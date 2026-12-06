#!/usr/bin/env python3
"""Check the current Narya sources, replay the archived runs on their snapshot, or lay
the sources out with Narya's own formatter.

  check   Check every file listed in tests.json from source with a build of the
          pinned Narya revision: one process per suite and flag set, and one per
          expected rejection.
  replay  Rerun each case of the archived reports with the exact archived binary,
          against the tagged snapshot of the sources they ran on.
  format  Run Narya's formatter over a copy of every listed file Narya accepts, and
          write back the files whose layout changes; with --check, only list them.

None of them uses Narya's compiled-file cache. check and replay write nothing into the
repository except their reports; format rewrites only the sources it reformats.
"""

import argparse
import difflib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "tests.json"
PINS = ROOT / "pins.json"
# Check every file from source, and write nothing next to the sources.
SOURCE_FLAGS = ["-no-reformat", "-source-only", "-no-write-compiled", "-v"]
DEFAULT_SNAPSHOT = "checkpoint-xv-import"
# Each tagged snapshot's commit, which its tag must still name, and its archived reports
# and expected rejections, under the names they ran with: the probe constant, and text its
# E0401 conversion error must contain.
SNAPSHOTS = {
    "checkpoint-xv-import": {
        "commit": "0209179494b507901d813f97f26a091335a00da8f18d76df0c85c9e62373beff",
        "suites": {
            "native": ("native", "results.json"),
            "obstruction": ("obstruction", "results.json"),
            "fibrancy": ("fibrancy", "checkpoint14-results.json"),
            "square": ("fibrancy", "results.json"),
        },
        "rejects": {
            "bad_beta.ny": ("bad_beta", ("unequal head variables", "does not equal")),
            "J_strict.ny": ("J_strict", ("unequal head variables", "does not equal")),
            "negative.ny": ("bad", ("unequal constructors", "does not equal")),
            "negative_boundary.ny": ("wrongBoundary", ("unequal head terms", "does not equal")),
            "negative_eta.ny": ("badForwardEta", ("unequal head terms", "does not equal")),
            "negative_back_eta.ny": ("backFiberRound", ("unequal head terms", "does not equal")),
        },
    },
}
VERSION = re.compile(r"built from commit (\S+)")
# A Narya diagnostic is a " ￫ severity[CODE]" line followed by " ￮ message" or by
# " ￭ file" and a source excerpt. File paths only ever appear inside the body.
HEADER = re.compile(r"^ ￫ (\w+)\[(\w+)\][ \t]*$", re.MULTILINE)
DEFINED = re.compile(r" ￮ constant (.+) defined(?:, containing \d+ holes?)?")
# Axiom assumed, hole, open holes, file contains open holes.
HOLE_OR_AXIOM = {"I0001", "I3003", "W3000", "E3002"}
HOLES = re.compile(r", containing \d+ holes?:?")
# Outside comments and strings, ? ¿ ʔ ⁇ are holes or hole syntax.
FORBIDDEN = re.compile(r"(?m)^\s*axiom\b|[?¿ʔ⁇]")


def code_only(source):
    """Drop Narya comments (` to end of line, nested {` `}) and string literals."""
    out, i, depth = [], 0, 0
    while i < len(source):
        pair = source[i : i + 2]
        if depth:  # inside a block comment, which may nest
            if pair in ("{`", "`}"):
                depth += 1 if pair == "{`" else -1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
        elif pair == "{`":
            depth, i = 1, i + 2
        elif source[i] == "`":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def diagnostics(log):
    """Split a Narya log into (severity, code, body) triples."""
    heads = list(HEADER.finditer(log))
    ends = [head.start() for head in heads[1:]] + [len(log)]
    return [(head[1], head[2], log[head.end() : end].strip("\n")) for head, end in zip(heads, ends)]


def defined(diags):
    """Names of the constants a log reports as defined."""
    names = set()
    for _, code, body in diags:
        match = DEFINED.fullmatch(body.split("\n", 1)[0]) if code == "I0000" else None
        if match:
            names.add(match[1])
    return names


def errors(diags):
    """The error diagnostics, as (code, body) pairs."""
    return [(code, body) for severity, code, body in diags if severity in ("error", "bug")]


def location(body):
    """The file an error diagnostic points at, if it names one."""
    first = body.split("\n", 1)[0]
    return first[3:] if first.startswith(" ￭ ") else None


def hole_or_axiom(diags):
    return (
        ["hole or axiom reported"]
        if any(
            code in HOLE_OR_AXIOM or (code == "I0000" and HOLES.search(body.split("\n", 1)[0]))
            for _, code, body in diags
        )
        else []
    )


def accept_problems(exit_code, diags):
    """Reasons a run expected to succeed did not; empty if it did."""
    found = hole_or_axiom(diags)
    if exit_code != 0:
        found.append(f"exit {exit_code}, expected 0")
    errs = errors(diags)
    if errs:
        places = sorted({Path(location(body) or "?").name for _, body in errs})
        found.append(f"{len(errs)} errors reported, expected none (in {', '.join(places)})")
    return found


def reject_problems(file, tests_dir, probe, code, markers, exit_code, diags):
    """Reasons a run expected to fail with one particular error did not."""
    found = hole_or_axiom(diags)
    if exit_code != 1:
        found.append(f"exit {exit_code}, expected 1")
    if probe in defined(diags):
        found.append(f"probe constant {probe} was defined")
    errs = errors(diags)
    if len(errs) != 1:
        found.append(f"{len(errs)} errors reported, expected exactly one")
        return found
    got, body = errs[0]
    where = location(body)
    if got != code:
        found.append(f"error {got}, expected {code}")
    if where is None or (tests_dir / where).resolve() != (tests_dir / file).resolve():
        found.append(f"error reported in {where}, expected {file}")
    absent = [marker for marker in markers if marker not in body]
    if absent:
        found.append(f"error lacks {absent}")
    return found


def as_text(output):
    """TimeoutExpired keeps partial output as bytes, even in text mode."""
    if isinstance(output, bytes):
        return output.decode("utf-8", "replace")
    return output or ""


def run_narya(binary, args, cwd, timeout):
    """Run Narya once: (exit code or None, output, why it did not run or None, seconds)."""
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [str(binary), *args],
            cwd=cwd,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
        result = proc.returncode, proc.stdout + proc.stderr, None
    except subprocess.TimeoutExpired as exc:
        result = (
            None,
            as_text(exc.stdout) + as_text(exc.stderr),
            f"timed out after {timeout} seconds",
        )
    except OSError as exc:
        result = None, "", str(exc)
    return (*result, round(time.monotonic() - start, 2))


def compiler(path, report, timeout, refuse):
    """Record the executable's SHA-256 and version; return the executable and version."""
    binary = path.resolve()
    if not binary.is_file():
        refuse(f"no Narya executable at {path}")
    report["compiler_sha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
    exit_code, version, error, _ = run_narya(binary, ["-version"], ROOT, timeout)
    report["version"] = version
    if exit_code != 0:
        refuse(f"{path} -version failed: {error or version.strip() or f'exit {exit_code}'}")
    return binary, version


def git_blob_sha1(data):
    """The SHA-1 Git blob name of some bytes, as upstream repositories record it."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def scan(tests_dir, names, refuse):
    """Refuse axioms and holes in the sources; return each file's SHA-256."""
    digests = {}
    for name in names:
        data = (tests_dir / name).read_bytes()
        if FORBIDDEN.search(code_only(data.decode("utf-8", "replace"))):
            refuse(f"axiom or hole marker in {tests_dir / name}")
        digests[name] = hashlib.sha256(data).hexdigest()
    return digests


# check ------------------------------------------------------------------------------


def load_manifest(refuse):
    """tests.json: the flag sets, and each suite's files with their flags and expectations."""
    try:
        manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
        flag_sets, suites = manifest["flag_sets"], manifest["suites"]
        for suite, files in suites.items():
            for name, entry in files.items():
                if entry["flags"] not in flag_sets:
                    raise ValueError(f"{suite}/{name} names no flag set {entry['flags']!r}")
                rejects = entry.get("rejects")
                if rejects is not None and not (
                    isinstance(rejects["probe"], str)
                    and isinstance(rejects["error"], str)
                    and all(isinstance(m, str) for m in rejects["markers"])
                ):
                    raise ValueError(f"{suite}/{name} has a malformed rejects entry")
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        refuse(f"cannot use {MANIFEST.name}: {type(exc).__name__}: {exc}")
    # Manifest names are POSIX paths relative to each suite root. Discover
    # recursively, including theory modules outside tests/; no source may
    # disappear from the checked development merely by moving directories.
    expected = {f"{suite}/{name}" for suite, files in suites.items() for name in files}
    present = {
        path.relative_to(ROOT).as_posix()
        for path in ROOT.rglob("*.ny")
        if path.is_file() and ".git" not in path.relative_to(ROOT).parts
    }
    unlisted = sorted(present - expected)
    if unlisted:
        refuse(
            f"not in {MANIFEST.name}: " + ", ".join(unlisted) + "; list each file with its flag set"
        )
    missing = sorted(expected - present)
    if missing:
        refuse(f"in {MANIFEST.name} but missing: " + ", ".join(missing))
    return flag_sets, suites


def git_state(paths):
    """The checkout's commit, and which of `paths` differ from it; None outside Git."""
    try:
        commit = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
        ).stdout.strip()
        status = subprocess.run(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", *paths],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return {"commit": commit, "uncommitted": [line[3:] for line in status.splitlines()]}


def record_run(report, suite, args, files, outcome):
    exit_code, log, error, seconds = outcome
    report["runs"].append(
        {
            "suite": suite,
            "args": args,
            "files": files,
            "exit": exit_code,
            "error": error,
            "seconds": seconds,
            "log": log,
        }
    )
    return len(report["runs"]) - 1


def record_test(report, suite, name, flag_set, expect, run, found):
    report["tests"].append(
        {
            "suite": suite,
            "file": name,
            "flags": flag_set,
            "expect": expect,
            "run": run,
            "passed": not found,
            "problems": found,
        }
    )
    print("check", suite, name, "FAIL: " + "; ".join(found) if found else "PASS", flush=True)


def check_accepted(binary, suite, flag_set, args, names, timeout, report):
    """Files expected to succeed: all in one process, and one each if that fails."""
    tests_dir = ROOT / suite
    outcome = run_narya(binary, [*args, *names], tests_dir, timeout)
    run = record_run(report, suite, args, names, outcome)
    found = [outcome[2]] if outcome[2] else []
    found += accept_problems(outcome[0], diagnostics(outcome[1]))
    if not found or len(names) == 1:
        for name in names:
            record_test(report, suite, name, flag_set, "accept", run, found)
        return
    print(
        f"check {suite}: {len(names)} {flag_set} files together: {'; '.join(found)}; "
        "checking each alone",
        flush=True,
    )
    for code, body in errors(diagnostics(outcome[1])):
        print(f"Narya {code}: {body}", flush=True)
    for name in names:
        outcome = run_narya(binary, [*args, name], tests_dir, timeout)
        run = record_run(report, suite, args, [name], outcome)
        alone = [outcome[2]] if outcome[2] else []
        alone += accept_problems(outcome[0], diagnostics(outcome[1]))
        record_test(report, suite, name, flag_set, "accept", run, alone)


def check_rejected(binary, suite, flag_set, args, name, rejects, timeout, report):
    """A file expected to fail with one particular error, in a process of its own."""
    tests_dir = ROOT / suite
    outcome = run_narya(binary, [*args, name], tests_dir, timeout)
    run = record_run(report, suite, args, [name], outcome)
    found = [outcome[2]] if outcome[2] else []
    found += reject_problems(
        name,
        tests_dir,
        rejects["probe"],
        rejects["error"],
        rejects["markers"],
        outcome[0],
        diagnostics(outcome[1]),
    )
    record_test(report, suite, name, flag_set, "reject", run, found)


def select_suites(name, suites, refuse):
    """The suites that a --suite argument names."""
    if name != "all" and name not in suites:
        refuse(f"no suite {name} in {MANIFEST.name}; choose from {', '.join(suites)} or all")
    return list(suites) if name == "all" else [name]


def pinned_compiler(args, report, refuse):
    """The given Narya, refused if it reports a revision other than the pinned one, unless
    --any-revision; the report records both revisions and whether they agree."""
    try:
        pinned = json.loads(PINS.read_text(encoding="utf-8"))["narya"]["sha"]
    except (OSError, ValueError, KeyError, TypeError) as exc:
        refuse(f"cannot read the pinned Narya revision from {PINS.name}: {exc}")
    binary, version = compiler(args.binary, report, args.timeout, refuse)
    match = VERSION.search(version)
    revision = match[1] if match else None
    reference = bool(revision) and len(revision) >= 7 and pinned.startswith(revision)
    report.update(pinned_revision=pinned, revision=revision, reference=reference)
    if not reference and not args.any_revision:
        refuse(
            f"this Narya reports revision {revision or 'unknown'}, not the pinned "
            f"{pinned[:8]}; pass --any-revision for a compatibility run"
        )
    return binary


def accepted_groups(entries):
    """The files expected to succeed, grouped by flag set."""
    groups = {}
    for name in sorted(entries):
        if "rejects" not in entries[name]:
            groups.setdefault(entries[name]["flags"], []).append(name)
    return groups


def check(args, report, refuse):
    flag_sets, suites = load_manifest(refuse)
    selected = select_suites(args.suite, suites, refuse)
    binary = pinned_compiler(args, report, refuse)
    report["manifest_sha256"] = hashlib.sha256(MANIFEST.read_bytes()).hexdigest()
    for suite in selected:
        tests_dir = ROOT / suite
        digests = scan(tests_dir, sorted(suites[suite]), refuse)
        report["files"].update({f"{suite}/{n}": d for n, d in digests.items()})
        for name, entry in sorted(suites[suite].items()):
            blob = entry.get("upstream_blob")
            if blob and git_blob_sha1((tests_dir / name).read_bytes()) != blob:
                refuse(f"{suite}/{name} differs from its upstream copy (Git blob {blob})")
    report["git"] = git_state([MANIFEST.name, *selected])
    for suite in selected:
        entries = suites[suite]
        for flag_set, names in accepted_groups(entries).items():
            check_accepted(
                binary,
                suite,
                flag_set,
                [*flag_sets[flag_set], *SOURCE_FLAGS],
                names,
                args.timeout,
                report,
            )
        for name in sorted(entries):
            if "rejects" in entries[name]:
                flag_set = entries[name]["flags"]
                check_rejected(
                    binary,
                    suite,
                    flag_set,
                    [*flag_sets[flag_set], *SOURCE_FLAGS],
                    name,
                    entries[name]["rejects"],
                    args.timeout,
                    report,
                )


# format -----------------------------------------------------------------------------

# Narya reformats each file named on its command line that it accepts, in place.
FORMAT_FLAGS = ["-source-only", "-no-write-compiled"]
DIFF_LINES = 500


def format_sources(args, refuse):
    """Lay the listed sources out with Narya's formatter; return the exit status."""
    flag_sets, suites = load_manifest(refuse)
    selected = select_suites(args.suite, suites, refuse)
    binary = pinned_compiler(args, {}, refuse)
    changed, total = [], 0
    with tempfile.TemporaryDirectory(prefix="hott-format-") as temporary:
        for suite in selected:
            tests_dir = ROOT / suite
            copy = Path(temporary) / suite
            shutil.copytree(tests_dir, copy, ignore=shutil.ignore_patterns("*.nyo", "*.bak.*"))
            # Narya leaves a file it stops on as it is, so the expected rejections keep
            # their own layout.
            for flag_set, names in accepted_groups(suites[suite]).items():
                exit_code, output, error, _ = run_narya(
                    binary, [*flag_sets[flag_set], *FORMAT_FLAGS, *names], copy, args.timeout
                )
                if exit_code != 0:
                    errs = errors(diagnostics(output))
                    if errs:
                        for code, body in errs:
                            print(f"Narya {code}: {body}", file=sys.stderr, flush=True)
                    elif output:
                        print(output[-8000:], file=sys.stderr, flush=True)
                    refuse(
                        f"Narya did not accept the {flag_set} files of {suite} "
                        f"({error or f'exit {exit_code}'}), so it formats none of them; "
                        "verify.py check shows why"
                    )
                for name in names:
                    total += 1
                    before, after = (tests_dir / name).read_bytes(), (copy / name).read_bytes()
                    if after != before:
                        changed.append((f"{suite}/{name}", tests_dir / name, before, after))
    if not args.check:
        for _, path, _, after in changed:
            path.write_bytes(after)
        print(f"format: {len(changed)} of {total} files reformatted")
        return 0
    for label, _, before, after in changed:
        diff = list(
            difflib.unified_diff(
                before.decode("utf-8", "replace").splitlines(keepends=True),
                after.decode("utf-8", "replace").splitlines(keepends=True),
                label,
                f"{label} (Narya's layout)",
                n=1,
            )
        )
        sys.stdout.writelines(
            line if line.endswith("\n") else line + "\n" for line in diff[:DIFF_LINES]
        )
        if len(diff) > DIFF_LINES:
            print(f"... and {len(diff) - DIFF_LINES} more lines of difference")
    advice = "; python3 verify.py format <narya> lays them out" if changed else ""
    print(f"format: {len(changed)} of {total} files are not in Narya's layout{advice}")
    return 1 if changed else 0


# replay -----------------------------------------------------------------------------


def same_file(path, other):
    """Whether two paths name one file, through symbolic or hard links."""
    try:
        return path.samefile(other)
    except OSError:
        return False


def tracked(path):
    """Whether Git tracks this path in the repository."""
    try:
        return (
            subprocess.run(
                ["git", "ls-files", "--error-unmatch", "--", str(path)],
                cwd=ROOT,
                capture_output=True,
                check=False,
            ).returncode
            == 0
        )
    except OSError:
        return False


def extract_snapshot(tag, expected, directories, into, refuse):
    """Unpack the snapshot's suite directories, once its tag is shown to name the expected
    commit; return that commit."""
    try:
        commit = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", f"refs/tags/{tag}^{{commit}}"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        refuse(f"the {tag} tag is not available here; fetch it with: git fetch origin tag {tag}")
    if commit != expected:
        refuse(f"the {tag} tag names commit {commit}, not the recorded snapshot {expected}")
    try:
        archive = subprocess.run(
            ["git", "archive", "--format=tar", commit, *directories],
            cwd=ROOT,
            capture_output=True,
            check=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        refuse(f"could not unpack commit {commit} of the {tag} tag")
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(into, filter="data")
    return commit


def load_cases(tree, snapshot, selected, digest, refuse):
    """The archived reports, and their cases, each checked against its expected outcome."""
    baselines, cases = {}, []
    for suite in snapshot["suites"] if selected == "all" else [selected]:
        directory, archive = snapshot["suites"][suite]
        baseline = json.loads((tree / directory / archive).read_text(encoding="utf-8"))
        if baseline.get("compiler_sha256", baseline.get("binary_sha256")) != digest:
            refuse(f"this executable is not the one recorded in {directory}/{archive}")
        baselines[suite] = baseline
        for test in baseline["tests"]:
            reject = snapshot["rejects"].get(test["file"])
            expected_exit = 1 if reject else 0
            outcome = "conversion rejection" if reject else "acceptance"
            label = test.get("expected", test.get("expected_exit", expected_exit))
            consistent = (
                test.get("exit", test.get("actual_exit")) == expected_exit
                and test.get("matched_expected", test.get("matched")) is True
                and label in (expected_exit, outcome)
            )
            if not consistent:
                refuse(
                    f"archived {suite} entry {test['file']} does not record the expected {outcome}"
                )
            cases.append((suite, directory, test, reject, expected_exit))
    return baselines, cases


def replay_problems(file, tests_dir, reject, exit_code, log, original_log):
    """Reasons a replay does not reproduce its archived run; empty if it does."""
    diags = diagnostics(log)
    archived = defined(diagnostics(original_log))
    found = [] if archived else ["archived log reports no declarations"]
    missing = sorted(archived - defined(diags))
    if missing:
        found.append(f"{len(missing)} archived declarations not defined, e.g. {missing[0]}")
    if reject is None:
        return found + accept_problems(exit_code, diags)
    probe, markers = reject
    return found + reject_problems(file, tests_dir, probe, "E0401", markers, exit_code, diags)


def replay(args, report, refuse):
    snapshot = SNAPSHOTS.get(args.snapshot)
    if snapshot is None:
        refuse(f"no replay table for snapshot {args.snapshot}; known: {', '.join(SNAPSHOTS)}")
    if args.suite != "all" and args.suite not in snapshot["suites"]:
        refuse(
            f"no suite {args.suite} in {args.snapshot}; choose from "
            f"{', '.join(snapshot['suites'])} or all"
        )
    binary, _ = compiler(args.binary, report, args.timeout, refuse)
    report["snapshot"] = args.snapshot
    directories = sorted({directory for directory, _ in snapshot["suites"].values()})
    with tempfile.TemporaryDirectory(prefix="hott-replay-") as temporary:
        tree = Path(temporary)
        report["snapshot_commit"] = extract_snapshot(
            args.snapshot, snapshot["commit"], directories, tree, refuse
        )
        baselines, cases = load_cases(tree, snapshot, args.suite, report["compiler_sha256"], refuse)
        for directory in sorted({case[1] for case in cases}):
            tests_dir = tree / directory / "tests"
            scan(tests_dir, sorted(path.name for path in tests_dir.glob("*.ny")), refuse)
        blob = baselines.get("native", {}).get("source_git_blob_sha1")
        if blob and git_blob_sha1((tree / "native/tests/univalence.ny").read_bytes()) != blob:
            refuse("the snapshot's native/tests/univalence.ny is not the archived source blob")
        for suite, directory, test, reject, expected_exit in cases:
            tests_dir = tree / directory / "tests"
            flags = test.get("flags", SOURCE_FLAGS + test.get("mode", []))
            original_log = test.get("log", test.get("stdout", "") + test.get("stderr", ""))
            exit_code, log, error, seconds = run_narya(
                binary, [*flags, test["file"]], tests_dir, args.timeout
            )
            found = replay_problems(test["file"], tests_dir, reject, exit_code, log, original_log)
            if error:
                found.insert(0, error)
            report["tests"].append(
                {
                    "suite": suite,
                    "file": test["file"],
                    "flags": flags,
                    "expected_exit": expected_exit,
                    "exit": exit_code,
                    "passed": not found,
                    "error": error,
                    "seconds": seconds,
                    "problems": found,
                    "log": log,
                }
            )
            print(
                "replay",
                suite,
                test["file"],
                "FAIL: " + "; ".join(found) if found else "PASS",
                flush=True,
            )


# main -------------------------------------------------------------------------------


def write_report(output, report):
    """Replace the report in one step, so nobody reads a half-written file."""
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if output.exists() and not output.is_file():  # a device such as /dev/null
        output.write_text(text, encoding="utf-8")
        return
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(f".{output.name}.tmp")
    temporary.write_text(text, encoding="utf-8")
    os.replace(temporary, output)


def main():
    sys.stdout.reconfigure(errors="backslashreplace")
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)
    check_parser = commands.add_parser(
        "check", help="check the current sources with a build of the pinned Narya revision"
    )
    check_parser.add_argument("binary", type=Path)
    check_parser.add_argument("--suite", default="all", help="a suite in tests.json, or all")
    check_parser.add_argument(
        "--any-revision",
        action="store_true",
        help="accept another Narya revision; the report then records a "
        "compatibility run, not reference verification",
    )
    check_parser.add_argument("--output", type=Path, default=ROOT / "verification_check.json")
    replay_parser = commands.add_parser(
        "replay", help="rerun the archived reports with the archived binary on their snapshot"
    )
    replay_parser.add_argument("binary", type=Path)
    replay_parser.add_argument(
        "--suite", default="all", help="native, obstruction, fibrancy, square, or all"
    )
    replay_parser.add_argument(
        "--snapshot", default=DEFAULT_SNAPSHOT, help="the tag of the sources the archived runs used"
    )
    replay_parser.add_argument("--output", type=Path, default=ROOT / "verification_replay.json")
    format_parser = commands.add_parser(
        "format", help="lay out the listed sources with Narya's own formatter"
    )
    format_parser.add_argument("binary", type=Path)
    format_parser.add_argument(
        "--check",
        action="store_true",
        help="change nothing; list the files not in Narya's layout, and fail if there are any",
    )
    format_parser.add_argument("--suite", default="all", help="a suite in tests.json, or all")
    format_parser.add_argument(
        "--any-revision",
        action="store_true",
        help="accept another Narya revision, whose formatter may lay code out differently",
    )
    for sub in (check_parser, replay_parser, format_parser):
        sub.add_argument(
            "--timeout",
            type=int,
            default=1800,
            help="seconds allowed for each Narya process (default 1800)",
        )
    args = parser.parse_args()
    if args.command == "format":
        return format_sources(args, parser.error)
    output = args.output.resolve()
    protected = {
        MANIFEST.resolve(),
        PINS.resolve(),
        Path(__file__).resolve(),
        *(path.resolve() for path in ROOT.glob("*/*results.json")),
    }
    if (
        output in protected
        or (output.is_relative_to(ROOT) and output.suffix == ".ny")
        or output.parent in {p.resolve() for p in ROOT.glob("*/tests")}
        or same_file(output, args.binary)
        or tracked(output)
    ):
        parser.error(
            "output must not overwrite the Narya executable, tests.json, pins.json, "
            "an archived report, a test source or any other file Git tracks"
        )
    if output.is_dir():
        parser.error("output must be a file, not a directory")
    if output.is_file():
        output.unlink()  # an earlier run's report must not pass for this run's
    report = {
        "mode": args.command,
        "suite": args.suite,
        "complete": False,
        "passed": False,
        "error": None,
        "compiler_sha256": None,
        "version": None,
    }
    if args.command == "check":
        report.update(
            pinned_revision=None,
            revision=None,
            reference=None,
            manifest_sha256=None,
            git=None,
            files={},
            runs=[],
            tests=[],
        )
    else:
        report.update(snapshot=None, snapshot_commit=None, tests=[])

    def refuse(message):
        report["error"] = message
        parser.error(message)

    try:
        (check if args.command == "check" else replay)(args, report, refuse)
        report["complete"] = True
    finally:
        tests = report["tests"]
        report["passed"] = report["complete"] and bool(tests) and all(t["passed"] for t in tests)
        write_report(output, report)
    passed = sum(t["passed"] for t in report["tests"])
    if args.command == "check":
        kind = (
            "the pinned revision"
            if report["reference"]
            else "a compatibility run, not the pinned revision"
        )
        print(
            f"check: {passed} of {len(tests)} files as expected, Narya "
            f"{report['revision']} ({kind}); report {output}"
        )
    else:
        print(
            f"replay: {passed} of {len(tests)} archived cases reproduced on "
            f"{report['snapshot']}; report {output}"
        )
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
