#!/usr/bin/env python3
"""Replay the archived Narya test cases without overwriting their evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = "aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d"
UNIVALENCE_BLOB = "a68d84a798abf8af02cb0293c75e7966858a3d8e"
MANIFEST = "SHA256SUMS"
SUITES = {
    "native": ("native", "results.json"),
    "obstruction": ("obstruction", "results.json"),
    "fibrancy": ("fibrancy", "checkpoint14_results.json"),
    "square": ("fibrancy", "results.json"),
}
# Expected conversion rejections: the probe's constant and text its E0401 must contain.
NEGATIVE = {
    "bad_beta.ny": ("bad_beta", ("unequal head variables", "does not equal")),
    "J_strict.ny": ("J_strict", ("unequal head variables", "does not equal")),
    "negative.ny": ("bad", ("unequal constructors", "does not equal")),
    "negative_boundary.ny": ("wrongBoundary", ("unequal head terms", "does not equal")),
    "negative_eta.ny": ("badForwardEta", ("unequal head terms", "does not equal")),
    "negative_back_eta.ny": ("backFibreRound", ("unequal head terms", "does not equal")),
}
# Names changed after the archived runs: snake_case file names and UK spelling
# (fibre, centre). The archives keep the names they ran with; replays use these maps.
RENAMED_FILES = {
    "backtransfer.ny": "back_transfer.ny", "backwardstep.ny": "backward_step.ny",
    "bridgeiso.ny": "bridge_iso.ny", "directback.ny": "direct_back.ny",
    "directbridge.ny": "direct_bridge.ny", "directionfill.ny": "direction_fill.ny",
    "etaassembly.ny": "eta_assembly.ny", "fiberstep.ny": "fibre_step.ny",
    "genericlocal.ny": "generic_local.ny", "innercontract.ny": "inner_contract.ny",
    "innercriterion.ny": "inner_criterion.ny", "localboundary.ny": "local_boundary.ny",
    "longspec.ny": "long_spec.ny", "outercriterion.ny": "outer_criterion.ny",
    "relativelifts.ny": "relative_lifts.ny", "retracttotal.ny": "retract_total.ny",
    "reverseobs.ny": "reverse_obs.ny", "rooteta.ny": "root_eta.ny",
    "totalassembly.ny": "total_assembly.ny", "totalcriterion.ny": "total_criterion.ny",
    "uniformlocal.ny": "uniform_local.ny", "weaklocal.ny": "weak_local.ny",
}
RENAMED_CONSTANTS = {
    "BackFiber": "BackFibre", "backFiberRound": "backFibreRound",
    "backwardCenter": "backwardCentre", "centerPair": "centrePair", "eqvFiber": "eqvFibre",
    "eqvFiberProof": "eqvFibreProof", "fibBisimFromFiberFibrancy": "fibBisimFromFibreFibrancy",
    "Fiber": "Fibre", "FiberEta": "FibreEta",
    "fiberFibrancyFromFibBisim": "fibreFibrancyFromFibBisim",
    "fiberFibrancyFromFibTotal": "fibreFibrancyFromFibTotal", "fiberRound": "fibreRound",
    "FibFiberFibrancy": "FibFibreFibrancy",
    "fibTotalFromFiberFibrancy": "fibTotalFromFibreFibrancy", "forwardCenter": "forwardCentre",
    "ForwardFiber": "ForwardFibre", "fromFiber": "fromFibre", "LeftFiber": "LeftFibre",
    "leftFiber": "leftFibre", "ObsFiber": "ObsFibre", "overFiber": "overFibre",
    "RelativeFiber": "RelativeFibre", "ReverseFiber": "ReverseFibre",
    "reverseFiberContr": "reverseFibreContr", "RightFiber": "RightFibre",
    "rightFiber": "rightFibre",
}
BASE_FLAGS = ["-no-reformat", "-source-only", "-no-write-compiled", "-v"]
# A Narya diagnostic is a " ￫ severity[CODE]" line followed by " ￮ message" or by
# " ￭ file" and a source excerpt. File paths only ever appear inside the body.
HEADER = re.compile(r"^ ￫ (\w+)\[(\w+)\][ \t]*$", re.M)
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
        pair = source[i:i + 2]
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
    return [(head[1], head[2], log[head.end():end].strip("\n"))
            for head, end in zip(heads, ends)]


def defined(diags):
    """Names of the constants a log reports as defined."""
    names = set()
    for _, code, body in diags:
        match = DEFINED.fullmatch(body.split("\n", 1)[0]) if code == "I0000" else None
        if match:
            names.add(match[1])
    return names


def problems(file, tests_dir, negative, exit_code, log, original_log):
    """Reasons a replay does not reproduce its archived run; empty if it does."""
    found = []
    diags = diagnostics(log)
    names = defined(diags)
    archived = {RENAMED_CONSTANTS.get(n, n) for n in defined(diagnostics(original_log))}
    if not archived:
        found.append("archived log reports no declarations")
    missing = sorted(archived - names)
    if missing:
        found.append(f"{len(missing)} archived declarations not defined, e.g. {missing[0]}")
    if any(code in HOLE_OR_AXIOM or (code == "I0000" and HOLES.search(body.split("\n", 1)[0]))
           for _, code, body in diags):
        found.append("hole or axiom reported")
    errors = [(code, body) for severity, code, body in diags if severity in ("error", "bug")]
    if not negative:
        if exit_code != 0:
            found.append(f"exit {exit_code}, expected 0")
        if errors:
            found.append(f"{len(errors)} errors reported, expected none")
        return found
    name, markers = NEGATIVE[file]
    if exit_code != 1:
        found.append(f"exit {exit_code}, expected 1")
    if name in names:
        found.append(f"probe constant {name} was defined")
    if len(errors) != 1:
        found.append(f"{len(errors)} errors reported, expected exactly one")
        return found
    code, body = errors[0]
    first = body.split("\n", 1)[0]
    where = first[3:] if first.startswith(" ￭ ") else None
    if code != "E0401":
        found.append(f"error {code}, expected E0401")
    if where is None or (tests_dir / where).resolve() != (tests_dir / file).resolve():
        found.append(f"error reported in {where}, expected {file}")
    absent = [marker for marker in markers if marker not in body]
    if absent:
        found.append(f"error lacks {absent}")
    return found


def check_sources(refuse):
    """Check sources and archives against SHA256SUMS; return the manifest's digest."""
    if not (ROOT / MANIFEST).is_file():
        refuse(f"{MANIFEST} is missing")
    manifest = (ROOT / MANIFEST).read_bytes()
    pinned = {}
    for number, line in enumerate(manifest.decode("utf-8").splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", line)
        if not match:
            refuse(f"{MANIFEST} line {number} is not '<sha256>  <path>'")
        pinned[match[2]] = match[1]
    directories = sorted({d for d, _ in SUITES.values()})
    sources = {path.relative_to(ROOT).as_posix()
               for d in directories for path in (ROOT / d / "tests").glob("*.ny")}
    archives = {f"{d}/{f}" for d, f in SUITES.values()}
    unlisted = sorted((sources | archives) - set(pinned))
    if unlisted:
        refuse(f"not listed in {MANIFEST}: {', '.join(unlisted)}")
    for name, digest in sorted(pinned.items()):
        path = ROOT / name
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            refuse(f"{name} differs from {MANIFEST}")
    source = (ROOT / "native/tests/univalence.ny").read_bytes()
    if hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest() != UNIVALENCE_BLOB:
        refuse("upstream univalence source differs from the pinned blob")
    for name in sorted(sources):
        if FORBIDDEN.search(code_only((ROOT / name).read_text(encoding="utf-8"))):
            refuse(f"axiom or hole marker in {ROOT / name}")
    return hashlib.sha256(manifest).hexdigest()


def load_cases(selected, digest, refuse):
    """Archived test entries to replay, each checked against its expected outcome."""
    cases = []
    for suite in SUITES if selected == "all" else [selected]:
        directory, archive = SUITES[suite]
        baseline = json.loads((ROOT / directory / archive).read_text(encoding="utf-8"))
        if baseline.get("compiler_sha256", baseline.get("binary_sha256")) != digest:
            refuse(f"archived report compiler mismatch: {suite}")
        for test in baseline["tests"]:
            file = RENAMED_FILES.get(test["file"], test["file"])
            negative = file in NEGATIVE
            expected_exit = 1 if negative else 0
            outcome = "conversion rejection" if negative else "acceptance"
            label = test.get("expected", test.get("expected_exit", expected_exit))
            consistent = (test.get("exit", test.get("actual_exit")) == expected_exit
                          and test.get("matched_expected", test.get("matched")) is True
                          and label in (expected_exit, outcome))
            if not consistent:
                refuse(f"archived {suite} entry {test['file']} does not record "
                       f"the expected {outcome}")
            cases.append((suite, directory, file, test, negative, expected_exit))
    return cases


def as_text(output):
    """TimeoutExpired keeps partial output as bytes, even in text mode."""
    if isinstance(output, bytes):
        return output.decode("utf-8", "replace")
    return output or ""


def replay(args, report, refuse):
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    if digest != PIN:
        refuse("compiler SHA-256 differs from the recorded executable")
    report["compiler_sha256"] = digest
    version = subprocess.run([str(binary), "-version"], capture_output=True, encoding="utf-8",
                             errors="replace", check=True, timeout=args.timeout)
    report["version"] = version.stdout + version.stderr
    report["manifest_sha256"] = check_sources(refuse)
    cases = load_cases(args.suite, digest, refuse)
    for suite, directory, file, test, negative, expected_exit in cases:
        tests_dir = ROOT / directory / "tests"
        flags = test.get("flags", BASE_FLAGS + test.get("mode", []))
        original_log = test.get("log", test.get("stdout", "") + test.get("stderr", ""))
        error = None
        try:
            proc = subprocess.run([str(binary), *flags, file], cwd=tests_dir,
                                  capture_output=True, encoding="utf-8", errors="replace",
                                  timeout=args.timeout)
            log, exit_code = proc.stdout + proc.stderr, proc.returncode
        except subprocess.TimeoutExpired as exc:
            log = as_text(exc.stdout) + as_text(exc.stderr)
            exit_code, error = None, f"timed out after {args.timeout} seconds"
        except OSError as exc:
            log, exit_code, error = "", None, str(exc)
        found = problems(file, tests_dir, negative, exit_code, log, original_log)
        if error:
            found.insert(0, error)
        report["tests"].append({"suite": suite, "file": file, "archived_file": test["file"],
                                "flags": flags, "expected_exit": expected_exit, "exit": exit_code,
                                "matched_expected": not found, "error": error,
                                "problems": found, "log": log})
        print(suite, file, "FAIL: " + "; ".join(found) if found else "PASS", flush=True)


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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--suite", choices=["all", *SUITES], default="all")
    parser.add_argument("--output", type=Path, default=ROOT / "verification_run.json")
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    output = args.output.resolve()
    if (output in {(ROOT / d / f).resolve() for d, f in SUITES.values()}
            or output == (ROOT / MANIFEST).resolve()
            or output.parent in {(ROOT / d / "tests").resolve() for d, _ in SUITES.values()}):
        parser.error("output must not overwrite an archived report, SHA256SUMS or a test source")
    if output.is_dir():
        parser.error("output must be a file, not a directory")
    if output.is_file():
        output.unlink()  # an earlier run's report must not pass for this run's
    report = {"suite": args.suite, "complete": False, "passed": False, "error": None,
              "compiler_sha256": None, "version": None, "manifest_sha256": None, "tests": []}

    def refuse(message):
        report["error"] = message
        parser.error(message)

    try:
        replay(args, report, refuse)
        report["complete"] = True
    finally:
        report["passed"] = (report["complete"] and bool(report["tests"])
                            and all(t["matched_expected"] for t in report["tests"]))
        write_report(output, report)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
