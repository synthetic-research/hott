#!/usr/bin/env python3
"""Replay the archived Narya test cases without overwriting their evidence."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = "aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d"
SUITES = {
    "native": ("native", "results.json"),
    "obstruction": ("obstruction", "results.json"),
    "fibrancy": ("fibrancy", "checkpoint14-results.json"),
    "square": ("fibrancy", "results.json"),
}
NEGATIVE = {
    "bad_beta.ny": ("bad_beta", ()),
    "J_strict.ny": ("J_strict", ()),
    "negative.ny": ("bad", ("unequal constructors",)),
    "negative_boundary.ny": ("wrongBoundary", ("unequal head terms", "does not equal")),
    "negative_eta.ny": ("badForwardEta", ("unequal head terms", "does not equal")),
    "negative_back_eta.ny": ("backFiberRound", ("unequal head terms", "does not equal")),
}
BASE_FLAGS = ["-no-reformat", "-source-only", "-no-write-compiled", "-v"]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--suite", choices=["all", *SUITES], default="all")
    parser.add_argument("--output", type=Path, default=ROOT / "verification-run.json")
    parser.add_argument("--timeout", type=int, default=120)
    args = parser.parse_args()
    binary = args.binary.resolve()
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    if digest != PIN:
        parser.error("compiler SHA-256 differs from the recorded executable")
    output = args.output.resolve()
    archive_paths = {(ROOT / d / f).resolve() for d, f in SUITES.values()}
    if output in archive_paths:
        parser.error("output must not overwrite an archived execution report")
    version = subprocess.run([str(binary), "-version"], capture_output=True,
                             text=True, check=True, timeout=args.timeout)
    source = (ROOT / "native/tests/univalence.ny").read_bytes()
    blob = hashlib.sha1(f"blob {len(source)}\0".encode() + source).hexdigest()
    if blob != "a68d84a798abf8af02cb0293c75e7966858a3d8e":
        parser.error("upstream univalence source differs from the pinned blob")
    for directory in {d for d, _ in SUITES.values()}:
        for path in (ROOT / directory / "tests").glob("*.ny"):
            if re.search(r"(?m)^\s*axiom\b|¿|ʔ", path.read_text(encoding="utf-8")):
                parser.error(f"axiom or hole marker in {path}")
    report = {"compiler_sha256": digest, "version": version.stdout + version.stderr,
              "suite": args.suite, "tests": []}
    for suite in SUITES if args.suite == "all" else [args.suite]:
        directory, archive = SUITES[suite]
        baseline = json.loads((ROOT / directory / archive).read_text(encoding="utf-8"))
        if baseline.get("compiler_sha256", baseline.get("binary_sha256")) != digest:
            parser.error(f"archived report compiler mismatch: {suite}")
        for test in baseline["tests"]:
            file = test["file"]
            expected_exit = test.get("expected_exit", test.get("exit"))
            flags = test.get("flags", BASE_FLAGS + test.get("mode", []))
            original_log = test.get("log", test.get("stdout", "") + test.get("stderr", ""))
            command = [str(binary), *flags, file]
            error = None
            try:
                proc = subprocess.run(command, cwd=ROOT / directory / "tests",
                                      capture_output=True, text=True, timeout=args.timeout)
                log = proc.stdout + proc.stderr
                exit_code = proc.returncode
            except (OSError, subprocess.TimeoutExpired) as exc:
                log, exit_code, error = "", None, str(exc)
            ok = exit_code == expected_exit and error is None
            if expected_exit == 0:
                # Replay the original successful declarations, not only the exit code.
                declarations = set(re.findall(r"constant [^\n]+ defined", original_log))
                ok = ok and bool(declarations) and all(s in log for s in declarations)
                ok = ok and not any(s in log for s in ("error[", "hole ?", "axiom "))
            else:
                name, markers = NEGATIVE[file]
                ok = ok and "error[E0401]" in log and all(m in log for m in markers)
                ok = ok and f"constant {name} defined" not in log
            report["tests"].append({"suite": suite, "file": file, "flags": flags,
                                    "expected_exit": expected_exit, "exit": exit_code,
                                    "matched_expected": bool(ok), "error": error, "log": log})
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                              encoding="utf-8")
            print(suite, file, "PASS" if ok else "FAIL", flush=True)
    return 0 if all(t["matched_expected"] for t in report["tests"]) else 1

if __name__ == "__main__":
    sys.exit(main())
