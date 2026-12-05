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
    "negative_boundary.ny": ("wrong_boundary", ("unequal head terms", "does not equal")),
    "negative_eta.ny": ("bad_forward_eta", ("unequal head terms", "does not equal")),
    "negative_back_eta.ny": ("back_fibre_round", ("unequal head terms", "does not equal")),
}
# Names changed after the archived runs: snake_case file and term names, PascalCase
# type families and UK spelling (fibre, centre). The archives keep the names they
# ran with; replays use these maps.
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
    "actualBridgeEqv": "actual_bridge_eqv", "actualLeft": "actual_left",
    "actualRight": "actual_right", "actualTuple": "actual_tuple", "alignLeft": "align_left",
    "alignRight": "align_right", "allBisim": "all_bisim", "apComp": "ap_comp",
    "apInject": "ap_inject", "apTwo": "ap_two", "backCanonical": "back_canonical",
    "backChild": "back_child", "backChildCode": "BackChildCode", "backChildObs": "BackChildObs",
    "backChildSpec": "back_child_spec", "backCompare": "back_compare",
    "backCompareAt": "back_compare_at", "BackFiber": "BackFibre",
    "backFiberRound": "back_fibre_round", "backInputEqv": "back_input_eqv",
    "backLeft": "back_left", "backRight": "back_right", "backRound": "back_round",
    "backStepCodeEqv": "back_step_code_eqv", "backTransfer": "back_transfer",
    "backwardCenter": "backward_centre", "backwardInner": "backward_inner",
    "badForwardEta": "bad_forward_eta", "bisimOuter11": "bisim_outer11",
    "bisimTotal11": "bisim_total11", "bridgeBackNatural": "bridge_back_natural",
    "bridgeBackRepath": "bridge_back_repath", "bridgeSpec": "bridge_spec",
    "cancelLeft": "cancel_left", "cancelRight": "cancel_right", "centerPair": "centre_pair",
    "childAt": "child_at", "childSectionEqv": "child_section_eqv",
    "childSideFill": "child_side_fill", "childSideState": "child_side_state",
    "childState": "child_state", "chooseActual": "choose_actual",
    "chooseCoherence": "choose_coherence", "chooseObs": "choose_obs", "chooseWit": "choose_wit",
    "collapseBisim": "collapse_bisim", "collapseTotal": "collapse_total",
    "compareLift": "compare_lift", "composeEqv": "compose_eqv", "constantM": "constant_m",
    "contrBridge": "contr_bridge", "contrPairBridge": "contr_pair_bridge",
    "counterBisim": "counter_bisim", "crossChild": "cross_child",
    "crossLeftFill": "cross_left_fill", "crossParams": "cross_params",
    "crossRightFill": "cross_right_fill", "crossSideX0": "cross_side_x0",
    "crossSideX1": "cross_side_x1", "crossSideY0": "cross_side_y0",
    "crossSideY1": "cross_side_y1", "crossX0": "cross_x0", "crossX1": "cross_x1",
    "crossY0": "cross_y0", "crossY1": "cross_y1", "decodeBack": "decode_back",
    "decodeBackFst": "decode_back_fst", "decodeBackSnd": "decode_back_snd",
    "decodeFst": "decode_fst", "decodeSnd": "decode_snd", "decodeStep": "decode_step",
    "diagonalBisim": "diagonal_bisim", "directBackward": "direct_backward",
    "directBackwardLift": "direct_backward_lift",
    "directBackwardLiftAt": "direct_backward_lift_at", "directForward": "direct_forward",
    "directForwardLift": "direct_forward_lift", "encodeBack": "encode_back",
    "encodeStep": "encode_step", "eqvFiber": "eqv_fibre", "eqvFiberProof": "eqv_fibre_proof",
    "exposeM": "expose_m", "faceX0": "face_x0", "faceX1": "face_x1", "faceY0": "face_y0",
    "faceY1": "face_y1", "fibBisimAssumingEta": "fib_bisim_assuming_eta",
    "fibBisimFrom11": "fib_bisim_from11",
    "fibBisimFromFiberFibrancy": "fib_bisim_from_fibre_fibrancy",
    "fibBisimFromTotal": "fib_bisim_from_total", "fibBisimWithLifts": "fib_bisim_with_lifts",
    "Fiber": "Fibre", "FiberEta": "FibreEta",
    "fiberFibrancyFromFibBisim": "fibre_fibrancy_from_fib_bisim",
    "fiberFibrancyFromFibTotal": "fibre_fibrancy_from_fib_total", "fiberRound": "fibre_round",
    "FibFiberFibrancy": "FibFibreFibrancy", "fibLifts": "fib_lifts",
    "fibTotal11AssumingEta": "fib_total11_assuming_eta",
    "fibTotalFromBisim": "fib_total_from_bisim",
    "fibTotalFromFiberFibrancy": "fib_total_from_fibre_fibrancy", "fillSquare": "fill_square",
    "fillSquareFst": "fill_square_fst", "fillSquareSnd": "fill_square_snd",
    "firstDirectionLaw": "first_direction_law", "firstStep": "first_step",
    "forgetBoundary": "forget_boundary", "forgetClaim": "forget_claim",
    "forwardCenter": "forward_centre", "ForwardFiber": "ForwardFibre",
    "forwardInner": "forward_inner", "fromFiber": "from_fibre", "fullCross": "full_cross",
    "graphBridge": "graph_bridge", "graphPair": "graph_pair", "graphRound": "graph_round",
    "graphToSupport": "graph_to_support", "graphTriangle": "graph_triangle",
    "graphUnbridge": "graph_unbridge", "higherBackward": "higher_backward",
    "higherBackwardLift": "higher_backward_lift", "higherBackwardPair": "higher_backward_pair",
    "higherForward": "higher_forward", "higherForwardLift": "higher_forward_lift",
    "higherForwardPair": "higher_forward_pair", "idCompareAt": "id_compare_at",
    "idEqv": "id_eqv", "imageCoherence": "image_coherence", "innerConcat": "inner_concat",
    "innerContrBridge": "inner_contr_bridge", "innerInverse": "inner_inverse",
    "innerTotal": "inner_total", "inputEqv": "input_eqv", "inverseEqv": "inverse_eqv",
    "labelBisim": "label_bisim", "leftActual": "left_actual", "leftActualAt": "left_actual_at",
    "leftAt": "left_at", "leftCode": "LeftCode", "leftContr": "left_contr",
    "leftCross": "left_cross", "leftCrossCoherence": "left_cross_coherence",
    "leftCrossLift": "left_cross_lift", "leftEdge": "left_edge", "LeftFiber": "LeftFibre",
    "leftFiber": "LeftObsFibre", "leftFullCross": "left_full_cross",
    "leftImageLaw": "left_image_law", "leftPair": "left_pair", "leftPath": "left_path",
    "leftPathAtImage": "left_path_at_image", "leftSpec": "left_spec",
    "leftSquare": "left_square", "leftTuplePath": "left_tuple_path",
    "liftSource": "lift_source", "localCoherence": "local_coherence",
    "localCross": "local_cross", "localCrossLift": "local_cross_lift",
    "localLeft": "local_left", "localRight": "local_right", "longChild": "long_child",
    "longChildFill": "long_child_fill", "longLeft": "long_left",
    "longLeftFill": "long_left_fill", "longRight": "long_right",
    "longRightFill": "long_right_fill", "nextAt": "next_at", "nextInterface": "next_interface",
    "noOuterLeftInverse": "no_outer_left_inverse", "noRootEta": "no_root_eta",
    "obsAtImage": "obs_at_image", "obsContract": "obs_contract",
    "obsContractPath": "obs_contract_path", "observedLeftPath": "observed_left_path",
    "observedRightPath": "observed_right_path", "ObsFiber": "ObsFibre",
    "originalCross": "original_cross", "outer11Bridge": "outer11_bridge",
    "overFiber": "over_fibre", "packActual": "pack_actual", "packWeak": "pack_weak",
    "pairBridgeEqv": "pair_bridge_eqv", "pairCode": "PairCode", "pairDecode": "pair_decode",
    "pairDecodeAt": "pair_decode_at", "pairEncode": "pair_encode", "pairRound": "pair_round",
    "pathAt": "path_at", "pathAtImage": "path_at_image", "pathImageLaw": "path_image_law",
    "pGood": "p_good", "piBridgeEqv": "pi_bridge_eqv", "piContr": "pi_contr",
    "plainBisim": "plain_bisim", "plainCorr": "plain_corr", "pointEqv": "point_eqv",
    "projectCrossEq": "project_cross_eq", "pullLeft": "pull_left",
    "pullLeftCompare": "pull_left_compare", "pullRight": "pull_right",
    "pullRightCompare": "pull_right_compare", "rebuiltCross": "rebuilt_cross",
    "reindexLift": "reindex_lift", "reindexTree": "reindex_tree",
    "RelativeFiber": "RelativeFibre", "relativeLifts": "relative_lifts",
    "requiredBoundary": "required_boundary", "retractContr": "retract_contr",
    "reverseBisim": "reverse_bisim", "ReverseFiber": "ReverseFibre",
    "reverseFiberContr": "reverse_fibre_contr", "reverseLeftActual": "reverse_left_actual",
    "reverseLeftSpec": "reverse_left_spec", "reverseRightActual": "reverse_right_actual",
    "reverseRightSpec": "reverse_right_spec", "reverseTriangle": "reverse_triangle",
    "rightActual": "right_actual", "rightActualAt": "right_actual_at", "rightAt": "right_at",
    "rightBisim": "right_bisim", "rightCode": "RightCode", "rightContr": "right_contr",
    "rightCorrDiag": "right_corr_diag", "rightCross": "right_cross",
    "rightCrossCoherence": "right_cross_coherence", "rightCrossLift": "right_cross_lift",
    "rightEdge": "right_edge", "RightFiber": "RightFibre", "rightFiber": "RightObsFibre",
    "rightFullCross": "right_full_cross", "rightImageLaw": "right_image_law",
    "rightPair": "right_pair", "rightPath": "right_path",
    "rightPathAtImage": "right_path_at_image", "rightSpec": "right_spec",
    "rightSquare": "right_square", "rightTuplePath": "right_tuple_path",
    "rootDecode": "root_decode", "rootEncode": "root_encode", "rootRebuild": "root_rebuild",
    "rootRound": "root_round", "sameEncoded": "same_encoded",
    "secondDirectionLaw": "second_direction_law", "secondStep": "second_step",
    "selectedActual": "selected_actual", "selectedBoundary": "selected_boundary",
    "selectedTuple": "selected_tuple", "selectionContr": "selection_contr",
    "selectionPath": "selection_path", "sideX0": "side_x0", "sideX1": "side_x1",
    "sideY0": "side_y0", "sideY1": "side_y1", "sigmaContr": "sigma_contr",
    "sigmaEqv": "sigma_eqv", "sigmaPath": "sigma_path", "specChild": "spec_child",
    "specLeft": "spec_left", "specRight": "spec_right", "squareActual": "square_actual",
    "squareSwap": "square_swap", "squareType": "SquareType",
    "stepBridgeFill": "step_bridge_fill", "stepCodeEqv": "step_code_eqv",
    "stepRound": "step_round", "sufficientSelected": "sufficient_selected",
    "supportToGraph": "support_to_graph", "swapSquare": "swap_square",
    "swapTwice": "swap_twice", "total11Bridge": "total11_bridge",
    "total11FromBisim": "total11_from_bisim", "totalActual": "total_actual",
    "totalActualBridge": "total_actual_bridge",
    "totalActualBridgeByRel": "total_actual_bridge_by_rel",
    "totalActualOver": "total_actual_over", "totalBackRelative": "total_back_relative",
    "totalBackStep": "total_back_step",
    "totalBackStepFromRelative": "total_back_step_from_relative",
    "totalBackwardAssumingEta": "total_backward_assuming_eta",
    "totalChildSection": "total_child_section", "totalContr": "total_contr",
    "totalFibrant": "total_fibrant", "totalForwardAssumingEta": "total_forward_assuming_eta",
    "totalI": "total_i", "totalInner": "total_inner",
    "totalInnerRetract": "total_inner_retract", "totalK": "total_k",
    "totalLeftOver": "total_left_over", "totalPi": "total_pi", "totalPiOver": "total_pi_over",
    "totalRelativeFromChildren": "total_relative_from_children",
    "totalRelativeFromStep": "total_relative_from_step", "totalRetract": "total_retract",
    "totalRightOver": "total_right_over", "totalSigma": "total_sigma",
    "totalSigmaOver": "total_sigma_over", "totalStep": "total_step",
    "totalStepFromRelative": "total_step_from_relative", "totalTransfer": "total_transfer",
    "totalUnit": "total_unit", "totalWeak": "total_weak", "totalWeakOver": "total_weak_over",
    "transferCompare": "transfer_compare", "tuplePath": "tuple_path",
    "unpackActual": "unpack_actual", "unpackWeak": "unpack_weak",
    "weakBridgeEqv": "weak_bridge_eqv", "weakBridgeSpec": "weak_bridge_spec",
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
