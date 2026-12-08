#!/usr/bin/env python3
"""Static inventory of tracked Narya sources at a Git revision.

Not a Narya parser, checker, or declaration dependency analyser.
Run from the repository checkout. Outputs are separate from proof sources.
"""
import argparse
import csv
import json
import posixpath
import re
import subprocess
from pathlib import Path

ROOT_MODULE = "fibrancy/comparison/diagonal_lifts.ny"
IMPORT = re.compile(r'^[ \t]*import[ \t]+"([^"\n]+)"', re.M)
DECL = re.compile(r'^[ \t]*(def|axiom)[ \t]+([^\s(:≔=]+)', re.M)
KEYWORD = re.compile(r'^[ \t]*(?:import|def|axiom)\b', re.M)
BLOCK = re.compile(r'\{\x60[\s\S]*?\x60\}')


def git(*args):
    return subprocess.check_output(["git", *args])


def strip_comments(source):
    # Known block-comment delimiters; preserve source line numbers.
    # This lexical scan does not handle arbitrary nested comments or strings.
    return BLOCK.sub(lambda m: re.sub(r"[^\n]", " ", m.group()), source)


def relative_import(module, target):
    if not target.endswith(".ny"):
        target += ".ny"
    return posixpath.normpath(posixpath.join(posixpath.dirname(module), target))


def write_tsv(path, header, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    revision = git("rev-parse", "--verify", args.ref + "^{commit}").decode().strip()
    files = sorted(
        p.decode("utf-8")
        for p in git("ls-tree", "-r", "-z", "--name-only", revision).split(b"\0")
        if p.endswith(b".ny")
    )
    graph, decls, warnings = {}, [], []
    for module in files:
        source = git("show", revision + ":" + module).decode("utf-8")
        clean = strip_comments(source)
        imports = list(IMPORT.finditer(clean))
        declarations = list(DECL.finditer(clean))
        graph[module] = sorted({relative_import(module, m[1]) for m in imports})
        decls.extend((module, clean.count("\n", 0, m.start()) + 1, m[1], m[2])
                     for m in declarations)
        matched = {m.start() for m in imports + declarations}
        for m in KEYWORD.finditer(clean):
            if m.start() not in matched:
                warnings.append([module, clean.count("\n", 0, m.start()) + 1,
                                 "unmatched keyword"])
        if "{"+chr(96) in clean or chr(96)+"}" in clean:
            warnings.append([module, None, "possible unmatched/nested block comment"])

    unresolved = [[p, d] for p, ds in graph.items() for d in ds if d not in graph]
    active, done, cycles = set(), set(), []

    def visit(p, seen):
        if p in active:
            cycles.append(p)
            return
        if p in seen:
            return
        seen.add(p)
        active.add(p)
        for d in graph.get(p, []):
            if d in graph:
                visit(d, seen)
        active.remove(p)

    for p in graph:
        visit(p, done)
    closure = set()
    if ROOT_MODULE in graph:
        visit(ROOT_MODULE, closure)
    else:
        warnings.append([ROOT_MODULE, None, "missing principal entry point"])
    areas = {}
    for p in files:
        area = "/".join(p.split("/")[:2])
        count = areas.setdefault(area, {"files": 0, "principal_closure": 0})
        count["files"] += 1
        count["principal_closure"] += int(p in closure)

    summary = {
        "revision": revision,
        "method": "lexical scan of tracked blobs; not a proof or declaration dependency audit",
        "source_files": len(files),
        "import_edges": sum(map(len, graph.values())),
        "principal_root": ROOT_MODULE,
        "principal_closure": sorted(closure),
        "principal_closure_count": len(closure),
        "areas": areas,
        "lexical_def_count": sum(d[2] == "def" for d in decls),
        "lexical_axiom_count": sum(d[2] == "axiom" for d in decls),
        "unresolved_imports": unresolved,
        "cycle_encounters": sorted(set(cycles)),
        "warnings": warnings,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    write_tsv(args.out / "imports.tsv",
              ["module", "relative_imports", "principal_closure"],
              [(p, ";".join(ds), p in closure) for p, ds in graph.items()])
    write_tsv(args.out / "declarations.tsv",
              ["module", "line", "kind", "name", "principal_closure"],
              [(*d, d[0] in closure) for d in decls])
    (args.out / "summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return int(bool(unresolved or cycles or warnings))


if __name__ == "__main__":
    raise SystemExit(main())
