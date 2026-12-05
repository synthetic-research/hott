#!/usr/bin/env python3
"""Run checkpoint XV's new positive tests and retained eta negative controls."""
import hashlib, json, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parent
binary = pathlib.Path(sys.argv[1]).resolve()
digest = hashlib.sha256(binary.read_bytes()).hexdigest()
assert digest == 'aae6652d94e049bb501e440418a4253b05f6a6aa640a92da008febca4521c11d', digest
version = subprocess.run([str(binary), '-version'], capture_output=True, text=True, check=True)
for p in (root/'tests').glob('*.ny'):
    assert not re.search(r'(?m)^\s*axiom\b|¿|ʔ', p.read_text()), p
cases = [
 ('directionfill.ny', ['longRightFill','longLeftFill','longChildFill','stepBridgeFill','swapTwice','crossParams','crossRightFill','crossLeftFill','crossChild'], None),
 ('square15.ny', ['fillSquareFst','fillSquareSnd','fillSquare','firstDirectionLaw','secondDirectionLaw'], None),
 ('rooteta.ny', ['rootRound','projectCrossEq','noRootEta','sameEncoded','noOuterLeftInverse'], None),
 ('negative_eta.ny', [], 'badForwardEta'),
 ('negative_back_eta.ny', [], 'backFiberRound'),
]
results = {'compiler_sha256':digest,'version':version.stdout+version.stderr,'scope':'Checkpoint XV focused tests; inherited checkpoint XIV results are separate.', 'tests':[]}
flags=['-parametric','-direction','p,rel,Br','-v','-no-reformat','-source-only','-no-write-compiled']
for file, names, failed in cases:
    p=subprocess.run([str(binary),*flags,file],cwd=root/'tests',capture_output=True,text=True,timeout=90)
    log=p.stdout+p.stderr
    if failed:
        ok=p.returncode!=0 and 'error[E0401]' in log and 'unequal head terms' in log and 'does not equal' in log and failed+' defined' not in log
    else:
        ok=p.returncode==0 and all('constant '+n+' defined' in log for n in names) and not any(s in log for s in ('error[','hole ?','axiom '))
    results['tests'].append({'file':file,'flags':flags,'exit':p.returncode,'expected':'conversion rejection' if failed else 'acceptance','matched_expected':ok,'log':log})
    (root/'results.json').write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n')
    print(file,p.returncode,'PASS' if ok else 'FAIL',flush=True)
assert all(t['matched_expected'] for t in results['tests'])
