# Manuscript audit — 10 December 2026

Scope: consolidate the preceding written proofs in [MANUSCRIPT.md](MANUSCRIPT.md), not develop a new foundation or claim independent refereeing. The owner requested this follow-up after the signature-level theorem. Stop with a single inspectable manuscript and evidence ledger.

## Proof audit

- Proposition 2.1: preserves the inhabitance qualification and does not claim an equivalence of witness types. The finite-word proof uses ordinary lists and identity elimination only; finality claims are confined to extensional semantics.
- Example 2.2: separate the two branch witness values from their identical endpoints. Both ordinary label bijections hold. No assertion of raw higher branch structure for this Set example.
- Lemma 3.1: marked pullback domains, not arbitrary monomorphisms or cartesian products of representables. The no-reuse rule is needed in the surviving-variable substitution case.
- Lemma 3.2: new explicit realization check. The original upstream proposal already takes arbitrary correspondences; this lemma additionally ensures that the collapse example can occur as the span of an actual shifted specification. It does not prove uniqueness of shifted codes. The proof uses the constant/variable restriction cases of POTT.
- Theorem 4.1: distinguish the smallness of fibres from size of the span classifier; use an explicit inaccessible bound and larger ambient universe. The full P G coordinate must be included in the relative fibre definition. The order of iteration is first mark then subsequent marks; precomposition inserts new marks after those already selected. The dependent right adjoint is external. The model does not supply full native comatch typing or conversion.
- Proposition 5.1: finite check independently reimplemented the low-dimensional presheaf and ordered matching choices (see below). The all-dimensional argument still requires the coskeleton universal property.
- Theorem 6.1: branch isomorphisms hold over all complete label witnesses, not only selected labels. The marked child domain has successor index, not root index. The comparison identification uses both invertible projections and side finality; it is not the actual-relative-code theorem of §7. No claim of necessity of the branch premise.
- §7: actual shifted specifications, fixed endpoint trees, compatible truncations. Uses the dependent-function decomposition, not an assumption that shift preserves arbitrary dependent products. Extensional equality in the model is not a native identity proof.
- §8: collapse span has an H-term by the representation theorem and the vertex assignment calculation. No statement of syntactic nonderivability for all Narya.

## Finite executable evidence

An independently written disposable Python script (/tmp/check_ordered.py in this session) enumerated the semicartesian substitution category in dimensions 0–2, with constants -2,-1 and nonnegative variable indices. It represented cells by dictionaries of edge values and square orders on canonical face maps. It used composition by substitution, restricted edge values (constant edges degenerate), restricted square orders (degenerate when fewer than two variables survive; otherwise permuted), and constructed marked fillers by the boundary rule in the manuscript.

Observed output:
```
truncated composition tests 13304 cell counts [1, 2, 29]
one-marked-axis naturality tests 21905
two-marked-axis naturality tests 987
all-e boundary: 2 fillers, fixed: 0
```

The first check exhausts every truncated cell and composable pair of substitutions between dimensions 0–2. The second exhausts all endpoint pairs at unmarked parameter dimensions 0–2 and substitutions with source dimension 0–2. The third tests all square inputs at parameter dimension 0 and 100 pseudorandom three-dimensional input cubes (seed 20261210) at parameter dimension 1, with substitutions from parameter dimensions 0–2. Both naturality checks verify the boundary equation on the input problem. This is corroboration, not a mechanization of the coskeleton proof or of any general categorical result. A local standalone script is not part of the native manifest. No Lean, Agda, Coq, Narya or Ruff executable was found on PATH. No new native source was written or independently checked.

## Primary sources reopened

- Pinned upstream bisim.ny 540–715 (native encode/decode and extensionality) and 716–836 (arbitrary correspondence, selected target transport, incomplete comparison proof); local hereditary.ny; pinned higher-types.rst and codata-types.rst. The native source is unfinished, not a published theorem.
- Altenkirch et al., author repository PDF [here](https://nottingham-repository.worktribe.com/OutputFile/39991021), Problems 3.5 and 3.7, including the actual case analysis for mk∀Π. Text inspected; screenshot attempts failed. The manuscript gives its own marked-pullback and span-realization argument.
- Tanaka, [TYPES 2024 proceedings HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol336-types2024/html/LIPIcs.TYPES.2024.8/LIPIcs.TYPES.2024.8.html), Thm 38 explicitly uses a terminal sequence and preservation of effective Kan complexes. This is adjacent work rather than evidence for originality.
- Awodey et al. [publisher record](https://doi.org/10.1016/j.aim.2026.110965), equivariance context. No new model theorem audit. Van den Berg/de Marchi citations are retained from earlier reading notes, not newly full-text audited.

## Status

Working manuscript completed, not independently refereed or mechanically verified. No authorship or submission decision made. The recommended independent checks are the dependent right-adjoint classifier/representation proof, the finite relative-code comparison (especially parameter reindexing), and the indexed projection naturality argument, followed by a mechanization in a consistent stratified setting and a targeted novelty review. No native source changes or research restart.

## Reproducibility appendix

Copy the following standalone Python block to a file and run with Python 3. This is the finite diagnostic script executed in the session, retained verbatim as an audit appendix (not a native proof test or a CI dependency).

```python
from itertools import product, combinations
from functools import lru_cache
from random import Random

@lru_cache(None)
def maps(m,n):
    return [a for a in product(range(-2,m),repeat=n) if len([x for x in a if x>=0])==len(set(x for x in a if x>=0))]

def comp(f,g):
    return tuple(g[x] if x>=0 else x for x in f)

@lru_cache(None)
def faces(n,d):
    return [a for a in maps(d,n) if [x for x in a if x>=0]==list(range(d))]

# edges indexed by canonical face maps; square order 0 means first axis first,
# 1 second axis first, -1 forced degenerate square.
def deg(b):
    # b edges are looked up by face maps in canonical order
    return ((b[(-2,0)]==b[(-1,0)]==0 and b[(0,-2)]==b[(0,-1)]) or
            (b[(0,-2)]==b[(0,-1)]==0 and b[(-2,0)]==b[(-1,0)]))

def square(edges,orientation):
    return (edges,{(0,1):-1 if deg(edges) else orientation})

def cells(n):
    if n<2:
        return [(dict(zip(faces(n,1),a)),{}) for a in product((0,1),repeat=len(faces(n,1)))]
    out=[]
    for a in product((0,1),repeat=4):
        b=dict(zip(faces(2,1),a))
        out.extend(square(b,o) for o in ([0] if deg(b) else [0,1]))
    return out

def edge(c,f):
    return c[0][f] if 0 in f else 0

def sq(c,f):
    if not (0 in f and 1 in f): return -1
    if f.index(0)<f.index(1): return c[1][f]
    o=c[1][tuple(1-x if x>=0 else x for x in f)]
    return -1 if o==-1 else 1-o

def restrict(c,f,m):
    return ({e:edge(c,comp(f,e)) for e in faces(m,1)},
            {s:sq(c,comp(f,s)) for s in faces(m,2)})

def const_map(n,j,b):
    return tuple(b if i==j else i-(i>j) for i in range(n))

def boundary(c,n,m):
    return {(j,b):restrict(c,const_map(n+m,j,b),n+m-1) for j in range(n) for b in [-2,-1]}

def fill(n,m,bdy):
    k=n+m
    es={}; ss={}
    for e in faces(k,1):
        bound=next(((j,e[j]) for j in range(n) if e[j]<0),None)
        es[e]=edge(bdy[bound],e[:bound[0]]+e[bound[0]+1:]) if bound else 0
    for s in faces(k,2):
        bound=next(((j,s[j]) for j in range(n) if s[j]<0),None)
        if bound:
            ss[s]=sq(bdy[bound],s[:bound[0]]+s[bound[0]+1:])
        else:
            edges={e:edge((es,{}),comp(s,e)) for e in faces(2,1)}
            ss[s]=-1 if deg(edges) else 0 # marked axes first, in increasing order
    return es,ss

def reparam(bdy,n,f,l):
    return {key:restrict(c,tuple(range(n-1))+tuple(v+n-1 if v>=0 else v for v in f),n-1+l) for key,c in bdy.items()}

count=0
for n in range(3):
    for c in cells(n):
        assert restrict(c,tuple(range(n)),n)==c
        for m in range(3):
            for f in maps(m,n):
                cf=restrict(c,f,m)
                assert cf in cells(m)
                for l in range(3):
                    for g in maps(l,m):
                        assert restrict(cf,g,l)==restrict(c,comp(f,g),l)
                        count+=1
print('truncated composition tests',count,'cell counts',[len(cells(i)) for i in range(3)])
count=0
for m in range(3):
    for a,b in product(cells(m),repeat=2):
        bdy={(0,-2):a,(0,-1):b}
        c=fill(1,m,bdy)
        assert boundary(c,1,m)==bdy
        for l in range(3):
            for f in maps(l,m):
                r=restrict(c,(0,)+tuple(v+1 if v>=0 else v for v in f),1+l)
                assert r==fill(1,l,reparam(bdy,1,f,l))
                count+=1
print('one-marked-axis naturality tests',count)
rng=Random(20261210)
count=0
for m in range(2):
    k=m+2
    if m==0: inputs=cells(2)
    else:
        inputs=[]
        for _ in range(100):
            es={e:rng.randrange(2) for e in faces(k,1)}
            ss={s:-1 if deg({e:edge((es,{}),comp(s,e)) for e in faces(2,1)}) else rng.randrange(2) for s in faces(k,2)}
            inputs.append((es,ss))
    for inp in inputs:
        bdy=boundary(inp,2,m); c=fill(2,m,bdy)
        assert boundary(c,2,m)==bdy
        for l in range(3):
            for f in maps(l,m):
                r=restrict(c,(0,1)+tuple(v+2 if v>=0 else v for v in f),2+l)
                assert r==fill(2,l,reparam(bdy,2,f,l))
                count+=1
print('two-marked-axis naturality tests',count)
a=[c for c in cells(2) if all(c[0].values())]
assert len(a)==2 and restrict(a[0],(1,0),2)==a[1] and restrict(a[1],(1,0),2)==a[0]
print('all-e boundary:',len(a),'fillers, fixed:',sum(restrict(c,(1,0),2)==c for c in a))
```

## First independent mechanisation increment

[OrdinaryLifting.lean](lean/OrdinaryLifting.lean) reconstructs Proposition 2.1 (including conditional factorization and selected partner uniqueness) and Example 2.2 in type-valued inductive identity, lists and dependent functions/pairs in Lean Init. The indexed counterexample is expressed by finite words of relation witnesses, not a formal proof of categorical finality. See [reproduction and verification status](lean/README.md). Local executable unavailable and DNS blocks download. A version-pinned independent GitHub workflow was added; no claim of successful verification until actual logs are inspected.

## Verified result (10 December 2026 JST)

The first [run 48383162301](https://github.com/synthetic-research/hott/actions/runs/48383162301) at 7f8bb82 reported all fifteen declarations axiom-free but failed executable code generation for the tactic-generated List.rec in mapPath and its dependents. Replaced this induction with explicit structural recursion, not a noncomputable declaration. [Run 48383327527, job 148586978392](https://github.com/synthetic-research/hott/actions/runs/48383327527/job/148586978392) at exact proof commit [50fa7318](https://github.com/synthetic-research/hott/tree/50fa7318d15d38d45a6b0929cc07507ffc931bc96ccd3fc67424d1fb389bd021) succeeded. Actual log inspected: Lean 4.19.0, compiler commit 6caaee842e94, Release, x86_64 Linux; no error or warning in the proof check; all fifteen named declarations report "does not depend on any axioms". The workflow checks successful lean exit, rejects axiom/placeholder reports and verifies the count. No noncomputable marker, sorry, or new axioms were needed. This establishes independent Lean acceptance of the stated finite-word proof constructions, including the indexed finite-observation obstruction, not the remaining categorical representation/finality theorems or native Narya soundness. This record refers to the successful proof revision; subsequent documentation edits do not change it.
