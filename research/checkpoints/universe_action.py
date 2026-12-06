"""Finite proof-carrying universe actions and based equivalence induction."""

from itertools import permutations, product

# Distinct codes of equal cardinality are not outer-equal.
CODES = (2, 2, 1)


def bijections(a, b):
    if CODES[a] == CODES[b]:
        yield from permutations(range(CODES[a]))


def identity(a):
    return tuple(range(CODES[a]))


def compose(v, u):
    return tuple(v[x] for x in u)


def inverse(u):
    return tuple(u.index(i) for i in range(len(u)))


def reflexive(a):
    return a, a, identity(a)


TRIPLES = tuple(
    (a, b, p) for a, b in product(range(len(CODES)), repeat=2) for p in bijections(a, b)
)


def squares(t, s):
    a, _, p = t
    c, _, q = s
    for u in bijections(a, c):
        v = compose(q, compose(u, inverse(p)))
        assert compose(v, p) == compose(q, u)
        yield t, s, u, v


def square_id(t):
    a, b, _ = t
    return t, t, identity(a), identity(b)


def square_comp(g, f):
    t, s, u, v = f
    s2, r, w, z = g
    assert s == s2
    return t, r, compose(w, u), compose(z, v)


def k(t):
    a, _, p = t
    return reflexive(a), t, identity(a), p


def at_refl(f):
    t, s, u, _ = f
    return reflexive(t[0]), reflexive(s[0]), u, u


ARROWS = tuple(f for t, s in product(TRIPLES, repeat=2) for f in squares(t, s))
OUT = {t: tuple(f for f in ARROWS if f[0] == t) for t in TRIPLES}


def check_action(fibres, action):
    """Check the complete finite action, not just its element transport."""
    assert set(fibres) == set(TRIPLES) and set(action) == set(ARROWS)
    identities = compositions = 0
    for t in TRIPLES:
        assert len(set(fibres[t])) == len(fibres[t])
        assert action[square_id(t)] == fibres[t]
        identities += 1
    for f in ARROWS:
        t, s, _, _ = f
        assert len(action[f]) == len(fibres[t]) == len(fibres[s])
        assert set(action[f]) == set(fibres[s])
        for g in OUT[s]:
            h = square_comp(g, f)
            assert action[h] == tuple(apply(fibres, action, g, y) for y in action[f])
            compositions += 1
    return identities, compositions


def apply(fibres, action, f, x):
    return action[f][fibres[f[0]].index(x)]


def check_branch(fibres, action, branch):
    assert set(branch) == set(range(len(CODES)))
    for a, values in branch.items():
        assert len(values) == CODES[a]
        assert all(x in fibres[reflexive(a)] for x in values)
    for f in ARROWS:
        g = at_refl(f)
        a, b, u = g[0][0], g[1][0], g[2]
        assert tuple(apply(fibres, action, g, x) for x in branch[a]) == tuple(
            branch[b][i] for i in u
        )


def compile_j(fibres, action, branch):
    check_action(fibres, action)
    check_branch(fibres, action, branch)
    return {t: tuple(apply(fibres, action, k(t), x) for x in branch[t[0]]) for t in TRIPLES}


def graph_action():
    # Path-sensitive fibres: (x,y) is admissible iff y=p(x).
    fibres = {t: tuple(enumerate(t[2])) for t in TRIPLES}
    action = {f: tuple((f[2][x], f[3][y]) for x, y in fibres[f[0]]) for f in ARROWS}
    branch = {a: fibres[reflexive(a)] for a in range(len(CODES))}
    return fibres, action, branch


def check():
    fibres, action, branch = graph_action()
    identities, compositions = check_action(fibres, action)
    j = compile_j(fibres, action, branch)
    beta = naturality = uniqueness = 0
    for a in branch:
        assert j[reflexive(a)] == branch[a]
        beta += 1
    for f in ARROWS:
        t, s, u, _ = f
        assert square_comp(f, k(t)) == square_comp(k(s), at_refl(f))
        for x in range(CODES[t[0]]):
            assert apply(fibres, action, f, j[t][x]) == j[s][u[x]]
            naturality += 1
    # All possible element maps at all triples, no assumed naturality.
    # Fix the reflexive branch. Naturality along k forces the entire J.
    other = tuple(t for t in TRIPLES if t != reflexive(t[0]))
    choices = tuple(tuple(product(fibres[t], repeat=CODES[t[0]])) for t in other)
    for values in product(*choices):
        trial = {reflexive(a): b for a, b in branch.items()}
        trial.update(zip(other, values, strict=True))
        if all(
            trial[t] == tuple(apply(fibres, action, k(t), x) for x in branch[t[0]]) for t in TRIPLES
        ):
            assert trial == j
            uniqueness += 1
    assert uniqueness == 1
    swap = (0, 0, (1, 0))
    assert j[swap] == ((0, 1), (1, 0))
    assert j[swap] != j[reflexive(0)]
    # A single well-typed arrow mutation preserves bijectivity but
    # destroys composition. A checker must reject it before J.
    f = k(swap)
    bad = {**action, f: tuple(reversed(action[f]))}
    try:
        compile_j(fibres, bad, branch)
    except AssertionError:
        pass
    else:
        raise AssertionError("nonfunctorial motive accepted")
    # A well-typed reflexive branch need not be natural in its parameters.
    constant = {**branch, 0: (branch[0][0],) * 2}
    try:
        compile_j(fibres, action, constant)
    except AssertionError:
        pass
    else:
        raise AssertionError("non-natural branch accepted")
    print(
        f"{len(TRIPLES)} triples, {len(ARROWS)} squares, {identities} identities, {compositions} action compositions"
    )
    print(
        f"{beta} J beta, {naturality} dependent naturality, {4 ** len(other)} candidate maps, {uniqueness} extension"
    )
    print("nontrivial universe loop computes graph transport; two invalid certificates rejected")


if __name__ == "__main__":
    check()
