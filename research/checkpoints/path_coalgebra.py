"""Uniform path-object calibration in an unbounded F2 chain complex."""

from itertools import product


def differential(k, x):
    assert k >= 0 and 0 <= x < 8
    return ((x >> 1) & 1) if k else 0


def valid(k, t):
    x, y, h = t
    return all(0 <= a < 8 for a in t) and (
        k > 0 or x ^ y == differential(1, h)
    )


def path_d(k, t):
    assert k > 0 and valid(k, t)
    x, y, h = t
    out = (differential(k, x), differential(k, y), x ^ y ^ differential(k + 1, h))
    assert valid(k - 1, out)
    return out


def refl(x):
    return x, x, 0


def contraction(k, t):
    assert valid(k, t)
    return 0, t[2], 0


def add(t, u):
    return tuple(x ^ y for x, y in zip(t, u, strict=True))


def words(k):
    return tuple(w for n in range(k + 1) for w in product(range(2), repeat=n))


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        variables = [x for x in a if x >= 2]
        if len(variables) == len(set(variables)):
            yield a


def restrict(tree, m, alpha):
    return {
        (w, v): tree[w, tuple(v[x - 2] if x >= 2 else x for x in alpha)]
        for w in {w for w, _ in tree}
        for v in product(range(2), repeat=m)
    }


def child(tree, side):
    return {(w[1:], v): t for (w, v), t in tree.items() if w and w[0] == side}


def tree_path(xs, ys, hs, k):
    assert xs.keys() == ys.keys() == hs.keys()
    out = {key: (xs[key], ys[key], hs[key]) for key in xs}
    assert all(valid(k, t) for t in out.values())
    return out


def check():
    d2 = homotopies = loops = 0
    for k in range(13):
        cells = tuple(t for t in product(range(8), repeat=3) if valid(k, t))
        for t in cells:
            assert valid(k + 1, contraction(k, t))
            lhs = path_d(k + 1, contraction(k, t))
            if k:
                lhs = add(lhs, contraction(k - 1, path_d(k, t)))
            assert lhs == add(t, refl(t[0]))
            homotopies += 1
            if k >= 2:
                assert path_d(k - 1, path_d(k, t)) == (0, 0, 0)
                d2 += 1
        # The third generator is a cycle, not a boundary, in every degree.
        assert differential(k, 4) == 0
        assert all(differential(k + 1, x) != 4 for x in range(8))
        loops += 1
    # Finite observations of the binary tree cofree on vertex-indexed C.
    keys = tuple((w, v) for w in words(4) for v in product(range(2), repeat=2))
    xs = {key: (sum(key[0]) + sum(key[1])) % 8 for key in keys}
    hs = {key: (len(key[0]) + 2 * sum(key[1])) % 8 for key in keys}
    ys = {key: xs[key] ^ differential(1, hs[key]) for key in keys}
    t = tree_path(xs, ys, hs, 0)
    restrictions = children = 0
    for m in range(4):
        for alpha in maps(m, 2):
            r = restrict(t, m, alpha)
            assert r == tree_path(*(restrict(a, m, alpha) for a in (xs, ys, hs)), 0)
            restrictions += 1
            for side in (0, 1):
                assert child(r, side) == restrict(child(t, side), m, alpha)
                children += 1
    # A difference by the non-boundary generator at a deep observation
    # cannot be repaired by choosing different higher data elsewhere.
    key = ((1, 0, 1, 0), (0, 1))
    bad = ys[key] ^ 4
    assert all(not valid(0, (xs[key], bad, h)) for h in range(8))
    print(f"{d2} differential-square checks; {homotopies} contraction checks")
    print(f"{loops} tested nontrivial homology degrees (uniform formula)")
    print(f"{restrictions} path restrictions; {children} child/restriction checks")
    print("depth-four non-boundary mutation rejected")


if __name__ == "__main__":
    check()
