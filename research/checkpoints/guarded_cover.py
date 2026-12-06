"""Finite guarded bisimulation certificates, with nonconstant cube input.

External experiment, not a native type checker.
"""

from itertools import product


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        v = [x for x in a if x >= 2]
        if len(v) == len(set(v)):
            yield a


def compose(a, b):
    return tuple(b[x - 2] if x >= 2 else x for x in a)


def shape(a):
    """Canonical support, retaining shared variables across factors."""
    names = {}
    return tuple(names.setdefault(x, len(names) + 2) if x >= 2 else x for x in a)


def support(a):
    return len({x for x in a if x >= 2})


def pair_shapes():
    return tuple(sorted({shape(a) for a in product(range(4), repeat=2)}))


def generic_requests(pair):
    """Chart for the pair, restricted to marked input, times y_1.

    The last source coordinate of beta is marked; p is residual.
    Retain every generic joint support, including shared variables.
    """
    d = support(pair)
    for m in range(d + 2):
        for beta in maps(m + 1, d):
            a, b = compose(pair, beta)
            for (p,) in maps(m, 1):
                used = {x for x in (a, b, p) if 2 <= x < m + 2}
                if len(used) == m:
                    yield m, a, b, p


def advance(q, m, a):
    # Advancing only on a fresh mark is stable under residual substitution.
    return min(q + 1, 4) if q < 5 and a != m + 2 else q


def label(q, variant):
    # The good variant differs at an unreachable control; the mutant
    # differs at control 4, after four fresh steps from initial control 0.
    return 2 if (variant == "good" and q == 5) or (variant == "bad" and q == 4) else 1


def local(m, p, q, variant):
    """Dependent edge labels over vertex values 2 + p(vertex)."""
    vertices = tuple(product(range(2), repeat=m))
    edges = tuple(e for e in maps(1, m) if 2 in e)
    base = tuple(2 + compose((p,), v)[0] for v in vertices)
    fibre = tuple(label(q, variant) if compose((p,), e) == (2,) else 0 for e in edges)
    assert all(0 <= x <= 2 for x in fibre)
    return base, fibre


def greatest(variant):
    """Descending finite subobject search on generic pair charts."""
    pairs = pair_shapes()
    requests = {p: tuple(generic_requests(p)) for p in pairs}
    nodes = {(g, b, p) for g, b, p in product(range(6), range(6), pairs)}
    relation = nodes.copy()
    rounds = []
    while True:
        keep = set()
        for g, b, pair in relation:
            for m, a, bb, p in requests[pair]:
                if local(m, p, g, variant) != local(m, p, b, "reference"):
                    break
                child_pair = (advance(g, m, a), advance(b, m, bb), shape((p, p)))
                if child_pair not in relation:
                    break
            else:
                keep.add((g, b, pair))
        # A surviving generic chart must include all its faces.
        for g, b, p in keep:
            d = support(p)
            assert all(
                (g, b, shape(compose(p, beta))) in keep
                for m in range(d + 1)
                for beta in maps(m, d)
            )
        rounds.append(len(keep))
        if keep == relation:
            return keep, rounds, sum(len(x) for x in requests.values())
        relation = keep


def check():
    good, good_rounds, requests = greatest("good")
    bad, bad_rounds, _ = greatest("bad")
    initial = {(0, 0, p) for p in ((0, 0), (1, 1), (2, 2))}
    assert initial <= good
    assert initial.isdisjoint(bad)
    # At a generic dimension-one state, repeat a fresh child with
    # actual nonconstant parameter p=x. This keeps dimension one.
    assert (0, 0, (2, 2)) not in bad
    g = b = 0
    for k in range(5):
        x = local(1, 2, g, "bad")
        y = local(1, 2, b, "reference")
        assert x[0] == y[0]
        assert (x == y) == (k < 4)
        g = advance(g, 1, 2)
        b = advance(b, 1, 2)
    print(f"{len(pair_shapes())} pair charts; {requests} generic marked requests")
    print(f"compatible relation sizes: {good_rounds}")
    print(f"mutant relation sizes: {bad_rounds}")
    print("initial diagonal accepted; delayed edge mismatch rejected at length four")


if __name__ == "__main__":
    check()
