"""Bare versus structured equivalences for a two-level final coalgebra."""

from itertools import permutations, product

# Slice over {0,1}: H(X)_0 = Bool, H(X)_1 = Bool x X_0.
# The chosen final carrier has sizes 2 and 4, encoded in this order.
ID = (tuple(range(2)), tuple(range(4)))
AUT = tuple(product(permutations(range(2)), permutations(range(4))))


def inverse(e):
    return tuple(tuple(a.index(x) for x in range(len(a))) for a in e)


def compose(e, f):
    return tuple(tuple(a[x] for x in b) for a, b in zip(e, f, strict=True))


def functor(e, d, x):
    if d == 0:
        return x
    return 2 * (x // 2) + e[0][x % 2]


def conjugate(e, structure):
    return tuple(
        tuple(functor(e, d, structure[d][x]) for x in inv) for d, inv in enumerate(inverse(e))
    )


def decoder(structure):
    a, b = structure
    return a, tuple(2 * (x // 2) + a[x % 2] for x in b)


def morphism(e, source, target):
    return all(
        target[d][e[d][x]] == functor(e, d, source[d][x])
        for d in range(2)
        for x in range(len(e[d]))
    )


def check():
    structures = tuple(product(product(range(2), repeat=2), product(range(4), repeat=4)))
    final = tuple(s for s in structures if all(len(set(a)) == len(a) for a in decoder(s)))
    assert len(structures) == 1024 and len(final) == 48
    assert {conjugate(e, ID) for e in AUT} == set(final)
    for e in AUT:
        assert decoder(conjugate(e, ID)) == inverse(e)
    laws = 0
    for s in final:
        for e, f in product(AUT, repeat=2):
            assert conjugate(e, conjugate(f, s)) == conjugate(compose(e, f), s)
            laws += 1
    pairs = candidates = 0
    for s, t in product(final, repeat=2):
        expected = compose(inverse(decoder(t)), decoder(s))
        assert morphism(expected, s, t)
        count = 0
        for e in AUT:
            if morphism(e, s, t):
                assert e == expected
                count += 1
            candidates += 1
        assert count == 1
        pairs += 1
    # This bare automorphism fixes the root-zero boundary pointwise
    # and preserves the root bit, but changes the prescribed child.
    e = (ID[0], (0, 1, 3, 2))
    assert e in AUT and all(e[1][x] == x for x in (0, 1))
    assert all(e[1][x] // 2 == x // 2 for x in range(4))
    assert not morphism(e, ID, ID)
    assert morphism(e, ID, conjugate(e, ID))
    assert conjugate(e, ID) != ID
    print(
        f"{len(structures)} structures; {len(final)} final structures; {len(AUT)} bare automorphisms"
    )
    print(f"{laws} conjugation laws; {pairs} final pairs; {candidates} candidate maps")
    print("one structured equivalence per final pair; fixed-boundary bare path changes child")


if __name__ == "__main__":
    check()
