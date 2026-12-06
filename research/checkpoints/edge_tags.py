"""Finite checks of the external edge-tag presheaf (not a Narya model)."""

from itertools import product


def cube_maps(m, n):
    """Maps m -> n; 0,1 are constants, 2+i is input variable i."""
    for a in product(range(m + 2), repeat=n):
        variables = [x for x in a if x >= 2]
        if len(variables) == len(set(variables)):
            yield a


def compose(a, b):
    return tuple(b[x - 2] if x >= 2 else x for x in a)


def edges(n):
    return tuple(a for a in cube_maps(1, n) if 2 in a)


def cells(n):
    es = edges(n)
    for bits in product(range(2), repeat=len(es)):
        yield dict(zip(es, bits, strict=True))


def restrict(a, m, w):
    return {e: w.get(compose(a, e), 0) for e in edges(m)}


def face(n, i, b):
    a = list(range(2, n + 1))
    a.insert(i, b)
    return tuple(a)


def replace(n, w, lo, hi, preserve):
    # Last axis is marked. Keep the new entire endpoint cells.
    return {
        e: (lo if e[-1] == 0 else hi)[e[:-1]] if e[-1] != 2 else (w[e] if preserve else 0)
        for e in edges(n + 1)
    }


def check():
    composition_cases = 0
    for n in range(3):
        for w in cells(n):
            assert restrict(tuple(range(2, n + 2)), n, w) == w
            for m in range(3):
                for a in cube_maps(m, n):
                    for k in range(3):
                        for b in cube_maps(k, m):
                            assert restrict(b, k, restrict(a, m, w)) == restrict(
                                compose(a, b), k, w
                            )
                            composition_cases += 1
    replacement_cases = 0
    for n in range(2):
        for w, lo, hi in product(cells(n + 1), cells(n), cells(n)):
            for preserve in (False, True):
                z = replace(n, w, lo, hi, preserve)
                assert restrict(face(n + 1, n, 0), n, z) == lo
                assert restrict(face(n + 1, n, 1), n, z) == hi
                for m in range(3):
                    for a in cube_maps(m, n):
                        da = (*a, m + 2)
                        assert restrict(da, m + 1, z) == replace(
                            m,
                            restrict(da, m + 1, w),
                            restrict(a, m, lo),
                            restrict(a, m, hi),
                            preserve,
                        )
                        replacement_cases += 1
            ends = [restrict(face(n + 1, n, b), n, w) for b in (0, 1)]
            assert replace(n, w, *ends, True) == w
    # Every edge lies in a marked face when at least two axes are marked.
    for n in range(2):
        for k in range(2, 4):
            covered = {
                compose(face(n + k, i, b), e)
                for i in range(n, n + k)
                for b in (0, 1)
                for e in edges(n + k - 1)
            }
            assert covered == set(edges(n + k))
    w = {(2,): 1}
    assert replace(0, w, {}, {}, False) != w
    assert replace(0, w, {}, {}, True) == w
    print(f"{composition_cases} composition checks; {replacement_cases} replacement checks")
    print("marked boundary coverage and reset/preserve separation passed")


if __name__ == "__main__":
    check()
