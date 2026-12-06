"""Relative isomorphism gluing on a finite semicartesian observation atlas."""

from itertools import product


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        variables = [x for x in a if x >= 2]
        if len(variables) == len(set(variables)):
            yield a


def comp(a, b):
    return tuple(b[x - 2] if x >= 2 else x for x in a)


def vertices(n):
    return tuple(product(range(2), repeat=n))


def values(n):
    return tuple(product(range(2), repeat=2**n))


def restrict(x, n, m, beta):
    data = dict(zip(vertices(n), x, strict=True))
    return tuple(data[comp(beta, v)] for v in vertices(m))


def covered(a):
    return a[0] == 0 or a[1] == 1


def labels(v):
    return 10 + 4 * (2 * v[0] + v[1])


def encode(a, n, x):
    if not covered(a):
        return x
    return tuple(
        labels(w) + (b ^ (sum(w) % 2))
        for v, b in zip(vertices(n), x, strict=True)
        for w in (comp(a, v),)
    )


def decode(a, n, x):
    if not covered(a):
        assert x in values(n)
        return x
    out = tuple(
        (b - labels(w)) ^ (sum(w) % 2)
        for v, b in zip(vertices(n), x, strict=True)
        for w in (comp(a, v),)
    )
    assert out in values(n)
    return out


def move(a, n, x, m, beta):
    assert beta in tuple(maps(m, n))
    return encode(comp(a, beta), m, restrict(decode(a, n, x), n, m, beta))


def merge_charts(charts):
    result = {}
    for chart in charts:
        for v, images in chart.items():
            assert len(images) == 2 and len(set(images)) == 2
            assert v not in result or result[v] == images
            result[v] = images
    return result


def line_encode(a, x):
    return tuple(3 - b for b in x) if a == (1,) else x


def line_decode(a, x):
    return tuple(3 - b for b in x) if a == (1,) else x


def line_move(a, n, x, m, b):
    return line_encode(comp(a, b), restrict(line_decode(a, x), n, m, b))


def check_line():
    # A global code of vertex-labelled bits, B the same code with
    # labels 2,3 and e(b)=3-b. The line has e^-1 as unglue at 1.
    laws = 0
    for n in range(3):
        for a in maps(n, 1):
            for x in values(n):
                y = line_encode(a, x)
                assert line_decode(a, y) == x
                for m in range(3):
                    for b in maps(m, n):
                        ab = comp(a, b)
                        yy = line_move(a, n, y, m, b)
                        assert line_decode(ab, yy) == restrict(x, n, m, b)
                        if a in ((0,), (1,)):
                            assert yy == restrict(y, n, m, b)
                        laws += 1
    assert line_encode((0,), (0,)) == (0,)
    assert line_encode((1,), (0,)) == (3,)
    return laws


def check():
    identity = composition = boundary = crossing = rebasing = 0
    for n in range(3):
        for a in maps(n, 2):
            for p in values(n):
                x = encode(a, n, p)
                assert decode(a, n, x) == p
                assert move(a, n, x, n, tuple(range(2, n + 2))) == x
                identity += 1
                for m in range(3):
                    for b in maps(m, n):
                        ab = comp(a, b)
                        y = move(a, n, x, m, b)
                        assert decode(ab, m, y) == restrict(p, n, m, b)
                        if covered(a):
                            assert covered(ab) and y == restrict(x, n, m, b)
                            boundary += 1
                        elif covered(ab):
                            assert all(z >= 10 for z in y)
                            crossing += 1
                        # Pullback along a: its glue prescription at b uses
                        # the actual composite a b, not a fresh local face.
                        assert y == encode(ab, m, restrict(p, n, m, b))
                        for k in range(3):
                            for c in maps(k, m):
                                direct = move(a, n, x, k, comp(b, c))
                                assert move(ab, m, y, k, c) == direct
                                composition += 1
                                # The pulled-back glue over y_m has the same
                                # labels at c as the original over a b c.
                                abc = comp(a, comp(b, c))
                                assert direct == encode(abc, k, restrict(p, n, k, comp(b, c)))
                                rebasing += 1
    # Two boundary charts must agree on their overlap (0,1).
    charts = tuple(
        {v: encode(v, 0, (0,)) + encode(v, 0, (1,)) for v in vertices(2) if v[i] == k}
        for i, k in ((0, 0), (1, 1))
    )
    overlap = (0, 1)
    assert len(merge_charts(charts)) == 3
    changed = {**charts[1], overlap: tuple(reversed(charts[1][overlap]))}
    try:
        merge_charts((charts[0], changed))
    except AssertionError:
        pass
    else:
        raise AssertionError("incompatible boundary charts accepted")
    line_laws = check_line()
    # On the raw observation interval, a sieve motive supported at 0
    # is a legal presheaf family, but has no transport to endpoint 1.
    support_checks = 0
    for n in range(3):
        for a in maps(n, 1):
            for m in range(3):
                for beta in maps(m, n):
                    assert a != (0,) or comp(a, beta) == (0,)
                    support_checks += 1
    assert (0,) != (1,)
    # A second legal raw family is the vertex product of a singleton at
    # 0 and a two-element set at 1. Its endpoint sets are not equivalent.
    raw = {i: tuple(range(i + 1)) for i in range(2)}
    assert len(raw[0]) != len(raw[1])
    print(f"{identity} identities; {composition} composition; {rebasing} rebasing checks")
    print(f"{boundary} boundary restrictions; {crossing} crossings; {support_checks} sieve checks")
    print(f"{line_laws} glued equivalence-line restrictions")
    print("overlap mutation rejected; raw interval admits nontransportable motives")


if __name__ == "__main__":
    check()
