"""All-restriction local systems and a monodromy obstruction to their universe."""

from itertools import product


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        variables = tuple(x for x in a if x >= 2)
        if len(variables) == len(set(variables)):
            yield a


def comp(a, b):
    return tuple(b[x - 2] if x >= 2 else x for x in a)


def base_restrict(g, beta):
    # Circle obtained by identifying both endpoints of the representable I.
    if g == 0:
        return 0
    x = beta[g - 2]
    return x if x >= 2 else 0


def a_move(g, beta, x):
    return x ^ int(g >= 2 and beta[g - 2] == 1)


def b_move(x, xx, y):
    # Use distinct labels in the two dependent fibres but equal sizes.
    assert y in (2 * x, 2 * x + 1)
    return 2 * xx + ((y - 2 * x) ^ (x ^ xx))


def sigma_move(g, beta, value):
    x, y = value
    xx = a_move(g, beta, x)
    return xx, b_move(x, xx, y)


def pi_move(g, beta, fn):
    # Here the A restriction is its own inverse.
    return tuple(b_move(a_move(g, beta, y), y, fn[a_move(g, beta, y)]) for y in range(2))


def id_move(g, beta, endpoints, proof):
    x, y = endpoints
    assert x == y and proof == ()
    assert a_move(g, beta, x) == a_move(g, beta, y)
    return ()


def relabel(g, x):
    return x + 10 if g == 0 else x


def unlabel(g, x):
    return x - 10 if g == 0 else x


def glue_move(g, beta, x):
    gg = base_restrict(g, beta)
    return relabel(gg, a_move(g, beta, unlabel(g, x)))


def check():
    laws = evaluation = boundaries = crossings = bijections = transport = 0
    sigmas = tuple((x, 2 * x + y) for x, y in product(range(2), repeat=2))
    pis = tuple(product((0, 1), (2, 3)))
    for n in range(3):
        for g in (0, *range(2, n + 2)):
            for m in range(3):
                for beta in maps(m, n):
                    gg = base_restrict(g, beta)
                    assert {a_move(g, beta, x) for x in range(2)} == {0, 1}
                    assert {sigma_move(g, beta, v) for v in sigmas} == set(sigmas)
                    assert {pi_move(g, beta, v) for v in pis} == set(pis)
                    assert {glue_move(g, beta, relabel(g, x)) for x in range(2)} == {
                        relabel(gg, x) for x in range(2)
                    }
                    bijections += 4
                    for fn, x in product(pis, range(2)):
                        xx = a_move(g, beta, x)
                        assert pi_move(g, beta, fn)[xx] == b_move(x, xx, fn[x])
                        evaluation += 1
                    for x in range(2):
                        assert id_move(g, beta, (x, x), ()) == ()
                        if g == 0:
                            assert glue_move(g, beta, relabel(g, x)) == relabel(g, x)
                            boundaries += 1
                        elif gg == 0:
                            assert glue_move(g, beta, x) >= 10
                            crossings += 1
                    for k in range(3):
                        for alpha in maps(k, m):
                            ba = comp(beta, alpha)
                            assert base_restrict(gg, alpha) == base_restrict(g, ba)
                            for x in range(2):
                                assert a_move(gg, alpha, a_move(g, beta, x)) == a_move(g, ba, x)
                                assert glue_move(
                                    gg, alpha, glue_move(g, beta, relabel(g, x))
                                ) == glue_move(g, ba, relabel(g, x))
                                laws += 2
                            for v in sigmas:
                                assert sigma_move(gg, alpha, sigma_move(g, beta, v)) == sigma_move(
                                    g, ba, v
                                )
                                laws += 1
                            for fn in pis:
                                assert pi_move(gg, alpha, pi_move(g, beta, fn)) == pi_move(
                                    g, ba, fn
                                )
                                laws += 1

    # A fresh observation coordinate gives transport by the span of
    # the two endpoint restrictions, and commutes with parameter change.
    def endpoints(n, g, x):
        lo = (*range(2, n + 2), 0)
        hi = (*range(2, n + 2), 1)
        return a_move(g, hi, a_move(g, lo, x))

    for n in range(3):
        lo = (*range(2, n + 2), 0)
        hi = (*range(2, n + 2), 1)
        for g in (0, *range(2, n + 3)):
            for x in range(2):
                if g != n + 2:
                    assert endpoints(n, g, x) == x
                for m in range(3):
                    for beta in maps(m, n):
                        gg = base_restrict(g, (*beta, m + 2))
                        left = a_move(base_restrict(g, hi), beta, endpoints(n, g, x))
                        right = endpoints(m, gg, a_move(base_restrict(g, lo), beta, x))
                        assert left == right
                        transport += 1
    # A loop with equal endpoints nevertheless transports by swap.
    assert base_restrict(2, (0,)) == base_restrict(2, (1,)) == 0
    monodromy = tuple(a_move(2, (1,), a_move(2, (0,), x)) for x in range(2))
    assert monodromy == (1, 0)
    for p in ((0, 1), (1, 0)):
        assert tuple(p[monodromy[x]] for x in range(2)) != p
    # A naive endpoint-only classifier must identify the two restrictions
    # of the same line; pulling back a constant family has trivial monodromy.
    print(f"{bijections} bijections; {laws} composition checks; {evaluation} evaluation checks")
    print(f"{boundaries} boundary checks; {crossings} crossings; {transport} transport squares")
    print("nontrivial circle monodromy")


if __name__ == "__main__":
    check()
