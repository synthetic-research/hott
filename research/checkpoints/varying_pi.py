"""Varying groupoid fibres with nontrivial action on vertical arrows."""

from itertools import product


def mult(l):
    return pow(2, l % 3, 7)


def cocycle(l, t):
    return (1 - mult(l)) * t % 7


def source(a, t, l):
    return cocycle(a * l, t)


def post(a, k, s, t, h):
    # K: BC7 -> three-object C7 groupoid. The comparison at l
    # has label cocycle(a*l,t), from k+a*l to k.
    return k, tuple((cocycle(a * l, t) + s * source(a, h, l)) % 7 for l in range(3))


def adjoints(a):
    # F selects either object of B; its arrow action is a*l.
    # G has one object; its normalized offsets are (0,b).
    for b, c in product(range(3), repeat=2):
        eps = (c, (c - a * b) % 3)
        yield b, eps


def g_arrow(a, adj, i, j, l):
    b, _ = adj
    return (pow(a, -1, 3) * l + (j - i) * b) % 3


def extend(a, adj, r):
    _, eps = adj
    k, values = r
    objs = tuple((k + e) % 3 for e in eps)
    arrows = {
        (i, j, l): mult(eps[j]) * values[g_arrow(a, adj, i, j, l)] % 7
        for i, j, l in product(range(2), range(2), range(3))
    }
    return objs, arrows


def check_section(section):
    objs, h = section
    assert all(0 <= x < 3 for x in objs)
    for i in range(2):
        assert h[i, i, 0] == 0
    for i, j, k, l, m in product(range(2), range(2), range(2), range(3), range(3)):
        assert h[i, k, (m + l) % 3] == (h[j, k, m] + mult(m) * h[i, j, l]) % 7


def vertical(j, jp, c):
    return all(
        (c[k] + j[1][i, k, l] - jp[1][i, k, l] - mult(l) * c[i]) % 7 == 0
        for i, k, l in product(range(2), range(2), range(3))
    )


def evaluation(a, f, adj, r):
    eps = adj[1][f]
    eta = -pow(a, -1, 3) * eps % 3
    return mult(eps) * r[1][eta] % 7


def check():
    sections = squares = morphisms = lifted = 0
    for a, f, k, s, t, h in product((1, 2), range(2), range(3), (1, 3), range(7), range(7)):
        r = post(a, k, s, t, h)
        for adj in adjoints(a):
            j = extend(a, adj, r)
            check_section(j)
            sections += 1
            # Restrict j and lift its coherence back through K,
            # using a vertical comparison of label zero at F(*).
            values = tuple(
                (j[1][f, f, a * l % 3] - cocycle(a * l, t)) * pow(s, -1, 7) % 7 for l in range(3)
            )
            assert all(
                values[l] == source(a, values[1] * pow((1 - mult(a)) % 7, -1, 7) % 7, l)
                for l in range(3)
            )
            lifted += 1
            # A source section morphism labelled m sends h to h+m.
            for m in range(7):
                r2 = post(a, k, s, t, (h + m) % 7)
                j2 = extend(a, adj, r2)
                c = tuple(mult(e) * s * m % 7 for e in adj[1])
                assert vertical(j, j2, c)
                morphisms += 1
            # Change F via theta and K via a modification m. Vary
            # the inverse presentation too, with different counits.
            for fp, theta, m in product(range(2), range(3), (0, 1)):
                sp = mult(theta) * s % 7
                tp = (mult(theta) * t + m) % 7
                kp = (k + theta + 1) % 3
                rp = post(a, kp, sp, tp, h)
                adjp = (
                    (adj[0] + 1) % 3,
                    ((adj[1][0] + 1) % 3, (adj[1][0] + 1 - a * (adj[0] + 1)) % 3),
                )
                jp = extend(a, adjp, rp)
                alpha = tuple(
                    pow(a, -1, 3) * (e - ep - theta) % 3
                    for e, ep in zip(adj[1], adjp[1], strict=True)
                )
                c = tuple(
                    (mult(ep + theta) * r[1][al] + mult(ep) * m) % 7
                    for ep, al in zip(adjp[1], alpha, strict=True)
                )
                assert vertical(j, jp, c)
                old = evaluation(a, f, adj, r)
                new = evaluation(a, fp, adjp, rp)
                assert (new + m - c[fp] - j[1][f, fp, theta] - mult(theta) * old) % 7 == 0
                squares += 1
    # Dropping the comparison leaves the domain object k+1,
    # not k. Dropping the action on arrow labels fails the law.
    k = 0
    # The composite K(h(1)) has source k, whereas its required
    # source is P(F(1))(k). The comparison supplies this bridge.
    assert k != (k + 1) % 3
    j = extend(1, (0, (0, 0)), post(1, 0, 1, 0, 1))
    # Deliberately replace the action on morphisms by identity.
    assert j[1][0, 0, 2] != (j[1][0, 0, 1] + j[1][0, 0, 1]) % 7
    print(f"{sections} section checks; {lifted} lifted sections; {morphisms} morphism checks")
    print(
        f"{squares} combined domain/fibre evaluation squares; nontrivial action mutation rejected"
    )


if __name__ == "__main__":
    check()
