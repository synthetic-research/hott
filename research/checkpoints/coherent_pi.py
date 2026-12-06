"""Coherent domain changes for dependent sections of cyclic groupoids."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Map:
    r: int
    s: int
    obj: tuple
    a: int
    b: tuple

    def arrow(self, i, j, l):
        return (self.a * l + self.b[j] - self.b[i]) % 3

    def after(self, f):
        assert f.s == self.r
        return Map(
            f.r,
            self.s,
            tuple(self.obj[i] for i in f.obj),
            self.a * f.a % 3,
            tuple(self.arrow(f.obj[0], i, x) for i, x in zip(f.obj, f.b, strict=True)),
        )


def maps(r, s):
    for obj, a, b in product(product(range(s), repeat=r), (1, 2), product(range(3), repeat=r - 1)):
        yield Map(r, s, obj, a, (0, *b))


def identity(n):
    return Map(n, n, tuple(range(n)), 1, (0,) * n)


def cells(f, g):
    assert (f.r, f.s) == (g.r, g.s)
    if f.a == g.a:
        for t in range(3):
            yield tuple((t + y - x) % 3 for x, y in zip(f.b, g.b, strict=True))


def natural(f, g, c):
    return all(
        (g.arrow(i, j, l) + c[i] - c[j] - f.arrow(i, j, l)) % 3 == 0
        for i, j, l in product(range(f.r), range(f.r), range(3))
    )


def adjoints(f):
    for g in maps(f.s, f.r):
        if g.a * f.a % 3 != 1:
            continue
        for eps in cells(f.after(g), identity(f.s)):
            eta = tuple(
                pow(f.a, -1, 3) * (-eps[f.obj[i]] - f.b[g.obj[f.obj[i]]] + f.b[i]) % 3
                for i in range(f.r)
            )
            assert natural(identity(f.r), g.after(f), eta)
            assert all(
                (eta[g.obj[y]] + g.arrow(f.obj[g.obj[y]], y, eps[y])) % 3 == 0 for y in range(f.s)
            )
            yield g, eta, eps


@dataclass(frozen=True)
class Section:
    base: Map
    labels: tuple
    a: int
    b: tuple

    def arrow(self, i, j, l):
        return (self.a * l + self.b[j] - self.b[i]) % 3


def sections(f):
    for x, a, b in product(
        product(range(3), repeat=f.r), range(3), product(range(3), repeat=f.r - 1)
    ):
        yield Section(f, x, a, (0, *b))


def pull(h, f):
    return Section(
        h.base.after(f),
        tuple(h.labels[i] for i in f.obj),
        h.a * f.a % 3,
        tuple(h.arrow(f.obj[0], i, b) for i, b in zip(f.obj, f.b, strict=True)),
    )


def extend(h, f, adj, target):
    g, _, eps = adj
    assert h.base == target.after(f)
    return Section(
        target,
        tuple(
            (h.labels[g.obj[y]] + target.arrow(f.obj[g.obj[y]], y, eps[y])) % 3 for y in range(f.s)
        ),
        h.a * g.a % 3,
        tuple(h.arrow(g.obj[0], i, b) for i, b in zip(g.obj, g.b, strict=True)),
    )


def change(h, fp, theta):
    # Fibre action of P(theta); vertical arrow labels are preserved.
    assert natural(h.base, fp, theta)
    return Section(fp, tuple((x + y) % 3 for x, y in zip(h.labels, theta, strict=True)), h.a, h.b)


def mate(f, fp, theta, adj, adjp):
    g, _, eps = adj
    gp, _, ep = adjp
    alpha = tuple(
        pow(fp.a, -1, 3) * (eps[y] - ep[y] - theta[g.obj[y]] - fp.b[gp.obj[y]] + fp.b[g.obj[y]]) % 3
        for y in range(f.s)
    )
    assert natural(g, gp, alpha)
    assert all(
        (ep[y] + fp.arrow(g.obj[y], gp.obj[y], alpha[y]) + theta[g.obj[y]] - eps[y]) % 3 == 0
        for y in range(f.s)
    )
    return alpha


def vertical(h, j, c):
    assert h.base == j.base
    return all(
        (j.arrow(i, k, l) + c[i] - c[k] - h.arrow(i, k, l)) % 3 == 0
        for i, k, l in product(range(h.base.r), range(h.base.r), range(3))
    )


def composite(f, h, adj, adjh):
    g, eta, eps = adj
    k, nu, delta = adjh
    return (
        g.after(k),
        tuple(
            (eta[x] + g.arrow(f.obj[x], k.obj[h.obj[f.obj[x]]], nu[f.obj[x]])) % 3
            for x in range(f.r)
        ),
        tuple(
            (delta[z] + h.arrow(f.obj[g.obj[k.obj[z]]], k.obj[z], eps[k.obj[z]])) % 3
            for z in range(h.s)
        ),
    )


def check():
    mates = comparisons = evals = cocycles = comp = assoc = 0
    # Exhaustive 1->2 squares; their inverses have different object choices.
    fs = tuple(maps(1, 2))
    for f, fp in product(fs, repeat=2):
        for theta in cells(f, fp):
            for a, b in product(tuple(adjoints(f)), tuple(adjoints(fp))):
                alpha = mate(f, fp, theta, a, b)
                mates += 1
                for h in sections(f):
                    hp = change(h, fp, theta)
                    t = extend(h, f, a, identity(2))
                    tp = extend(hp, fp, b, identity(2))
                    c = tuple(h.arrow(a[0].obj[y], b[0].obj[y], alpha[y]) for y in range(2))
                    assert vertical(t, tp, c)
                    comparisons += 1
                    # Compare the two routes starting at P(theta_x)h(x).
                    for x in range(1):
                        old = h.arrow(x, a[0].obj[f.obj[x]], a[1][x])
                        across = t.arrow(f.obj[x], fp.obj[x], theta[x])
                        new = hp.arrow(x, b[0].obj[fp.obj[x]], b[1][x])
                        assert (old + across + c[fp.obj[x]]) % 3 == new
                        evals += 1
                for fpp in fs:
                    for psi in cells(fp, fpp):
                        d = next(adjoints(fpp))
                        beta = mate(fp, fpp, psi, b, d)
                        gamma = mate(
                            f,
                            fpp,
                            tuple((x + y) % 3 for x, y in zip(theta, psi, strict=True)),
                            a,
                            d,
                        )
                        assert tuple((x + y) % 3 for x, y in zip(alpha, beta, strict=True)) == gamma
                        cocycles += 1
    # Composites use the actual pulled-back target action, not identity.
    for f, h in product(maps(1, 2), maps(2, 1)):
        for a, b in product(tuple(adjoints(f)), tuple(adjoints(h))):
            hf = h.after(f)
            ab = composite(f, h, a, b)
            assert ab in tuple(adjoints(hf))
            for j in sections(hf):
                mid = extend(j, f, a, h)
                assert extend(mid, h, b, identity(1)) == extend(j, hf, ab, identity(1))
                comp += 1
            for q in maps(1, 2):
                c = next(adjoints(q))
                assert composite(hf, q, ab, c) == composite(f, q.after(h), a, composite(h, q, b, c))
                assoc += 1
    # A nontrivial theta between the same F and F changes the mate.
    f = next(maps(1, 2))
    a = next(adjoints(f))
    assert mate(f, f, (1,), a, a) != (0, 0)
    print(f"{mates} mates; {comparisons} section comparisons; {evals} evaluation squares")
    print(f"{cocycles} mate cocycles; {comp} composite transports; {assoc} adjoint associativity")
    print("nontrivial theta retained")


if __name__ == "__main__":
    check()
