"""Dependent sections transported along weak equivalences of cyclic groupoids."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Map:
    source: int
    target: int
    obj: tuple[int, ...]
    scale: int
    offset: tuple[int, ...]

    def arrow(self, i, j, l):
        return (self.scale * l + self.offset[j] - self.offset[i]) % 3

    def after(self, f):
        assert f.target == self.source
        return Map(
            f.source,
            self.target,
            tuple(self.obj[i] for i in f.obj),
            self.scale * f.scale % 3,
            tuple(self.arrow(f.obj[0], i, l) for i, l in zip(f.obj, f.offset, strict=True)),
        )


def maps(r, s):
    for obj, a, b in product(product(range(s), repeat=r), (1, 2), product(range(3), repeat=r - 1)):
        yield Map(r, s, obj, a, (0, *b))


def adjoints(f):
    # All inverse object choices, offsets and counits; eta is forced by F.
    for g in maps(f.target, f.source):
        if g.scale * f.scale % 3 != 1:
            continue
        fg = f.after(g)
        for c in range(3):
            eps = tuple((c - b) % 3 for b in fg.offset)
            eta = tuple(
                (pow(f.scale, -1, 3) * (-eps[f.obj[i]] - f.offset[g.obj[f.obj[i]]] + f.offset[i]))
                % 3
                for i in range(f.source)
            )
            yield g, eta, eps


def arrows(n):
    return product(range(n), range(n), range(3))


def natural(f, g, h):
    return all(
        (g.arrow(i, j, l) + h[i] - h[j] - f.arrow(i, j, l)) % 3 == 0 for i, j, l in arrows(f.source)
    )


@dataclass(frozen=True)
class Section:
    # Over F: fibre objects are labels at the actual base object;
    # base arrow l translates the label by l, with trivial action on
    # fibre arrows (which are C3-labelled arrows between any labels).
    base: Map
    labels: tuple[int, ...]
    scale: int
    offset: tuple[int, ...]

    def arrow(self, i, j, l):
        return (self.scale * l + self.offset[j] - self.offset[i]) % 3


def sections(f):
    for x, a, b in product(
        product(range(3), repeat=f.source), range(3), product(range(3), repeat=f.source - 1)
    ):
        yield Section(f, x, a, (0, *b))


def identity(n):
    return Map(n, n, tuple(range(n)), 1, (0,) * n)


def transport(h, adj):
    g, _, eps = adj
    return Section(
        identity(g.source),
        tuple((h.labels[i] + e) % 3 for i, e in zip(g.obj, eps, strict=True)),
        h.scale * g.scale % 3,
        tuple(h.arrow(g.obj[0], i, b) for i, b in zip(g.obj, g.offset, strict=True)),
    )


def section_natural(h, k, g, components):
    # Natural vertical transformation h -> k, with k precomposed by g.
    return all(
        (
            k.arrow(g.obj[i], g.obj[j], g.arrow(i, j, l))
            + components[i]
            - components[j]
            - h.arrow(i, j, l)
        )
        % 3
        == 0
        for i, j, l in arrows(g.source)
    )


def comparison(f, a, b):
    g, _, eps = a
    gg, eta2, eps2 = b
    alpha = tuple(
        (eta2[g.obj[y]] + gg.arrow(f.obj[g.obj[y]], y, eps[y])) % 3 for y in range(f.target)
    )
    assert natural(g, gg, alpha)
    assert all(
        (f.arrow(g.obj[y], gg.obj[y], alpha[y]) + eps2[y]) % 3 == eps[y] for y in range(f.target)
    )
    return alpha


def check():
    triangles = evaluations = choices = coherence = nonstrict = 0
    compatibility = 0
    # Both directions between groupoids of unequal object counts.
    for r, s in ((1, 2), (2, 1)):
        for f in maps(r, s):
            invs = tuple(adjoints(f))
            for g, eta, eps in invs:
                assert natural(identity(r), g.after(f), eta)
                assert natural(f.after(g), identity(s), eps)
                for i in range(r):
                    assert (f.arrow(i, g.obj[f.obj[i]], eta[i]) + eps[f.obj[i]]) % 3 == 0
                    triangles += 1
                for y in range(s):
                    assert (eta[g.obj[y]] + g.arrow(f.obj[g.obj[y]], y, eps[y])) % 3 == 0
                    triangles += 1
                for h in sections(f):
                    t = transport(h, (g, eta, eps))
                    ev = tuple(h.arrow(i, g.obj[f.obj[i]], eta[i]) for i in range(r))
                    assert section_natural(h, t, f, ev)
                    evaluations += 1
                    nonstrict += any(
                        h.labels[i] != t.labels[f.obj[i]] or ev[i] != 0 for i in range(r)
                    )
            for a, b in product(invs, repeat=2):
                alpha = comparison(f, a, b)
                for h in sections(f):
                    t, tt = transport(h, a), transport(h, b)
                    components = tuple(
                        h.arrow(a[0].obj[y], b[0].obj[y], alpha[y]) for y in range(s)
                    )
                    assert section_natural(t, tt, identity(s), components)
                    choices += 1
                    for i in range(r):
                        y = f.obj[i]
                        assert (a[1][i] + alpha[y]) % 3 == b[1][i]
                        ev = h.arrow(i, a[0].obj[y], a[1][i])
                        ev2 = h.arrow(i, b[0].obj[y], b[1][i])
                        assert (ev + components[y]) % 3 == ev2
                        compatibility += 1
                for c in invs:
                    beta = comparison(f, b, c)
                    gamma = comparison(f, a, c)
                    assert tuple((x + y) % 3 for x, y in zip(alpha, beta, strict=True)) == gamma
                    coherence += 1
    assert nonstrict > 0
    # Dropping the counit action changes the actual transported fibre label.
    f = next(maps(1, 2))
    g, eta, eps = next(a for a in adjoints(f) if any(a[2]))
    h = next(sections(f))
    t = transport(h, (g, eta, eps))
    assert t.labels != tuple(h.labels[i] for i in g.obj)
    print(
        f"{triangles} triangle components; {evaluations} evaluation comparisons ({nonstrict} nonliteral)"
    )
    print(f"{choices} inverse-choice comparisons; {coherence} comparison cocycles")
    print(f"{compatibility} evaluation/choice compatibility checks")
    print("counit omission changes dependent object; weak inverse choices coherently compared")


if __name__ == "__main__":
    check()
