"""Executable set-code groupoid calibration; not a full HoTT kernel."""

from dataclasses import dataclass
from itertools import permutations, product


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        variables = [x for x in a if x >= 2]
        if len(variables) == len(set(variables)):
            yield a


def compose(a, b):
    return tuple(b[x - 2] if x >= 2 else x for x in a)


def vertices(n):
    return tuple(product(range(2), repeat=n))


@dataclass(frozen=True)
class Code:
    # One finite set per vertex; distinct names are distinct outer codes.
    dim: int
    fibres: tuple[tuple[str, ...], ...]

    def __post_init__(self):
        assert self.dim >= 0 and len(self.fibres) == 2**self.dim
        assert all(len(set(s)) == len(s) for s in self.fibres)

    def restrict(self, m, alpha):
        assert alpha in tuple(maps(m, self.dim))
        values = dict(zip(vertices(self.dim), self.fibres, strict=True))
        return Code(m, tuple(values[compose(alpha, v)] for v in vertices(m)))

    def elements(self):
        return product(*self.fibres)


@dataclass(frozen=True)
class Path:
    source: Code
    target: Code
    # Images of the source elements, in source order, at each vertex.
    images: tuple[tuple[str, ...], ...]

    def __post_init__(self):
        assert self.source.dim == self.target.dim
        for a, b, f in zip(self.source.fibres, self.target.fibres, self.images, strict=True):
            assert len(a) == len(f) == len(b) and set(f) == set(b)

    def transport(self, a):
        return tuple(
            f[s.index(x)] for s, f, x in zip(self.source.fibres, self.images, a, strict=True)
        )

    def after(self, p):
        assert p.target == self.source
        return Path(
            p.source,
            self.target,
            tuple(
                tuple(f[s.index(x)] for x in g)
                for s, f, g in zip(self.source.fibres, self.images, p.images, strict=True)
            ),
        )

    def inverse(self):
        return Path(
            self.target,
            self.source,
            tuple(
                tuple(a[f.index(x)] for x in b)
                for a, b, f in zip(self.source.fibres, self.target.fibres, self.images, strict=True)
            ),
        )

    def restrict(self, m, alpha):
        data = dict(zip(vertices(self.source.dim), self.images, strict=True))
        return Path(
            self.source.restrict(m, alpha),
            self.target.restrict(m, alpha),
            tuple(data[compose(alpha, v)] for v in vertices(m)),
        )


def refl(a):
    return Path(a, a, a.fibres)


def paths(a, b):
    if tuple(map(len, a.fibres)) == tuple(map(len, b.fibres)):
        for f in product(*(tuple(permutations(s)) for s in b.fibres)):
            yield Path(a, b, f)


def restrict_element(a, n, m, alpha):
    data = dict(zip(vertices(n), a, strict=True))
    return tuple(data[compose(alpha, v)] for v in vertices(m))


def j_graph(p, a):
    # Reflexive branch (a,a), transported along (id,p) in the graph motive.
    return a, p.transport(a)


def check():
    a = Code(1, (("a", "b"), ("c", "d", "e")))
    b = Code(1, (("0", "1"), ("2", "3", "4")))
    c = Code(1, (("x", "y"), ("z", "w", "v")))
    assert a != b
    ab, bc, aa = tuple(paths(a, b)), tuple(paths(b, c)), tuple(paths(a, a))
    assert len(ab) == 12 and len(aa) == 12
    assert any(p.transport(x) != x for p in aa for x in a.elements())
    composition = substitution = j_beta = j_naturality = 0
    for p in ab:
        assert p.inverse().after(p) == refl(a)
        assert p.after(p.inverse()) == refl(b)
        for q in bc:
            for x in a.elements():
                assert q.after(p).transport(x) == q.transport(p.transport(x))
                composition += 1
        for x in a.elements():
            assert j_graph(refl(a), x) == (x, x)
            j_beta += 1
            for m in range(3):
                for alpha in maps(m, 1):
                    u, v = j_graph(p, x)
                    y = restrict_element(x, 1, m, alpha)
                    assert j_graph(p.restrict(m, alpha), y) == (
                        restrict_element(u, 1, m, alpha),
                        restrict_element(v, 1, m, alpha),
                    )
                    substitution += 1
            for u in aa:
                for v in tuple(paths(b, b)):
                    pp = v.after(p).after(u.inverse())
                    assert pp.after(u) == v.after(p)
                    z, w = j_graph(p, x)
                    assert j_graph(pp, u.transport(x)) == (u.transport(z), v.transport(w))
                    j_naturality += 1
    # For the one-object C2 groupoid the identity equivalence has two
    # natural automorphisms, unlike an object of a discrete identity type.
    central = tuple(g for g in range(2) if all((g + h) % 2 == (h + g) % 2 for h in range(2)))
    assert len(central) == 2
    print(f"{len(ab)} paths between distinct codes; {len(aa)} loops")
    print(f"{composition} transport composition; {substitution} cube restrictions")
    print(f"{j_beta} J beta; {j_naturality} J square naturality")
    print("C2 identity equivalence has two natural automorphisms")


if __name__ == "__main__":
    check()
