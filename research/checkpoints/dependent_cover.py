"""Finite representable-cover certificates for dependent edge-labelled local values.

External calibration only: no native codata realization.
"""

from dataclasses import dataclass
from itertools import combinations, product

from substitution_kernel import Sub, identity, maps


@dataclass(frozen=True)
class Face:
    # -1 is a free coordinate; 0 and 1 are fixed.
    pattern: tuple[int, ...]

    def __post_init__(self):
        assert set(self.pattern) <= {-1, 0, 1}

    @property
    def dim(self):
        return self.pattern.count(-1)

    def inclusion(self):
        variables = iter(range(2, self.dim + 2))
        return Sub(self.dim, tuple(next(variables) if x == -1 else x for x in self.pattern))

    def factor(self, alpha):
        assert len(alpha.outputs) == len(self.pattern)
        if any(x != -1 and x != y for x, y in zip(self.pattern, alpha.outputs, strict=True)):
            return None
        return Sub(
            alpha.source,
            tuple(y for x, y in zip(self.pattern, alpha.outputs, strict=True) if x == -1),
        )

    def meet(self, other):
        assert len(self.pattern) == len(other.pattern)
        out = []
        for x, y in zip(self.pattern, other.pattern, strict=True):
            if x != -1 and y != -1 and x != y:
                return None
            out.append(y if x == -1 else x)
        return Face(tuple(out))


def vertices(n):
    return tuple(product(range(2), repeat=n))


def edges(n):
    return tuple(a.outputs for a in maps(1, n) if 2 in a.outputs)


def endpoint(e, bit):
    return tuple(bit if x == 2 else x for x in e)


@dataclass(frozen=True)
class Cell:
    # Vertex base values are naturals. An edge label is bounded by
    # its two endpoint base values. Degenerate edges have label 0.
    dim: int
    base: tuple[int, ...]
    fibre: tuple[int, ...]

    def __post_init__(self):
        assert self.dim >= 0
        v = dict(zip(vertices(self.dim), self.base, strict=True))
        assert all(x >= 0 for x in self.base)
        assert len(self.fibre) == len(edges(self.dim))
        for e, x in zip(edges(self.dim), self.fibre, strict=True):
            assert 0 <= x <= min(v[endpoint(e, 0)], v[endpoint(e, 1)])

    def restrict(self, beta):
        assert len(beta.outputs) == self.dim
        v = dict(zip(vertices(self.dim), self.base, strict=True))
        w = dict(zip(edges(self.dim), self.fibre, strict=True))
        return Cell(
            beta.source,
            tuple(v[beta.after(Sub(0, a)).outputs] for a in vertices(beta.source)),
            tuple(w.get(beta.after(Sub(1, e)).outputs, 0) for e in edges(beta.source)),
        )


def certify(charts):
    """Check dependent typing and overlap equality on generic intersections."""
    for f, value in charts:
        assert f.dim == value.dim
    for (f, x), (g, y) in combinations(charts, 2):
        overlap = f.meet(g)
        if overlap is not None:
            a = f.factor(overlap.inclusion())
            b = g.factor(overlap.inclusion())
            if x.restrict(a) != y.restrict(b):
                return f, g, overlap
    return None


def evaluate(charts, alpha):
    answers = [
        value.restrict(beta)
        for face, value in charts
        if (beta := face.factor(alpha)) is not None
    ]
    if not answers:
        return None
    assert all(x == answers[0] for x in answers)
    return answers[0]


def extend_boundary(charts, base):
    """Extend a certified face union at fixed base by zero on free edges."""
    assert certify(charts) is None
    for f, x in charts:
        assert base.restrict(f.inclusion()).base == x.base
    out = []
    for e in edges(base.dim):
        a = evaluate(charts, Sub(1, e))
        out.append(0 if a is None else a.fibre[0])
    return Cell(base.dim, base.base, tuple(out))


def check():
    n = 3
    base = Cell(n, tuple(2 + sum(v) for v in vertices(n)), (0,) * len(edges(n)))
    whole = Cell(n, base.base, (1,) * len(edges(n)))
    # Three faces, including a nontrivial triple overlap.
    faces = (Face((0, -1, -1)), Face((-1, 1, -1)), Face((-1, -1, 0)))
    charts = tuple((f, whole.restrict(f.inclusion())) for f in faces)
    assert certify(charts) is None
    extension = extend_boundary(charts, base)
    assert extension != whole
    assert all(extension.restrict(f.inclusion()) == x for f, x in charts)
    # A changed edge on the first/second overlap preserves all vertices.
    f, x = charts[0]
    e = (1, 2)
    mutated = list(x.fibre)
    mutated[edges(2).index(e)] = 0
    bad = ((f, Cell(2, x.base, tuple(mutated))), *charts[1:])
    assert certify(bad) is not None
    assert all(a.base == b.base for (_, a), (_, b) in zip(charts, bad, strict=True))
    factors = restrictions = crossings = 0
    for m in range(4):
        for alpha in maps(m, n):
            a = evaluate(charts, alpha)
            for f in faces:
                beta = f.factor(alpha)
                if beta is not None:
                    assert f.inclusion().after(beta) == alpha
                    factors += 1
            for k in range(3):
                for beta in maps(k, m):
                    aa = alpha.after(beta)
                    assert extension.restrict(alpha).restrict(beta) == extension.restrict(aa)
                    b = evaluate(charts, aa)
                    if a is not None:
                        assert b == a.restrict(beta)
                    if b is not None:
                        assert extension.restrict(aa) == b
                        crossings += a is None
                    restrictions += 1
    assert base.restrict(identity(n)) == base
    assert crossings > 0
    print(f"{factors} face factorizations; {restrictions} restrictions; {crossings} crossings")
    print("typed overlap mutation rejected; two distinct extensions of one boundary")


if __name__ == "__main__":
    check()
