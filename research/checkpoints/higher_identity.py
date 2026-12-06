"""Finite connected cyclic-groupoid calibration of higher identity."""

from dataclasses import dataclass
from itertools import product
from math import gcd


@dataclass(frozen=True)
class Groupoid:
    objects: int
    order: int

    def __post_init__(self):
        assert self.objects > 0 and self.order > 1


@dataclass(frozen=True)
class Equiv:
    source: Groupoid
    target: Groupoid
    obj: tuple[int, ...]
    scale: int
    offsets: tuple[int, ...]

    def __post_init__(self):
        n = self.source.order
        assert n == self.target.order and gcd(self.scale, n) == 1
        assert 0 <= self.scale < n
        assert len(self.obj) == len(self.offsets) == self.source.objects
        assert all(0 <= x < self.target.objects for x in self.obj)
        assert self.offsets[0] == 0 and all(0 <= x < n for x in self.offsets)

    def arrow(self, i, j, x):
        return (self.scale * x + self.offsets[j] - self.offsets[i]) % self.source.order

    def after(self, f):
        assert f.target == self.source
        n = self.source.order
        return Equiv(
            f.source,
            self.target,
            tuple(self.obj[i] for i in f.obj),
            self.scale * f.scale % n,
            tuple(self.arrow(f.obj[0], i, x) for i, x in zip(f.obj, f.offsets, strict=True)),
        )


def identity(a):
    return Equiv(a, a, tuple(range(a.objects)), 1, (0,) * a.objects)


def equivalences(a, b):
    assert a.order == b.order
    n = a.order
    for obj in product(range(b.objects), repeat=a.objects):
        for s in range(n):
            if gcd(s, n) == 1:
                for offsets in product(range(n), repeat=a.objects - 1):
                    yield Equiv(a, b, obj, s, (0, *offsets))


@dataclass(frozen=True)
class TwoCell:
    source: Equiv
    target: Equiv
    labels: tuple[int, ...]

    def __post_init__(self):
        f, g = self.source, self.target
        assert f.source == g.source and f.target == g.target
        n = f.source.order
        assert len(self.labels) == f.source.objects
        assert all(0 <= x < n for x in self.labels)
        for i, j, x in product(range(f.source.objects), range(f.source.objects), range(n)):
            assert (g.arrow(i, j, x) + self.labels[i] - self.labels[j] - f.arrow(i, j, x)) % n == 0

    def after(self, t):
        assert t.target == self.source
        n = self.source.source.order
        return TwoCell(
            t.source,
            self.target,
            tuple((x + y) % n for x, y in zip(t.labels, self.labels, strict=True)),
        )

    def left(self, h):
        f, g = self.source, self.target
        return TwoCell(
            h.after(f),
            h.after(g),
            tuple(h.arrow(i, j, x) for i, j, x in zip(f.obj, g.obj, self.labels, strict=True)),
        )

    def right(self, h):
        return TwoCell(
            self.source.after(h), self.target.after(h), tuple(self.labels[i] for i in h.obj)
        )


def id2(f):
    return TwoCell(f, f, (0,) * f.source.objects)


def two_cells(f, g):
    assert f.source == g.source and f.target == g.target
    if f.scale == g.scale:
        n = f.source.order
        for t in range(n):
            yield TwoCell(
                f, g, tuple((t + y - x) % n for x, y in zip(f.offsets, g.offsets, strict=True))
            )


def adjoint_inverse(f):
    a, b = f.source, f.target
    n = a.order
    g = Equiv(b, a, (0,) * b.objects, pow(f.scale, -1, n), (0,) * b.objects)
    eta = TwoCell(identity(a), g.after(f), tuple(g.scale * x % n for x in f.offsets))
    eps = TwoCell(f.after(g), identity(b), (0,) * b.objects)
    assert eps.right(f).after(eta.left(f)) == id2(f)
    assert eps.left(g).after(eta.right(g)) == id2(g)
    return g, eta, eps


def check():
    a, b = Groupoid(1, 3), Groupoid(2, 3)
    ab, ba, bb = tuple(equivalences(a, b)), tuple(equivalences(b, a)), tuple(equivalences(b, b))
    triangles = interchange = squares = pasted = 0
    for f in (*ab, *ba, *bb):
        adjoint_inverse(f)
        triangles += 2
    # The two routes from the reflexive triple to a new triple
    # differ by the actual square cell theta, not literal equality.
    for f, g, u, v in product(ab, ab, tuple(equivalences(a, a)), bb):
        for theta in two_cells(v.after(f), g.after(u)):
            squares += 1
            for w in bb:
                # Compose with (id,w,psi), using the actual pasted square.
                for h in ab:
                    for psi in two_cells(w.after(g), h):
                        comp = psi.right(u).after(theta.left(w))
                        assert comp.source == w.after(v).after(f)
                        assert comp.target == h.after(u)
                        pasted += 1
    # Interchange: independent 2-cells can be whiskered in either order.
    for f, g in product(ab, repeat=2):
        for alpha in two_cells(f, g):
            for h, k in product(ba, repeat=2):
                for beta in two_cells(h, k):
                    assert beta.right(g).after(alpha.left(h)) == alpha.left(k).after(beta.right(f))
                    interchange += 1
    assert a.objects != b.objects and ab
    c = Groupoid(1, 2)
    assert len(tuple(two_cells(identity(c), identity(c)))) == 2
    print(f"{len(ab)} equivalences between unequal object counts; {triangles} triangles")
    print(f"{squares} higher squares; {pasted} pasted squares; {interchange} interchange checks")
    print("C2 retains two 2-loops; strict isomorphism of groupoids is insufficient")


if __name__ == "__main__":
    check()
