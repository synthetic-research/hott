"""Restricted external request kernel; not a native type checker."""

from collections import deque
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Sub:
    source: int
    outputs: tuple[int, ...]

    def __post_init__(self):
        assert self.source >= 0
        assert all(0 <= x < self.source + 2 for x in self.outputs)
        variables = [x for x in self.outputs if x >= 2]
        assert len(variables) == len(set(variables))

    def after(self, beta):
        assert len(beta.outputs) == self.source
        return Sub(beta.source, tuple(beta.outputs[x - 2] if x >= 2 else x for x in self.outputs))

    def extend(self, k):
        return Sub(self.source + k, (*self.outputs, *range(self.source + 2, self.source + k + 2)))


def maps(m, n):
    for a in product(range(m + 2), repeat=n):
        v = [x for x in a if x >= 2]
        if len(v) == len(set(v)):
            yield Sub(m, a)


def identity(n):
    return Sub(n, tuple(range(2, n + 2)))


def split(alpha, k):
    m = alpha.source - k
    assert m >= 0
    marked = tuple((i, x - m - 2) for i, x in enumerate(alpha.outputs) if x >= m + 2)
    return marked, Sub(m, tuple(x for x in alpha.outputs if x < m + 2))


def join(marked, beta, k):
    positions = dict(marked)
    it = iter(beta.outputs)
    return Sub(
        beta.source + k,
        tuple(
            beta.source + 2 + positions[i] if i in positions else next(it)
            for i in range(len(marked) + len(beta.outputs))
        ),
    )


def boundary(a, faces):
    return any(a[i] == e for i, e in faces)


@dataclass(frozen=True)
class State:
    alpha: Sub
    history: tuple[int, ...]
    reused: bool


def normal(alpha, history, faces):
    assert alpha.source >= len(history)
    return State(alpha, history, boundary(alpha.outputs, faces))


def restrict(s, beta, faces):
    assert len(beta.outputs) + len(s.history) == s.alpha.source
    return normal(s.alpha.after(beta.extend(len(s.history))), s.history, faces)


def child(s, choice, faces):
    assert s.alpha.source > len(s.history)
    assert choice in (0, 1)
    return normal(s.alpha, (choice, *s.history), faces)


@dataclass(frozen=True)
class Program:
    # Finite automaton, initial state 0; each local table is total on
    # (pattern, side), encoded lexicographically in base 3.
    transitions: tuple[tuple[int, int], ...]
    tables: tuple[tuple[int, ...], ...]
    dimension: int

    def __post_init__(self):
        n = len(self.transitions)
        assert n > 0 and len(self.tables) == n and self.dimension >= 0
        assert all(len(t) == 2 and all(0 <= x < n for x in t) for t in self.transitions)
        assert all(len(t) == 2 * 3**self.dimension and set(t) <= {0, 1} for t in self.tables)

    def bit(self, q, pattern, side):
        i = 0
        for x in pattern:
            i = 3 * i + x
        return self.tables[q][2 * i + side]

    def control(self, history):
        q = 0
        for choice in reversed(history):
            q = self.transitions[q][choice]
        return q

    def local(self, s, side):
        m = s.alpha.source - len(s.history) - 1
        assert m >= 0
        q = self.control(s.history)
        return {
            v: self.bit(
                q,
                tuple(
                    min(x, 2) for x in s.alpha.after(Sub(0, v).extend(len(s.history) + 1)).outputs
                ),
                side,
            )
            for v in product(range(2), repeat=m)
        }


def certify(generated, prescribed, faces):
    """Return None for agreement, otherwise an actual counterexample history/pattern/side."""
    n = generated.dimension
    assert prescribed.dimension == n
    todo = deque([(0, 0, 0, ())])
    seen = set()
    while todo:
        g, b, k, h = todo.popleft()
        key = (g, b, k)
        if key in seen:
            continue
        seen.add(key)
        for p in product(range(3), repeat=n):
            if p.count(2) <= k + 1 and boundary(p, faces):
                for side in (0, 1):
                    if generated.bit(g, p, side) != prescribed.bit(b, p, side):
                        return h, p, side
        for c in (0, 1):
            todo.append(
                (generated.transitions[g][c], prescribed.transitions[b][c], min(n, k + 1), (c, *h))
            )
    return None


def observe(s, generated, prescribed, side):
    return (prescribed if s.reused else generated).local(s, side)


def example(default, bad=False):
    n = 2
    faces = ((0, 0), (1, 1))
    tables = tuple(
        tuple(
            (sum(p) + q + side) % 2 if boundary(p, faces) and not (bad and q == 4) else default
            for p in product(range(3), repeat=n)
            for side in (0, 1)
        )
        for q in range(5)
    )
    return Program(tuple((min(q + 1, 4), q) for q in range(5)), tables, n)


def check():
    faces = ((0, 0), (1, 1))
    prescribed, generated = example(0), example(1)
    assert certify(generated, prescribed, faces) is None
    counter = certify(example(1, bad=True), prescribed, faces)
    assert counter is not None
    h, p, side = counter
    assert len(h) == 4 and boundary(p, faces)
    assert example(1, bad=True).bit(4, p, side) != prescribed.bit(4, p, side)
    composition = factors = crossings = observations = children = 0
    for k in range(3):
        for m in range(3):
            for a in maps(m + k, 2):
                j, b = split(a, k)
                assert join(j, b, k) == a
                assert a.after(identity(a.source)) == a
                for l in range(3):
                    for beta in maps(l, m):
                        aa = a.after(beta.extend(k))
                        assert split(aa, k) == (j, b.after(beta))
                        factors += 1
                        s = normal(a, (0,) * k, faces)
                        t = restrict(s, beta, faces)
                        assert not s.reused or t.reused
                        crossings += not s.reused and t.reused
                        for d in range(2):
                            for gamma in maps(d, l):
                                assert restrict(t, gamma, faces) == restrict(
                                    s, beta.after(gamma), faces
                                )
                                composition += 1
    for k in range(3):
        for h in product(range(2), repeat=k):
            for m in range(3):
                for a in maps(m + k + 1, 2):
                    s = normal(a, h, faces)
                    for l in range(3):
                        for beta in maps(l, m):
                            t = restrict(s, beta.extend(1), faces)
                            for side in (0, 1):
                                v = observe(s, generated, prescribed, side)
                                assert observe(t, generated, prescribed, side) == {
                                    w: v[beta.after(Sub(0, w)).outputs]
                                    for w in product(range(2), repeat=l)
                                }
                                observations += 1
                            for c in (0, 1):
                                assert child(t, c, faces) == restrict(
                                    child(s, c, faces), beta, faces
                                )
                                children += 1
    assert crossings > 0
    print(f"{composition} composition, {factors} marked factorization, {crossings} mode crossings")
    print(f"{observations} observation restrictions, {children} child restrictions")
    print(
        f"unbounded certificate accepted; delayed mismatch rejected at history length {len(counter[0])}"
    )


if __name__ == "__main__":
    check()
