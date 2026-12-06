"""Finite calibration of the relative request decoder, not native Narya."""

from itertools import product

from edge_tags import compose, cube_maps


def vertices(n):
    return product(range(2), repeat=n)


def extend(beta, m, k):
    """Extend beta:m->n by k unchanged marked inputs."""
    return (*beta, *range(m + 2, m + k + 2))


def on_boundary(alpha):
    """The union of faces x0=0 and x1=1 in the root square."""
    return alpha[0] == 0 or alpha[1] == 1


def boundary_bit(alpha, history, side):
    assert on_boundary(alpha)
    return (sum(alpha) + sum(history) + side) % 2


def advance(state, choice):
    alpha, n, history = state
    assert n > 0
    return alpha, n - 1, (*history, choice)


def restrict_state(state, beta, m):
    alpha, n, history = state
    assert len(beta) == n
    return compose(alpha, extend(beta, m, len(history))), m, history


def local(state, side, default):
    """Observe on the last residual axis, returning a vertex labelling."""
    alpha, n, history = state
    assert n > 0
    k = len(history) + 1
    labels = {}
    for v in vertices(n - 1):
        a = compose(alpha, extend(v, 0, k))
        labels[v] = boundary_bit(a, history, side) if on_boundary(a) else default
    return labels


def decode(alpha, m, history, side, default):
    state = (alpha, m + len(history) + 1, ())
    for choice in history:
        state = advance(state, choice)
    return local(state, side, default)


def restrict_labels(labels, beta, m):
    return {v: labels[compose(beta, v)] for v in vertices(m)}


def check():
    naturality = crossing = boundary = transitions = beta_laws = 0
    different_extensions = False
    for k in range(3):
        for history in product(range(2), repeat=k):
            for n in range(3):
                for alpha in cube_maps(n + k + 1, 2):
                    state = (alpha, n + 1, history)
                    for side, default in product(range(2), repeat=2):
                        a = local(state, side, default)
                        assert decode(alpha, n, history, side, default) == a
                        beta_laws += 1
                        if on_boundary(alpha):
                            assert all(
                                bit == boundary_bit(
                                    compose(alpha, extend(v, 0, k + 1)),
                                    history,
                                    side,
                                )
                                for v, bit in a.items()
                            )
                            boundary += 1
                        for m in range(3):
                            for beta in cube_maps(m, n):
                                db = extend(beta, m, 1)
                                t = restrict_state(state, db, m + 1)
                                assert local(t, side, default) == restrict_labels(
                                    a, beta, m
                                )
                                naturality += 1
                                if not on_boundary(alpha) and on_boundary(t[0]):
                                    crossing += 1
                        if local(state, side, 0) != local(state, side, 1):
                            different_extensions = True
                    for m in range(3):
                        for beta in cube_maps(m, n):
                            for choice in range(2):
                                assert advance(
                                    restrict_state(state, extend(beta, m, 1), m + 1),
                                    choice,
                                ) == restrict_state(advance(state, choice), beta, m)
                                transitions += 1
    assert different_extensions and crossing > 0
    # A naive constant reset on an interior request fails at a prescribed face.
    alpha = (2, 0)  # residual x0, x1=0, unused marked variable
    beta = (0,)  # restrict x0 to 0
    assert not on_boundary(alpha)
    restricted = compose(alpha, extend(beta, 0, 1))
    assert on_boundary(restricted)
    assert boundary_bit(restricted, (), 1) == 1
    assert 0 != boundary_bit(restricted, (), 1)
    assert local((alpha, 2, ()), 1, 0)[(0,)] == 1
    print(f"{beta_laws} decode beta checks; {transitions} child naturality checks")
    print(f"{naturality} local naturality checks, including {crossing} crossings")
    print(f"{boundary} prescribed boundary checks; two extensions and reset failure")


if __name__ == "__main__":
    check()
