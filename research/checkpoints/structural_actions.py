"""Structural set-valued actions over finite equivalence-square contexts."""

from functools import cache
from itertools import permutations, product

CODES = (2, 2, 1)
L = ("el", 0)
R = ("el", 1)
UNIT = ("unit",)
EMPTY = ("empty",)


def compose(v, u):
    return tuple(v[x] for x in u)


def inverse(u):
    return tuple(u.index(i) for i in range(len(u)))


def refl(a):
    p = tuple(range(CODES[a]))
    return a, a, p


TRIPLES = tuple(
    (a, b, p)
    for a, b in product(range(len(CODES)), repeat=2)
    if CODES[a] == CODES[b]
    for p in permutations(range(CODES[b]))
)
ARROWS = tuple(
    (t, s, u, compose(s[2], compose(u, inverse(t[2]))))
    for t, s in product(TRIPLES, repeat=2)
    if CODES[t[0]] == CODES[s[0]]
    for u in permutations(range(CODES[s[0]]))
)
OUT = {t: tuple(f for f in ARROWS if f[0] == t) for t in TRIPLES}


def inv_square(f):
    t, s, u, v = f
    return s, t, inverse(u), inverse(v)


def comp_square(g, f):
    t, s, u, v = f
    s2, r, w, z = g
    assert s == s2
    return t, r, compose(w, u), compose(z, v)


def k(t):
    a, _, p = t
    return refl(a), t, tuple(range(CODES[a])), p


def var(i):
    return "var", i


def image(x):
    return "image", x


def eval_term(e, t, env):
    tag, arg = e
    if tag == "var":
        return env[arg]
    assert tag == "image"
    x = eval_term(arg, t, env)
    assert x in range(CODES[t[0]])
    return t[2][x]


def term_type(e, ctx):
    tag, arg = e
    if tag == "var":
        assert 0 <= arg < len(ctx)
        return ctx[arg]
    assert tag == "image" and term_type(arg, ctx) == L
    return R


def check_type(ty, ctx=()):
    tag = ty[0]
    if tag == "el":
        assert ty in (L, R)
    elif tag in ("unit", "empty"):
        assert ty in (UNIT, EMPTY)
    elif tag == "id":
        _, a, e, h = ty
        check_type(a, ctx)
        assert term_type(e, ctx) == a == term_type(h, ctx)
    else:
        assert tag in ("sigma", "pi")
        _, a, b = ty
        check_type(a, ctx)
        check_type(b, (*ctx, a))


@cache
def values(ty, t, env=()):
    tag = ty[0]
    if tag == "el":
        return tuple(range(CODES[t[ty[1]]]))
    if tag == "unit":
        return ((),)
    if tag == "empty":
        return ()
    if tag == "id":
        _, a, e, h = ty
        x, y = eval_term(e, t, env), eval_term(h, t, env)
        assert x in values(a, t, env) and y in values(a, t, env)
        return ((),) if x == y else ()
    _, a, b = ty
    xs = values(a, t, env)
    fibres = tuple(values(b, t, (*env, x)) for x in xs)
    if tag == "sigma":
        return tuple((x, y) for x, ys in zip(xs, fibres, strict=True) for y in ys)
    assert tag == "pi"
    return tuple(product(*fibres))


@cache
def move(ty, f, env, env2, value):
    t, s, u, v = f
    assert value in values(ty, t, env)
    tag = ty[0]
    if tag == "el":
        result = (u, v)[ty[1]][value]
    elif tag in ("unit", "id"):
        result = ()
    elif tag == "sigma":
        _, a, b = ty
        x, y = value
        xx = move(a, f, env, env2, x)
        result = xx, move(b, f, (*env, x), (*env2, xx), y)
    else:
        assert tag == "pi"
        _, a, b = ty
        xs = values(a, t, env)
        out = []
        for yy in values(a, s, env2):
            x = move(a, inv_square(f), env2, env, yy)
            out.append(move(b, f, (*env, x), (*env2, yy), value[xs.index(x)]))
        result = tuple(out)
    assert result in values(ty, s, env2)
    return result


def action_laws(ty):
    identities = compositions = 0
    for t in TRIPLES:
        a, b, _ = t
        f = t, t, tuple(range(CODES[a])), tuple(range(CODES[b]))
        for x in values(ty, t):
            assert move(ty, f, (), (), x) == x
            identities += 1
    for f in ARROWS:
        t, s, _, _ = f
        for x in values(ty, t):
            y = move(ty, f, (), (), x)
            assert move(ty, inv_square(f), (), (), y) == x
            for g in OUT[s]:
                assert move(ty, g, (), (), y) == move(ty, comp_square(g, f), (), (), x)
                compositions += 1
    return identities, compositions


def check():
    # Binding levels: x at 0 and y at 1. The equality fibre is
    # inhabited exactly when y is the actual image of x under p.
    eq = ("id", R, image(var(0)), var(1))
    graph = ("sigma", L, ("sigma", R, eq))
    # A nonconstant dependent domain: the inner function has either
    # zero or one input depending on the actual x, y and universe path.
    family = ("sigma", R, ("pi", eq, R))
    dependent = ("pi", L, family)
    functions = ("pi", L, R)
    empty_product = ("pi", EMPTY, R)
    empty_sum = ("sigma", EMPTY, R)
    totals = [0, 0]
    for ty in (graph, dependent, functions, empty_product, empty_sum, UNIT):
        check_type(ty)
        for i, n in enumerate(action_laws(ty)):
            totals[i] += n
    evaluations = 0
    for ty in (dependent, functions):
        _, a, b = ty
        for f in ARROWS:
            t, s, _, _ = f
            for fn in values(ty, t):
                fn2 = move(ty, f, (), (), fn)
                for x in values(a, t):
                    y = move(a, f, (), (), x)
                    old = fn[values(a, t).index(x)]
                    assert fn2[values(a, s).index(y)] == move(b, f, (x,), (y,), old)
                    evaluations += 1
    beta = naturality = 0
    for t in TRIPLES:
        a, _, p = t
        branch = tuple((x, (x, ())) for x in range(CODES[a]))
        j = tuple(move(graph, k(t), (), (), x) for x in branch)
        assert j == tuple((x, (p[x], ())) for x in range(CODES[a]))
        if t == refl(a):
            assert j == branch
            beta += 1
        for f in OUT[t]:
            s, u = f[1], f[2]
            for x, val in enumerate(j):
                target = move(graph, k(s), (), (), (u[x], (u[x], ())))
                assert move(graph, f, (), (), val) == target
                naturality += 1
    pi_beta = pi_naturality = 0
    for t in TRIPLES:
        a, _, p = t
        branch = tuple((x, (x,)) for x in range(CODES[a]))
        j = move(dependent, k(t), (), (), branch)
        assert j == tuple((y, (y,)) for y in p)
        if t == refl(a):
            assert j == branch
            pi_beta += 1
        for f in OUT[t]:
            s = f[1]
            branch2 = tuple((x, (x,)) for x in range(CODES[s[0]]))
            assert move(dependent, f, (), (), j) == move(dependent, k(s), (), (), branch2)
            pi_naturality += 1
    # The two decoded types can have equal cardinality without being
    # interchangeable in the syntax of the motive.
    bad = ("sigma", R, ("id", R, image(var(0)), var(0)))
    try:
        check_type(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("wrong source of universe transport accepted")
    # The target input must be pulled back along the inverse domain action.
    t = refl(0)
    s = (0, 0, (1, 0))
    f = t, s, (1, 0), (0, 1)
    assert f in ARROWS
    fn = (0, 1)
    correct = move(functions, f, (), (), fn)
    wrong = tuple(f[3][x] for x in fn)
    assert correct == (1, 0) and wrong != correct
    assert wrong[f[2][0]] != f[3][fn[0]]
    # For the dependent product, merely moving the output at the same
    # source index need not even produce a typed result.
    fn = tuple((x, (0,)) for x in range(2))
    assert fn in values(dependent, t)
    assert fn not in values(dependent, s)
    assert move(dependent, f, (), (), fn) in values(dependent, s)
    assert all(values(empty_product, t) == ((),) for t in TRIPLES)
    assert all(values(empty_sum, t) == () for t in TRIPLES)
    print(f"{totals[0]} identity, {totals[1]} composition, {evaluations} evaluation checks")
    print(f"{beta} reflexive J, {naturality} graph J naturality checks")
    print(f"{pi_beta} dependent Pi J beta, {pi_naturality} Pi J naturality checks")
    print("output-only Pi transport fails evaluation; dependent index reuse fails typing")
    print("wrong-source universe transport rejected statically")


if __name__ == "__main__":
    check()
