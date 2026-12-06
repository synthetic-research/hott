"""Small Id/J fragment and a based-path telescope compiler (no universe)."""

from itertools import count

NAMES = count()
BASE = ("base",)


def fresh():
    return next(NAMES)


def var(x):
    return ("v", x)


def ident(a, x, y):
    return ("id", a, x, y)


def refl(x):
    return ("r", x)


def subst(t, env):
    # All names are allocated by fresh; freshen both binders on descent.
    tag = t[0]
    if tag == "v":
        return env.get(t[1], t)
    if tag == "base":
        return t
    if tag == "j":
        _, p, y, q, motive, branch = t
        y1, q1 = fresh(), fresh()
        return (
            "j",
            subst(p, env),
            y1,
            q1,
            subst(motive, {**env, y: var(y1), q: var(q1)}),
            subst(branch, env),
        )
    return (tag, *(subst(x, env) for x in t[1:]))


def normal(t):
    tag = t[0]
    if tag in ("v", "base"):
        return t
    if tag == "j":
        _, p, y, q, motive, branch = t
        p = normal(p)
        if p[0] == "r":
            return normal(branch)
        return ("j", p, y, q, normal(motive), normal(branch))
    return (tag, *(normal(x) for x in t[1:]))


def alpha(t, bound=()):
    tag = t[0]
    if tag == "v":
        return ("bound", bound.index(t[1])) if t[1] in bound else t
    if tag == "base":
        return t
    if tag == "j":
        _, p, y, q, motive, branch = t
        return (tag, alpha(p, bound), alpha(motive, (q, y, *bound)), alpha(branch, bound))
    return (tag, *(alpha(x, bound) for x in t[1:]))


def equal(x, y):
    return alpha(normal(x)) == alpha(normal(y))


def type_ok(ctx, a):
    if a == BASE:
        return
    assert a[0] == "id"
    _, b, x, y = a
    type_ok(ctx, b)
    assert equal(infer(ctx, x), b) and equal(infer(ctx, y), b)


def infer(ctx, t):
    tag = t[0]
    if tag == "v":
        return ctx[t[1]]
    if tag == "r":
        x = t[1]
        return ident(infer(ctx, x), x, x)
    assert tag == "j"
    _, p, y, q, motive, branch = t
    a = normal(infer(ctx, p))
    assert a[0] == "id"
    _, b, x, z = a
    assert y != q and y not in ctx and q not in ctx
    type_ok({**ctx, y: b, q: ident(b, x, var(y))}, motive)
    assert equal(infer(ctx, branch), subst(motive, {y: x, q: refl(x)}))
    return subst(motive, {y: z, q: p})


def extend(ctx, x):
    a = infer(ctx, x)
    y, p = fresh(), fresh()
    return {**ctx, y: a, p: ident(a, x, var(y))}, (x, y, p)


def telescope(base, steps):
    ctx = base.copy()
    for x, y, p in steps:
        assert y != p and y not in ctx and p not in ctx
        a = infer(ctx, x)
        ctx.update({y: a, p: ident(a, x, var(y))})
    return ctx


def compile_coherence(base, steps, goal, seed):
    ctx = telescope(base, steps)
    type_ok(ctx, goal)
    if not steps:
        assert equal(infer(base, seed), goal)
        return seed
    x, y, p = steps[-1]
    branch = compile_coherence(base, steps[:-1], subst(goal, {y: x, p: refl(x)}), seed)
    u, v = fresh(), fresh()
    result = ("j", var(p), u, v, subst(goal, {y: var(u), p: var(v)}), branch)
    assert equal(infer(ctx, result), goal)
    return result


def concat(ctx, p, q):
    _, a, x, y = normal(infer(ctx, p))
    _, b, z, _ = normal(infer(ctx, q))
    assert equal(a, b) and equal(y, z)
    u, v = fresh(), fresh()
    return ("j", q, u, v, ident(a, x, var(u)), p)


def collapse(steps, t):
    for x, y, p in reversed(steps):
        t = subst(t, {y: x, p: refl(x)})
    return t


def check():
    checked = beta = substitutions = 0
    for dimension in range(1, 6):
        root = fresh()
        base = {root: BASE}
        x = var(root)
        anchors = []
        for _ in range(dimension - 1):
            a = fresh()
            base[a] = ident(infer(base, x), x, x)
            anchors.append(a)
            x = var(a)
        ctx, s1 = extend(base, x)
        ctx, s2 = extend(ctx, var(s1[1]))
        ctx, s3 = extend(ctx, var(s2[1]))
        steps = (s1, s2, s3)
        p, q, r = (var(s[2]) for s in steps)
        left = concat(ctx, concat(ctx, p, q), r)
        right = concat(ctx, p, concat(ctx, q, r))
        goal = ident(infer(ctx, left), left, right)
        seed = refl(refl(x))
        term = compile_coherence(base, steps, goal, seed)
        assert equal(infer(ctx, term), goal)
        assert not equal(left, right)
        checked += 1
        assert equal(collapse(steps, term), seed)
        beta += 1
        # Substitute reflexivity for arbitrary higher base loops,
        # then freshen the entire telescope.
        root2 = fresh()
        base2 = {root2: BASE}
        env = {root: var(root2)}
        image = var(root2)
        for a in anchors:
            image = refl(image)
            assert equal(infer(base2, image), subst(base[a], env))
            env[a] = image
        steps2 = []
        for a, y, p0 in steps:
            y2, p2 = fresh(), fresh()
            steps2.append((subst(a, env), y2, p2))
            env.update({y: var(y2), p0: var(p2)})
        t2 = compile_coherence(base2, tuple(steps2), subst(goal, env), subst(seed, env))
        assert equal(t2, subst(term, env))
        substitutions += 1
        try:
            compile_coherence(base, steps, goal, refl(x))
        except AssertionError:
            pass
        else:
            raise AssertionError("wrong-dimensional branch accepted")
    # Two independent loops are NOT a based-path telescope expansion.
    x, p, q = fresh(), fresh(), fresh()
    a = var(x)
    ctx = {x: BASE, p: ident(BASE, a, a), q: ident(BASE, a, a)}
    pq, qp = concat(ctx, var(p), var(q)), concat(ctx, var(q), var(p))
    assert equal(infer(ctx, pq), infer(ctx, qp)) and not equal(pq, qp)
    try:
        telescope(ctx, ((a, x, p),))
    except AssertionError:
        pass
    else:
        raise AssertionError("independent loop treated as a free endpoint expansion")
    # In the one-object S3 groupoid, independent loops need not commute.
    u, v = (1, 0, 2), (0, 2, 1)
    assert tuple(u[i] for i in v) != tuple(v[i] for i in u)
    print(
        f"{checked} typed associators, {beta} reflexive computations, {substitutions} reindexings"
    )
    print("wrong branches and invalid loop expansion rejected; S3 noncommutation retained")


if __name__ == "__main__":
    check()
