# Simplification, sign reasoning with factorisation, and deciding conditions.

"""
    sign_of(x) -> UInt8

The set of signs `x` can take (a NEG/ZER/POS/CPX mask), using the symbols'
assumptions, facts from [`assume!`](@ref), and the factored, cancelled and
expanded forms of `x`. See [`ispositive`](@ref) and friends for the Boolean
versions.
"""
function sign_of(x::Term)::UInt8
    s = _signset(x)
    _definite(s) && return s
    x isa Union{Num,Const,Sym} && return s
    n = _numeric_sign(x)
    n === nothing || return n
    for y in (_safe(factor, x), _safe(cancel, x), _safe(expand, x))
        y === nothing && continue
        t = s & _signset(y)
        t != 0 && (s = t)
        _definite(s) && return s
        if y isa Mul
            m = _numsign(y.c)
            for (b, e) in y.factors
                m = _smul(m, _powsign_deep(b, e))
            end
            t = s & m
            t != 0 && (s = t)
            _definite(s) && return s
        end
    end
    return s
end
sign_of(x::Number) = sign_of(toterm(x))

# The sign of a real constant such as `sqrt(9985) - 85`, from its Float64 value and a bound
# on the rounding error in it. `nothing` when `x` contains a symbol, or a function without
# an error bound below, or when the value is too close to zero to tell.
function _numeric_sign(x::Term)
    r = _errval(x)
    r === nothing && return nothing
    v, e = r
    (isfinite(v) && isfinite(e) && abs(v) > 2e) || return nothing
    return v > 0 ? POS : NEG
end

const _EPS = 4eps(Float64)      # a few ulps for each operation

# (value, bound on the absolute error), or nothing
_errval(x::Term) = nothing
_errval(x::Num) = (v = Float64(x.val); (v, _EPS * abs(v)))
_errval(x::Const) = x.name === :π ? (Float64(π), _EPS * π) : nothing
function _errval(x::Add)
    v, e = _errval(Num(x.c))
    for (t, k) in x.terms
        r = _errval(t)
        r === nothing && return nothing
        c = Float64(k)
        v += c * r[1]
        e += abs(c) * r[2] + _EPS * (abs(c * r[1]) + abs(v))
    end
    return v, e
end
function _errval(x::Mul)
    v, e = _errval(Num(x.c))
    for (b, p) in x.factors
        r = _errpow(b, p)
        r === nothing && return nothing
        e = abs(v) * r[2] + abs(r[1]) * e + e * r[2]
        v *= r[1]
        e += _EPS * abs(v)
    end
    return v, e
end
_errval(x::Pow) = _errpow(x.base, x.exp)
function _errpow(b::Term, p::Term)
    r, q = _errval(b), _errval(p)
    (r === nothing || q === nothing) && return nothing
    rel = r[2] / abs(r[1])
    rel < 1e-3 || return nothing                    # also when the base may be zero
    if r[1] < 0                                     # real only for an integer power
        p isa Num && isinteger(p.val) || return nothing
    end
    d = 1.01 * abs(q[1]) * rel + 1.01 * q[2] * (abs(log(abs(r[1]))) + rel)   # error of p log b
    d < 1e-3 || return nothing
    v = p isa Num && isinteger(p.val) ? r[1]^Float64(p.val) : r[1]^q[1]
    return v, abs(v) * (1.01 * d + _EPS)
end
function _errval(x::Fn)
    x.head in (:exp, :log, :sin, :cos, :atan, :tanh) || return nothing
    r = _errval(x.args[1])
    r === nothing && return nothing
    a, e = r
    e < 1e-3 || return nothing
    x.head === :exp && return (v = exp(a); (v, v * (1.01e + _EPS)))
    if x.head === :log
        a > 0 && e / a < 1e-3 || return nothing
        v = log(a)
        return v, 1.01e / a + _EPS * abs(v)
    end
    v = x.head === :sin ? sin(a) : x.head === :cos ? cos(a) : x.head === :atan ? atan(a) : tanh(a)
    return v, e + _EPS * abs(v)                     # all have slope at most 1
end
_definite(s) = s == POS || s == NEG || s == ZER || s == (POS | ZER) || s == (NEG | ZER)

function _safe(f, x)
    try
        return f(x)
    catch err
        err isa InterruptException && rethrow()
        return nothing
    end
end

function _powsign_deep(b::Term, e::Term)
    sb = (b isa Add) ? _sign_add_deep(b) : _signset(b)
    e == ONE && return sb
    if isint(e)
        (sb & CPX) != 0 && return ANYS
        n = numerator(e.val)
        m = iseven(n) ? (((sb & (NEG | POS)) != 0 ? POS : 0x00) | (sb & ZER)) : sb
        n < 0 && (m &= ~ZER)
        return m == 0 ? POS : m
    end
    return _powsign(b, e)
end
# a sum: also try it expanded (catches p - p^2 written as p*(1 - p) and similar)
function _sign_add_deep(b::Add)
    s = _signset(b)
    _definite(s) && return s
    y = _safe(expand, b)
    y === nothing && return s
    t = s & _signset(y)
    return t == 0 ? s : t
end

const _SIGNDOC = """
    ispositive(x), isnegative(x), isnonnegative(x), isnonpositive(x), iszero_known(x)

Whether the sign is *provably* positive (etc.) under the assumptions; `false`
means "not known", not "known false".
"""
# newer Julia has Base.ispositive and Base.isnegative (for real numbers): extend
# them for terms, so `using PracticalCAS` causes no name clash
@static if isdefined(Base, :ispositive)
    import Base: ispositive, isnegative
    @doc _SIGNDOC ispositive(x::Term) = sign_of(x) == POS
    @doc _SIGNDOC isnegative(x::Term) = sign_of(x) == NEG
else
    @doc _SIGNDOC ispositive(x) = sign_of(x) == POS
    @doc _SIGNDOC isnegative(x) = sign_of(x) == NEG
end
@doc _SIGNDOC isnonnegative(x) = (s = sign_of(x); (s & (NEG | CPX)) == 0)
@doc _SIGNDOC isnonpositive(x) = (s = sign_of(x); (s & (POS | CPX)) == 0)
iszero_known(x) = sign_of(x) == ZER || iszero(cancel(toterm(x)))

"""
    decide(c) -> true, false or nothing

Whether the condition `c` holds for all values allowed by the assumptions
(`true`), for none (`false`), or depends on the parameters (`nothing`).
"""
function decide(c::Rel)
    d = _add((c.lhs, _mul((MONE, c.rhs))))
    d = cancel(d)
    d isa Num && return _rel(c.op, d, ZERO)
    s = sign_of(d)
    (s & CPX) != 0 && return nothing
    ok = _OPMASK[c.op]
    (s & ~ok) == 0 && return true
    (s & ok) == 0 && return false
    return nothing
end
decide(b::Bool) = b
function decide(c::And)
    vals = [decide(a) for a in c.args]
    any(v -> v === false, vals) && return false
    all(v -> v === true, vals) && return true
    return nothing
end
function decide(c::Or)
    vals = [decide(a) for a in c.args]
    any(v -> v === true, vals) && return true
    all(v -> v === false, vals) && return false
    return nothing
end

# ---- simplify ---------------------------------------------------------------------

"""
    simplify(x)

A simpler equivalent form of `x`: tries the cancelled, factored and expanded
forms (after simplifying inside functions and powers) and keeps the smallest.
Uses the assumptions on the symbols: `sqrt(x^2)` is `x` for `x ≥ 0`, `abs(x)`
drops for known signs, `log(exp(x))` is `x` for real `x`. On a condition,
decides it under the assumptions or reduces it: `r*(K - n) > 0` with `r > 0`
becomes `n < K`.
"""
function simplify(x::Term)::Term
    x isa Union{Num,Const,Sym} && return x
    y = _simp_inner(x)
    cands = Term[y]
    for f in (cancel, factor, expand, _trigsimp, _gencollect)
        z = _safe(f, y)
        z !== nothing && push!(cands, z)
    end
    z = _safe(cancel, _safe(expand, y))
    z !== nothing && push!(cands, z)
    best = cands[argmin([complexity(c) for c in cands])]
    return best
end
simplify(x::Number) = toterm(x)
simplify(x::AbstractArray) = map(simplify, x)
simplify(e::Eqn) = Eqn(simplify(e.lhs), simplify(e.rhs))

function _simp_inner(x::Term)::Term
    x isa Union{Num,Const,Sym} && return x
    if x isa Fn
        args = Term[simplify(a) for a in x.args]
        return _fnsimp(_fncall(x.head, args))
    elseif x isa Pow
        b = simplify(x.base)
        e = simplify(x.exp)
        return _powsimp(b, e)
    elseif x isa Mul
        return _gammacombine(_map(_simp_inner, x))
    elseif x isa Add
        return _map(_simp_inner, x)
    end
    return x
end

# Γ(u + m) = Γ(u) u (u + 1)⋯(u + m - 1), and u! = Γ(u + 1): gamma and factorial
# factors of a product whose arguments differ by integers are written over the
# smallest one, so that ratios such as Γ(a + 1)/Γ(a) = a cancel
_gammaarg(b::Fn) = b.head === :gamma ? b.args[1] : _add((b.args[1], ONE))
function _gammacombine(x::Term)::Term
    x isa Mul || return x
    gs = [(i, b, e) for (i, (b, e)) in enumerate(x.factors) if b isa Fn && b.head in (:gamma, :factorial)]
    length(gs) >= 2 || return x
    used = falses(length(x.factors))
    out = Term[Num(x.c)]
    changed = false
    for (i, bi, _) in gs
        used[i] && continue
        ui = _gammaarg(bi)
        grp = Tuple{Int,Term,Term,Q}[]
        for (j, bj, ej) in gs
            used[j] && continue
            d = _safe(cancel, _gammaarg(bj) - ui)
            d isa Num && d.val isa Q && _isint(d.val) && abs(d.val) <= 30 && push!(grp, (j, bj, ej, d.val))
        end
        length(grp) >= 2 || continue
        m0 = minimum(g[4] for g in grp)
        basefn = grp[findfirst(g -> g[4] == m0, grp)][2]
        base = _gammaarg(basefn)
        for (j, _, ej, d) in grp
            used[j] = true
            m = Int(d - m0)
            push!(out, _pow(basefn, ej))
            m > 0 && push!(out, _pow(_mul(Term[_add((base, Num(q))) for q in 0:m-1]), ej))
        end
        changed = true
    end
    changed || return x
    for (i, (b, e)) in enumerate(x.factors)
        used[i] || push!(out, _pow(b, e))
    end
    return _mul(out)
end


# function-level rules that need assumptions or factorisation
function _fnsimp(x::Term)::Term
    x isa Fn || return x
    h, a = x.head, x.args[1]
    if h === :log
        # log(b^e) = e*log(b) for b > 0 and real e; log of a product of positives
        if a isa Pow && ispositive(a.base) && _isreal_struct(a.exp)
            return _mul((a.exp, _log(a.base)))
        end
        if a isa Mul && a.c > 0 && all(p -> ispositive(p.first) && _isreal_struct(p.second), a.factors) && length(a.factors) >= 1
            parts = Term[isone(a.c) ? ZERO : _log(Num(a.c))]
            for (b, e) in a.factors
                push!(parts, _mul((e, _log(b))))
            end
            return _add(parts)
        end
    elseif h === :abs
        s = sign_of(a)
        (s & (NEG | CPX)) == 0 && return a
        (s & (POS | CPX)) == 0 && return _mul((MONE, a))
    elseif h === :sign
        s = sign_of(a)
        s == POS && return ONE
        s == NEG && return MONE
    end
    return x
end

# sqrt(f^2 g) = |f| sqrt(g), and |f| = f when f ≥ 0
function _powsimp(b::Term, e::Term)::Term
    if e isa Num && e.val isa Q && !_isint(e.val) && !(b isa Num)
        q = denominator(e.val)
        c, fs = factor_list(b)
        if !isempty(fs) && any(fk -> fk.second >= q, fs)
            out = Term[]
            inside = Term[c]
            for (f, k) in fs
                whole, r = divrem(k, Int(q))
                if whole != 0
                    af = iseven(q) ? _absknown(f) : f
                    push!(out, _pow(af, Num(whole * e.val * q)))
                end
                r != 0 && push!(inside, _pow(f, Num(r)))
            end
            push!(out, _pow(_mul(inside), e))
            return _mul(out)
        end
    end
    return _pow(b, e)
end
function _absknown(f::Term)
    s = sign_of(f)
    (s & (NEG | CPX)) == 0 && return f
    (s & (POS | CPX)) == 0 && return _mul((MONE, f))
    return _abs(f)
end

# a single fraction whose numerator and denominator are collected by their
# transcendental parts (exp(…), R^t, …) with factored coefficients:
# K*n₀/(n₀ + (K - n₀)*exp(-r*t)) rather than K*n₀/(n₀ + K*exp(-r*t) - n₀*exp(-r*t))
function _gencollect(x::Term)::Term
    c = cancel(x)
    return _quot(_collect_tr(numerator(c)), _collect_tr(denominator(c)))
end
_istrans(b, e) = b isa Fn || b isa Const || !(e isa Num)
function _collect_tr(p::Term)::Term
    p isa Add || return p
    groups = Dict{Term,Vector{Term}}()
    order = Term[]
    for t in _summands(p)
        mono, coef = Term[], Term[]
        if t isa Mul
            push!(coef, Num(t.c))
            for (b, e) in t.factors
                push!(_istrans(b, e) ? mono : coef, _powraw(b => e))
            end
        else
            b, e = _base_exp(t)
            push!(_istrans(b, e) ? mono : coef, t)
        end
        m = _mul(mono)
        haskey(groups, m) || push!(order, m)
        push!(get!(groups, m, Term[]), _mul(coef))
    end
    length(order) == length(_summands(p)) && return p
    return _add(Term[_mul((factor(_add(groups[m])), m)) for m in order])
end

# sin² + cos² = 1: rewrite cos² as 1 - sin² and see whether it gets smaller
function _trigsimp(x::Term)::Term
    cs = _collect_sub!(Term[], y -> y isa Fn && y.head === :cos, x)
    isempty(cs) && return x
    y = x
    for c in cs
        u = c.args[1]
        y = _replace_pow(y, c, 2, _add((ONE, _mul((MONE, _pow(_sin(u), TWO))))))
    end
    return cancel(expand(y))
end
function _replace_pow(x::Term, b::Term, k::Int, r::Term)::Term
    if x isa Pow && x.base == b && isint(x.exp) && abs(x.exp.val) >= k
        n = Int(numerator(x.exp.val))
        q, m = divrem(abs(n), k)
        y = _mul((_pow(r, Num(q)), _pow(b, Num(m))))
        return n > 0 ? y : _pow(y, MONE)
    end
    x isa Union{Num,Const,Sym} && return x
    return _map(z -> _replace_pow(z, b, k, r), x)
end

"""
    isequiv(a, b) -> Bool

Whether `a - b` simplifies to zero (exact equality as functions, as far as
cancellation and the elementary rules can tell).
"""
function isequiv(a, b)
    d = toterm(a) - toterm(b)
    iszero(d) && return true
    iszero(cancel(d)) && return true
    z = _safe(x -> cancel(expand(simplify(x))), d)
    return z !== nothing && iszero(z)
end

# conditions: equivalent when (lhs - rhs) differ by a positive constant factor
# after orienting both as `> / ≥ / == / ≠`
function isequiv(a::Rel, b::Rel)
    ga, oa = _oriented(a)
    gb, ob = _oriented(b)
    oa === ob || return false
    r = _safe(cancel, ga / gb)
    r isa Num || return false
    return oa in (:(==), :!=) ? !iszero(r.val) : r.val > 0
end
isequiv(a::Bool, b::Bool) = a == b
isequiv(a::Rel, b::Bool) = decide(a) === b
isequiv(a::Bool, b::Rel) = decide(b) === a
function _oriented(c::Rel)
    g = cancel(c.lhs - c.rhs)
    c.op in (:<, :<=) && return (_mul((MONE, g)), _FLIPOP[c.op])
    return (g, c.op)
end

"""
    logcombine(x)

Combine sums of logarithms into one (`log(a) - log(b)` to `log(a/b)`), as a
formal identity (exact for positive arguments).
"""
function logcombine(x::Term)::Term
    x isa Add || return x
    logs = Term[]
    rest = Term[Num(x.c)]
    for (t, k) in x.terms
        if t isa Fn && t.head === :log && k isa Q && _isint(k)
            push!(logs, _pow(t.args[1], Num(k)))
        elseif t isa Mul && k isa Q
            # k * c * log(u) with rational c
            i = findfirst(p -> p.first isa Fn && p.first.head === :log && p.second == ONE, t.factors)
            if i !== nothing && length(t.factors) == 1
                push!(logs, _pow(t.factors[1].first.args[1], Num(k * t.c)))
            else
                push!(rest, _scale(t, k))
            end
        else
            push!(rest, _scale(t, k))
        end
    end
    length(logs) <= 1 && return x
    return _add(vcat(rest, Term[_log(cancel(_mul(logs)))]))
end

# ---- conditions ------------------------------------------------------------------------

simplify(b::Bool) = b
function simplify(c::Rel)
    v = decide(c)
    v !== nothing && return v
    d = cancel(_add((c.lhs, _mul((MONE, c.rhs)))))
    op = c.op
    # drop factors of known sign (flipping the relation for negative ones)
    cf, fs = factor_list(d)
    cf.val < 0 && (op = _FLIPOP[op])
    keep = Term[]
    for (f, k) in fs
        s = sign_of(f)
        if s == POS || (s == NEG && op in (:(==), :!=)) || (iseven(k) && (s & (ZER | CPX)) == 0)
            continue
        elseif s == NEG
            isodd(k) && (op = _FLIPOP[op])
        elseif op in (:(==), :!=)
            push!(keep, f)
        else
            push!(keep, _pow(f, Num(k)))
        end
    end
    isempty(keep) && return decide(Rel(op, ONE, ZERO)) # cannot happen generically
    g = op in (:(==), :!=) ? _mul(keep) : _mul(keep)
    return _present(op, g)
end

# show `g op 0` with positive terms on the left and negative ones on the right
function _present(op::Symbol, g::Term)
    if g isa Add
        pos, neg = Term[], Term[]
        g.c > 0 && push!(pos, Num(g.c))
        g.c < 0 && push!(neg, Num(-g.c))
        for (t, k) in g.terms
            k > 0 ? push!(pos, _scale(t, k)) : push!(neg, _scale(t, -k))
        end
        if !isempty(pos) && !isempty(neg)
            l, r = _add(pos), _add(neg)
            # a single symbol alone on one side reads best on the left
            if r isa Sym && !(l isa Sym)
                return Rel(_FLIPOP[op], r, l)
            end
            return Rel(op, l, r)
        end
    end
    return Rel(op, g, ZERO)
end

function simplify(c::And)
    parts = Any[simplify(a) for a in c.args]
    return _and(parts)
end
function simplify(c::Or)
    parts = Any[simplify(a) for a in c.args]
    # a < b ∨ a == b is a ≤ b
    for i in eachindex(parts), j in eachindex(parts)
        p, q = parts[i], parts[j]
        (p isa Rel && q isa Rel && q.op === :(==) && p.op in (:<, :>)) || continue
        if (p.lhs == q.lhs && p.rhs == q.rhs) || (p.lhs == q.rhs && p.rhs == q.lhs)
            parts[i] = Rel(p.op === :< ? :<= : :>=, p.lhs, p.rhs)
            parts[j] = false
        end
    end
    return _or(parts)
end

# ---- real forms -----------------------------------------------------------------------

# exp(u + iv) = eᵘ (cos v + i sin v) and bᵗ = |b|ᵗ (cos θt + i sin θt) for complex b,
# inside out
function _cexpand(x::Term)::Term
    x isa Union{Num,Const,Sym} && return x
    if x isa Mul
        # factors are base => exponent pairs: rebuild each as a power so the
        # rules below see it
        return _mul(Term[Num(x.c); [(e == ONE ? _cexpand(b) : _cexpand(Pow(b, e))) for (b, e) in x.factors]])
    end
    y = _map(_cexpand, x)

    if y isa Fn && y.head === :exp
        u, v = _reim(y.args[1])
        (u isa Fn && u.head in (:re, :im)) && return y
        iszero(v) && return y
        return _mul((_exp(u), _add((_cos(v), _mul((IM, _sin(v)))))))
    elseif y isa Pow && !_isreal_struct(y.base) && _isreal_struct(y.exp)
        u, v = _reim(y.base)
        (u isa Fn && u.head in (:re, :im)) && return y
        θ = _argument(simplify(u), simplify(v))
        θ === nothing && return y
        ρ = simplify(_add((_pow(u, TWO), _pow(v, TWO))))
        φ = _mul((θ, y.exp))
        return _mul((_pow(ρ, _mul((HALF, y.exp))), _add((_cos(φ), _mul((IM, _sin(φ)))))))
    end
    return y
end

# the argument of u + iv (u, v real), when the signs decide the quadrant
function _argument(u::Term, v::Term)
    su, sv = sign_of(u), sign_of(v)
    if su == ZER
        sv == POS && return _mul((HALF, PI))
        sv == NEG && return _mul((Num(Q(-1, 2)), PI))
        return nothing
    end
    a = _fncall(:atan, Term[simplify(v / u)])
    su == POS && return a
    su == NEG && return _add((a, PI))
    return nothing
end

"""
    realform(x)

For an expression known to be real but written with complex numbers (as the
solutions of linear models with complex eigenvalues are), the same value with
`exp(a + ib) = eᵃ(cos b + i sin b)` and complex powers rewritten in polar form,
and the imaginary parts cancelled: oscillations as `cos` and `sin`. Returns
`x` unchanged if the real part cannot be separated.
"""
function realform(x)
    x = toterm(x)
    y = _safe(z -> expand(_cexpand(expand(z))), x)
    y === nothing && return x
    re, _ = _reim(y)
    (re isa Fn && re.head in (:re, :im)) && return x
    r = simplify(re)
    return r
end

"""
    trig_linearize(x)

Products and powers of `sin` and `cos` rewritten as sums of `sin` and `cos` of
multiple angles (`2 sin(x) cos(x) = sin(2x)`), through complex exponentials.
"""
function trig_linearize(x)
    x = toterm(x)
    d = Dict{Term,Term}()
    for f in _collect_sub!(Term[], y -> y isa Fn && y.head in (:sin, :cos), x)
        u = f.args[1]
        e1, e2 = _exp(_mul((IM, u))), _exp(_mul((MONE, IM, u)))
        d[f] = f.head === :cos ? _mul((HALF, _add((e1, e2)))) : _mul((HALF, _pow(IM, MONE), _add((e1, _mul((MONE, e2))))))
    end
    isempty(d) && return x
    return realform(subs(x, d))
end
