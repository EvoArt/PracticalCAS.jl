# Factorisation over ℚ.
#
# Complete for what textbook models produce, heuristic beyond it:
#   1. rational content and monomial factors come out;
#   2. content with respect to each variable splits off (recursively factored);
#   3. square-free decomposition (Yun) in one variable;
#   4. each square-free part is split by finding factors linear in some
#      variable (candidates from the divisors of the leading and trailing
#      coefficients), quadratics whose discriminant is a perfect square, and
#      polynomials in x^k for k > 1;
#   5. in one variable, factors of any degree by recombining the numerical roots
#      (each checked by exact division), which is complete unless there are very
#      many roots.

function yun(p::MP, v::Int)
    out = Pair{MP,Int}[]
    dp = deriv(p, v)
    a = pgcd(p, dp)
    b = divexact(p, a)
    c = divexact(dp, a)
    d = c - deriv(b, v)
    i = 1
    while deg(b, v) > 0
        ai = pgcd(b, d)
        b = divexact(b, ai)
        c = divexact(d, ai)
        d = c - deriv(b, v)
        deg(ai, v) > 0 && push!(out, ai => i)
        i += 1
        i > 200 && break
    end
    return out
end

"""
    factor_poly(p) -> (c, [f₁ => k₁, …])

`p = c * ∏ fᵢ^kᵢ` with `c` rational and each `fᵢ` a primitive integer
polynomial with positive leading coefficient.
"""
function factor_poly(p::MP)
    iszero(p) && return (Q(0), Pair{MP,Int}[])
    c = qcontent(p)
    q = scale(p, inv(c))
    out = Pair{MP,Int}[]
    # monomial factors
    m = [mindeg(q, i) for i in 1:q.nv]
    if any(>(0), m)
        for i in 1:q.nv
            m[i] > 0 && push!(out, mpvar(q.nv, i) => m[i])
        end
        q = MP(q.nv, Dict(e .- m => v for (e, v) in q.t))
    end
    _factor_rec!(out, q, 1)
    # merge equal factors, fix the constant
    merged = Dict{MP,Int}()
    for (f, k) in out
        merged[f] = get(merged, f, 0) + k
    end
    facs = [f => k for (f, k) in merged]
    prodf = mpconst(p.nv, 1)
    for (f, k) in facs
        prodf = prodf * f^k
    end
    cc = divexact(p, prodf)
    cval = (cc !== nothing && isconst(cc)) ? constval(cc) : c
    sort!(facs; by = fk -> (totaldeg(fk.first), nterms(fk.first), string(sort!(collect(keys(fk.first.t))))))
    return (cval, facs)
end

function _factor_rec!(out, p::MP, mult::Int)
    isconst(p) && return
    p = mpnormalize(p)
    vs = vars_in(p)
    if totaldeg(p) == 1
        push!(out, p => mult)
        return
    end
    for v in vs
        cv = content_in(p, v)
        if !isconst(cv)
            _factor_rec!(out, cv, mult)
            _factor_rec!(out, mpnormalize(divexact(p, cv)), mult)
            return
        end
    end
    v = vs[argmin([deg(p, w) for w in vs])]
    sq = yun(p, v)
    if length(sq) > 1 || (length(sq) == 1 && sq[1].second > 1)
        rest = p
        for (q, k) in sq
            _factor_rec!(out, mpnormalize(q), mult * k)
            rest = divexact(rest, q^k)
        end
        rest !== nothing && !isconst(rest) && _factor_rec!(out, mpnormalize(rest), mult)
        return
    end
    for q in _split_sqfree(p)
        push!(out, mpnormalize(q) => mult)
    end
end

function _intdivisors(n::BigInt; cap::Int = 400)
    n = abs(n)
    iszero(n) && return BigInt[1]
    n > big(10)^12 && return BigInt[1, n]
    ds = BigInt[]
    i = big(1)
    while i * i <= n
        if n % i == 0
            push!(ds, i)
            i * i != n && push!(ds, div(n, i))
            length(ds) > cap && break
        end
        i += 1
    end
    return sort!(ds)
end

# polynomial divisors (up to sign and rational scaling) of p, which is free of v
function _poly_divisors(p::MP; cap::Int = 300)
    c, facs = factor_poly(p)
    ints = _intdivisors(numerator(abs(c)))
    divs = MP[mpconst(p.nv, 1)]
    for (f, k) in facs
        new = MP[]
        for d in divs, j in 0:k
            push!(new, d * f^j)
            length(new) > cap && break
        end
        divs = new
    end
    out = MP[]
    for d in divs, n in ints
        push!(out, scale(d, n))
        length(out) > cap && break
    end
    return out
end

function _split_sqfree(p::MP)
    totaldeg(p) <= 1 && return [p]
    vs = vars_in(p)
    degs = [deg(p, w) for w in vs]
    v = vs[argmin(degs)]
    d = deg(p, v)
    d == 1 && return [p]
    # a polynomial in v^g
    g = reduce(gcd, (e[v] for e in keys(p.t)); init = 0)
    if g > 1
        q = deflate(p, v, g)
        parts = _split_sqfree(q)
        if length(parts) > 1
            return reduce(vcat, (_split_sqfree(mpnormalize(inflate(f, v, g))) for f in parts))
        end
    end
    if d == 2
        r = _split_quadratic(p, v)
        r !== nothing && return r
        length(vs) == 1 && return [p]
    end
    # linear factors a*v + b with a | lc, b | tc
    cs = coeffs(p, v)
    lcp, tcp = cs[end], cs[1]
    if !iszero(tcp)
        A = _poly_divisors(lcp)
        B = _poly_divisors(tcp)
        tries = 0
        for a in A, b in B, s in (1, -1)
            tries += 1
            tries > 4000 && break
            f = mpvar(p.nv, v) * a + scale(b, s)
            q = divexact(p, f)
            if q !== nothing
                return vcat([mpnormalize(f)], _split_sqfree(mpnormalize(q)))
            end
        end
    end
    if length(vs) == 1
        r = _split_roots(p, v)
        r === nothing || return vcat([r[1]], _split_sqfree(r[2]))
    end
    # other variables, if any, may expose a split
    for w in vs
        w == v && continue
        deg(p, w) == 2 || continue
        r = _split_quadratic(p, w)
        r !== nothing && return r
    end
    return [p]
end

# A factor of lowest degree of the square-free p, a polynomial in v alone with integer
# coefficients, and the cofactor; nothing when p is irreducible. A factor over ℤ is
# a∏(v - rᵢ) over some of the roots, scaled by the leading coefficient a of p, so try the
# sets of roots (closed under conjugation) whose product has integer coefficients.
function _split_roots(p::MP, v::Int; maxsets::Int = 100_000)
    cs = BigInt[numerator(iszero(c) ? Q(0) : constval(c)) for c in coeffs(p, v)]
    d = length(cs) - 1
    d >= 4 || return nothing                    # rational roots have been tried
    return setprecision(BigFloat, 256 + 8d + 4ndigits(maximum(abs, cs); base = 2)) do
        dcs = BigInt[k * cs[k+1] for k in 1:d]
        atoms = Vector{BigFloat}[]              # monic real factors, constant first
        for z0 in _numroots(ComplexF64.(cs ./ maximum(abs, cs)))
            z = Complex{BigFloat}(z0)
            for _ in 1:60                       # Newton; the roots are simple
                dz = evalpoly(z, cs) / evalpoly(z, dcs)
                isfinite(abs(dz)) || return nothing
                z -= dz
                abs(dz) <= 1e-60 * max(abs(z), 1) && break
            end
            if abs(imag(z)) <= 1e-40 * max(abs(z), 1)
                push!(atoms, [-real(z), big(1.0)])
            elseif imag(z) > 0
                push!(atoms, [abs2(z), -2real(z), big(1.0)])
            end
        end
        sum(a -> length(a) - 1, atoms) == d || return nothing
        tried = 0
        found = nothing
        function visit(i, f, left)              # add atoms from i on, `left` degrees to go
            found === nothing && tried < maxsets || return
            if left == 0
                tried += 1
                g = cs[end] .* f
                all(c -> abs(c - round(c)) <= 1e-20 * max(abs(c), 1), g) || return
                q = MP(p.nv)
                for (k, c) in enumerate(g)
                    q = q + scale(mpvar(p.nv, v)^(k - 1), Q(round(BigInt, c)))
                end
                q = mpnormalize(scale(q, inv(qcontent(q))))
                r = divexact(p, q)
                r === nothing || (found = (q, mpnormalize(r)))
                return
            end
            for j in i:length(atoms)
                length(atoms[j]) - 1 <= left && visit(j + 1, _convolve(f, atoms[j]), left - length(atoms[j]) + 1)
            end
        end
        for m in 1:d÷2
            visit(1, [big(1.0)], m)
        end
        return found
    end
end
function _convolve(a, b)
    c = zeros(eltype(a), length(a) + length(b) - 1)
    for i in eachindex(a), j in eachindex(b)
        c[i+j-1] += a[i] * b[j]
    end
    return c
end

function _split_quadratic(p::MP, v::Int)
    cs = coeffs(p, v)
    length(cs) == 3 || return nothing
    c, b, a = cs
    D = b * b - scale(a * c, 4)
    s = mpsqrt(D)
    s === nothing && return nothing
    x = mpvar(p.nv, v)
    f1 = scale(a * x, 2) + b - s
    f2 = scale(a * x, 2) + b + s
    pp(f) = (cc = content_in(f, v); mpnormalize(divexact(f, cc)))
    return [pp(f1), pp(f2)]
end
