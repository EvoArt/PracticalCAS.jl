# Randomised checks of identities that must hold for every input. Exact ones are
# compared at rational points, so there is no tolerance to hide behind. The seeds are
# fixed; a failure prints the expression that caused it.
using Random

const PV = let; @syms x y z; [x, y, z]; end
randq(r, m = 5) = big(rand(r, -m:m)) // rand(r, 1:3)
randpoint(r) = Dict{Term,Term}(v => toterm(big(rand(r, 1:9)) // rand(r, (7, 11, 13))) for v in PV)
at(e, p) = (v = subs(toterm(e), p); v isa Num ? v.val : v)

function randpoly(r; vars = PV, terms = 4, deg = 2)
    s = toterm(randq(r))
    for _ in 1:terms
        s += randq(r) * prod(v^rand(r, 0:deg) for v in vars)
    end
    return s
end

# a random expression in +, -, *, / and small powers, with the function that computes it
# directly from exact numbers
function randexpr(r, depth)
    if depth == 0 || rand(r) < 0.15
        rand(r, Bool) && (q = randq(r); return toterm(q), _ -> q)
        i = rand(r, 1:3)
        return PV[i], p -> p[PV[i]].val
    end
    a, f = randexpr(r, depth - 1)
    op = rand(r, 1:5)
    op == 5 && (k = rand(r, 2:3); return a^k, p -> f(p)^k)
    b, g = randexpr(r, depth - 1)
    op == 1 && return a + b, p -> f(p) + g(p)
    op == 2 && return a - b, p -> f(p) - g(p)
    op == 3 && return a * b, p -> f(p) * g(p)
    iszero(cancel(b)) && return a, f
    return a / b, p -> f(p) // g(p)
end

# value of the direct computation, or nothing at a pole
direct(g, p) = try; g(p); catch e; e isa Union{DivideError,ArgumentError} ? nothing : rethrow(); end

@testset "random expressions" begin
    r = Xoshiro(20261227)
    @testset "arithmetic agrees with exact numbers" begin
        for _ in 1:300
            e, g = randexpr(r, 4)
            p = randpoint(r)
            v = direct(g, p)
            v === nothing && continue
            at(e, p) == v || @info "arithmetic" e p
            @test at(e, p) == v
        end
    end
    @testset "$name keeps the value" for (name, f) in (("expand", expand), ("cancel", cancel), ("factor", factor), ("simplify", simplify),
                                                       ("collect", e -> collect(e, PV[1])))
        for _ in 1:80
            e, g = randexpr(r, 3)
            p = randpoint(r)
            v = direct(g, p)
            v === nothing && continue
            w = f(e)
            at(w, p) == v || @info name e w p
            @test at(w, p) == v
        end
    end
    @testset "canonical form" begin
        for _ in 1:100
            a, b, c = (randexpr(r, 2)[1] for _ in 1:3)
            @test a + b == b + a && hash(a + b) == hash(b + a)
            @test a * b == b * a && hash(a * b) == hash(b * a)
            @test (a + b) + c == a + (b + c)
            @test iszero(a - a) && a + 0 == a && a * 1 == a
        end
    end
    @testset "printing can be read back" begin
        m = Module()
        for v in PV; Core.eval(m, :($(v.name) = $v)); end
        for _ in 1:150
            e, _ = randexpr(r, 3)
            s = string(e)
            back = Core.eval(m, Meta.parse(replace(s, r"(?<![\w.])(\d+)" => s"big(\1)//1")))    # exact numbers
            isequiv(toterm(back), e) || @info "printing" e s back
            @test isequiv(toterm(back), e)
            l = latex(e)
            @test count(==('{'), l) == count(==('}'), l)
            @test count("\\left(", l) == count("\\right)", l)
        end
    end
end

@testset "random polynomials" begin
    r = Xoshiro(2)
    x, y, z = PV
    for _ in 1:40
        a, b, c = (randpoly(r; terms = 3, deg = 1) for _ in 1:3)
        any(iszero, (a, b, c)) && continue
        @test expand(a * b) == expand(expand(a) * expand(b))
        @test cancel(a * c / (b * c)) == cancel(a / b)
        k, fs = factor_list(expand(a * b^2))
        @test expand(k * prod(f^m for (f, m) in fs; init = toterm(1))) == expand(a * b^2)
        @test sum((f isa Num ? 0 : m) for (f, m) in fs; init = 0) >= (isempty(free_symbols(b)) ? 0 : 2)
    end
    # factors into the linear factors it was built from
    for _ in 1:25
        rts = [randq(r) for _ in 1:rand(r, 2:4)]
        p = expand(prod(x - q for q in rts))
        @test sum(m for (f, m) in factor_list(p)[2]) == length(rts)
        @test Set(solve(p, x)) == Set(toterm.(rts))
    end
    # coefficients rebuild the polynomial
    for _ in 1:25
        p = randpoly(r)
        cs = polycoeffs(p, x)
        @test isequiv(sum(c * x^(k - 1) for (k, c) in enumerate(cs)), p)
        @test all(k -> isequiv(coeff(p, x, k - 1), cs[k]), eachindex(cs))
    end
end

@testset "random calculus" begin
    r = Xoshiro(3)
    x, y, z = PV
    smooth(u) = rand(r, (exp, sin, cos, atan, w -> log(w^2 + 1), w -> sqrt(w^2 + 1), tanh, w -> 1 / (w^2 + 2)))(u)
    for _ in 1:60
        f = smooth(randpoly(r; vars = [x], terms = 1, deg = 2)) * randpoly(r; vars = [x], terms = 1) + smooth(x)
        g = smooth(x) + randq(r) * x
        x0, h = 0.4 + rand(r), 1e-5
        num = (evalf(f, x => x0 + h) - evalf(f, x => x0 - h)) / 2h
        @test isapprox(evalf(diff(f, x), x => x0), num; rtol = 1e-5, atol = 1e-5)
        @test numeq(diff(f * g, x), diff(f, x) * g + f * diff(g, x), x => x0)
        @test numeq(diff(subs(f, x => g), x), subs(diff(f, x), x => g) * diff(g, x), x => x0)
        F = lambdify(f, [x])
        @test isapprox(F(x0), evalf(f, x => x0); rtol = 1e-10, atol = 1e-12)
        @test subs(taylor(f, x, 0, 2), x => 0) ≅ subs(f, x => 0)
    end
    for _ in 1:30       # integrate undoes diff, and definite integrals add up
        p = randpoly(r; vars = [x], terms = 3, deg = 3)
        @test isequiv(diff(integrate(p, x), x), p)
        a, b, c = randq(r), randq(r), randq(r)
        @test integrate(p, x, a, b) + integrate(p, x, b, c) == integrate(p, x, a, c)
        q = randpoly(r; vars = [x], terms = 2, deg = 2)
        iszero(q) || @test isequiv(apart(cancel(p / q), x), p / q)
    end
    for _ in 1:30       # limits of rational functions at infinity and at removable points
        p, q = (randpoly(r; vars = [x], terms = 2, deg = 2) for _ in 1:2)
        (iszero(q) || iszero(p)) && continue
        a = toterm(randq(r))
        iszero(subs(q, x => a)) || @test limit(expand(p * (x - a)) / expand(q * (x - a)), x, a) == subs(p, x => a) / subs(q, x => a)
        dp, dq = degree(p, x), degree(q, x)
        dp < dq && @test limit(p / q, x, ∞) == 0
        dp == dq && @test limit(p / q, x, ∞) == coeff(p, x, dp) / coeff(q, x, dq)
    end
end

@testset "random linear algebra" begin
    r = Xoshiro(4)
    @syms λ t::nonneg
    ratmat(n, m = n) = [big(rand(r, -4:4)) // rand(r, 1:2) for _ in 1:n, _ in 1:m]
    for n in (1, 2, 3, 4, 5), _ in 1:6
        A, B = ratmat(n), ratmat(n)
        SA = symbolic(A)
        @test det(SA) == det(A)
        @test tr(SA) == tr(A)
        @test det(symbolic(A * B)) == det(SA) * det(symbolic(B))
        @test rank(SA) == rank(Float64.(A))
        iszero(det(A)) || @test inv(SA) == inv(A)
        # Cayley–Hamilton
        cs = charcoeffs(SA)
        @test all(iszero, sum(cs[k+1].val * A^(n - k) for k in 0:n))
        b = [big(rand(r, -4:4)) // 1 for _ in 1:n]
        s = linsolve(SA, toterm.(b))
        s === nothing || @test A * [v.val for v in s] == b
        @test all(v -> all(iszero, A * [q.val for q in v]), nullspace(SA))
        @test length(nullspace(SA)) == n - rank(Float64.(A))
    end
    for _ in 1:12       # eigenvalues and the exponential against LAPACK
        A = rand(r, -3:3, 2, 2)
        ev = sort(ComplexF64.(evalf.(eigvals(symbolic(A)))); by = z -> (round(real(z); digits = 6), imag(z)))
        @test isapprox(ev, sort(ComplexF64.(eigvals(float.(A))); by = z -> (round(real(z); digits = 6), imag(z))); atol = 1e-6)
        E = evalf(matexp(A, t), t => 0.3)
        @test isapprox(E, exp(0.3 * A); rtol = 1e-7)
        @test matpow(A, 3) == symbolic(A^3)
    end
end

@testset "random stability verdicts against eigenvalues" begin
    r = Xoshiro(5)
    @syms u::positive v::positive
    for n in (2, 3, 4), _ in 1:15
        J = rand(r, -3:3, n, n) - 2I
        ev = eigvals(float.(J))
        abs(maximum(real, ev)) > 1e-6 && @test routh_hurwitz(symbolic(J)) === (maximum(real, ev) < 0)
        D = [big(rand(r, -3:3)) // 5 for _ in 1:n, _ in 1:n]
        m = maximum(abs, eigvals(Float64.(D)))
        abs(m - 1) > 1e-6 && @test jury(symbolic(D)) === (m < 1)
    end
    for _ in 1:15       # competition with random coefficients: every equilibrium's verdict is right
        a, b, k = (big(rand(r, 1:9)) // 5 for _ in 1:3)
        m = ode(u => u * (1 - u - a * v), v => k * v * (1 - v - b * u))
        for s in stability(m)
            ev = eigvals(Float64.(evalf(s.jacobian)))
            abs(maximum(real, ev)) > 1e-9 && @test s.verdict === (maximum(real, ev) < 0 ? :stable : :unstable)
        end
    end
end

@testset "random linear systems and recurrences" begin
    r = Xoshiro(6)
    x, y, z = PV
    @syms n::natural t::nonneg
    for _ in 1:15
        A = [big(rand(r, -4:4)) // 1 for _ in 1:3, _ in 1:3]
        iszero(det(A)) && continue
        b = [big(rand(r, -4:4)) // 1 for _ in 1:3]
        s = only(solve([sum(A[i, j] * PV[j] for j in 1:3) ~ b[i] for i in 1:3], PV))
        @test [s[v].val for v in PV] == A \ b
    end
    for _ in 1:15       # x(t+1) = a x + b, iterated exactly
        a, b, c = randq(r), randq(r), randq(r)
        s = rsolve(a * x + b, x, n; ic = c)
        it = c
        for k in 0:4
            (iszero(a) && k == 0) || @test isequiv(subs(s, n => k), it)
            it = a * it + b
        end
        w = dsolve(a * x + b, x, t; ic = c)
        @test isequiv(diff(w, t), a * w + b) && isequiv(subs(w, t => 0), c)
    end
end

@testset "factorisation into irreducibles" begin
    r = Xoshiro(7)
    @syms x
    irr = [x^2 + 1, x^2 + x + 1, 2x^2 - 3x + 4, x^2 - 2, 3x^2 + 5x + 1, x^3 + x + 1, 2x^3 - x^2 + 7, x^4 + x + 1, x^4 - 10x^2 + 1, x^5 - x - 1, x + 2, 3x - 1]
    for _ in 1:40
        fs = [rand(r, irr) for _ in 1:rand(r, 2:4)]
        c, out = factor_list(expand(prod(fs)))
        @test sum(last, out) == length(fs)
        @test Set(first.(out)) == Set(fs) && c == 1
    end
    @test length(factor_list(x^12 - 1)[2]) == 6 && length(factor_list(x^15 - 1)[2]) == 4        # cyclotomic
    @test length(factor_list(x^8 - 40x^6 + 352x^4 - 960x^2 + 576)[2]) == 1                      # Swinnerton-Dyer: irreducible, splits mod every prime
    a = big(10)^15 + 37
    @test length(factor_list(expand((x^2 + a) * (x^2 + x + a + 2)))[2]) == 2
end

@testset "bound variables" begin
    @syms x y k::natural m::natural
    z = solve(x^3 + x + 1, x)
    @test length(z) == 3 && all(s -> isempty(free_symbols(s)), z) && all(s -> subs(s, x => 2) == s, z)
    @test all(s -> abs(evalf(s)^3 + evalf(s) + 1) < 1e-10, z)
    S = summation(exp(-k^2) * y, k, 0, m)
    @test Set(free_symbols(S)) == Set([y, m]) && subs(S, k => 3) == S
end

@testset "equations: every root, no spurious ones" begin
    @syms x a::positive
    for (k, v) in ((3, 2), (3, -2), (4, -1), (5, 3), (6, 7), (7, -1))
        z = evalf.(solve(x^k - v, x))
        @test length(z) == k && all(w -> abs(w^k - v) < 1e-9, z) && all(abs(z[i] - z[j]) > 1e-3 for i in 1:k for j in 1:i-1)
    end
    @test length(solve(x^3 - a, x)) == 3
    @test length(equilibria(ode(x => a - x^3))) == 1                  # a model's variable is real
    @test solve(log(x) + log(x + 1) ~ 0, x) == solve(x^2 + x - 1, x)[2:2]
    @test evalf.(solve(sqrt(x + 3) ~ x - 1, x)) ≈ [(3 + sqrt(17)) / 2]
    @test sort(evalf.(solve(exp(x) + exp(-x) ~ 4, x))) ≈ [-acosh(2), acosh(2)]
    @test sort(evalf.(solve(4^x - 3 * 2^x + 2, x))) ≈ [0, 1]
end

@testset "integration keeps what isn't a constant" begin
    @syms x::positive t
    for f in (log(2x + 2), x * log(2x + 2)^2, x * log(6x + 4), log(3 - 3x)), v in (0.2, 0.7)
        @test numeq(diff(integrate(f, x), x), f, x => v)
    end
    # across the branch cuts of the complex logarithms
    @test isapprox(evalf(integrate(1 / (t^3 + t + 1), t, 3, 8)), 0.0442410576921148; rtol = 1e-10)
    @test integrate(exp(-x) * cos(2x), x, 0, ∞) == 1 // 5
end
