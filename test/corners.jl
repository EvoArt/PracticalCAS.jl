# Less-travelled branches, each against a value worked out another way.

@testset "floats in, floats out" begin
    @syms x::positive
    F = integrate(0.5x^2 + 1.5exp(-0.25x) + 1 / (x + 0.5), x)
    @test isapprox(evalf(F, x => 2.0) - evalf(F, x => 1.0),
        0.5 * 7 / 3 + 6 * (exp(-0.25) - exp(-0.5)) + log(2.5 / 1.5); rtol = 1e-10)
end

@testset "limits of special functions" begin
    @syms x
    for (f, a, dir, v) in ((erf(x), ∞, :both, 1), (erf(x), -∞, :both, -1), (Si(x), ∞, :both, π / 2), (Si(x), -∞, :both, -π / 2),
                           (Ci(x), ∞, :both, 0), (Ei(x), -∞, :both, 0), (abs(x) / (1 + abs(x)), -∞, :both, 1))
        @test isapprox(evalf(limit(f, x, a; dir = dir)), v; atol = 1e-12)
    end
    @test limit(erfi(x), x, ∞) == ∞ && limit(Ei(x), x, ∞) == ∞
    @test limit(Ci(x), x, 0; dir = :right) == -∞ && limit(Ei(x), x, 0; dir = :right) == -∞
    @test limit(sin(x) / x + cos(x)^2 * exp(-x) + 2, x, ∞) == 2          # squeezed
end

@testset "derivatives of unevaluated sums and integrals" begin
    @syms x k::natural m::natural
    S = summation(exp(-k^2 * x), k, 0, m)
    @test numeq(diff(S, x), sum(-j^2 * exp(-j^2 * 0.3) for j in 0:4), x => 0.3, m => 4)
    @test_throws ArgumentError diff(S, m)
    f = exp(sin(x)) / x
    F = integrate(f, x)
    @test diff(F, x) == f
end

@testset "products" begin
    @syms k::natural m::natural a::positive x::positive
    for f in (toterm(3), a, k, 2k, a^k, a^(2k + 1), k^2 * a, (k + 1) / k, 1 / k)
        P = product(f, k, 1, m)
        for M in (1, 4)
            @test numeq(P, prod(evalf(toterm(f), k => j, a => 1.3) for j in 1:M), m => M, a => 1.3)
        end
    end
    @test product(k, k, 3, 2) == 1 && product(k, k, 1, 5) == 120
end

@testset "maps with fractional-linear and shifted forms" begin
    @syms n t::natural
    for (f, n0) in (((2n + 3) / (n + 4), 5), (n / (3n + 2), 1), (1 / (n + 1), 2), ((3n - 1) / (n + 1), 3))
        s, u = rsolve(f, n, t; ic = n0), n0 // 1
        for T in 0:5
            @test isapprox(evalf(s, t => T), u; rtol = 1e-9)
            u = f isa Term ? Rational(subs(f, n => u)) : f
        end
    end
end

@testset "reduction of order with variable coefficients" begin
    @syms t::positive
    @funs y
    s = dsolve(diff(y(t), t, 2) + diff(y(t), t) / t ~ 0, y(t))
    @test simplify(diff(s, t, 2) + diff(s, t) / t) == 0 && length(free_symbols(s)) == 3
end

@testset "cycles and Neimark–Sacker in two variables" begin
    @syms x::nonneg y::nonneg r::positive
    cs = cycles(recurrence(x => 16 // 5 * x * (1 - x), y => y / 2), 2)
    @test length(cs) == 1
    pts = sort([evalf(p[x]) for p in cs[1].points])
    @test pts ≈ [(4.2 - sqrt(0.84)) / 6.4, (4.2 + sqrt(0.84)) / 6.4]
    # delayed logistic: at r = 2 the eigenvalues are exp(±iπ/3)
    h = hopf(recurrence(x => r * x * (1 - y), y => x), Dict(x => 1 - 1 / r, y => 1 - 1 / r))
    @test solve(h.equality, r) == [2] && isapprox(evalf(subs(h.frequency, r => 2)), π / 3; rtol = 1e-12)
end
