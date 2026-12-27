# Worked models checked against independent numbers: simulation, iteration or a closed form
# from the literature.
@testset "models against numerical solutions" begin
    @syms n::nonneg r::positive K::positive t::nonneg S::nonneg I::nonneg β::positive γ::positive
    f = dsolve(r * n * (1 - n / K), n, t; ic = 2)
    sol = simulate(ode(n => 0.7n * (1 - n / 10)), 2, 6)
    @test isapprox(evalf(f, r => 0.7, K => 10, t => 6), sol.u[end, 1]; rtol = 1e-7)
    # SIR: S + I + γ/β log conserved, and the simulation keeps it
    sir = ode(S => -β * S * I, I => β * S * I - γ * I)
    H = conserved_quantity(sir)
    @test isconserved(H, sir)
    num = simulate(ode(S => -2S * I, I => 2S * I - I), [0.99, 0.01], 8)
    val(i) = evalf(H, β => 2, γ => 1, S => num.u[i, 1], I => num.u[i, 2])
    @test isapprox(val(1), val(size(num.u, 1)); rtol = 1e-6)
    # Ricker cycles: the 2-cycle multiplier predicts where it is stable
    c = only(cycles(recurrence(n => r * n * (1 - n)), 2))
    for ρ in (3.1, 3.3, 3.5)
        m = 0.3
        for _ in 1:2000; m = ρ * m * (1 - m); end
        two = abs(ρ * (ρ * m * (1 - m)) * (1 - ρ * m * (1 - m)) - m) < 1e-9
        @test decide(subs(c.condition, r => toterm(rationalize(ρ)))) === two
    end
end

@testset "games against brute force" begin
    r = Xoshiro(7)
    for _ in 1:25
        A = rand(r, -3:3, 3, 3)
        found = Set(e.support[1] for e in ess(MatrixGame(A)) if length(e.support) == 1 && e.holds === true)
        brute = Set(i for i in 1:3 if all(j -> j == i || A[i, i] > A[j, i] || (A[i, i] == A[j, i] && A[i, j] > A[j, j]), 1:3))
        @test found == brute
        # at a mixed Nash equilibrium every strategy in use earns the same, and none earns more
        for e in nash(MatrixGame(A))
            e.holds === true || continue
            x = Float64.(evalf(e.x)); w = A * x
            @test sum(x) ≈ 1 && all(i -> w[i] ≈ maximum(w), e.support)
        end
    end
end

@testset "stochastic models against direct calculation" begin
    @syms s p::(0, 1) q::(0, 1) N::positive σ::positive
    for (n, sel) in ((4, 0), (6, 1 // 2))
        P = Float64.(evalf(wright_fisher(n; s = sel)))
        @test all(isapprox.(sum(P; dims = 2), 1; atol = 1e-12))
        u = (P^2000)[2:n, n+1]
        a = absorption(wright_fisher(n; s = sel), collect(2:n), [1, n + 1])
        @test isapprox(Float64.(evalf(a.probabilities[:, 2])), u; rtol = 1e-8)
    end
    π_ = stationary_distribution([1-p p/2 p/2; q 1-q 0; 0 q 1-q])
    P = [0.7 0.15 0.15; 0.4 0.6 0; 0 0.4 0.6]
    @test isapprox(evalf(π_, p => 0.3, q => 0.4)' * P, evalf(π_, p => 0.3, q => 0.4)'; atol = 1e-12)
    # Kimura's fixation probability tends to the neutral one
    u = diffusion_fixation(σ * p * (1 - p), p * (1 - p) / N, p)
    @test limit(u, σ, 0) ≅ p
end

@testset "inherited symbionts, sanctions and frailty" begin
    # equilibria with thresholds in several parameters
    @syms f::(0, 1) λ::(0, 1) c::(0, 1) S::(0, 1) m::(0, 1)
    e = solve(simplify((f * (1 - c) + (1 - f) * λ) / (1 - c * f) - f), f)
    @test length(e) == 2 && any(v -> v ≅ 1, e) && any(v -> v ≅ λ / c, e)
    h = Num(1 // 2)
    rel(a, b) = (1 - c * a) * (1 - S * (1 - b))
    d = expand((1 - m) * rel(1, 1) + m * (f * rel(1, 1) + (1 - f) * rel(1, h)) - (1 - m) * rel(0, 0) - m * (f * rel(0, h) + (1 - f) * rel(0, 0)))
    @test only(solve(subs(d, f => 1), S)) ≅ c / (1 - m / 2)
    @test only(solve(subs(d, f => 0), S)) ≅ c / (1 - m * (1 - c) / 2)
    @syms t::positive k::positive a::positive b::positive
    A = (1 - exp(-k * t)) / k
    z = exp(-k * t) * a / (b + A)
    @test diff(z, t) ≅ -k * z - z^2 / a
    @test limit(z, t, ∞) == 0
    @test limit(k * a * log((b + A) / b), t, ∞) ≅ k * a * log(1 + 1 / (k * b))
end
