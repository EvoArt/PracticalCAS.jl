# Symbolic results against plain numerical methods: finite differences, quadrature,
# Runge–Kutta and iteration. None of these use the package beyond evaluating a formula.

# central difference with one Richardson step, error O(h⁴)
_fd(f, v; h = 1e-3) = (4 * (f(v + h / 2) - f(v - h / 2)) / h - (f(v + h) - f(v - h)) / 2h) / 3
_unit(n, i) = [j == i ? 1.0 : 0.0 for j in 1:n]
_partial(f, v, i) = _fd(s -> f(v .+ s .* _unit(length(v), i)), 0.0)
# composite Gauss–Legendre, five points on each of m panels
function _quad(f, lo, hi; m = 60)
    xs = (0.0, 0.5384693101056831, -0.5384693101056831, 0.9061798459386640, -0.9061798459386640)
    ws = (0.5688888888888889, 0.4786286704993665, 0.4786286704993665, 0.2369268850561891, 0.2369268850561891)
    h = (hi - lo) / m
    return sum(h / 2 * w * f(lo + (i - 0.5 + x / 2) * h) for i in 1:m for (x, w) in zip(xs, ws))
end
function _rk4(f, y, t1; m = 2000)
    h = t1 / m
    for i in 0:m-1
        t = i * h
        k1 = f(y, t); k2 = f(y + h / 2 * k1, t + h / 2); k3 = f(y + h / 2 * k2, t + h / 2); k4 = f(y + h * k3, t + h)
        y += h / 6 * (k1 + 2k2 + 2k3 + k4)
    end
    return y
end

@testset "gradients, Jacobians and Hessians by finite differences" begin
    @syms x::positive y::positive z::positive
    vars = [x, y, z]
    fs = [x * y / (1 + x * z), exp(-x * y) * sin(z), log(x + y^2) / z, sqrt(x^2 + y^2 + z^2), x^y + y^z, atan(y / x) * z,
          (x + 2y + 3z)^3 / (1 + x), tanh(x - y) * cosh(z / 2), erf(x * y) + erfi(z / 2), Si(x) * Ei(y) + Ci(z), x * exp(z * (1 - x / y)),
          abs(x - 2y) * z]
    r = Xoshiro(31)
    for f in fs, _ in 1:4
        v = 0.4 .+ 1.2 .* rand(r, 3)
        abs(v[1] - 2v[2]) < 0.01 && continue
        F = lambdify(f, vars); g = w -> F(w...)
        at = (vars .=> v)
        G = evalf(gradient(f, vars), at...)
        @test isapprox(vec(collect(G)), [_partial(g, v, i) for i in 1:3]; rtol = 1e-7, atol = 1e-8)
        H = evalf(hessian(f, vars), at...)
        dg = [lambdify(diff(f, u), vars) for u in vars]
        @test isapprox(H, [_partial(w -> dg[i](w...), v, j) for i in 1:3, j in 1:3]; rtol = 1e-6, atol = 1e-7)
        @test H ≈ transpose(H)
    end
    for _ in 1:4
        v = 0.4 .+ 1.2 .* rand(r, 3)
        J = evalf(jacobian(fs, vars), (vars .=> v)...)
        Fs = [lambdify(f, vars) for f in fs]
        @test isapprox(J, [_partial(w -> Fs[i](w...), v, j) for i in eachindex(fs), j in 1:3]; rtol = 1e-6, atol = 1e-7)
    end
end

@testset "integrals by quadrature" begin
    @syms x::positive
    for f in (x^3 * exp(-2x), log(x)^2, 1 / (x^3 + x + 1), sin(x)^2 * cos(x), sqrt(1 + x^2), x * atan(x), exp(x) / (1 + exp(x))^2,
              1 / (x^4 + 1), 1 / (2 + sin(x)), x^2 * sin(3x), exp(-x^2), tanh(x), x * erf(x)), (lo, hi) in ((1 // 2, 2), (1, 7 // 2), (3, 8))
        g = lambdify(f, [x])
        @test isapprox(evalf(integrate(f, x, lo, hi)), _quad(g, Float64(lo), Float64(hi)); rtol = 1e-9, atol = 1e-12)
    end
end

@testset "differential equations by Runge–Kutta" begin
    @syms n::nonneg t::nonneg x y
    for (f, n0) in ((n * (1 - n / 3), 0.5), (2 - 3n, 1.0), (-n^2, 2.0), (n * (1 - n) - n / 4, 0.2), (n * t, 0.5), (-n + sin(t), 1.0), (exp(-t) - 2n, 0.0), (-n * log(n / 2), 0.3))
        s = dsolve(f, n, t; ic = rationalize(n0))
        g = lambdify(f, [n, t])
        for T in (0.5, 2.0)
            @test isapprox(evalf(s, t => T), _rk4(g, n0, T); rtol = 1e-8)
        end
    end
    r = Xoshiro(32)
    for _ in 1:8
        A = rand(r, -3:3, 2, 2); v = rand(r, -2:2, 2)
        z = evalf(matexp(A, t), t => 0.7) * v
        @test isapprox(z, _rk4((u, _) -> A * u, float.(v), 0.7); rtol = 1e-7, atol = 1e-9)
    end
end

@testset "sums and recurrences term by term" begin
    @syms k::natural m::natural n::nonneg t::nonneg q::(0, 1)
    for f in (k, k^3 - k, (1 // 2)^k, k * 3^k, 1 / ((k + 1) * (k + 2)), k^2 * q^k, (2k + 1) * q^k)
        S = summation(f, k, 0, m); g = lambdify(f, [k, q])
        for M in (0, 1, 7)
            @test isapprox(evalf(S, m => M, q => 0.3), sum(g(j, 0.3) for j in 0:M); rtol = 1e-10, atol = 1e-12)
        end
    end
    for (f, n0) in ((3n / 2, 2), (n / 2 + 1, 5), (2n / (1 + n / 4), 1 // 2), (n / (1 + n), 3))
        s = rsolve(f, n, t; ic = n0); g = lambdify(f, [n])
        @test isapprox(evalf(s, t => 6), foldl((u, _) -> g(u), 1:6; init = Float64(n0)); rtol = 1e-10)
    end
end

@testset "Taylor polynomials and limits close to the point" begin
    @syms x
    for f in (exp(sin(x)), log(1 + x) / (1 + x), sqrt(1 + x + x^2), 1 / (1 + exp(x)), tanh(x) * cos(x), x / (exp(x) - 1))
        g = lambdify(f, [x])
        for m in (2, 4)
            T = lambdify(taylor(f, x, 0, m), [x])
            e(h) = abs(g(h) - T(h))
            @test e(0.05) < 0.05^m && (e(0.05) < 1e-12 || e(0.05) < e(0.1) / 2^m)      # error of order > m
        end
    end
    for (f, z) in ((sin(3x) / tan(2x), 0), ((exp(x) - 1 - x) / x^2, 0), ((x^3 - 1) / (x^2 - 1), 1), (log(x) / (x - 1), 1), ((sqrt(x) - 2) / (x - 4), 4))
        g = lambdify(f, [x])
        @test isapprox(evalf(limit(f, x, z)), (g(z + 1e-4) + g(z - 1e-4)) / 2; rtol = 1e-6)
    end
end
