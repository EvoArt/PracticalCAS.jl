# The public interface: every export exists and is documented, no ambiguities, input types,
# error paths and display.
@testset "exports" begin
    for n in names(PracticalCAS)
        @test isdefined(PracticalCAS, n)
    end
    undocumented = filter(n -> !haskey(Base.Docs.meta(PracticalCAS), Base.Docs.Binding(PracticalCAS, n)) && parentmodule(getfield(PracticalCAS, n) isa Union{Function,Type} ? getfield(PracticalCAS, n) : Term) === PracticalCAS, names(PracticalCAS))
    isempty(undocumented) || @info "exports without a docstring" undocumented
    @test isempty(undocumented)
    @test isempty(Test.detect_ambiguities(PracticalCAS))
end

@testset "Julia numbers" begin
    @syms x r::positive
    for b in (3, Int8(3), Int32(3), UInt8(3), UInt(3), big(3), 3 // 1, big(3) // 1)
        @test x + b == b + x == x + Num(3)
        @test x - b == x + Num(-3) && b - x == Num(3) - x
        @test x * b == b * x == 3 * x
        @test x / b == x * (1 // 3) && b / x == 3 * inv(x)
        @test x^b == x * x * x
    end
    for b in (typemin(Int), typemin(Int8), typemax(UInt))
        @test x - b == x + Num(-big(b))
    end
    @test x + true == x + 1 && x * false == 0
    @test evalf(x + 0.5, x => 1) == 1.5
    @test evalf(x * π, x => 1) ≈ π
    @test toterm(ℯ) == exp(toterm(1))
    @test toterm(2 + 3im) == 2 + 3 * toterm(im)
    @test (1 // 2) * x + 0.5x isa Term
    @test zero(x) == 0 && one(x) == 1 && zero(Term) == 0
    @test Float64(toterm(1 // 4)) === 0.25 && Rational(Num(1 // 4)) == 1 // 4
    @test sum([x, x, x]) == 3x && prod([x, x]) == x^2
    @test [x 1; 0 x] * [1, x] == [2x, x^2]
    @test_throws DivideError x / 0
    @test_throws DivideError toterm(0)^-1
end

@testset "lambdify" begin
    @syms x y
    @test lambdify(x^20, [x])(100) ≈ 1e40                # no integer overflow
    @test lambdify(2^x, [x])(-1) ≈ 0.5
    @test lambdify(x^(1 // 3), [x])(8.0) ≈ 2
    @test lambdify([x + y, x * y], [x, y])(2.0, 3.0) ≈ [5, 6]
    @test lambdify([x y; 1 x], [x, y])(2.0, 3.0) ≈ [2 3; 1 2]
    @test lambdify(erf(x) + gamma(x), [x])(1.5) ≈ evalf(erf(x) + gamma(x), x => 1.5)
    @test_throws ArgumentError lambdify(x + y, [x])
    @funs u
    @test_throws ArgumentError lambdify(u(x), [x])
end

@testset "special functions against known values" begin
    @syms x
    for (f, v, w) in ((erf(x), 0.5, 0.5204998778130465), (erf(x), 3.0, 0.9999779095030014), (erf(x), -1.0, -0.8427007929497149),
                      (erfi(x), 1.0, 1.6504257587975429), (Ei(x), 1.0, 1.8951178163559368), (Ei(x), -1.0, -0.21938393439552029),
                      (Si(x), 1.0, 0.9460830703671830), (Ci(x), 1.0, 0.3374039229009681), (Si(x), 20.0, 1.5482417010434399),
                      (gamma(x), 0.1, 9.513507698668732), (gamma(x), 10.5, 1133278.3889487855))
        @test isapprox(evalf(f, x => v), w; rtol = 1e-9)
    end
    for f in (erf, erfi, Ei, Si, Ci), v in (0.4, 1.7)
        h = 1e-5
        @test isapprox(evalf(diff(f(x), x), x => v), (evalf(f(x), x => v + h) - evalf(f(x), x => v - h)) / 2h; rtol = 1e-5)
    end
end

@testset "elementary functions, all derivatives" begin
    @syms x::(0, 1)
    h = 1e-6
    for f in (exp, log, sin, cos, tan, asin, acos, atan, sinh, cosh, tanh, sqrt, abs), v in (0.3, 0.8)
        num = (f(v + h) - f(v - h)) / 2h
        @test isapprox(evalf(f(x), x => v), f(v); rtol = 1e-12)
        @test isapprox(evalf(diff(f(x), x), x => v), num; rtol = 1e-6)
        @test isapprox(lambdify(f(x), [x])(v), f(v); rtol = 1e-12)
    end
end

@testset "sine and cosine at multiples of π/12" begin
    for k in -30:30
        a = toterm(π) * (k // 12)
        @test isapprox(evalf(sin(a)), sin(π * k / 12); atol = 1e-14) && isapprox(evalf(cos(a)), cos(π * k / 12); atol = 1e-14)
        k % 3 == 0 || k % 2 == 0 && @test isempty(PracticalCAS._collect_sub!(Term[], z -> z isa Fn, sin(a) + cos(a)))
    end
end

@testset "conditions" begin
    @syms x r::positive p::(0, 1)
    a, b, c = x > 1, x < 3, r > 2
    @test !(a & b) == (!a | !b) && !(a | b) == (!a & !b) && !(!a) == a
    @test (a & true) == a && (a & false) === false && (a | true) === true && (a | false) == a
    @test (a & a) == a && (a & b) == (b & a) && hash(a & b) == hash(b & a)
    @test subs(a & b, x => 2) === true && subs(a & b, x => 5) === false && subs(a | b, x => 5) === true
    @test decide(eq(p, 2)) === false || decide(eq(p, 2)) === nothing
    @test decide((r > 0) & (p < 1)) === true && decide((r < 0) | (p > 1)) === false
    for s in (a & b, a | c, (a & b) | c, !a, eq(x, 1), neq(x, 1))
        @test !isempty(string(s)) && !isempty(latex(s))
    end
    # facts do not leak, even through an error
    @syms V::positive C::positive
    @test_throws ErrorException assuming(() -> error("stop"), V < C)
    @test decide(V < C) === nothing
    assume!(V < C); @test decide(V < C) === true
    forget!(); @test decide(V < C) === nothing
end

@testset "signs of constants" begin
    @test decide(sqrt(toterm(9985)) < 85) === false && decide(sqrt(toterm(1905)) > 35) === true
    @test ispositive(toterm(π) - 3) && isnegative(exp(toterm(1)) - 3) && ispositive(log(toterm(3)) - 1)
    @test decide(sqrt(toterm(2)) + sqrt(toterm(3)) > toterm(π)) === true
    # √2 + √3 = √(5 + 2√6) exactly: never decided the wrong way
    d = sqrt(toterm(2)) + sqrt(toterm(3)) - sqrt(5 + 2sqrt(toterm(6)))
    @test !ispositive(d) && !isnegative(d)
    # 10⁸(√(10¹⁶+1) − 10⁸) = 1/2: lost to rounding, so not to be decided wrongly either
    @test !isnegative(sqrt(toterm(big(10)^16 + 1)) - big(10)^8)
    r = Xoshiro(9)
    for _ in 1:200
        a, b, c = rand(r, 2:200), rand(r, 2:200), rand(r, 1:30)
        v = sqrt(big(a)) + sqrt(big(b)) - c
        abs(v) > 1e-9 && @test decide(sqrt(toterm(a)) + sqrt(toterm(b)) > c) === (v > 0)
    end
end

@testset "precompile workload" begin       # its examples all have to run
    @test withenv(() -> PracticalCAS._workload(), "PRACTICALCAS_STRICT_WORKLOAD" => "1") > 0
end

@testset "symbols" begin
    @syms a::integer b::natural c::positive d::(0, ∞) e::complex f
    @test ispositive(c) && ispositive(d) && isnonnegative(b)
    @test sym(:q; lo = 0, lo_open = true) isa Sym
    @test string(f) == "f" && f == only(free_symbols(f + 1))
    @test_throws ArgumentError sym(:q; lo = 0, hi = toterm(π))
    g = f; @syms f::positive
    @test f != g                                          # same name, different assumptions
end

@testset "errors say what is wrong" begin
    @syms x y t
    @test_throws ArgumentError evalf(x + 1)
    @test_throws ArgumentError coeff(exp(x), x)
    @test_throws ArgumentError leslie([1, 2], [1, 2])
    @test_throws ArgumentError left_eigvec(symbolic([1 0; 0 2]), 3)
    @test_throws ArgumentError right_eigvec(symbolic([1 0; 0 2]), 3)
    @test_throws DimensionMismatch det(symbolic([1 2 3; 4 5 6]))
    @test_throws LinearAlgebra.SingularException inv(symbolic([1 2; 2 4]))
    @test linsolve(symbolic([1 1; 1 1]), toterm.([1, 2])) === nothing
    @test_throws ArgumentError quasi_steady_state(ode(x => -x, y => x - y), t)
    @test_throws ArgumentError quasi_steady_state(ode(x => -x), x)
    @test_throws ArgumentError replicator(hawk_dove(1, 2), [x, y])
    @test isempty(solve(toterm(1), x))
    @test isempty(solve([x + y ~ 1, x + y ~ 2], [x, y]))
end

@testset "display" begin
    @syms n::nonneg r::positive K::positive V::positive C::positive p q
    m = ode(n => r * n * (1 - n / K))
    @test occursin("dn/dt", string(m)) && occursin("n(t+1)", string(recurrence(n => r * n)))
    s = string(stability(m, Dict(n => K)))
    @test occursin("verdict:     stable", s) && occursin("-r", s)
    @test occursin("Hawk", string(ess(hawk_dove(V, C))[1])) && occursin("Nash", string(nash(hawk_dove(V, C))[1]))
    @test string(3n ~ K) == "3*n ~ K"
    for e in (p / q, p^q, (p + q)^2, sqrt(p + 1), exp(-p^2 / 2), abs(p), log(p), 1 / (p * q), -p / 2, p^(1 // 3), 2.5p, integrate(exp(p^3), p))
        l = latex(e)
        @test count(==('{'), l) == count(==('}'), l)
        @test sprint(show, MIME"text/latex"(), e) isa String
    end
end
