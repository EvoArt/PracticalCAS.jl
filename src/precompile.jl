# A workload run while the package is precompiled, so that the first call of each kind in a
# session finds its code already compiled (it is cached with the package). It covers what
# people do first: build and print expressions, algebra, calculus, equations, matrices, and
# the eco-evo tools. When adding a feature with a slow first call, add an example here.
#
# Set the environment variable PRACTICALCAS_FAST_PRECOMPILE to skip it while developing.

function _workload()
    s(n; kw...) = sym(n; kw...)
    x, y, a, b = s(:x), s(:y), s(:a), s(:b)
    r, K, V, C = (s(n; lo = 0) for n in (:r, :K, :V, :C))
    n, t = (s(m; lo = 0, lo_open = false) for m in (:n, :t))
    p = s(:p; lo = 0, hi = 1)
    k = s(:k; integer = true, lo = 0, lo_open = false)
    io = IOContext(IOBuffer(), :limit => true, :color => false)
    disp(z) = (show(io, MIME"text/plain"(), z); show(io, z))
    logistic = r * n * (1 - n / K)
    jobs = (
        () -> macroexpand(@__MODULE__, :(@syms x r::positive p::(0, 1) q::[0, 1] k::(positive, integer) z::complex)),
        () -> (sym(:x; positive = true), sym(:x; integer = true), sym(:x; nonnegative = true), sym(:x; natural = true), sym(:x; complex = true)),
        () -> disp(((x + y)^2 * exp(x) / y - x // 2 + 1.5x + sqrt(x)) ~ a),
        () -> (disp(Term[x, y]); disp(Term[x y; a b]); disp(x < y); disp(r > 0); disp(r > 1)),
        () -> latex(logistic + exp(-x^2 / 2) / sqrt(y)),
        () -> show(io, MIME"text/latex"(), logistic),
        () -> (subs(logistic, n => K / 2), evalf(sin(x) + x^2 * exp(x), x => 2), free_symbols(logistic)),
        () -> (expand((x + y)^3), factor(x^3 - 6x^2 + 11x - 6), factor(x^2 + 2x * y + y^2), cancel((x^2 - 1) / (x - 1))),
        () -> (collect(a * x + b * x + a, x), polycoeffs(a * x^2 + b * x, x), apart(1 / (x * (x + 1)), x)),
        () -> (simplify((x^2 - 1) / (x - 1) + sin(x)^2 + cos(x)^2), simplify(sqrt(4 * r^2)), isequiv(x * (x + 1), x^2 + x)),
        () -> (decide(p * (1 - p) > 0), simplify((V - C) / C > 0), assuming(() -> decide(V < C), V < C)),
        () -> disp(solve(a * x^2 + b * x + y, x)),
        () -> (solve(logistic, n), solve(exp(x) ~ 2, x), solve([x + y ~ a, x - y ~ b], [x, y])),
        () -> (diff(logistic, n), diff(sin(x) * log(x), x), jacobian([x * y, x + y], [x, y]), hessian(x^2 * y, [x, y])),
        () -> (limit(sin(x) / x, x, 0), limit(exp(-r * t), t, ∞), limit((3x^2 + 1) / (x^2 - 2), x, ∞), taylor(exp(x), x, 0, 3)),
        () -> (integrate(x^2, x, 0, 1), integrate(exp(-r * t), t, 0, ∞)),
        () -> (summation(k^2, k, 1, 10), summation(k^2, k, 1, n), summation(p^k, k, 0, ∞)),
        () -> (A = Term[a b; b a]; (det(A), inv(A), disp(eigvals(A)), eigen(A), charpoly(A, x), rank(A))),
        () -> (matexp([-r 0; r -r], t), matexp([-1 1; 1 -2], t), matpow([1-p p; p 1-p], k)),
        () -> (dsolve(logistic, n, t; ic = 1), dsolve(a - b * x, x, t; ic = 0), dsolve([-x, x - 2y], [x, y], t; ic = [1, 1])),
        () -> (rsolve(r * n, n, t), rsolve(r * n / (1 + (r - 1) * n / K), n, t)),
        () -> (m = ode(n => logistic); disp(m); disp(equilibria(m)); disp(stability(m))),
        () -> (m = recurrence(n => n + logistic); disp(m); disp(stability(m))),
        () -> disp(stability(ode(n => n * (1 - n / K) - a * n * V, V => V * (r * n - 1)))),
        () -> (g = hawk_dove(V, C); disp(ess(g)); disp(nash(g)); disp(replicator(g))),
        () -> disp(classify_singular(-(x - r)^2 + (y - r)^2, x, y)),
        () -> (simulate(ode(n => n * (1 - n)), 0.1, 1.0), simulate(recurrence(n => n * (2 - n)), 0.1, 3)),
        () -> foreach(f -> integrate(f, x), (1 / (x^2 + 1), 1 / (x^3 + 1), 1 / (x^4 + 1), x * exp(x), exp(-x^2), log(x), x * log(x),
            sin(x)^2, x * exp(x) * sin(x), tan(x), sqrt(1 - x^2), 1 / sqrt(x^2 + 1), 1 / (2 + cos(x)), exp(x) / (1 + exp(x)), sin(x) / x)),
    )
    for f in jobs
        try
            f()
        catch err       # a broken example must not stop the package loading; the tests run them strictly
            haskey(ENV, "PRACTICALCAS_STRICT_WORKLOAD") && rethrow()
        end
    end
    return length(jobs)
end

if ccall(:jl_generating_output, Cint, ()) == 1 && !haskey(ENV, "PRACTICALCAS_FAST_PRECOMPILE")
    _workload()
    # printing is compiled for each type of stream, and these can't be opened here
    for io in (Base.TTY, Base.PipeEndpoint, IOStream), S in (io, IOContext{io}), T in (Vector{Term}, Matrix{Term}, Sym, Add, Mul, Stability, Vector{Stability})
        precompile(show, (S, MIME"text/plain", T))
    end
end
