# Answers from other systems. reference/wolfram.tsv holds problems answered by the Wolfram
# Language and reference/sympy.tsv random ones answered by SymPy and mpmath; the scripts
# beside them write them. The answers are values at a point, so the form of a result
# doesn't matter.

module ReferenceProblems
using PracticalCAS, LinearAlgebra
@syms x y a::positive b::positive c::positive r::positive K::positive V::positive G::positive
@syms n::nonneg t::nonneg p::(0, 1) s::(0, 1) k::natural m::natural
const POINT = (x => 7 // 10, y => 13 // 10, a => 6 // 5, b => 3 // 5, c => 17 // 10, r => 4 // 5, K => 5 // 2,
               n => 2 // 5, t => 11 // 10, p => 3 // 10, s => 1 // 5, V => 2, G => 3)
const PT = POINT
nderiv(f, x, m) = foldl((g, _) -> diff(g, x), 1:m; init = f)
between(F, x, lo, hi) = subs(F, x => hi) - subs(F, x => lo)
unsolved(z::Term) = !isempty(PracticalCAS._collect_sub!(Term[], u -> u isa Fn && u.head in (:Integral, :Limit, :Sum, :Product), z))
unsolved(::Nothing) = true
unsolved(z::Number) = false
unsolved(z) = any(unsolved, z)
flat(z::Union{Term,Number}) = ComplexF64[evalf(toterm(z), POINT...)]
flat(z) = isempty(z) ? ComplexF64[] : reduce(vcat, (flat(q) for q in z))
answer(code) = Core.eval(@__MODULE__, Meta.parse(code))
end

# the same numbers, in order or as a set
function _agrees(got, want, kind)
    length(got) == length(want) || return false
    close(u, v) = abs(u - v) <= 1e-8 * max(1, abs(v)) || (isinf(real(u)) && real(u) == real(v))
    kind == "list" && return all(close.(got, want))
    left = copy(want)
    for u in got
        i = findfirst(v -> abs(u - v) <= 1e-7 * max(1, abs(v)), left)
        i === nothing && return false
        deleteat!(left, i)
    end
    return true
end

_num(s) = parse(Float64, replace(s, "Infinity" => "Inf", "HUGE_VAL" => "Inf"))

# problems PracticalCAS leaves unevaluated, or answers with an error saying it can't do them.
# A problem that isn't listed there has to be solved; a listed one that gets solved is printed,
# to be taken off the list.
const _UNSOLVED = Set(readlines(joinpath(@__DIR__, "reference", "unsolved.txt")))

@testset "$file" for file in ("wolfram.tsv", "sympy.tsv")
    problems = [split(l, '\t') for l in eachline(joinpath(@__DIR__, "reference", file)) if !startswith(l, "#")]
    for group in unique(first.(problems))
        @testset "$group" begin
            for (g, kind, code, ans) in problems
                g == group || continue
                want = [complex(_num.(split(v, ' '))...) for v in split(ans, ',')]
                got = try
                    z = ReferenceProblems.answer(code)
                    ReferenceProblems.unsolved(z) ? nothing : ReferenceProblems.flat(z)
                catch err
                    err isa ArgumentError ? nothing : err
                end
                if got === nothing
                    code in _UNSOLVED || println("unsolved\t", code)
                    @test_broken false
                    @test code in _UNSOLVED
                else
                    ok = got isa Vector && _agrees(got, want, kind)
                    ok || println("differs\t", code, "\n    got  ", got isa Vector ? got : sprint(showerror, got)[1:min(end, 200)], "\n    want ", want)
                    @test ok
                    code in _UNSOLVED && println("now solved, take it off the list\t", code)
                end
            end
        end
    end
end
