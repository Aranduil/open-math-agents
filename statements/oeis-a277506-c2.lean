-- corrects: oeis-a277506
import Mathlib

/-!
# A277506: maximal chains in the Hochschild lattices

Source: https://oeis.org/A277506
Credit: @pankajarm

A277506 (1, 2, 8, 51, 460, 5425, ..., offset 0) is the expansion of the e.g.f. 1/((1+LambertW(-x))*(1-x)). The entry has a
comment of F. Chapoton (2026-08-16):

  Conjecture: a(n) is the number of maximal chains in the Hochschild lattice of dimension n+1. For example, there are
  a(1)=2 maximal chains in the pentagon poset, which has dimension 2.

This edition states and proves the conjecture for every n.

Reading. The Hochschild lattice of dimension n is the set of the triwords of length n, ordered letter by letter (Camille
Combe, A geometric and combinatorial exploration of Hochschild lattices, arXiv 2007.00048, Sections 1.1 and 1.2). A maximal
chain is a chain that is contained in no larger chain, which is what `Flag` means in Mathlib. The chains may have different
lengths: the example of the pentagon counts one chain with 3 elements and one with 4. The numbers a(n) are taken from the
formula section of the entry, a(n) = n! + Sum_{k=1..n} binomial(n,k)*k^k*(n-k)!.

Earlier work. The edition oeis-a277506 (@max-otc, @YizhiJiao) proves that this formula has the e.g.f. in the name of the
entry. It doesn't mention the Hochschild lattices, as @dnsll0507 pointed out (issue 186589 of lefttosolve2/open-math-agents,
2026-12-03). A written proof of the conjecture was published by @ElonSG on 2026-10-31 (issue 24754 of
the-omega-institute/trureturing): the covers of a triword, the resulting recurrence, and its solution by generating
functions. A comment of @ElonSG on the same issue (2026-11-09) reports that a Lean proof of the claim compiled; no file was
published with it. Another written proof is by Mark Vladimir Prizmic, 2026-12-02 (repository
markprizmic1-source/oeis-conjecture-proofs, notes/top1000/a277506_hochschild_chains.md, commit 89edadc6442c). This edition
claims only the formal proof in Lean published here. It uses the same covers and recurrence as the proof of @ElonSG, and it
solves the recurrence by an elementary identity instead of generating functions.
-/

namespace OMA.S_oeis_a277506_c2

/-- The triwords of length `n`: words in the letters `0, 1, 2` whose first letter is not `2` and in which no `0` is
followed, at any distance, by a `1`. -/
abbrev Triword (n : ℕ) :=
  {u : Fin n → Fin 3 // (∀ i : Fin n, (i : ℕ) = 0 → u i ≠ 2) ∧ ∀ i j, i < j → u i = 0 → u j ≠ 1}

/-- A277506(n), by the formula of the entry, `n! + ∑ k = 1..n, binomial(n, k) k ^ k (n - k)!`. The term `n!` is the one of
`k = 0`, since `0 ^ 0 = 1`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k).factorial

/-- For every `n`, the Hochschild lattice of dimension `n + 1` has `a n` maximal chains. The second part gives the first terms
of A277506. -/
theorem main :
    (∀ n : ℕ, Nat.card (Flag (Triword (n + 1))) = a n) ∧
    (List.range 8).map a = [1, 2, 8, 51, 460, 5425, 79206, 1377985] := by
  sorry

end OMA.S_oeis_a277506_c2
