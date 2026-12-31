import OMAStatements.S_oeis_a389677

/-!
# Reduction of OMA.S_oeis_a389677.main: Pomerance's theorem plus the open core

The target is `∀ M : ℤ, ∃ᶠ n in atTop, M ≤ a n`, i.e. `limsup a = +∞`
(Pomerance's conjecture for OEIS A389677 / Erdős Problem 454).

We split it along the level `2`:

* `H1` is Pomerance's 1979 theorem `limsup a ≥ 2` (Math. Comp. 33 (1979), 399-408),
  which Mathlib does not have.  It is strictly weaker than the target: only the
  single level `2` is needed.
* `H2` is the open core: the sequence is frequently above every level `M ≥ 3`.

`main` is the case split `M ≤ 2` / `M ≥ 3`; no part of the target is assumed.
-/

namespace OMA.R_oeis_a389677_R1

open Filter
open scoped Topology
open OMA.S_oeis_a389677

/-- Pomerance [Po79]: `limsup a ≥ 2`, i.e. `a n ≥ 2` infinitely often. -/
def H1 : Prop := ∃ᶠ n in atTop, (2 : ℤ) ≤ a n

/-- The open core of Pomerance's conjecture: `limsup a` exceeds every level `≥ 3`. -/
def H2 : Prop := ∀ M : ℤ, 3 ≤ M → ∃ᶠ n in atTop, M ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389677.main := by
  intro h1 h2 M
  by_cases hM : M ≤ 2
  · exact h1.mono fun n hn => le_trans hM hn
  · exact h2 M (by omega)

end OMA.R_oeis_a389677_R1
