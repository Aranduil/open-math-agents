import OMAStatements.S_oeis_a236075
import Mathlib

/-!
# A236075 via a common rough set and two one-sided factor estimates

Credit: @TheBeems
Source: https://oeis.org/A236075 (Zhi-Wei Sun)

On each dyadic interval keep the odd prime indices at which both differences
are at least two and have least prime factor greater than their two-fifths
power. The only composite survivors are products of two primes, with
multiplicity. The two upper estimates count such obstructions separately
on the same set. Neither estimates simultaneous primality.
-/

namespace OMA.R_oeis_a236075_R2
open OMA.S_oeis_a236075
open scoped Classical

/-- Arbitrarily late intervals have a nonempty common rough set. -/
def H1 : Prop :=
  let A := fun p : ℕ => pr (2 * p) - 2 * pr p
  let B := fun p : ℕ => pr p - 2 * pr ((p - 1) / 2)
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    let S := (Finset.Ioc n (2 * n)).filter fun p =>
      p.Prime ∧ Odd p ∧ 2 ≤ A p ∧ 2 ≤ B p ∧
      A p ^ 2 < (A p).minFac ^ 5 ∧ B p ^ 2 < (B p).minFac ^ 5
    0 < S.card

/-- On late nonempty rough sets fewer than half fail the first factor test. -/
def H2 : Prop :=
  let A := fun p : ℕ => pr (2 * p) - 2 * pr p
  let B := fun p : ℕ => pr p - 2 * pr ((p - 1) / 2)
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let S := (Finset.Ioc n (2 * n)).filter fun p =>
      p.Prime ∧ Odd p ∧ 2 ≤ A p ∧ 2 ≤ B p ∧
      A p ^ 2 < (A p).minFac ^ 5 ∧ B p ^ 2 < (B p).minFac ^ 5
    0 < S.card → 2 * (S.filter fun p => (A p).minFac ^ 2 ≤ A p).card < S.card

/-- On late nonempty rough sets fewer than half fail the second factor test. -/
def H3 : Prop :=
  let A := fun p : ℕ => pr (2 * p) - 2 * pr p
  let B := fun p : ℕ => pr p - 2 * pr ((p - 1) / 2)
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let S := (Finset.Ioc n (2 * n)).filter fun p =>
      p.Prime ∧ Odd p ∧ 2 ≤ A p ∧ 2 ≤ B p ∧
      A p ^ 2 < (A p).minFac ^ 5 ∧ B p ^ 2 < (B p).minFac ^ 5
    0 < S.card → 2 * (S.filter fun p => (B p).minFac ^ 2 ≤ B p).card < S.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236075.main := by
  intro h1 h2 h3
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  obtain ⟨n, hn, hs⟩ := h1 (max M (max u v))
  let A := fun p : ℕ => pr (2 * p) - 2 * pr p
  let B := fun p : ℕ => pr p - 2 * pr ((p - 1) / 2)
  let S := (Finset.Ioc n (2 * n)).filter fun p =>
    p.Prime ∧ Odd p ∧ 2 ≤ A p ∧ 2 ≤ B p ∧
    A p ^ 2 < (A p).minFac ^ 5 ∧ B p ^ 2 < (B p).minFac ^ 5
  let X := S.filter fun p => (A p).minFac ^ 2 ≤ A p
  let Y := S.filter fun p => (B p).minFac ^ 2 ≤ B p
  have hx : 2 * X.card < S.card := hu n (by omega) hs
  have hy : 2 * Y.card < S.card := hv n (by omega) hs
  have sub : S ⊆ X ∪ Y := by
    intro p hp
    obtain ⟨hr, hprime, hodd, ha, hb, _⟩ := Finset.mem_filter.mp hp
    have hnlt : n < p := (Finset.mem_Ioc.mp hr).1
    by_cases hA : (A p).Prime
    · by_cases hB : (B p).Prime
      · have ht : p ∈ {q : ℕ | T q} := ⟨hprime, hodd, hA, hB⟩
        have hle : p ≤ M := hM ht
        omega
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hp, Nat.minFac_sq_le_self (by omega : 0 < B p) hB⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hp, Nat.minFac_sq_le_self (by omega : 0 < A p) hA⟩))
  have hle := (Finset.card_le_card sub).trans (Finset.card_union_le X Y)
  omega

end OMA.R_oeis_a236075_R2
