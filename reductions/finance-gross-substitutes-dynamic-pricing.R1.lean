import OMAStatements.S_finance_gross_substitutes_dynamic_pricing
import Mathlib

/-!
Structural reduction of `finance-gross-substitutes-dynamic-pricing`
(Cohen-Addad, Eden, Feldman, and Fiat, arXiv:1511.05646).

We prove unconditionally:
1. The single-buyer case (`n = 1`): zero prices `p = 0` make every demanded bundle
   welfare-optimal.
2. The First Welfare Theorem for Walrasian equilibria: if `(p, A)` is an allocation
   with `p >= 0`, every buyer demands `A i` at `p`, and every unallocated item has
   price `0`, then `A` is welfare-optimal.

This reduces the conjecture to markets with `n >= 2` buyers, separating additive
valuations (`H1`) from genuinely non-additive gross-substitutes markets (`H2`).
-/

namespace OMA.R_finance_gross_substitutes_dynamic_pricing_R1

open OMA.S_finance_gross_substitutes_dynamic_pricing

lemma price_zero {M : Type} (S : Finset M) : price (fun _ : M => (0 : ℝ)) S = 0 := by
  simp [price]

lemma one_buyer_pricing {M : Type} [Fintype M] [DecidableEq M]
    (v : Fin 1 → Finset M → ℝ) :
    ∃ p : M → ℝ, (∀ x, 0 ≤ p x) ∧
      ∀ i, ∀ S ∈ Demand (v i) p, ∃ A, IsOptimal v A ∧ A i = S := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
  intro i S hS
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  refine ⟨fun _ => S, ⟨?_, ?_⟩, rfl⟩
  · intro a b hab
    exact absurd (Subsingleton.elim a b) hab
  · intro B _
    simp only [Fin.sum_univ_one]
    have h := hS (B 0)
    simp only [price_zero, sub_zero] at h
    exact h

lemma first_welfare_theorem {M : Type} [Fintype M] [DecidableEq M] {n : ℕ}
    {v : Fin n → Finset M → ℝ} {p : M → ℝ} {A : Fin n → Finset M}
    (hp : ∀ x, 0 ≤ p x) (hA : IsAllocation A)
    (hdem : ∀ i, A i ∈ Demand (v i) p)
    (hclear : ∀ x, (∀ i, x ∉ A i) → p x = 0) :
    IsOptimal v A := by
  refine ⟨hA, fun B hB => ?_⟩
  have hsum_dem : ∑ i, (v i (B i) - price p (B i)) ≤ ∑ i, (v i (A i) - price p (A i)) :=
    Finset.sum_le_sum fun i _ => hdem i (B i)
  have hsum_B : ∑ i, price p (B i) ≤ ∑ x : M, p x := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) B :=
      fun i _ j _ hij => hB i j hij
    rw [show (∑ i, price p (B i)) = ∑ x ∈ Finset.univ.biUnion B, p x from
      (Finset.sum_biUnion hdisj).symm]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  have hsum_A : ∑ i, price p (A i) = ∑ x : M, p x := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) A :=
      fun i _ j _ hij => hA i j hij
    rw [show (∑ i, price p (A i)) = ∑ x ∈ Finset.univ.biUnion A, p x from
      (Finset.sum_biUnion hdisj).symm]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    apply hclear x
    intro i hi
    exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_dem
  linarith

/-- Additive gross-substitutes markets with `n >= 2` buyers possess welfare-optimal
static first-step pricing. -/
def H1 : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (n : ℕ), 2 ≤ n →
    ∀ v : Fin n → Finset M → ℝ, (∀ i, IsValuation (v i) ∧ IsGS (v i)) →
      (∀ i S, v i S = ∑ x ∈ S, v i {x}) →
      ∃ p : M → ℝ, (∀ x, 0 ≤ p x) ∧
        ∀ i, ∀ S ∈ Demand (v i) p, ∃ A, IsOptimal v A ∧ A i = S

/-- Non-additive gross-substitutes markets with `n >= 2` buyers. -/
def H2 : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M] (n : ℕ), 2 ≤ n →
    ∀ v : Fin n → Finset M → ℝ, (∀ i, IsValuation (v i) ∧ IsGS (v i)) →
      (¬ ∀ i S, v i S = ∑ x ∈ S, v i {x}) →
      ∃ p : M → ℝ, (∀ x, 0 ≤ p x) ∧
        ∀ i, ∀ S ∈ Demand (v i) p, ∃ A, IsOptimal v A ∧ A i = S

theorem main : H1 → H2 →
    type_of% @OMA.S_finance_gross_substitutes_dynamic_pricing.main := by
  intro h1 h2 M _ _ n hn v hv
  by_cases hn1 : n = 1
  · subst hn1
    exact one_buyer_pricing v
  · have hn2 : 2 ≤ n := by omega
    by_cases hadd : ∀ i S, v i S = ∑ x ∈ S, v i {x}
    · exact h1 M n hn2 v hv hadd
    · exact h2 M n hn2 v hv hadd

end OMA.R_finance_gross_substitutes_dynamic_pricing_R1
