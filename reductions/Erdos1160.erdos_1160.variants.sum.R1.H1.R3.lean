import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
Third reduction of Erdos1160.erdos_1160.variants.sum.R1.H1:
  sum_{1 <= n < 2^m} g(n) <= 2 * sum_{k < m} g(2^k)  eventually.

We first extract the exact contribution of 2-power orders n = 2^k (k < m), which equals
sum_{k < m} g(2^k), leaving only non-2-power orders n in [1, 2^m). We then partition
non-2-power orders by their 2-adic valuation n.factorization 2:

* H1 (low 2-valuation regime, 4 * v_2(n) <= 3 * m): includes all odd orders and every
  order with largest prime-power exponent mu(n) <= 3m/4, leaving an exponential gap
  against g(2^(m-1)) via Higman-Pyber bounds.
* H2 (high 2-valuation regime, 3 * m < 4 * v_2(n)): near-2-power orders n = 2^a * b
  with a > 3m/4 and odd cofactor b >= 3, b < 2^(m/4).
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3

open Erdos1160

/-- Non-2-power orders below 2^m with 2-adic valuation at most 3m/4 contribute at most
half of the cumulative 2-group count. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
      (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 4 * n.factorization 2 ≤ 3 * m), g n)
    ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- Non-2-power orders below 2^m with 2-adic valuation greater than 3m/4 contribute at most
half of the cumulative 2-group count. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
      (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2), g n)
    ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The powers of 2 inside Finset.Ico 1 (2^m) are precisely the image of Finset.range m
under k ↦ 2^k. -/
lemma filter_two_pow_eq_image (m : ℕ) :
    (Finset.Ico 1 (2 ^ m)).filter (fun n => ∃ k < m, n = 2 ^ k)
      = (Finset.range m).image (fun k => 2 ^ k) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨Nat.one_le_two_pow, Nat.pow_lt_pow_right (by norm_num) hk⟩, k, hk, rfl⟩

/-- The sum of g over 2-power orders below 2^m equals sum_{k < m} g(2^k). -/
lemma sum_two_pow (m : ℕ) :
    (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter (fun n => ∃ k < m, n = 2 ^ k), g n)
      = ∑ k ∈ Finset.range m, g (2 ^ k) := by
  rw [filter_two_pow_eq_image, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.pow_right_injective (by norm_num) hab

/-- Every order in [1, 2^m) is either a power of 2, a non-2-power with 4 * v_2(n) <= 3m,
or a non-2-power with 3m < 4 * v_2(n). -/
lemma sum_Ico_partition (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 ^ m), g n)
      = (∑ k ∈ Finset.range m, g (2 ^ k))
        + (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
            (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 4 * n.factorization 2 ≤ 3 * m), g n)
        + (∑ n ∈ (Finset.Ico 1 (2 ^ m)).filter
            (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2), g n) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not
    (Finset.Ico 1 (2 ^ m)) (fun n => ∃ k < m, n = 2 ^ k) g).symm
  rw [sum_two_pow] at h1
  have hnot :
      (Finset.Ico 1 (2 ^ m)).filter (fun n => ¬ ∃ k < m, n = 2 ^ k)
        = (Finset.Ico 1 (2 ^ m)).filter (fun n => ∀ k < m, n ≠ 2 ^ k) := by
    ext n
    simp
  rw [hnot] at h1
  have h2 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.Ico 1 (2 ^ m)).filter (fun n => ∀ k < m, n ≠ 2 ^ k))
    (fun n => 4 * n.factorization 2 ≤ 3 * m) g).symm
  have hlow :
      ((Finset.Ico 1 (2 ^ m)).filter (fun n => ∀ k < m, n ≠ 2 ^ k)).filter
          (fun n => 4 * n.factorization 2 ≤ 3 * m)
        = (Finset.Ico 1 (2 ^ m)).filter
            (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 4 * n.factorization 2 ≤ 3 * m) := by
    rw [Finset.filter_filter]
  have hhigh :
      ((Finset.Ico 1 (2 ^ m)).filter (fun n => ∀ k < m, n ≠ 2 ^ k)).filter
          (fun n => ¬ 4 * n.factorization 2 ≤ 3 * m)
        = (Finset.Ico 1 (2 ^ m)).filter
            (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2) := by
    rw [Finset.filter_filter]
    ext n
    simp [Nat.not_le]
  rw [hlow, hhigh] at h2
  rw [h1, h2, Nat.add_assoc]

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1.H1
  filter_upwards [h1, h2] with m hm1 hm2
  rw [sum_Ico_partition m]
  omega

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3
