import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R3_H1_R1
import Mathlib.NumberTheory.Primorial

-- Credit: @laurilehtinen
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b777c5ce0838cdbe8c3adbb0b8e8794851efb2bb/proofs/Erdos977.erdos_977.variants.factorial.R3.H1.R1.H2.lean

/-!
# Proof of `Erdos977.erdos_977.variants.factorial.R3.H1.R1.H2`

Applies the abc conjecture at `ε = 1/2` to the pairwise coprime triple `(1, n!, n! + 1)`.
Since every prime dividing `n!` is at most `n`, `rad(n!) ∣ primorial n`, so
`rad(1 * n! * (n! + 1)) ≤ primorial n * rad(n! + 1)`. Squaring gives
`c^2 ≤ ⌈(max K 1)^2⌉₊ * (primorial n * rad(c))^3`, and `factorial_estimate` closes `H1`.
-/

open Finset Nat

private lemma rad_factorial_dvd_primorial (n : ℕ) :
    ∏ p ∈ n.factorial.primeFactors, p ∣ primorial n := by
  unfold primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpr.dvd_factorial.mp hdvd)), hpr⟩

private lemma rad_triple_le (n : ℕ) :
    ∏ p ∈ (1 * n.factorial * (n.factorial + 1)).primeFactors, p ≤
      primorial n * ∏ p ∈ (n.factorial + 1).primeFactors, p := by
  rw [one_mul]
  have hcop : n.factorial.Coprime (n.factorial + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdisj : Disjoint n.factorial.primeFactors (n.factorial + 1).primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  rw [Nat.primeFactors_mul (Nat.factorial_pos n).ne' (Nat.succ_ne_zero _),
    Finset.prod_union hdisj]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (primorial_pos n) (rad_factorial_dvd_primorial n))

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_factorial_R3_H1_R1.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  let K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℕ := ⌈K' ^ 2⌉₊
  refine OMA.R_Erdos977_erdos_977_variants_factorial_R3.factorial_estimate C ?_
  intro n
  set c : ℕ := n.factorial + 1
  have hc_pos : 0 < c := Nat.succ_pos _
  have hcop_fc : n.factorial.Coprime c := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpair : ({1, n.factorial, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact Nat.coprime_one_left _
            | exact Nat.coprime_one_right _ | exact hcop_fc | exact hcop_fc.symm
  have hbd := hK 1 n.factorial c one_pos (Nat.factorial_pos n) hc_pos hpair (by dsimp [c]; omega)
  set r : ℕ := ∏ p ∈ (1 * n.factorial * c).primeFactors, p
  set R : ℕ := primorial n * ∏ p ∈ c.primeFactors, p
  have hr_le : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_triple_le n
  have hbd'' : (c : ℝ) ≤ K' * (R : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    exact hbd.le.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (by positivity) hr_le (by norm_num)) (by positivity) hK'_pos.le)
  have hsq : (c : ℝ) ^ 2 ≤ K' ^ 2 * (R : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ c by positivity) hbd'' 2
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (show (0 : ℝ) ≤ R by positivity)] at hpow
    norm_num at hpow
    exact hpow
  have hreal := hsq.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (K' ^ 2)) (by positivity))
  exact_mod_cast hreal
