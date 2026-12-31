import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H1_R1

-- Step Erdos312.erdos_312.R1.H1.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- Source: uses the greedy lemma of @JoakimMunkhammar in R1.H1.R1
-- (after @LDJAI) and the cutoff in @PythonProgrammer77's reduction.

namespace PrimeBudget

open Finset

/-- The first term of Legendre's formula suffices, even just below a multiple of p. -/
lemma twice_valuation (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    N ≤ 2 * N.factorial.factorization p * p := by
  have hf : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    simpa using (Finset.single_le_sum (f := fun i => N / p ^ i)
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
  have hq : p ≤ (N / p) * p := by
    simpa using Nat.mul_le_mul_right p (Nat.div_pos hpN hp.pos)
  have hr : N % p < p := Nat.mod_lt _ hp.pos
  have hs := Nat.div_add_mod N p
  have hmul := Nat.mul_le_mul_right p hf
  rw [Nat.mul_comm p] at hs
  rw [mul_assoc]
  omega

lemma weighted (N : ℕ) (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ N) :
    ∑ p ∈ S, Real.log p * (p : ℝ)⁻¹ ≤ 2 * Real.log N := by
  let val := fun p => (N.factorial.factorization p : ℝ) * Real.log p
  have hfact : ∑ p ∈ N.factorial.primeFactors, val p = Real.log N.factorial := by
    have hprod : (N.factorial : ℝ) =
        ∏ p ∈ N.factorial.primeFactors, (p : ℝ) ^ N.factorial.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero N)
    rw [hprod, Real.log_prod]
    · simp only [val, Real.log_pow]
    · intro p hp
      have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have sub : S ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨pr, le⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨pr, Nat.dvd_factorial pr.pos le, N.factorial_ne_zero⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by positivity)
  calc
    _ = ∑ p ∈ S, (N : ℝ) * (Real.log p * (p : ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ S, 2 * val p := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨pr, le⟩ := hS p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast pr.pos
      have h : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) :=
        (div_le_iff₀ hp0).mpr (by exact_mod_cast twice_valuation N p pr le)
      simpa only [div_eq_mul_inv, val, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
    _ ≤ 2 * Real.log N.factorial := by
      rw [← hfact, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))) (by norm_num)
    _ ≤ (N : ℝ) * (2 * Real.log N) := by
      have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N : (0 : ℝ) < N.factorial)
        (show (N.factorial : ℝ) ≤ (N : ℝ) ^ N by exact_mod_cast Nat.factorial_le_pow N)
      rw [Real.log_pow] at h
      linarith

lemma mass (A : Multiset ℕ) (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 ≤ L)
    (hp : ∀ p ∈ A, Nat.Prime p ∧ p ≤ N)
    (hm : ∀ p ∈ A, (A.count p : ℝ) ≤ L * Real.log p) :
    (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ L * (2 * Real.log N) := by
  rw [Finset.sum_multiset_map_count]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (weighted N hN A.toFinset (fun p h => hp p (Multiset.mem_toFinset.mp h))) hL)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p h => ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm p (Multiset.mem_toFinset.mp h)) (by positivity)

end PrimeBudget

open OMA.R_Erdos312_erdos_312_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1.H1 := by
  intro L hL K hK A hp hm hsum
  let r := 1 / (16 * L) * K
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  have hr : 0 < r := by unfold r; positivity
  have budget : L * (2 * r) = K / 8 := by
    unfold r
    field_simp
    ring
  by_cases hsmall : r ≤ 1 / 2
  · refine greedy A (Real.exp (-r)) (Real.exp_pos _) ?_ 1 zero_le_one (hK.trans hsum).le
    intro p h
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) htwo).trans
      (by linarith [Real.add_one_le_exp (-r)])
  -- Discard denominators up to exp(r). Their total contribution is at most K/8.
  let X := Real.exp r
  let B := A.filter (fun p : ℕ => (p : ℝ) ≤ X)
  let C := A.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X)
  have xb : 1 ≤ X := Real.one_le_exp_iff.mpr hr.le
  have hN : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr xb
  have small : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ K / 8 := by
    rw [← budget]
    apply (PrimeBudget.mass B ⌊X⌋₊ hN L hL0.le ?_ ?_).trans
    · have hl := Real.log_le_log (by exact_mod_cast hN : (0 : ℝ) < ⌊X⌋₊)
        (Nat.floor_le (zero_le_one.trans xb))
      rw [show Real.log X = r from Real.log_exp _] at hl
      exact mul_le_mul_of_nonneg_left (by linarith) hL0.le
    · intro p h
      obtain ⟨ha,hx⟩ := Multiset.mem_filter.mp h
      exact ⟨hp p ha, Nat.le_floor hx⟩
    · intro p h
      have hsub : B ≤ A := Multiset.filter_le _ _
      exact (Nat.cast_le.mpr (Multiset.count_le_of_le p hsub)).trans
        (hm p (Multiset.mem_of_le hsub h))
  have enough : 1 ≤ (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
    have split : B + C = A := Multiset.filter_add_not _ _
    rw [← split, mass_add] at hsum
    have : 1 < L * (2 * r) :=
      lt_of_lt_of_le (by linarith : 1 < 2 * r) (le_mul_of_one_le_left (by positivity) hL)
    linarith
  have coins : ∀ p ∈ C, (p : ℝ)⁻¹ ≤ Real.exp (-r) := by
    intro p h
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos r) (le_of_not_ge (Multiset.mem_filter.mp h).2)
  obtain ⟨S, hs, bounds⟩ := greedy C (Real.exp (-r)) (Real.exp_pos _) coins 1 zero_le_one enough
  exact ⟨S, hs.trans (Multiset.filter_le _ _), bounds⟩
