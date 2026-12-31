import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Finset

private lemma geom_sum_512 (n : ℕ) :
    511 * (∑ s : Fin n, (512 : ℤ) ^ s.val) = (512 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

private lemma coeff_eq_zero_of_sum_zero {n : ℕ} (f : Fin n → ℤ)
    (hf : ∀ s, |f s| ≤ 301) (hsum : ∑ s : Fin n, f s * (512 : ℤ) ^ s.val = 0) :
    ∀ s, f s = 0 := by
  have hind : ∀ i : ℕ, ∀ hi : i < n, f ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let s0 : Fin n := ⟨i, hi⟩
      have hdvd_other : ∀ s : Fin n, s ≠ s0 → ((512 : ℤ) ^ (i + 1)) ∣ (f s * (512 : ℤ) ^ s.val) := by
        intro s hs
        rcases lt_trichotomy s.val i with hlt | heq | hgt
        · have hfz : f s = 0 := by
            have := ih s.val hlt s.isLt
            simpa using this
          simp [hfz]
        · exfalso
          exact hs (Fin.ext heq)
        · have hpow : (512 : ℤ) ^ (i + 1) ∣ (512 : ℤ) ^ s.val :=
            pow_dvd_pow (512 : ℤ) hgt
          exact dvd_mul_of_dvd_right hpow (f s)
      have hsplit : f s0 * (512 : ℤ) ^ i +
          ∑ s ∈ univ.erase s0, f s * (512 : ℤ) ^ s.val = 0 := by
        have hadd := add_sum_erase univ (fun s : Fin n => f s * (512 : ℤ) ^ s.val) (mem_univ s0)
        rw [hsum] at hadd
        exact hadd
      have hdvd_sum : ((512 : ℤ) ^ (i + 1)) ∣ ∑ s ∈ univ.erase s0, f s * (512 : ℤ) ^ s.val := by
        refine dvd_sum fun s hs => hdvd_other s (ne_of_mem_erase hs)
      have hdvd_term : ((512 : ℤ) ^ (i + 1)) ∣ (f s0 * (512 : ℤ) ^ i) := by
        have hneg : f s0 * (512 : ℤ) ^ i = -(∑ s ∈ univ.erase s0, f s * (512 : ℤ) ^ s.val) := by
          linarith
        rw [hneg]
        exact dvd_neg.mpr hdvd_sum
      have hdvd_512 : (512 : ℤ) ∣ f s0 := by
        rcases hdvd_term with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpow_ne : ((512 : ℤ) ^ i) ≠ 0 := by positivity
        have hk' : f s0 * (512 : ℤ) ^ i = (512 * k) * (512 : ℤ) ^ i := by
          rw [hk, pow_succ]
          ring
        exact mul_right_cancel₀ hpow_ne hk'
      rcases hdvd_512 with ⟨k, hk⟩
      have hbd := abs_le.mp (hf s0)
      rw [hk] at hbd
      have hk0 : k = 0 := by omega
      change f s0 = 0
      rw [hk, hk0]
      ring
  intro s
  exact hind s.val s.isLt

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn e he f hf hdvd
  set S : ℤ := ∑ s : Fin n, f s * (512 : ℤ) ^ s.val
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have h512_ge : (512 : ℤ) ≤ (512 : ℤ) ^ n := by
    calc (512 : ℤ) = (512 : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (512 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn_pos
  have habs_le : |S| ≤ 301 * ∑ s : Fin n, (512 : ℤ) ^ s.val := by
    calc |S| ≤ ∑ s : Fin n, |f s * (512 : ℤ) ^ s.val| := abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin n, |f s| * (512 : ℤ) ^ s.val := by
        refine sum_congr rfl fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 512) _)]
      _ ≤ ∑ s : Fin n, 301 * (512 : ℤ) ^ s.val := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hf s) (pow_nonneg (by norm_num : (0 : ℤ) ≤ 512) _)
      _ = 301 * ∑ s : Fin n, (512 : ℤ) ^ s.val := (mul_sum _ _ _).symm
  have hgeom := geom_sum_512 n
  have habs_lt : |S| < (512 : ℤ) ^ n - e := by
    rcases he with rfl | rfl <;> nlinarith
  have hS_zero : S = 0 := by
    rcases hdvd with ⟨k, hk⟩
    have hpos : 0 < (512 : ℤ) ^ n - e := by
      rcases he with rfl | rfl <;> linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hge : (512 : ℤ) ^ n - e ≤ |S| := by
        rw [hk, abs_mul, abs_of_pos hpos]
        exact le_mul_of_one_le_right hpos.le hk1
      linarith
    simp [hk, hk0]
  exact coeff_eq_zero_of_sum_zero f hf hS_zero
