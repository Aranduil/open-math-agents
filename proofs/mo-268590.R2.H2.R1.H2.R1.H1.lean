import OMAReductions.R_mo_268590_R2_H2_R1_H2_R1

-- Step mo-268590.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-268590.R2.H2.R1.H2.R1
-- Credit: @sdphadke

instance (b N : ℕ) : Decidable (OMA.S_mo_268590.NontrivPalindrome b N) := by
  unfold OMA.S_mo_268590.NontrivPalindrome
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
open OMA.S_mo_268590 in
theorem OMA.solution : OMA.R_mo_268590_R2_H2_R1_H2_R1.H1 := by
  intro N b hN hb _h3 hlt _h2 _h9
  -- b ≤ 6: otherwise L := (digits b N).length ≥ 4 and b^L ≤ b*N forces b^3 ≤ 300 < 7^3.
  have hb6 : b ≤ 6 := by
    by_contra hgt
    have hgt : 6 < b := Nat.lt_of_not_le hgt
    have hN0 : N ≠ 0 := by
      rintro rfl
      simp at hlt
    have hL : 4 ≤ (Nat.digits b N).length := by omega
    have hpow := Nat.base_pow_length_digits_le b N (by omega) hN0
    have h1 : b ^ 4 ≤ b ^ (Nat.digits b N).length :=
      Nat.pow_le_pow_right (by omega) hL
    have h2 : b ^ 4 ≤ b * 300 :=
      le_trans h1 (le_trans hpow (Nat.mul_le_mul_left b hN))
    have h3 : b ^ 3 ≤ 300 := by
      have h2' : b * b ^ 3 ≤ b * 300 := by
        have : b ^ 4 = b * b ^ 3 := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h2' (by omega)
    have h4 : 7 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hgt 3
    norm_num at h4
    omega
  -- Finite check: b ∈ [2, 6], N ≤ 300.
  have hfin : ∀ n ∈ Finset.range 301, ∀ c ∈ Finset.Icc 2 6,
      ¬ ∀ i < 4, NontrivPalindrome (c + i) n := by decide
  exact hfin N (Finset.mem_range.mpr (by omega)) b (Finset.mem_Icc.mpr ⟨hb, hb6⟩)
