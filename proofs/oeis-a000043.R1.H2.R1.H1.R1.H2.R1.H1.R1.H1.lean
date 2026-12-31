import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a000043.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a000043.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, p ≤ 150 → p.Prime → 31 < p → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →     Nat.Coprime (p - 1) (2 ^ p - 1) →     (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1] → (2 ^ p - 1).Prime

private def powTwoSubOneMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (powTwoSubOneMod b m k ^ 2 * b) % m

private theorem powTwoSubOneMod_modEq (b m : ℕ) :
    ∀ k : ℕ, powTwoSubOneMod b m k ≡ b ^ (2 ^ k - 1) [MOD m]
  | 0 => by
    simpa [powTwoSubOneMod] using Nat.mod_modEq 1 m
  | k + 1 => by
    have ih := powTwoSubOneMod_modEq b m k
    have hpow : (b ^ (2 ^ k - 1)) ^ 2 * b = b ^ (2 ^ (k + 1) - 1) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hstep : powTwoSubOneMod b m k ^ 2 * b ≡ b ^ (2 ^ (k + 1) - 1) [MOD m] := by
      rw [← hpow]
      exact (ih.pow 2).mul_right b
    exact (Nat.mod_modEq _ m).trans hstep

private theorem fermat_res_eq_one (p : ℕ) (hp : 1 < p)
    (hmod : (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) :
    powTwoSubOneMod (p - 1) (2 ^ p - 1) (p - 1) ^ 2 % (2 ^ p - 1) = 1 := by
  have hexp : (2 ^ (p - 1) - 1) * 2 = 2 ^ p - 2 := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    have h2 : 2 ^ p = 2 ^ (p - 1) * 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    omega
  have hsq : ((p - 1) ^ (2 ^ (p - 1) - 1)) ^ 2 = (p - 1) ^ (2 ^ p - 2) := by
    rw [← pow_mul, hexp]
  have h1 : powTwoSubOneMod (p - 1) (2 ^ p - 1) (p - 1) ^ 2 ≡ 1 [MOD 2 ^ p - 1] :=
    ((powTwoSubOneMod_modEq (p - 1) (2 ^ p - 1) (p - 1)).pow 2).trans (hsq ▸ hmod)
  have hm : 1 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hm] using h1

private theorem prime_mersenne_of_sModNat (p : ℕ) (hp : 2 ≤ p)
    (h : LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) = 0) :
    (2 ^ p - 1).Prime := by
  have hp1 : 1 < p := by omega
  apply lucas_lehmer_sufficiency p hp1
  rw [LucasLehmerTest, LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p hp1,
    ← LucasLehmer.norm_num_ext.sModNat_eq_sMod p (p - 2) hp, h]
  simp

private def checkCase (p : ℕ) : Bool :=
  ([2, 3, 5, 7, 11].any (fun d => p % d == 0)) ||
  (if p == 61 || p == 89 || p == 107 || p == 127 then
    LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) == 0
  else
    powTwoSubOneMod (p - 1) (2 ^ p - 1) (p - 1) ^ 2 % (2 ^ p - 1) != 1)

private theorem checkAll_eq_true : (List.range' 32 119).all checkCase = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p hhi hp hlo _ _ hmod
  have hmem : p ∈ List.range' 32 119 :=
    List.mem_range'.mpr ⟨p - 32, by omega, by omega⟩
  have hchk : checkCase p = true :=
    List.all_eq_true.mp checkAll_eq_true p hmem
  have hndiv : ([2, 3, 5, 7, 11].any (fun d => p % d == 0)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨d, hd, hdiv⟩
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;>
      simp at hd <;> omega
  simp only [checkCase, hndiv, Bool.false_or] at hchk
  by_cases hcond : (p == 61 || p == 89 || p == 107 || p == 127) = true
  · rw [if_pos hcond] at hchk
    exact prime_mersenne_of_sModNat p (by omega) (beq_iff_eq.mp hchk)
  · rw [if_neg hcond] at hchk
    have hf := fermat_res_eq_one p (by omega) hmod
    simp [hf] at hchk
