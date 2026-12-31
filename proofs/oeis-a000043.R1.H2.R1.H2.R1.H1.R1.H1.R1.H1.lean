import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a000043.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou

namespace OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

private def powTwoSubOneMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (powTwoSubOneMod b m k ^ 2 * b) % m

private lemma powTwoSubOneMod_eq (b m k : ℕ) :
    powTwoSubOneMod b m k = b ^ (2 ^ k - 1) % m := by
  induction k with
  | zero => simp [powTwoSubOneMod]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hexp : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [powTwoSubOneMod, ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul', ← pow_succ,
      ← hexp]

private lemma fermat_mod_eq (p : ℕ) (hp : 1 ≤ p) :
    ((p - 1) / 2) ^ (2 ^ p - 2) % (2 ^ p - 1) =
      (powTwoSubOneMod ((p - 1) / 2) (2 ^ p - 1) (p - 1)) ^ 2 % (2 ^ p - 1) := by
  rw [powTwoSubOneMod_eq, ← Nat.pow_mod, ← pow_mul']
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by decide)
  have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  have hexp : 2 * (2 ^ (p - 1) - 1) = 2 ^ p - 2 := by omega
  rw [hexp]

private lemma not_fermat_of_ne (p : ℕ) (hp : 2 ≤ p)
    (hne : (powTwoSubOneMod ((p - 1) / 2) (2 ^ p - 1) (p - 1)) ^ 2 % (2 ^ p - 1) ≠ 1)
    (hfermat : ((p - 1) / 2) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) : False := by
  have hm : 1 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    omega
  have h1 : 1 % (2 ^ p - 1) = 1 := Nat.mod_eq_of_lt hm
  have hmod : ((p - 1) / 2) ^ (2 ^ p - 2) % (2 ^ p - 1) = 1 := by
    simpa [Nat.ModEq, h1] using hfermat
  rw [fermat_mod_eq p (by omega)] at hmod
  exact hne hmod

private lemma cases_p (p : ℕ) (hge : 101 ≤ p) (hle : p ≤ 150) (hmod : p % 4 = 3) (hp : p.Prime) :
    p = 103 ∨ p = 107 ∨ p = 127 ∨ p = 131 ∨ p = 139 := by
  have h12 : p = 103 ∨ p = 107 ∨ p = 111 ∨ p = 115 ∨ p = 119 ∨ p = 123 ∨
      p = 127 ∨ p = 131 ∨ p = 135 ∨ p = 139 ∨ p = 143 ∨ p = 147 := by omega
  rcases h12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

end OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp hge hmod _hsq hfermat _hq
  rcases OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.cases_p p hge hle hmod hp with
    rfl | rfl | rfl | rfl | rfl
  · exact False.elim
      (OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.not_fermat_of_ne 103
        (by decide) (by decide +kernel) hfermat)
  · exact lucas_lehmer_sufficiency 107 (by norm_num) (by norm_num)
  · exact lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
  · exact False.elim
      (OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.not_fermat_of_ne 131
        (by decide) (by decide +kernel) hfermat)
  · exact False.elim
      (OMA.P_oeis_a000043_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.not_fermat_of_ne 139
        (by decide) (by decide +kernel) hfermat)
