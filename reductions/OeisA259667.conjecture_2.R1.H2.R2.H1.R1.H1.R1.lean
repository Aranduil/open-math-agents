import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1
import Mathlib.Tactic

/-!
# Reduction of `OeisA259667.conjecture_2.R1.H2.R2.H1.R1.H1`

The target is split by the two residue classes left open by the lowest
ternary digits (`j % 9 = 1` or `j % 9 = 4`) after discarding every instance in
which the next three 46-trit blocks above the two tested blocks already contain
a digit `2`.  Thus the hypotheses concern only branches whose first 230
ternary digits all avoid `2`.
-/

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  let k : ℕ := 45
  let M := 3 ^ (k + 1)
  ∀ r y : ℕ, r < 3 ^ k → ¬ 3 ∣ r → y < M →
    2 ∉ Nat.digits 3 (4 ^ r % M) → 2 ∉ Nat.digits 3 y →
    let B := 4 ^ r * (4 ^ (3 ^ k) / M)
    let q := ((y + M - (4 ^ r / M) % M) * B ^ (Nat.totient M - 1)) % M
    let j := r + 3 ^ k * q
    3 ^ 45 < j → j % 9 = 1 →
    2 ∉ Nat.digits 3 ((4 ^ j / M / M) % 3 ^ (3 * (k + 1))) →
    2 ∈ Nat.digits 3 (4 ^ j / M / M)

def H2 : Prop :=
  let k : ℕ := 45
  let M := 3 ^ (k + 1)
  ∀ r y : ℕ, r < 3 ^ k → ¬ 3 ∣ r → y < M →
    2 ∉ Nat.digits 3 (4 ^ r % M) → 2 ∉ Nat.digits 3 y →
    let B := 4 ^ r * (4 ^ (3 ^ k) / M)
    let q := ((y + M - (4 ^ r / M) % M) * B ^ (Nat.totient M - 1)) % M
    let j := r + 3 ^ k * q
    3 ^ 45 < j → j % 9 = 4 →
    2 ∉ Nat.digits 3 ((4 ^ j / M / M) % 3 ^ (3 * (k + 1))) →
    2 ∈ Nat.digits 3 (4 ^ j / M / M)

lemma mem_of_low_mod {n k : ℕ}
    (h : 2 ∈ Nat.digits 3 (n % 3 ^ k)) :
    2 ∈ Nat.digits 3 n :=
  (OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1.blocks n k).mpr (Or.inl h)

lemma low_clean_mod9 {r : ℕ} (hr3 : ¬ 3 ∣ r)
    (hlow : 2 ∉ Nat.digits 3 (4 ^ r % 3 ^ 46)) :
    r % 9 = 1 ∨ r % 9 = 4 := by
  have hper : 4 ^ r % 27 = 4 ^ (r % 9) % 27 := by
    have h9 : 4 ^ 9 % 27 = 1 := by norm_num
    have hr : r = 9 * (r / 9) + r % 9 := by omega
    conv_lhs => rw [hr, pow_add, pow_mul]
    rw [Nat.mul_mod]
    have hpow : (4 ^ 9) ^ (r / 9) % 27 = 1 := by
      rw [Nat.pow_mod, h9]
      simp
    rw [hpow, one_mul, Nat.mod_mod]
  have h27 : ((4 ^ r % 3 ^ 46) % 27) = 4 ^ r % 27 := by
    have hdvd : 27 ∣ 3 ^ 46 := by
      have h := pow_dvd_pow 3 (by norm_num : 3 ≤ 46)
      exact h
    exact Nat.mod_mod_of_dvd (4 ^ r) hdvd
  have hr3mod : r % 3 ≠ 0 := by
    intro h
    exact hr3 (Nat.dvd_of_mod_eq_zero h)
  have hmodrel : (r % 9) % 3 = r % 3 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 9)]
  have hlt : r % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have dirty_of : ∀ c : ℕ, r % 9 = c → 2 ∈ Nat.digits 3 (4 ^ c % 27) → False := by
    intro c hc hbadc
    apply hlow
    have hbad : 2 ∈ Nat.digits 3 (4 ^ r % 27) := by
      rw [hper, hc]
      exact hbadc
    apply (OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1.blocks (4 ^ r % 3 ^ 46) 3).mpr
    left
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num, h27]
    exact hbad
  have hne2 : r % 9 ≠ 2 := fun h => (dirty_of 2 h (by norm_num)).elim
  have hne5 : r % 9 ≠ 5 := fun h => (dirty_of 5 h (by norm_num)).elim
  have hne7 : r % 9 ≠ 7 := fun h => (dirty_of 7 h (by norm_num)).elim
  have hne8 : r % 9 ≠ 8 := fun h => (dirty_of 8 h (by norm_num)).elim
  omega

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 r y hr hr3 hy hlow hyclean
  dsimp only
  intro hj
  let k : ℕ := 45
  let M : ℕ := 3 ^ (k + 1)
  let B := 4 ^ r * (4 ^ (3 ^ k) / M)
  let q := ((y + M - (4 ^ r / M) % M) * B ^ (Nat.totient M - 1)) % M
  let j := r + 3 ^ k * q
  let Q := 4 ^ j / M / M
  change 2 ∈ Nat.digits 3 Q
  by_cases hseen : 2 ∈ Nat.digits 3 (Q % 3 ^ (3 * (k + 1)))
  · exact mem_of_low_mod hseen
  · have hmod9 := low_clean_mod9 hr3 hlow
    have hj9 : j % 9 = r % 9 := by
      have hpow9 : 9 ∣ 3 ^ k := by
        have hk : 2 ≤ k := by dsimp only [k]; norm_num
        have h := pow_dvd_pow 3 hk
        simpa using h
      have hzero : (3 ^ k * q) % 9 = 0 :=
        Nat.mod_eq_zero_of_dvd (hpow9.mul_right q)
      dsimp only [j]
      rw [Nat.add_mod, hzero, add_zero, Nat.mod_mod]
    rcases hmod9 with h1r | h4r
    · have hj1 : j % 9 = 1 := by rw [hj9, h1r]
      have hh := h1 r y hr hr3 hy hlow hyclean hj
      exact hh hj1 hseen
    · have hj4 : j % 9 = 4 := by rw [hj9, h4r]
      have hh := h2 r y hr hr3 hy hlow hyclean hj
      exact hh hj4 hseen

end OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1_H1_R1
