import OMAReductions.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → Summable (fun t : {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
        t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} =>
      ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
        (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2))

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → Summable (fun t : {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
        t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} =>
      ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
        (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2))

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
