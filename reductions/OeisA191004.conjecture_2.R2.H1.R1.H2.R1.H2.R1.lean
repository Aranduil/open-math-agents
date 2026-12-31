import OMAReductions.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1

/-!
Refine H2 at m = 1456.
-/

namespace OMA.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 728 < m → m ≤ 1456 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ((Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

def H2 : Prop :=
  ∀ m : ℕ, 1456 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ((Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1456
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1_H2_R1
