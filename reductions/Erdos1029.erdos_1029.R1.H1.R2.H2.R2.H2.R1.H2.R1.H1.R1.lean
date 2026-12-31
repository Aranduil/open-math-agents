import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at a = 453.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ a : ℕ, 302 < a → a ≤ 453 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

def H2 : Prop :=
  ∀ a : ℕ, 453 < a → a ≤ 604 → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 a hlo hhi
  by_cases h : a ≤ 453
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
