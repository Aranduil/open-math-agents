import OMAReductions.R_Erdos644_erdos_644_parts_i_R2_H1_R1_H2_R1

/-!
Bisect H1 band (301, 602] at m = 451.
-/

namespace OMA.R_Erdos644_erdos_644_parts_i_R2_H1_R1_H2_R1_H1_R1

open Filter Asymptotics Finset

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 451 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

def H2 : Prop :=
  ∀ m : ℕ, 451 < m → m ≤ 602 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset (Fin n)), E ⊆ F → E.card ≤ 7 →
        ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      (∀ e ∈ F, ∀ g ∈ F, ¬ Disjoint e g) →
      ∃ T : Finset (Fin n), 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 451
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos644_erdos_644_parts_i_R2_H1_R1_H2_R1_H1_R1
