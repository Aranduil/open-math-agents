import OMAReductions.R_oeis_a354717_R1_H2_R2_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at D = 450.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ D : ℕ, 300 < D → D ≤ 450 → ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∃ S : Finset ℕ, Nat.sqrt p + 3 < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p < q ∧ D*q < (D+1)*p

variable {a : ℕ → ℕ} {i j k l r t p q c b D B : ℕ}

def H2 : Prop :=
  ∀ D : ℕ, 450 < D → D ≤ 600 → ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∃ S : Finset ℕ, Nat.sqrt p + 3 < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p < q ∧ D*q < (D+1)*p

variable {a : ℕ → ℕ} {i j k l r t p q c b D B : ℕ}

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 D hlo hhi
  by_cases h : D ≤ 450
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H3_R1_H2_R1_H1_R1
