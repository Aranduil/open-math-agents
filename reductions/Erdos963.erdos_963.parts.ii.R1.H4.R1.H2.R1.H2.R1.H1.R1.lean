import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 8 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 8 ≤ d → ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1
