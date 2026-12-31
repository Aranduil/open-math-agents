import OMAReductions.R_mo_38356_R1_H2_R1

/-!
Bisect H1 band [2, 302] at B = 152.
-/

namespace OMA.R_mo_38356_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, 2 ≤ B → B ≤ 152 → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

def H2 : Prop :=
  ∀ B : ℕ, 152 < B → B ≤ 302 → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

theorem main : H1 → H2 → OMA.R_mo_38356_R1_H2_R1.H1 := by
  intro h1 h2 B hlo hhi
  by_cases h : B ≤ 152
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_38356_R1_H2_R1_H1_R1
