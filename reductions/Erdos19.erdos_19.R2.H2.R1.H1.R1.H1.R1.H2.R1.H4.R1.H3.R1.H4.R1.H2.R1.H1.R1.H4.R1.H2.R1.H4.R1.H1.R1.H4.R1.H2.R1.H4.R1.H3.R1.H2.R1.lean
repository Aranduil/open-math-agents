import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-! Split the finite cells of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2. -/

open private B13Diff.cm01_diff from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

def H1 : Prop := ∀ t ∈ ([(2, 4, 1, 2), (2, 16, 2, 1), (4, 5, 1, 1), (4, 8, 2, 1), (4, 9, 0, 0), (4, 9, 2, 1), (4, 16, 2, 1), (4, 17, 2, 1), (4, 17, 2, 2), (4, 25, 0, 0)] ++ [(2, 1, 1, 0), (2, 5, 0, 0), (2, 5, 2, 2), (2, 17, 1, 0), (2, 17, 2, 2), (2, 20, 1, 0), (2, 21, 2, 0), (4, 4, 0, 1), (4, 4, 1, 1), (4, 4, 2, 0), (4, 4, 2, 1), (4, 9, 0, 2), (4, 9, 1, 1), (4, 16, 0, 2), (4, 17, 0, 0), (4, 21, 2, 0), (4, 24, 1, 2), (4, 25, 2, 1)] ++ [(2, 1, 0, 1), (2, 1, 2, 1), (2, 4, 0, 0), (2, 4, 2, 0), (2, 5, 2, 0), (2, 16, 1, 1), (2, 16, 1, 2), (2, 21, 2, 1), (4, 5, 1, 2), (4, 5, 2, 1), (4, 8, 1, 0), (4, 16, 0, 1), (4, 17, 0, 2), (4, 17, 1, 1), (4, 21, 1, 2), (4, 24, 0, 0), (4, 24, 0, 2), (4, 24, 1, 1), (4, 25, 0, 2)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false
def H2 : Prop := ∀ t ∈ ([(2, 1, 0, 0), (2, 16, 2, 2), (2, 17, 0, 1), (2, 20, 2, 0), (2, 20, 2, 2), (4, 4, 2, 2), (4, 5, 2, 0), (4, 9, 2, 2), (4, 16, 0, 0), (4, 16, 1, 1), (4, 16, 2, 2), (4, 17, 0, 1), (4, 20, 0, 1), (4, 20, 1, 1), (4, 20, 2, 1), (4, 24, 2, 2), (4, 25, 1, 1)] ++ [(2, 4, 0, 1), (2, 17, 0, 2), (2, 17, 1, 1), (2, 20, 2, 1), (2, 21, 0, 1), (2, 21, 0, 2), (4, 4, 0, 2), (4, 8, 0, 0), (4, 8, 0, 2), (4, 9, 0, 1), (4, 20, 0, 0), (4, 20, 0, 2), (4, 20, 1, 2), (4, 21, 0, 2), (4, 21, 2, 2), (4, 24, 2, 0), (4, 25, 1, 0), (4, 25, 1, 2)] ++ [(2, 1, 1, 1), (2, 1, 2, 0), (2, 5, 1, 0), (2, 16, 0, 2), (2, 16, 1, 0), (2, 20, 0, 0), (2, 20, 1, 1), (4, 5, 0, 0), (4, 5, 0, 1), (4, 5, 2, 2), (4, 8, 1, 2), (4, 9, 1, 2), (4, 17, 1, 0), (4, 17, 2, 0), (4, 20, 2, 2), (4, 21, 0, 0), (4, 21, 2, 1), (4, 24, 0, 1), (4, 24, 2, 1)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false
def H3 : Prop := ∀ t ∈ ([(2, 1, 2, 2), (2, 4, 1, 0), (2, 5, 0, 1), (2, 5, 1, 1), (2, 5, 2, 1), (2, 16, 0, 0), (2, 17, 2, 1), (2, 20, 0, 1), (2, 21, 1, 1), (4, 4, 0, 0), (4, 4, 1, 0), (4, 4, 1, 2), (4, 5, 1, 0), (4, 9, 2, 0), (4, 16, 1, 2), (4, 21, 0, 1)] ++ [(2, 1, 0, 2), (2, 4, 2, 2), (2, 5, 0, 2), (2, 17, 0, 0), (2, 17, 1, 2), (2, 17, 2, 0), (2, 20, 1, 2), (2, 21, 0, 0), (2, 21, 1, 0), (2, 21, 1, 2), (2, 21, 2, 2), (4, 5, 0, 2), (4, 8, 0, 1), (4, 8, 1, 1), (4, 9, 1, 0), (4, 20, 1, 0), (4, 21, 1, 0)] ++ [(2, 1, 1, 2), (2, 4, 0, 2), (2, 4, 1, 1), (2, 4, 2, 1), (2, 5, 1, 2), (2, 16, 0, 1), (2, 16, 2, 0), (2, 20, 0, 2), (4, 8, 2, 0), (4, 8, 2, 2), (4, 16, 1, 0), (4, 16, 2, 0), (4, 17, 1, 2), (4, 20, 2, 0), (4, 21, 1, 1), (4, 24, 1, 0), (4, 25, 0, 1), (4, 25, 2, 0), (4, 25, 2, 2)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3
  have g2 : ∀ m1 p0 p1, (m1 = 1 ∨ m1 = 4 ∨ m1 = 5 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21) → p0 <= 2 → p1 <= 2 → B13Diff.cm01_diff 2 m1 p0 p1 = false := by
    intro m1 p0 p1 h a b
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (2, 1, 0, 0) (by decide)
      · exact h1 (2, 1, 0, 1) (by decide)
      · exact h3 (2, 1, 0, 2) (by decide)
      · exact h1 (2, 1, 1, 0) (by decide)
      · exact h2 (2, 1, 1, 1) (by decide)
      · exact h3 (2, 1, 1, 2) (by decide)
      · exact h2 (2, 1, 2, 0) (by decide)
      · exact h1 (2, 1, 2, 1) (by decide)
      · exact h3 (2, 1, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (2, 4, 0, 0) (by decide)
      · exact h2 (2, 4, 0, 1) (by decide)
      · exact h3 (2, 4, 0, 2) (by decide)
      · exact h3 (2, 4, 1, 0) (by decide)
      · exact h3 (2, 4, 1, 1) (by decide)
      · exact h1 (2, 4, 1, 2) (by decide)
      · exact h1 (2, 4, 2, 0) (by decide)
      · exact h3 (2, 4, 2, 1) (by decide)
      · exact h3 (2, 4, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (2, 5, 0, 0) (by decide)
      · exact h3 (2, 5, 0, 1) (by decide)
      · exact h3 (2, 5, 0, 2) (by decide)
      · exact h2 (2, 5, 1, 0) (by decide)
      · exact h3 (2, 5, 1, 1) (by decide)
      · exact h3 (2, 5, 1, 2) (by decide)
      · exact h1 (2, 5, 2, 0) (by decide)
      · exact h3 (2, 5, 2, 1) (by decide)
      · exact h1 (2, 5, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h3 (2, 16, 0, 0) (by decide)
      · exact h3 (2, 16, 0, 1) (by decide)
      · exact h2 (2, 16, 0, 2) (by decide)
      · exact h2 (2, 16, 1, 0) (by decide)
      · exact h1 (2, 16, 1, 1) (by decide)
      · exact h1 (2, 16, 1, 2) (by decide)
      · exact h3 (2, 16, 2, 0) (by decide)
      · exact h1 (2, 16, 2, 1) (by decide)
      · exact h2 (2, 16, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h3 (2, 17, 0, 0) (by decide)
      · exact h2 (2, 17, 0, 1) (by decide)
      · exact h2 (2, 17, 0, 2) (by decide)
      · exact h1 (2, 17, 1, 0) (by decide)
      · exact h2 (2, 17, 1, 1) (by decide)
      · exact h3 (2, 17, 1, 2) (by decide)
      · exact h3 (2, 17, 2, 0) (by decide)
      · exact h3 (2, 17, 2, 1) (by decide)
      · exact h1 (2, 17, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (2, 20, 0, 0) (by decide)
      · exact h3 (2, 20, 0, 1) (by decide)
      · exact h3 (2, 20, 0, 2) (by decide)
      · exact h1 (2, 20, 1, 0) (by decide)
      · exact h2 (2, 20, 1, 1) (by decide)
      · exact h3 (2, 20, 1, 2) (by decide)
      · exact h2 (2, 20, 2, 0) (by decide)
      · exact h2 (2, 20, 2, 1) (by decide)
      · exact h2 (2, 20, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h3 (2, 21, 0, 0) (by decide)
      · exact h2 (2, 21, 0, 1) (by decide)
      · exact h2 (2, 21, 0, 2) (by decide)
      · exact h3 (2, 21, 1, 0) (by decide)
      · exact h3 (2, 21, 1, 1) (by decide)
      · exact h3 (2, 21, 1, 2) (by decide)
      · exact h1 (2, 21, 2, 0) (by decide)
      · exact h1 (2, 21, 2, 1) (by decide)
      · exact h3 (2, 21, 2, 2) (by decide)
  have g4 : ∀ m1 p0 p1, (m1 = 4 ∨ m1 = 5 ∨ m1 = 8 ∨ m1 = 9 ∨ m1 = 16 ∨ m1 = 17 ∨ m1 = 20 ∨ m1 = 21 ∨ m1 = 24 ∨ m1 = 25) → p0 <= 2 → p1 <= 2 → B13Diff.cm01_diff 4 m1 p0 p1 = false := by
    intro m1 p0 p1 h a b
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · interval_cases p0 <;> interval_cases p1
      · exact h3 (4, 4, 0, 0) (by decide)
      · exact h1 (4, 4, 0, 1) (by decide)
      · exact h2 (4, 4, 0, 2) (by decide)
      · exact h3 (4, 4, 1, 0) (by decide)
      · exact h1 (4, 4, 1, 1) (by decide)
      · exact h3 (4, 4, 1, 2) (by decide)
      · exact h1 (4, 4, 2, 0) (by decide)
      · exact h1 (4, 4, 2, 1) (by decide)
      · exact h2 (4, 4, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (4, 5, 0, 0) (by decide)
      · exact h2 (4, 5, 0, 1) (by decide)
      · exact h3 (4, 5, 0, 2) (by decide)
      · exact h3 (4, 5, 1, 0) (by decide)
      · exact h1 (4, 5, 1, 1) (by decide)
      · exact h1 (4, 5, 1, 2) (by decide)
      · exact h2 (4, 5, 2, 0) (by decide)
      · exact h1 (4, 5, 2, 1) (by decide)
      · exact h2 (4, 5, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (4, 8, 0, 0) (by decide)
      · exact h3 (4, 8, 0, 1) (by decide)
      · exact h2 (4, 8, 0, 2) (by decide)
      · exact h1 (4, 8, 1, 0) (by decide)
      · exact h3 (4, 8, 1, 1) (by decide)
      · exact h2 (4, 8, 1, 2) (by decide)
      · exact h3 (4, 8, 2, 0) (by decide)
      · exact h1 (4, 8, 2, 1) (by decide)
      · exact h3 (4, 8, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (4, 9, 0, 0) (by decide)
      · exact h2 (4, 9, 0, 1) (by decide)
      · exact h1 (4, 9, 0, 2) (by decide)
      · exact h3 (4, 9, 1, 0) (by decide)
      · exact h1 (4, 9, 1, 1) (by decide)
      · exact h2 (4, 9, 1, 2) (by decide)
      · exact h3 (4, 9, 2, 0) (by decide)
      · exact h1 (4, 9, 2, 1) (by decide)
      · exact h2 (4, 9, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (4, 16, 0, 0) (by decide)
      · exact h1 (4, 16, 0, 1) (by decide)
      · exact h1 (4, 16, 0, 2) (by decide)
      · exact h3 (4, 16, 1, 0) (by decide)
      · exact h2 (4, 16, 1, 1) (by decide)
      · exact h3 (4, 16, 1, 2) (by decide)
      · exact h3 (4, 16, 2, 0) (by decide)
      · exact h1 (4, 16, 2, 1) (by decide)
      · exact h2 (4, 16, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (4, 17, 0, 0) (by decide)
      · exact h2 (4, 17, 0, 1) (by decide)
      · exact h1 (4, 17, 0, 2) (by decide)
      · exact h2 (4, 17, 1, 0) (by decide)
      · exact h1 (4, 17, 1, 1) (by decide)
      · exact h3 (4, 17, 1, 2) (by decide)
      · exact h2 (4, 17, 2, 0) (by decide)
      · exact h1 (4, 17, 2, 1) (by decide)
      · exact h1 (4, 17, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (4, 20, 0, 0) (by decide)
      · exact h2 (4, 20, 0, 1) (by decide)
      · exact h2 (4, 20, 0, 2) (by decide)
      · exact h3 (4, 20, 1, 0) (by decide)
      · exact h2 (4, 20, 1, 1) (by decide)
      · exact h2 (4, 20, 1, 2) (by decide)
      · exact h3 (4, 20, 2, 0) (by decide)
      · exact h2 (4, 20, 2, 1) (by decide)
      · exact h2 (4, 20, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h2 (4, 21, 0, 0) (by decide)
      · exact h3 (4, 21, 0, 1) (by decide)
      · exact h2 (4, 21, 0, 2) (by decide)
      · exact h3 (4, 21, 1, 0) (by decide)
      · exact h3 (4, 21, 1, 1) (by decide)
      · exact h1 (4, 21, 1, 2) (by decide)
      · exact h1 (4, 21, 2, 0) (by decide)
      · exact h2 (4, 21, 2, 1) (by decide)
      · exact h2 (4, 21, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (4, 24, 0, 0) (by decide)
      · exact h2 (4, 24, 0, 1) (by decide)
      · exact h1 (4, 24, 0, 2) (by decide)
      · exact h3 (4, 24, 1, 0) (by decide)
      · exact h1 (4, 24, 1, 1) (by decide)
      · exact h1 (4, 24, 1, 2) (by decide)
      · exact h2 (4, 24, 2, 0) (by decide)
      · exact h2 (4, 24, 2, 1) (by decide)
      · exact h2 (4, 24, 2, 2) (by decide)
    · interval_cases p0 <;> interval_cases p1
      · exact h1 (4, 25, 0, 0) (by decide)
      · exact h3 (4, 25, 0, 1) (by decide)
      · exact h1 (4, 25, 0, 2) (by decide)
      · exact h2 (4, 25, 1, 0) (by decide)
      · exact h2 (4, 25, 1, 1) (by decide)
      · exact h2 (4, 25, 1, 2) (by decide)
      · exact h3 (4, 25, 2, 0) (by decide)
      · exact h1 (4, 25, 2, 1) (by decide)
      · exact h3 (4, 25, 2, 2) (by decide)
  exact ⟨g2, g4⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
