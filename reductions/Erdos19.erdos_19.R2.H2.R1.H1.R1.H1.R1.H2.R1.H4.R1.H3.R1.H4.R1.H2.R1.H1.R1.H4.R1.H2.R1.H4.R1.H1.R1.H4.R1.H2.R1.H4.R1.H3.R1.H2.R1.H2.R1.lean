import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-! Split the finite cells of Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2. -/

open private B13Diff.cm01_diff from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop := ∀ t ∈ ([(2, 1, 0, 0), (2, 16, 2, 2), (2, 17, 0, 1), (2, 20, 2, 0), (2, 20, 2, 2), (4, 4, 2, 2), (4, 5, 2, 0), (4, 9, 2, 2), (4, 16, 0, 0), (4, 16, 1, 1), (4, 16, 2, 2), (4, 17, 0, 1), (4, 20, 0, 1), (4, 20, 1, 1), (4, 20, 2, 1), (4, 24, 2, 2), (4, 25, 1, 1)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false
def H2 : Prop := ∀ t ∈ ([(2, 4, 0, 1), (2, 17, 0, 2), (2, 17, 1, 1), (2, 20, 2, 1), (2, 21, 0, 1), (2, 21, 0, 2), (4, 4, 0, 2), (4, 8, 0, 0), (4, 8, 0, 2), (4, 9, 0, 1), (4, 20, 0, 0), (4, 20, 0, 2), (4, 20, 1, 2), (4, 21, 0, 2), (4, 21, 2, 2), (4, 24, 2, 0), (4, 25, 1, 0), (4, 25, 1, 2)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false
def H3 : Prop := ∀ t ∈ ([(2, 1, 1, 1), (2, 1, 2, 0), (2, 5, 1, 0), (2, 16, 0, 2), (2, 16, 1, 0), (2, 20, 0, 0), (2, 20, 1, 1), (4, 5, 0, 0), (4, 5, 0, 1), (4, 5, 2, 2), (4, 8, 1, 2), (4, 9, 1, 2), (4, 17, 1, 0), (4, 17, 2, 0), (4, 20, 2, 2), (4, 21, 0, 0), (4, 21, 2, 1), (4, 24, 0, 1), (4, 24, 2, 1)] : List (Nat × Nat × Nat × Nat)), B13Diff.cm01_diff t.1 t.2.1 t.2.2.1 t.2.2.2 = false

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 t ht
  rcases List.mem_append.mp ht with ht | ht
  case inr => exact h3 t ht
  rcases List.mem_append.mp ht with ht | ht
  case inr => exact h2 t ht
  exact h1 t ht

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
