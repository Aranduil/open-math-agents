import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, 600 < m → m ≤ 1200 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

def H2 : Prop :=
  ∀ m n : ℕ, 1200 < m → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 1200
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1
