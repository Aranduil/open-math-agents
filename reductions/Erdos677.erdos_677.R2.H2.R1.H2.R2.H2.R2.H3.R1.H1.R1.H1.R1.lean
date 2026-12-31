import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R1
