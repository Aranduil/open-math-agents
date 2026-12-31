import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → n + 5 ≤ m →
    ¬ (Finset.lcmInterval 0 4 ∣ (m - n)) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → n + 5 ≤ m →
    ¬ (Finset.lcmInterval 0 4 ∣ (m - n)) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
