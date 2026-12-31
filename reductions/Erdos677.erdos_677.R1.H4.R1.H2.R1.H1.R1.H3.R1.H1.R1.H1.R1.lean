import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k m n : ℕ, k ≤ 75 → 7 ≤ k → k ≤ 8 → n + k ≤ m →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 75 < k → k ≤ 150 → 7 ≤ k → k ≤ 8 → n + k ≤ m →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 k m n hhi
  by_cases h : k ≤ 75
  · exact h1 k m n h
  · exact h2 k m n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
