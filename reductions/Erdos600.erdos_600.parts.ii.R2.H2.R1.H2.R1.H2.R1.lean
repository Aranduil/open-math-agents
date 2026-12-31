import OMAReductions.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R1

/-!
Refine H2 at r = 1208.
-/

namespace OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ r : ℕ, 604 < r → r ≤ 1208 → (Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n (r + 1) : ℝ) /
      (Erdos600.eFunction n r : ℝ)) atTop (𝓝 1)) →
    Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((r + 1) + 1) : ℝ) /
      (Erdos600.eFunction n (r + 1) : ℝ)) atTop (𝓝 1)

def H2 : Prop :=
  ∀ r : ℕ, 1208 < r → (Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n (r + 1) : ℝ) /
      (Erdos600.eFunction n r : ℝ)) atTop (𝓝 1)) →
    Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((r + 1) + 1) : ℝ) /
      (Erdos600.eFunction n (r + 1) : ℝ)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1208
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos600_erdos_600_parts_ii_R2_H2_R1_H2_R1_H2_R1
