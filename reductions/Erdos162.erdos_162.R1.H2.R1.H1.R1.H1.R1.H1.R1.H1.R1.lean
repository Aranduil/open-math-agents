import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Topology SimpleGraph Finset

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 75 → ∃ l : ℝ, Tendsto (fun a : ℕ =>
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

def H2 : Prop :=
  ∀ b : ℕ, 75 < b → b ≤ 150 → ∃ l : ℝ, Tendsto (fun a : ℕ =>
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hhi
  by_cases h : b ≤ 75
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
