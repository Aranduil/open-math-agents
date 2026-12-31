import OMAReductions.R_erdos_529_R1_H4_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_erdos_529_R1_H4_R1_H2_R1_H1_R1

open Filter OMA.S_erdos_529

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → (fun n : ℕ ↦ (∑ w ∈ selfAvoidingWalks k n, ∑ i, ((position w n i : ℝ)) ^ 2) /
    (selfAvoidingWalks k n).card) =O[atTop] (fun n : ℕ ↦ (n : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → (fun n : ℕ ↦ (∑ w ∈ selfAvoidingWalks k n, ∑ i, ((position w n i : ℝ)) ^ 2) /
    (selfAvoidingWalks k n).card) =O[atTop] (fun n : ℕ ↦ (n : ℝ))

theorem main : H1 → H2 → OMA.R_erdos_529_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_erdos_529_R1_H4_R1_H2_R1_H1_R1
