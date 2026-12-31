import OMAReductions.R_erdos_271_R3_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_erdos_271_R3_H2_R1_H1_R1

open Filter Asymptotics
open OMA.S_erdos_271

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

theorem main : H1 → H2 → OMA.R_erdos_271_R3_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_erdos_271_R3_H2_R1_H1_R1
