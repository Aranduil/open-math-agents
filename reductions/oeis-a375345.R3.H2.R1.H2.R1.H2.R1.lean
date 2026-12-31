import OMAReductions.R_oeis_a375345_R3_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a375345_R3_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ k c : ℕ, 600 < k → k ≤ 1200 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

def H2 : Prop :=
  ∀ k c : ℕ, 1200 < k → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k c hlo
  by_cases h : k ≤ 1200
  · exact h1 k c hlo h
  · exact h2 k c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a375345_R3_H2_R1_H2_R1_H2_R1
