import OMAReductions.R_oeis_a375345_R3_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a375345_R3_H2_R1_H1_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 150 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

def H2 : Prop :=
  ∀ k c : ℕ, 150 < k → k ≤ 300 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a375345_R3_H2_R1.H1 := by
  intro h1 h2 k c hhi
  by_cases h : k ≤ 150
  · exact h1 k c h
  · exact h2 k c (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a375345_R3_H2_R1_H1_R1
