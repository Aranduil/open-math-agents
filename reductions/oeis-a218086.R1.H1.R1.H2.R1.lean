import OMAReductions.R_oeis_a218086_R1_H1_R1

/-!
Refine H2 at k = 8504.
-/

namespace OMA.R_oeis_a218086_R1_H1_R1_H2_R1

open OMA.S_oeis_a218086

def H1 : Prop :=
  ∀ k n : ℕ, 4252 < k → k ≤ 8504 → 40576 < n → k.Prime → n.Prime →
    (k % 4 = 3 → ¬ (2*k+1).Prime) → (n % 4 = 3 → ¬ (2*n+1).Prime) →
    LucasLehmerTest k → LucasLehmerTest n →
    let L := Real.log k
    let v := Real.log L
    let e := ((n : ℝ) / k - (L + v - 1)) * L - v + 9/5
    3/10 < |e|

def H2 : Prop :=
  ∀ k n : ℕ, 8504 < k → 40576 < n → k.Prime → n.Prime →
    (k % 4 = 3 → ¬ (2*k+1).Prime) → (n % 4 = 3 → ¬ (2*n+1).Prime) →
    LucasLehmerTest k → LucasLehmerTest n →
    let L := Real.log k
    let v := Real.log L
    let e := ((n : ℝ) / k - (L + v - 1)) * L - v + 9/5
    3/10 < |e|

theorem main : H1 → H2 → OMA.R_oeis_a218086_R1_H1_R1.H2 := by
  intro h1 h2 k n hlo
  by_cases h : k ≤ 8504
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a218086_R1_H1_R1_H2_R1
