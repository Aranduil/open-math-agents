import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1
import Mathlib

-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Upstream Direct Child Reduction: Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R2
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1
-- Lean version: 4.33.1

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R2

/-- Exact LCM denominator D6(x) = prod(x+1..x+6) / lcm(x+1..x+6) depending only on x mod 20. -/
private def d6Mod20 (x : ℕ) : ℕ :=
  match x % 20 with
  | 0 => 12
  | 1 => 12
  | 2 => 24
  | 3 => 24
  | 4 => 60
  | 5 => 12
  | 6 => 24
  | 7 => 24
  | 8 => 12
  | 9 => 60
  | 10 => 24
  | 11 => 24
  | 12 => 12
  | 13 => 12
  | 14 => 120
  | 15 => 24
  | 16 => 12
  | 17 => 12
  | 18 => 24
  | 19 => 120
  | _ => 12

/-- Unconditional k = 6 prime-bound regime with m < 6 ^ (6 ^ 2) * (n + 6). -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m → m < 6 ^ (6 ^ 2) * (n + 6) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Remaining k >= 7 prime-bound regime with m < k ^ (k ^ 2) * (n + k). -/
def H2 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → n + k ≤ m → m < k ^ (k ^ 2) * (n + k) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H1
  try dsimp only
  intro m n k hk hm hbound hsmooth
  by_cases hk6 : k = 6
  · subst hk6
    exact h1 m n hm hbound hsmooth
  · exact h2 m n k (by omega) hm (by simpa [Nat.pow_two] using hbound) hsmooth

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R2
