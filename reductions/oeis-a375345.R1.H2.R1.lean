import OMAReductions.R_oeis_a375345_R1
import Mathlib

/-!
Kurkov proper-jump residual for A375345.

H1 records the reachable rectangle bound C ≤ r(r-1) at proper jumps.
H2 records minFac extraction under that bound.
-/

namespace OMA.R_oeis_a375345_R1_H2_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ n m r : ℕ, 2 ≤ n → m + r + 1 = n →
    1 < Nat.gcd (b n m) r → Nat.gcd (b n m) r < r →
      b n m + r ≤ r * (r - 1)

def H2 : Prop :=
  ∀ n m r : ℕ, 2 ≤ n → m + r + 1 = n →
    1 < Nat.gcd (b n m) r → Nat.gcd (b n m) r < r →
      b n m + r ≤ r * (r - 1) →
      r ^ 2 ≤ b n m + Nat.gcd (b n m) r + (r - 1) →
      ¬ (b n m + Nat.gcd (b n m) r + (r - 1)).Prime →
      ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ b n m + Nat.gcd (b n m) r + (r - 1)

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1.H2 := by
  intro hRect hDiv n m r hn htime
  change 1 < Nat.gcd (b n m) r → Nat.gcd (b n m) r < r →
      r ^ 2 ≤ b n m + Nat.gcd (b n m) r + (r - 1) →
      ¬ (b n m + Nat.gcd (b n m) r + (r - 1)).Prime →
      ∃ d, 2 ≤ d ∧ d < r ∧ d ∣ b n m + Nat.gcd (b n m) r + (r - 1)
  intro hg hgr hlate hcomp
  exact hDiv n m r hn htime hg hgr (hRect n m r hn htime hg hgr) hlate hcomp

end OMA.R_oeis_a375345_R1_H2_R1
