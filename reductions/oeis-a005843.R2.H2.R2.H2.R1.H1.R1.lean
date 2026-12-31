import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 150 → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

def H2 : Prop :=
  ∀ n p : ℕ, 150 < n → n ≤ 300 → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 150
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H1_R1
