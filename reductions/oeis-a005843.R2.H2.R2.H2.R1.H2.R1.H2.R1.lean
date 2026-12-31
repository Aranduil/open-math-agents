import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, 600 < n → n ≤ 1200 → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

def H2 : Prop :=
  ∀ n p : ℕ, 1200 < n → 51 < n → p ≤ n → p.Prime → (2*n-p).IsSemiprime →
    2*n < (2*n-p).minFac ^ 3 →
    ∃ p' ≤ n, p'.Prime ∧ (2*n-p).minFac < (2*n-p').minFac

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 1200
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1_H2_R1
