import OMAReductions.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a037065_R1

def H1 : Prop :=
  ∀ n b c k : ℕ, 600 < n → n ≤ 1200 → 0 < n → (b=1 ∨ b=3 ∨ b=7 ∨ b=9) → 7 ≤ c → c < 10 →
    (b+c)%3 ≠ 0 → 1 ≤ k → k ≤ n+1 → ((10^(n+1)/9)*60 + b + (c-6)*10^k).Prime →
    ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
      1 ≤ j ∧ j ≤ n+1 ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ (10^(n+1)/9)*60 + d - (6-e)*10^j →
        ¬ p ∣ (10^(n+1)/9)*60 + d - (6-e)*10^j

def H2 : Prop :=
  ∀ n b c k : ℕ, 1200 < n → 0 < n → (b=1 ∨ b=3 ∨ b=7 ∨ b=9) → 7 ≤ c → c < 10 →
    (b+c)%3 ≠ 0 → 1 ≤ k → k ≤ n+1 → ((10^(n+1)/9)*60 + b + (c-6)*10^k).Prime →
    ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
      1 ≤ j ∧ j ≤ n+1 ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ (10^(n+1)/9)*60 + d - (6-e)*10^j →
        ¬ p ∣ (10^(n+1)/9)*60 + d - (6-e)*10^j

theorem main : H1 → H2 → OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n b c k hlo
  by_cases h : n ≤ 1200
  · exact h1 n b c k hlo h
  · exact h2 n b c k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1_H2_R1
