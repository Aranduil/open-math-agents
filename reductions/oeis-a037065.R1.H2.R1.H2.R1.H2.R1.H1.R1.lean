import OMAReductions.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_oeis_a037065_R1

def H1 : Prop :=
  ∀ n b c k : ℕ, 300 < n → n ≤ 450 → 0 < n → (b=1 ∨ b=3 ∨ b=7 ∨ b=9) → 7 ≤ c → c < 10 →
    (b+c)%3 ≠ 0 → 1 ≤ k → k ≤ n+1 → ((10^(n+1)/9)*60 + b + (c-6)*10^k).Prime →
    ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
      1 ≤ j ∧ j ≤ n+1 ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ (10^(n+1)/9)*60 + d - (6-e)*10^j →
        ¬ p ∣ (10^(n+1)/9)*60 + d - (6-e)*10^j

def H2 : Prop :=
  ∀ n b c k : ℕ, 450 < n → n ≤ 600 → 0 < n → (b=1 ∨ b=3 ∨ b=7 ∨ b=9) → 7 ≤ c → c < 10 →
    (b+c)%3 ≠ 0 → 1 ≤ k → k ≤ n+1 → ((10^(n+1)/9)*60 + b + (c-6)*10^k).Prime →
    ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
      1 ≤ j ∧ j ≤ n+1 ∧
      ∀ p : ℕ, p.Prime → p^2 ≤ (10^(n+1)/9)*60 + d - (6-e)*10^j →
        ¬ p ∣ (10^(n+1)/9)*60 + d - (6-e)*10^j

theorem main : H1 → H2 → OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n b c k hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n b c k hlo h
  · exact h2 n b c k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H2_R1_H1_R1
