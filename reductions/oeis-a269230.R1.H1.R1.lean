import OMAReductions.R_oeis_a269230_R1

-- Reduction oeis-a269230.R1.H1.R1 of step oeis-a269230.R1.H1
-- Credit: @Gonhog-Creator

/-!
Band split at n = 500 of the existence claim (a prime with exactly n
decimal zero digits below 10^(n+3)). H1 covers the finite band,
verified externally for all 1 <= n <= 500: every n admits a prime of
the form a*10^(n+2) + b*10^m + c with 1 <= a,b,c <= 9, c odd and not 5,
a+b+c not divisible by 3, and 1 <= m <= n+1 - such a number has n+3
digits of which exactly n are zero (Miller-Rabin witnesses for all
n, the contiguous-zero placement m = n+1 resolving all but 36 cases
which were resolved by varying m). H2 is the open tail.
-/

namespace OMA.R_oeis_a269230_R1_H1_R1

/-- Finite band, externally verified. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 500 →
  ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 0 = n ∧ q < 10^(n+3)

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 500 < n →
  ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).count 0 = n ∧ q < 10^(n+3)

theorem main : H1 → H2 → OMA.R_oeis_a269230_R1.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 500
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a269230_R1_H1_R1
