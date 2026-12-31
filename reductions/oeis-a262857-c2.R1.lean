import OMAStatements.S_oeis_a262857_c2
import Mathlib

-- Reduction oeis-a262857-c2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A262857
/-!
Zhi-Wei Sun's question for coefficients (1,2,1,2), in the correction
by Sudharsan Rajendiran. Look for a square times 1, 2 or a split prime
after removing two weighted cubes. Even allowing the square factor,
the test misses 23. An explicit witness handles this exception.
-/

namespace OMA.R_oeis_a262857_c2_R1

/-- The classical binary quadratic form theorem at split odd primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) →
  ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2

/-- A sufficient prime and square sieve on the indices left after descent. -/
def H2 : Prop := ∀ n : ℕ, ¬ 8 ∣ n → n ≠ 23 →
  ∃ w x t p : ℕ, (p = 1 ∨ p = 2 ∨ (p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3))) ∧
    n = w ^ 3 + 2 * x ^ 3 + t ^ 2 * p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262857_c2.main := by
  intro split sieve n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0, 0, 0, 0, by simp [hz]⟩
    by_cases div : 8 ∣ n
    · obtain ⟨w, x, y, z, e⟩ := ih (n / 8)
        (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
      refine ⟨2*w, 2*x, 4*z, 2*y, ?_⟩
      calc
        n = 8 * (n / 8) := (Nat.mul_div_cancel' div).symm
        _ = _ := by rw [e]; ring
    by_cases exc : n = 23
    · exact ⟨1, 2, 2, 1, by rw [exc]; decide⟩
    obtain ⟨w,x,t,p,hp,e⟩ := sieve n div exc
    obtain ⟨a,b,eq⟩ : ∃ a b : ℕ, p = a ^ 2 + 2 * b ^ 2 := by
      rcases hp with rfl | rfl | ⟨pr,mod8⟩
      · exact ⟨1,0,by decide⟩
      · exact ⟨0,1,by decide⟩
      · exact split p pr mod8
    exact ⟨w,x,t*a,t*b, by rw [e, eq]; ring⟩

end OMA.R_oeis_a262857_c2_R1
