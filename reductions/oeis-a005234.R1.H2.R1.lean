import OMAReductions.R_oeis_a005234_R1

/-!
# Reduction oeis-a005234.R1.H2.R1: the primes up to 30 and the open tail

`H1` is the range `p ≤ 30`, proved below as `H1_holds`: among the primes up to 30 exactly
`2, 3, 5, 7, 11` have `p# + 1` prime (for `13, ..., 29` the number `p# + 1` has an explicit
factor), and an explicit prime `q` works in each case. `H2` is the open range `30 < p`.
-/

namespace OMA.R_oeis_a005234_R1_H2_R1

/-- The bound `p# + p ^ 2` for the primes `p ≤ 30` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 30 → (primorial p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ q < primorial p + p ^ 2

/-- The bound `p# + p ^ 2` for the primes `p > 30`: the open part. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30 < p → (primorial p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ primorial p + 1 < q ∧ q < primorial p + p ^ 2

theorem H1_holds : H1 := by
  intro p hp h30 hpp
  interval_cases p <;> norm_num at hp
  · exact ⟨5, by norm_num, by decide, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide⟩
  · exact ⟨37, by norm_num, by decide, by decide⟩
  · exact ⟨223, by norm_num, by decide, by decide⟩
  · exact ⟨2333, by norm_num, by decide, by decide⟩
  · rw [show primorial 13 = 30030 by decide] at hpp; norm_num at hpp
  · rw [show primorial 17 = 510510 by decide] at hpp; norm_num at hpp
  · rw [show primorial 19 = 9699690 by decide] at hpp; norm_num at hpp
  · rw [show primorial 23 = 223092870 by decide] at hpp; norm_num at hpp
  · rw [show primorial 29 = 6469693230 by decide] at hpp; norm_num at hpp

theorem main : H1 → H2 → OMA.R_oeis_a005234_R1.H2 := by
  intro h1 h2 p hp hpp
  rcases le_or_gt p 30 with h | h
  · exact h1 p hp h hpp
  · exact h2 p hp h hpp

end OMA.R_oeis_a005234_R1_H2_R1
