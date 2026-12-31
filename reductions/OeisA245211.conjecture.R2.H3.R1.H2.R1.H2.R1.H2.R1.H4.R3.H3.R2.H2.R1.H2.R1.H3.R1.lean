import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
Split the "exactly three non-doubling steps" child (`K = 3`, squarefree, `199 < ω ≤ 300`) by the
count `ω`.

With at most three multipliers other than one in the prime cycle, one of four disjoint blocks
of 27 positions is all doubling steps, which forces every prime there to be `-1` modulo 3, 5,
11, 13, 19 and 29 (2 is a primitive root of each). From that point the cycle is: one step by
`d₁`, a run of doubling steps, one step by `d₂`, a run, one step by `d₃ = (2^ω + 1)/(d₁ d₂)`,
back to `-1`. The residues modulo `3·5·11·13·19·29` of the states after the first step form
a table that a kernel computation checks for each `ω`; after the second step, the run must
die (some residue zero) before a step by the whole remaining product can return to `-1`.

The hypotheses of the parent rule out every other odd `ω` in the range: primes and prime
powers (243, 289), 205 and 295, 207 and the seven counts of the sibling `H1`.

* `H1`, `H2`, `H3`: the counts 201, 203, 213, 217, 219, 237, 245, 247, 249, 253, 261, 267, 275, 279, 285, 287, 291; 225, 231; 255, 273
  (no fixed point, by the table check; three groups to keep each check short).
* `H4`: `ω = 297`, which stays open (its table needs about 1.7 million state-divisor checks,
  too many for one kernel check within the time limit).
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1

/-- `K = 3`, counts 201, 203, 213, 217, 219, 237, 245, 247, 249, 253, 261, 267, 275, 279, 285, 287, 291. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({201, 203, 213, 217, 219, 237, 245, 247, 249, 253, 261, 267, 275, 279, 285, 287, 291} : Finset ℕ) →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → OeisA245211.a n ≠ n

/-- `K = 3`, counts 225 and 231. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({225, 231} : Finset ℕ) →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → OeisA245211.a n ≠ n

/-- `K = 3`, counts 255 and 273. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card ∈ ({255, 273} : Finset ℕ) →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → OeisA245211.a n ≠ n

/-- `K = 3`, count 297 (open). -/
def H4 : Prop :=
  ∀ n : ℕ, Squarefree n → n.primeFactors.card = 297 →
    (n.primeFactors.filter (fun p => ∀ q ∈ n.primeFactors, p ≠ 2 * q + 1)).card = 3 → OeisA245211.a n ≠ n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1.H3 := by
  intro hA hB hC hD n _ hs _ hodd hpp _ _ _ _ _ _ h205 h295 _ _ hrange h207 hS1 hK
  obtain ⟨hlo, hhi⟩ := hrange
  generalize hr : n.primeFactors.card = r at *
  interval_cases r <;> first
    | exact absurd hodd (by decide)
    | (refine hA n hs ?_ hK; rw [hr]; decide)
    | (refine hB n hs ?_ hK; rw [hr]; decide)
    | (refine hC n hs ?_ hK; rw [hr]; decide)
    | exact hD n hs hr hK
    | exact absurd rfl h205
    | exact absurd rfl h295
    | exact absurd rfl h207
    | (refine absurd ?_ hS1; decide)
    | exact (hpp 3 5 Nat.prime_three (Nat.succ_pos 4) rfl).elim
    | (refine (hpp 17 2 ?_ (Nat.succ_pos 1) rfl).elim; norm_num)
    | (refine (hpp _ 1 ?_ one_pos (pow_one _).symm).elim; norm_num)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H2_R1_H2_R1_H3_R1
