import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1612.
-/

namespace OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 806 < n → n ≤ 1612 → Even n → ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  let represented := candidates.filter fun p =>
    let x := root p
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2
  4 * represented.card ≤ 3 * sifted.card

def H2 : Prop :=
  ∀ n : ℕ, 1612 < n → Even n → ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
  let root := fun p : ℕ => (p + 1) * (n - p).totient
  let candidates := (range n).filter fun p => p.Prime ∧ Odd (n - p)
  let sifted := candidates.filter fun p => root p ^ 2 + 1 < (root p ^ 2 + 1).minFac ^ 3
  let represented := candidates.filter fun p =>
    let x := root p
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a * d = b * c + 1 ∧ a * c + b * d = x ∧
      (a ^ 2 + b ^ 2).Prime ∧ (c ^ 2 + d ^ 2).Prime ∧
      a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2 ∧ c ^ 2 + d ^ 2 < (a ^ 2 + b ^ 2) ^ 2
  4 * represented.card ≤ 3 * sifted.card

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1
