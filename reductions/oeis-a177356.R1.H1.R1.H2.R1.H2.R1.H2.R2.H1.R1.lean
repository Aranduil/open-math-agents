import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2

/-!
Refine H1 at n = 4094.
-/

namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n x : ℕ, 2047 < n → n ≤ 4094 → 1 ≤ x → x ≤ n →
    ∃ i k r : ℕ, n ≤ i ∧
      let d := 2^k
      let B := n + i + k + r
      let q := fun t : ℕ => 2 * rumorSeq 2 n x t / (t+1+n)
      (B+2) * (B+d+2) < 2 * d * 2^r ∧
        ∃ flip : Bool, ∀ j < k+r,
          q (i+j+d) = if flip then 1 - q (i+j) else q (i+j)

def H2 : Prop :=
  ∀ n x : ℕ, 4094 < n → 1 ≤ x → x ≤ n →
    ∃ i k r : ℕ, n ≤ i ∧
      let d := 2^k
      let B := n + i + k + r
      let q := fun t : ℕ => 2 * rumorSeq 2 n x t / (t+1+n)
      (B+2) * (B+d+2) < 2 * d * 2^r ∧
        ∃ flip : Bool, ∀ j < k+r,
          q (i+j+d) = if flip then 1 - q (i+j) else q (i+j)

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n x hlo
  by_cases h : n ≤ 4094
  · exact h1 n x hlo h
  · exact h2 n x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
