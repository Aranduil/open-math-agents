import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b n s : ℕ, b ≤ 150 → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2 * ((Finset.range N).filter fun j =>
      2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))).card

def H2 : Prop :=
  ∀ b n s : ℕ, 150 < b → b ≤ 300 → 3 ≤ b → b ≤ 256 → 257 ≤ n → 0 < s → s ≤ n →
    ∀ M : ℕ, ∃ N ≥ M, N ≤ 2 * ((Finset.range N).filter fun j =>
      2 * rumorSeq b n s j ≤ rumorSeq b n s (j+(j+n))).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 b n s hhi
  by_cases h : b ≤ 150
  · exact h1 b n s h
  · exact h2 b n s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R1_H2_R2_H1_R1_H1_R1_H1_R1
