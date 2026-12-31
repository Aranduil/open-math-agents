import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b n s : ℕ, b ≤ 150 → 257 ≤ b → b ≤ n → 0 < s → s ≤ n →
    ∃ N : ℕ, ∀ L ≥ N, b^L / 2 < 2 * ((Finset.range (b^L / 2)).filter fun j =>
      ∀ i : Fin (L+2), (b * rumorSeq b n s (j+i.val) / (j+i.val+1+n)) % 16 =
        (b * rumorSeq b n s j / (j+1+n)) % 16).card

def H2 : Prop :=
  ∀ b n s : ℕ, 150 < b → b ≤ 300 → 257 ≤ b → b ≤ n → 0 < s → s ≤ n →
    ∃ N : ℕ, ∀ L ≥ N, b^L / 2 < 2 * ((Finset.range (b^L / 2)).filter fun j =>
      ∀ i : Fin (L+2), (b * rumorSeq b n s (j+i.val) / (j+i.val+1+n)) % 16 =
        (b * rumorSeq b n s j / (j+1+n)) % 16).card

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 b n s hhi
  by_cases h : b ≤ 150
  · exact h1 b n s h
  · exact h2 b n s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1
