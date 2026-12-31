import OMAReductions.R_arxiv_2511_19744_R1_H1_R3
import Mathlib

/-!
Threshold split for H2 of arxiv-2511.19744.R1.H1.R3 at B = 54.
For B ≤ 54 the modulus m = 55 = 5 * 11 works: it is odd, prime to 23, and
x ^ 221 = x for every residue x modulo 55 (4 and 10 divide 220), checked by decide.
The leftover is the same statement for B > 54.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 54 → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬23 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

def H2 : Prop :=
  ∀ B : ℕ, 54 < B → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬23 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨55, by omega, ⟨27, by norm_num⟩, by norm_num, ?_⟩
  decide +kernel

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R3.H2 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 54 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_arxiv_2511_19744_R1_H1_R3_H2_R1
