import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2_H1_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    10 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) →
    4207 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    381 ≤ #(A + A + A + A + A)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    10 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) →
    4207 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    381 ≤ #(A + A + A + A + A)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2.H1 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2_H1_R1
