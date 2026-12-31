import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H3_R1

/-!
Bisect H1 band (0, 300] at M = 150.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H3_R1_H1_R1

open Finset Arxiv.«2607.08366»
open OMA.R_Arxiv_2607_08366_min_modulus_R1 (isValidMod_subset)

def H1 : Prop :=
  ∀ M : ℕ, 0 < M → M ≤ 150 → ∀ C : Finset (ZMod M), 4 ≤ #C → 2^#C = M+1 →
    IsValidMod C → ∀ z : ZMod M, (∀ a ∈ C, z ≠ 2*a) →
    (∀ k : ℕ, 0 < k → ∀ w : List (ZMod M), (∀ a ∈ w, a ∈ C) → w.length + 2*k = #C →
      w.sum ≠ (∑ a ∈ C, a) - k • z) →
    ∃ (D : Finset (ZMod M)) (d : ZMod M), C = D.image (fun a => a+d) ∧
      ∀ a ∈ D, ∃ b ∈ D, a = 2*b

def H2 : Prop :=
  ∀ M : ℕ, 150 < M → M ≤ 300 → ∀ C : Finset (ZMod M), 4 ≤ #C → 2^#C = M+1 →
    IsValidMod C → ∀ z : ZMod M, (∀ a ∈ C, z ≠ 2*a) →
    (∀ k : ℕ, 0 < k → ∀ w : List (ZMod M), (∀ a ∈ w, a ∈ C) → w.length + 2*k = #C →
      w.sum ≠ (∑ a ∈ C, a) - k • z) →
    ∃ (D : Finset (ZMod M)) (d : ZMod M), C = D.image (fun a => a+d) ∧
      ∀ a ∈ D, ∃ b ∈ D, a = 2*b

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 150
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H3_R1_H1_R1_H3_R1_H1_R1
