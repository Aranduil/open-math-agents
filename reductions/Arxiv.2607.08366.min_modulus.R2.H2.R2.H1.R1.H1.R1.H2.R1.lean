import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H1_R1_H1_R1_H2_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

def H1 : Prop :=
  ∀ n N : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 7 ≤ n → 2^(n-1)+n*(n-1) ≤ N → N < minModulus n →
    ∀ A : Finset (ZMod N), A.card = n → 0 ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      Set.InjOn (fun x => 2*x) (A : Set (ZMod N)) → ¬ IsValidMod A

def H2 : Prop :=
  ∀ n N : ℕ, 300 < n → n ≤ 300 → 7 ≤ n → 2^(n-1)+n*(n-1) ≤ N → N < minModulus n →
    ∀ A : Finset (ZMod N), A.card = n → 0 ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      Set.InjOn (fun x => 2*x) (A : Set (ZMod N)) → ¬ IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n N hlo
  by_cases h : n ≤ 300
  · exact h1 n N hlo h
  · exact h2 n N (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H1_R1_H1_R1_H2_R1
