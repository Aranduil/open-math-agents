import OMAReductions.R_mo_373218_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_373218_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_373218 (Atlas Fano SmoothMap)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas n X),
    n ≠ 1 → Fano A → Fano B →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas n X),
    n ≠ 1 → Fano A → Fano B →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

theorem main : H1 → H2 → OMA.R_mo_373218_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_373218_R1_H2_R1_H2_R1_H1_R1
