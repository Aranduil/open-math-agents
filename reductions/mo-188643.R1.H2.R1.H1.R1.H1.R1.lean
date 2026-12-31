import OMAReductions.R_mo_188643_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_mo_188643_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_188643
open Filter Set Topology
open scoped Pointwise

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → p.Prime → p ≠ 2 → ∃ k : ℕ,
    ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
        ∃ _ : ∀ j, Finite (P j),
        (∀ j, IsPGroup p (P j) ∧ ∀ K : Subgroup (P j),
          ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → p.Prime → p ≠ 2 → ∃ k : ℕ,
    ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
        ∃ _ : ∀ j, Finite (P j),
        (∀ j, IsPGroup p (P j) ∧ ∀ K : Subgroup (P j),
          ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

theorem main : H1 → H2 → OMA.R_mo_188643_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_188643_R1_H2_R1_H1_R1_H1_R1
