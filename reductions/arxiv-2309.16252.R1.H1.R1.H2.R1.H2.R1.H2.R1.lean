import OMAReductions.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1208.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Function
open scoped commutatorElement

def H1 : Prop :=
  ∀ d : ℕ, 604 < d → d ≤ 1208 → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

def H2 : Prop :=
  ∀ d : ℕ, 1208 < d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1208
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1_H2_R1
