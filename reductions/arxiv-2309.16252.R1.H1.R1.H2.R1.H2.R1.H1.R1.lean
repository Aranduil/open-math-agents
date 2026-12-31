import OMAReductions.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at d = 453.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Function
open scoped commutatorElement

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 453 → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

def H2 : Prop :=
  ∀ d : ℕ, 453 < d → d ≤ 604 → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 453
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1_H2_R1_H1_R1
