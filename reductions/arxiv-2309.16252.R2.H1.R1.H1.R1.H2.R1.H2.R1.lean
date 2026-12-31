import OMAReductions.R_arxiv_2309_16252_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1208.
-/

namespace OMA.R_arxiv_2309_16252_R2_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 604 < k → k ≤ 1208 → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (W : Type) [Group W] [Finite W], commutator W = ⊤ →
        (∃ s : Finset W, s.card ≤ k ∧ Subgroup.closure (s : Set W) = ⊤) →
        (∃ M : Subgroup W, M.Normal ∧ M ≠ ⊥ ∧
          (∃ (I : Type) (_ : Finite I) (_ : Nonempty I),
            Nonempty (M ≃* (I → alternatingGroup (Fin 5)))) ∧
          ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → M ≤ N) →
        ∃ f : Γ →* W, Function.Surjective f

def H2 : Prop :=
  ∀ k : ℕ, 1208 < k → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (W : Type) [Group W] [Finite W], commutator W = ⊤ →
        (∃ s : Finset W, s.card ≤ k ∧ Subgroup.closure (s : Set W) = ⊤) →
        (∃ M : Subgroup W, M.Normal ∧ M ≠ ⊥ ∧
          (∃ (I : Type) (_ : Finite I) (_ : Nonempty I),
            Nonempty (M ≃* (I → alternatingGroup (Fin 5)))) ∧
          ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → M ≤ N) →
        ∃ f : Γ →* W, Function.Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1208
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2309_16252_R2_H1_R1_H1_R1_H2_R1_H2_R1
