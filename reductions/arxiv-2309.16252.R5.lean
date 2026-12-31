import OMAStatements.S_arxiv_2309_16252

/-! Reduce Nikolov's conjecture to exactly d-generator quotients whose marking realizes every epimorphism to PSL₂(𝔽₅). -/
namespace OMA.R_arxiv_2309_16252_R5

/-- Every finite perfect marked group is covered by one simultaneously realizing all the marked simple quotients. -/
def H1 : Prop := ∀ (d : ℕ) (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ (K : Type) (_ : Group K) (_ : Finite K), commutator K = ⊤ ∧
      ∃ q : FreeGroup (Fin d) →* K, Function.Surjective q ∧
        (∀ e : FreeGroup (Fin d) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5),
          Function.Surjective e → ∃ t, e = MonoidHom.comp t q) ∧ ∃ r : K →* H, Function.Surjective r

/-- Realizing every marked simple quotient forces each generating set to have at least d elements. -/
def H2 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ (K : Type) [Group K]
    (q : FreeGroup (Fin d) →* K), Function.Surjective q →
    (∀ e : FreeGroup (Fin d) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5),
      Function.Surjective e → ∃ t, e = MonoidHom.comp t q) →
    ∀ s : Finset K, Subgroup.closure (s : Set K) = ⊤ → d ≤ s.card

/-- The remaining lifting problem tests only the exactly d-generated finite perfect groups with such a marking. -/
def H3 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (K : Type) [Group K] [Finite K], commutator K = ⊤ →
      (∀ s : Finset K, Subgroup.closure (s : Set K) = ⊤ → d ≤ s.card) →
      (∃ q : FreeGroup (Fin d) →* K, Function.Surjective q ∧
        ∀ e : FreeGroup (Fin d) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5),
          Function.Surjective e → ∃ t, e = MonoidHom.comp t q) → ∃ r : Γ →* K, Function.Surjective r

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro h₁ h₂ h₃ d hd
  obtain ⟨Γ, inst, hfg, hperf, hcov⟩ := h₃ d hd
  refine ⟨Γ, inst, hfg, hperf, ?_⟩
  intro H _ _ hH hs
  obtain ⟨K, _, _, hK, q, hq, hall, r, hr⟩ := h₁ d H hH hs
  obtain ⟨t, ht⟩ := hcov K hK (h₂ d hd K q hq hall) ⟨q,hq,hall⟩
  exact ⟨r.comp t, hr.comp ht⟩

end OMA.R_arxiv_2309_16252_R5
