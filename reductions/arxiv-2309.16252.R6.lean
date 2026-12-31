import OMAStatements.S_arxiv_2309_16252
import Mathlib.GroupTheory.FreeGroup.Reduce

-- Reduction of Nikolov's Conjecture A. The local word tables may vary with the target.
-- Builds on @brennanmceachran's fixed-word and central lifting criteria (notes 1773757, 1783360).
namespace OMA.R_arxiv_2309_16252_R6

/-- All targets at one word-length and rank bound are covered by a single perfect group. -/
def H1 : Prop := ∀ r L : ℕ, ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
  ∀ (H : Type) [Group H], (∃ (g : Fin r → H) (w : Fin r → FreeGroup (Fin r)),
    Function.Surjective (FreeGroup.lift g) ∧ ∀ i, w i ∈ commutator _ ∧
    FreeGroup.norm (w i) ≤ L ∧ FreeGroup.lift g (w i) = g i) → ∃ f : Γ →* H, Function.Surjective f

/-- Quotienting a perfect group by its center produces a centerless group and preserves word budgets. -/
def H2 : Prop := ∀ (H : Type) [Group H], commutator H = ⊤ →
  Subgroup.center (H ⧸ Subgroup.center H) = ⊥ ∧ ∀ r L : ℕ,
  (∃ (g : Fin r → H ⧸ Subgroup.center H) (w : Fin r → FreeGroup (Fin r)),
    Function.Surjective (FreeGroup.lift g) ∧ ∀ i, w i ∈ commutator _ ∧
    FreeGroup.norm (w i) ≤ L ∧ FreeGroup.lift g (w i) = g i) →
  ∃ (g : Fin r → H) (w : Fin r → FreeGroup (Fin r)), Function.Surjective (FreeGroup.lift g) ∧
    ∀ i, w i ∈ commutator _ ∧ FreeGroup.norm (w i) ≤ L ∧ FreeGroup.lift g (w i) = g i

/-- Uniform bounds only for centerless finite targets. Each target chooses its own words and generators. -/
def H3 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ r L : ℕ, ∀ (H : Type) [Group H] [Finite H],
  commutator H = ⊤ → Subgroup.center H = ⊥ →
  (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
  ∃ (g : Fin r → H) (w : Fin r → FreeGroup (Fin r)), Function.Surjective (FreeGroup.lift g) ∧
    ∀ i, w i ∈ commutator _ ∧ FreeGroup.norm (w i) ≤ L ∧ FreeGroup.lift g (w i) = g i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2309_16252.main := by
  classical
  intro h₁ h₂ h₃ d hd
  obtain ⟨r,L,hbudget⟩ := h₃ d hd
  obtain ⟨Γ,hΓ,hfg,hperf,hcover⟩ := h₁ r L
  refine ⟨Γ,hΓ,hfg,hperf,?_⟩
  rintro H _ _ hH ⟨s,hs,hgen⟩
  let π := QuotientGroup.mk' (Subgroup.center H)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hp : commutator (H ⧸ Subgroup.center H) = ⊤ := by
    have he := map_commutator_eq H π
    simpa [hH, Subgroup.map_top_of_surjective π hπ, MonoidHom.range_eq_top.mpr hπ,
      ← commutator_def] using he.symm
  obtain ⟨hc,hlift⟩ := h₂ H hH
  apply hcover H
  apply hlift r L
  apply hbudget _ hp hc
  refine ⟨s.image π, (Finset.card_image_le.trans hs), ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective π hπ]

end OMA.R_arxiv_2309_16252_R6
