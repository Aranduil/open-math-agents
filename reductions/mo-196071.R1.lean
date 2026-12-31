import OMAStatements.S_mo_196071
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_196071
open Set
open scoped Manifold ContDiff

namespace OMA.R_mo_196071_R1

-- Removing the exceptional points lets one cut along a smooth embedded curve.
-- The two sides then have smooth boundary, so surface smoothing and collar gluing
-- apply directly. H2 handles continuity at the removed points.
def H1 : Prop :=
  ∀ C : Set Sphere₂, Nonempty (Circle ≃ₜ C) → (singularPoints C).Finite →
    ∃ T : Set Sphere₂, T.Finite ∧ T ⊆ equator ∧
      ∃ (e : ↥((singularPoints C)ᶜ) ≃ₜ ↥(Tᶜ)) (f g : Sphere₂ → Sphere₂),
        (∀ x : ↥((singularPoints C)ᶜ), f x = (e x : Sphere₂)) ∧
        (∀ y : ↥(Tᶜ), g y = (e.symm y : Sphere₂)) ∧
        (∀ x : ↥((singularPoints C)ᶜ), (x : Sphere₂) ∈ C ↔ (e x : Sphere₂) ∈ equator) ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ f (singularPoints C)ᶜ ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ g Tᶜ

-- A homeomorphism of finitely punctured spheres extends over the punctures.
def H2 : Prop :=
  ∀ S T : Set Sphere₂, S.Finite → T.Finite →
    ∀ e : ↥(Sᶜ) ≃ₜ ↥(Tᶜ), ∃ h : Sphere₂ ≃ₜ Sphere₂,
      ∀ x : ↥(Sᶜ), h x = (e x : Sphere₂)

theorem main : H1 → H2 → type_of% @OMA.S_mo_196071.main := by
  classical
  intro hp hf C hC hS
  obtain ⟨T, hT, hTe, e, f, g, hef, heg, heC, hfs, hgs⟩ := hp C hC hS
  obtain ⟨h, he⟩ := hf (singularPoints C) T hS hT e
  have hes (y : ↥(Tᶜ)) : h.symm y = (e.symm y : Sphere₂) := by
    apply h.injective
    rw [h.apply_symm_apply, he, e.apply_symm_apply]
  have haway (x : Sphere₂) : h x ∈ Tᶜ ↔ x ∈ (singularPoints C)ᶜ := by
    constructor
    · intro hx
      have hval := hes (⟨h x, hx⟩ : ↥(Tᶜ))
      change h.symm (h x) = (e.symm ⟨h x, hx⟩ : Sphere₂) at hval
      rw [h.symm_apply_apply] at hval
      exact hval ▸ (e.symm ⟨h x, hx⟩).property
    · intro hx
      rw [show h x = (e ⟨x, hx⟩ : Sphere₂) from he ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
  have hsing (x : Sphere₂) : h x ∈ T ↔ x ∈ singularPoints C := by
    simpa using not_congr (haway x)
  have hST : h '' singularPoints C = T := by
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.injective.mem_set_image]
    exact (hsing x).symm
  have himage (x : Sphere₂) : h x ∈ equator ↔ x ∈ C := by
    by_cases hx : x ∈ singularPoints C
    · exact iff_of_true (hTe ((hsing x).2 hx)) hx.1
    · have heval : h x = (e ⟨x, hx⟩ : Sphere₂) := he ⟨x, hx⟩
      rw [heval]
      exact (heC ⟨x, hx⟩).symm
  refine ⟨h, ?_, ?_, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.injective.mem_set_image]
    exact (himage x).symm
  · exact hfs.congr (fun x hx => (he ⟨x, hx⟩).trans (hef ⟨x, hx⟩).symm)
  · rw [hST]
    exact hgs.congr (fun y hy => (hes ⟨y, hy⟩).trans (heg ⟨y, hy⟩).symm)

end OMA.R_mo_196071_R1
