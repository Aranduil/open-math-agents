import OMAReductions.R_mo_199122_R1_H1_R1
import Mathlib

-- Step mo-199122.R1.H1.R1.H1: the trivial normal subgroup.
-- When `N = bot` the quotient map `G -> G / bot` is an isomorphism, so the
-- approximation property transfers from `G` to the quotient.  The transfer is
-- proved directly: pull each predual functional on the quotient back along the
-- inverse isomorphism, note that contractive Schur multipliers correspond under
-- composition, and push the finitely supported approximant forward again.
-- Credit: @benfavre

open OMA.S_mo_199122

namespace OMAProof199122

theorem transport (G K : Type) [Group G] [Group K] (e : G ≃* K)
    (hG : HasApproximationProperty G) : HasApproximationProperty K := by
  intro m l hl ε hε
  let L : Fin m → ((G → ℂ) →ₗ[ℂ] ℂ) :=
    fun i => (l i).comp (LinearMap.funLeft ℂ ℂ (e.symm : K → G))
  have hL : ∀ i, IsPredualFunctional (L i) := by
    intro i δ hδ
    obtain ⟨a, ha⟩ := hl i δ hδ
    refine ⟨Finsupp.mapDomain e.symm a, fun f hf => ?_⟩
    have hf' : ContractiveSchurMultiplier (fun k => f (e.symm k)) := by
      intro n x M
      have := hf n (x.trans e.symm.toEquiv.toEmbedding) M
      simpa [map_mul, map_inv] using this
    have hsum : (Finsupp.mapDomain e.symm a).sum (fun g c => c * f g)
        = a.sum (fun k c => c * f (e.symm k)) := by
      rw [Finsupp.sum_mapDomain_index]
      · intro b; simp
      · intro b c₁ c₂; ring
    rw [hsum]
    exact ha _ hf'
  obtain ⟨u, hu⟩ := hG m L hL ε hε
  refine ⟨Finsupp.equivMapDomain e.toEquiv u, fun i => ?_⟩
  have h1 : ((Finsupp.equivMapDomain e.toEquiv u : K →₀ ℂ) : K → ℂ) - 1
      = LinearMap.funLeft ℂ ℂ (e.symm : K → G) ((u : G → ℂ) - 1) := by
    funext k
    simp [LinearMap.funLeft_apply, Finsupp.equivMapDomain_apply]
  rw [h1]
  exact hu i

end OMAProof199122

theorem OMA.solution : OMA.R_mo_199122_R1_H1_R1.H1 := by
  intro G _ _ N _ hN hG _
  subst hN
  exact OMAProof199122.transport G (G ⧸ (⊥ : Subgroup G))
    QuotientGroup.quotientBot.symm hG
