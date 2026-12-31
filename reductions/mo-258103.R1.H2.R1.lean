import OMAReductions.R_mo_258103_R1

-- Credit: @qixingyiguan
namespace OMA.R_mo_258103_R1_H2_R1

open Set Filter Topology OMA.S_mo_258103
open scoped Manifold ContDiff

/-- A relatively compact embedding with equicontinuous disc families. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Γ : Subgroup (Equiv.Perm (Ball n)),
    FreeDiscreteHolomorphic Γ → DivergenceType Γ →
    (¬ ∃ K : Set (Ball n), IsCompact K ∧ ∀ z : Ball n, ∃ g : Γ, g.val z ∈ K) →
    ∃ (m : ℕ) (N : Type) (_ : MetricSpace N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (E m) N) (_ : IsManifold 𝓘(ℂ, E m) ∞ N)
      (F : E n → N), EmbedsQuotient (m := m) Γ F ∧
      let Δ := Metric.ball (0 : ℂ) 1
      let S := F '' Metric.ball 0 1
      IsCompact (closure S) ∧ ∀ f : ℕ → ℂ → N,
        (∀ j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) (f j) Δ ∧ MapsTo (f j) Δ S) →
        Equicontinuous (fun j (z : Δ) => f j z)

/-- The analytic limit theorem does not refer to a quotient or an embedding. -/
def H2 : Prop :=
  ∀ (m : ℕ) (N : Type) [MetricSpace N] [SecondCountableTopology N]
    [ChartedSpace (E m) N] [IsManifold 𝓘(ℂ, E m) ∞ N],
    let Δ := Metric.ball (0 : ℂ) 1
    ∀ (f : ℕ → ℂ → N) (h : ℂ → N),
      (∀ j, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) (f j) Δ) →
      (∀ K : Set ℂ, IsCompact K → K ⊆ Δ → TendstoUniformlyOn f h atTop K) →
      MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E m) h Δ

lemma extract {X N : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MetricSpace N]
    (S : Set N) (hs : IsCompact (closure S)) (u : ℕ → X → N)
    (hu : Equicontinuous u) (hm : ∀ j x, u j x ∈ S) :
    ∃ (a : ℕ → ℕ) (v : C(X,N)), StrictMono a ∧ (∀ x, v x ∈ closure S) ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun j => u (a j)) v atTop K := by
  let B := closure (range u)
  have eqc : B.Equicontinuous :=
    Set.Equicontinuous.closure (equicontinuous_iff_range.mp hu)
  have hp : IsCompact {w : X → N | ∀ x, w x ∈ closure S} :=
    isCompact_pi_infinite (s := fun _ : X => closure S) (fun _ => hs)
  have sub : B ⊆ {w : X → N | ∀ x, w x ∈ closure S} := by
    apply closure_minimal _ hp.isClosed
    rintro _ ⟨j,rfl⟩ x
    exact subset_closure (hm j x)
  let A := {w : C(X,N) | w.toFun ∈ B}
  have image : ContinuousMap.toFun '' A = B := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h => h) ?_
    exact fun w hw => ⟨⟨w,eqc.continuous_of_mem hw⟩, hw, rfl⟩
  have hc : IsCompact A := by
    apply ArzelaAscoli.isCompact_of_equicontinuous
    · rw [image]
      exact hp.of_isClosed_subset isClosed_closure sub
    · apply equicontinuous_iff_range.mpr
      exact Set.Equicontinuous.mono eqc (by rintro _ ⟨w,rfl⟩; exact w.property)
  let U : ℕ → C(X,N) := fun j => ⟨u j, hu.continuous j⟩
  have hU : ∀ j, U j ∈ A := fun j => subset_closure (mem_range_self (f := u) j)
  obtain ⟨v,hv,a,ha,ht⟩ := hc.tendsto_subseq hU
  exact ⟨a,v,ha,sub hv,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht⟩

theorem main : H1 → H2 → OMA.R_mo_258103_R1.H2 := by
  classical
  intro embed analytic n hn Γ hΓ hd hnc
  obtain ⟨m,N,d,sc,ch,man,F,hF,hS,he⟩ := embed n hn Γ hΓ hd hnc
  refine ⟨m,N,d,sc,ch,man,F,hF,?_⟩
  let D := Metric.ball (0 : ℂ) 1
  let _ : LocallyCompactSpace D := Metric.isOpen_ball.locallyCompactSpace
  intro f hf
  obtain ⟨a,v,ha,hv,ht⟩ := extract _ hS (fun j (z : D) => f j z) (he f hf)
    (fun j z => (hf j).2 z.property)
  let h := fun z : ℂ => if hz : z ∈ D then v ⟨z,hz⟩ else f 0 z
  have lim (K : Set ℂ) (hk : IsCompact K) (ks : K ⊆ D) :
      TendstoUniformlyOn (fun j => f (a j)) h atTop K := by
    have hc : IsCompact ((Subtype.val : D → ℂ) ⁻¹' K) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_self_of_subset_left ks]
      exact hk
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht _ hc) ε hε] with j hj z hz
    simpa only [h,dif_pos (ks hz)] using hj ⟨z,ks hz⟩ hz
  refine ⟨a,h,ha,analytic m N (fun j => f (a j)) h (fun j => (hf (a j)).1) lim,?_,lim⟩
  intro z hz
  simpa only [h,dif_pos (show z ∈ D from hz)] using hv ⟨z,hz⟩

end OMA.R_mo_258103_R1_H2_R1
