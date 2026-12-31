import OMAStatements.S_neural_code_decomposable_convexity
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.S_neural_code_decomposable_convexity

theorem glue {n a : ℕ} (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C) (σ τ : Finset (Fin n))
    (hd : Disjoint σ τ) (hs : σ ∈ C)
    (dec : ∀ c ∈ C, (c ∩ τ).Nonempty → ∃ e ⊆ τ, c = e ∪ σ)
    (hemb : IsConvexCode (restrict C τ))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin a)))
    (hu : Realizes (restrict C τᶜ) U) (cu : ∀ i, Convex ℝ (U i))
    (B : Set (EuclideanSpace ℝ (Fin a))) (bo : IsOpen B) (bc : Convex ℝ B)
    (bn : B.Nonempty) (patch : ∀ x ∈ B, ∀ i, x ∈ U i ↔ i ∈ σ) :
    IsConvexCode C := by
  classical
  obtain ⟨b,V,hv,cv⟩ := hemb
  obtain ⟨p,hp⟩ := bn
  obtain ⟨q,hq⟩ := (hv.2 ∅).mp ⟨∅,h0,by simp⟩
  have ds : ∀ ⦃i⦄, i ∈ σ → i ∉ τ := Finset.disjoint_left.mp hd
  have miss (c : Finset (Fin n)) (h : ¬ (c ∩ τ).Nonempty) : ∀ i, i ∈ c → i ∉ τ :=
    fun i hi ht => h ⟨i, Finset.mem_inter.mpr ⟨hi,ht⟩⟩
  have splitC (c) (hc : c ∈ C) : c ∩ τ ∪ σ ∈ C ∧ c ∩ τᶜ ∈ C := by
    by_cases h : (c ∩ τ).Nonempty
    · obtain ⟨e,he,rfl⟩ := dec c hc h
      have sub : ∀ i, i ∈ e → i ∈ τ := fun _ hi => he hi
      have h1 : (e ∪ σ) ∩ τ ∪ σ = e ∪ σ := by ext; grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      have h2 : (e ∪ σ) ∩ τᶜ = σ := by ext; grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      rw [h1,h2]
      exact ⟨hc,hs⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.empty_union]
      have neg := miss c h
      have eq : c ∩ τᶜ = c := by ext; grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      rw [eq]
      exact ⟨hs,hc⟩
  let E := EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let W : Fin n → Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) := fun i => if i ∈ τ then B ×ˢ V i else U i ×ˢ Set.univ
  have mw (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) (i : Fin n) :
      (x,y) ∈ W i ↔ if i ∈ τ then x ∈ B ∧ y ∈ V i else x ∈ U i := by
    unfold W
    split
    · rfl
    · exact and_iff_left (Set.mem_univ y)
  refine ⟨_,fun i => f ⁻¹' W i, ⟨?_,?_⟩,?_⟩
  · intro i
    apply IsOpen.preimage f.continuous
    unfold W
    split
    · exact bo.prod (hv.1 i)
    · exact (hu.1 i).prod isOpen_univ
  · intro c
    constructor
    · intro hc
      by_cases h : (c ∩ τ).Nonempty
      · obtain ⟨y,hy⟩ := (hv.2 _).mp ⟨c,hc,rfl⟩
        obtain ⟨e,he,rfl⟩ := dec c hc h
        have sub : ∀ i, i ∈ e → i ∈ τ := fun _ hi => he hi
        refine ⟨f.symm (p,y),fun i => ?_⟩
        simp only [Set.mem_preimage,f.apply_symm_apply,mw]
        split <;> simp [hp,hy,patch p hp] <;> grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      · have neg := miss c h
        obtain ⟨x,hx⟩ := (hu.2 _).mp ⟨c,hc,rfl⟩
        refine ⟨f.symm (x,q),fun i => ?_⟩
        simp only [Set.mem_preimage,f.apply_symm_apply,mw]
        split <;> simp [hq,hx] <;> grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
    · rintro ⟨z,hz⟩
      simp only [Set.mem_preimage] at hz
      generalize f z = w at hz
      obtain ⟨x,y⟩ := w
      by_cases h : x ∈ B
      · let t := Finset.univ.filter fun i => y ∈ V i
        obtain ⟨d,hd',eq⟩ := (hv.2 t).mpr ⟨y,by simp [t]⟩
        have eqc : c = d ∩ τ ∪ σ := by
          ext i
          specialize hz i
          rw [mw] at hz
          have hi := Finset.ext_iff.mp eq i
          simp [t] at hi
          have fixed := patch x h i
          split at hz <;> grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        rw [eqc]
        exact (splitC d hd').1
      · let t := Finset.univ.filter fun i => x ∈ U i
        obtain ⟨d,hd',eq⟩ := (hu.2 t).mpr ⟨x,by simp [t]⟩
        have eqc : c = d ∩ τᶜ := by
          ext i
          specialize hz i
          have hi := Finset.ext_iff.mp eq i
          simp [t] at hi
          rw [mw] at hz
          split at hz <;> (try simp [h] at hz) <;> grind only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        rw [eqc]
        exact (splitC d hd').2
  · intro i
    apply Convex.linear_preimage _ f.toLinearEquiv.toLinearMap
    unfold W
    split
    · exact bc.prod (cv i)
    · exact (cu i).prod convex_univ

theorem thicken {n : ℕ} (D : Set (Finset (Fin n))) (σ : Finset (Fin n))
    (h0 : ∅ ∈ D) (hs : σ ∈ D) (hc : IsConvexCode D) :
    ∃ (a : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin a))),
      Realizes D V ∧ (∀ i, Convex ℝ (V i)) ∧
      ∃ B : Set (EuclideanSpace ℝ (Fin a)), IsOpen B ∧ Convex ℝ B ∧ B.Nonempty ∧
        ∀ z ∈ B, ∀ i, z ∈ V i ↔ i ∈ σ := by
  classical
  obtain ⟨d,U,hu,cu⟩ := hc
  obtain ⟨p,hp⟩ := (hu.2 σ).mp hs
  have ho : IsOpen (⋂ i ∈ σ, U i) :=
    isOpen_biInter_finset fun i _ => hu.1 i
  have hm : p ∈ ⋂ i ∈ σ, U i := Set.mem_iInter₂.mpr fun i hi => (hp i).mpr hi
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ho p hm
  let E := EuclideanSpace ℝ (Fin d) × ℝ
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let K : Set E := {z | ‖z.1 - p‖ + z.2 < r}
  have ko : IsOpen K :=
    isOpen_lt (((continuous_fst.sub continuous_const).norm).add continuous_snd) continuous_const
  have kc : Convex ℝ K := by
    have hd : ConvexOn ℝ Set.univ (fun z : E => dist z.1 p) :=
      (convexOn_dist p convex_univ).comp_linearMap (LinearMap.fst ℝ _ ℝ)
    have ht : ConvexOn ℝ Set.univ (fun z : E => z.2) :=
      (LinearMap.snd ℝ _ ℝ).convexOn convex_univ
    simpa [K, dist_eq_norm] using (hd.add ht).convex_lt r
  let W : Fin n → Set E := fun i =>
    K ∩ (U i ×ˢ (if i ∈ σ then Set.univ else Set.Iio (0 : ℝ)))
  have mw (z : E) (i : Fin n) :
      z ∈ W i ↔ z ∈ K ∧ z.1 ∈ U i ∧ (i ∈ σ ∨ z.2 < 0) := by
    change (z ∈ K ∧ z.1 ∈ U i ∧ z.2 ∈ (if i ∈ σ then Set.univ else Set.Iio (0 : ℝ))) ↔ _
    by_cases hi : i ∈ σ <;> simp [hi]
  have top (z : E) (hz : z ∈ K) (ht : 0 ≤ z.2) : ∀ i, z ∈ W i ↔ i ∈ σ := by
    have h : z.1 ∈ Metric.ball p r := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact lt_of_le_of_lt (le_add_of_nonneg_right ht) hz
    intro i
    rw [mw]
    exact ⟨fun h' => h'.2.2.resolve_right (not_lt.mpr ht),
      fun hi => ⟨hz,Set.mem_iInter₂.mp (sub h) i hi,Or.inl hi⟩⟩
  let B : Set E := K ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  refine ⟨_,fun i => f ⁻¹' W i,⟨?_,?_⟩,?_,f ⁻¹' B,?_,?_,?_,?_⟩
  · intro i
    apply IsOpen.preimage f.continuous
    apply ko.inter
    apply (hu.1 i).prod
    split
    · exact isOpen_univ
    · exact isOpen_Iio
  · intro c
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (hu.2 c).mp h
      let z : E := (x,-‖x-p‖-1)
      have hz : z ∈ K := by
        change ‖x-p‖ + (-‖x-p‖-1) < r
        linarith
      have ht : z.2 < 0 := by
        change -‖x-p‖-1 < 0
        linarith [norm_nonneg (x-p)]
      refine ⟨f.symm z,fun i => ?_⟩
      rw [Set.mem_preimage,f.apply_symm_apply,mw]
      simpa only [hz,ht,or_true,and_true,true_and] using (show z.1 ∈ U i ↔ i ∈ c from hx i)
    · rintro ⟨x,hx⟩
      change ∀ i, f x ∈ W i ↔ i ∈ c at hx
      by_cases h : f x ∈ K
      · by_cases t : (f x).2 < 0
        · apply (hu.2 c).mpr
          refine ⟨(f x).1,fun i => ?_⟩
          simpa only [mw,h,t,or_true,true_and,and_true] using hx i
        · have eq : c = σ := Finset.ext fun i => (hx i).symm.trans (top _ h (le_of_not_gt t) i)
          exact eq.symm ▸ hs
      · have eq : c = ∅ := by
          ext i
          simp [← hx i,mw,h]
        exact eq.symm ▸ h0
  · intro i
    apply Convex.linear_preimage _ f.toLinearEquiv.toLinearMap
    apply kc.inter
    apply (cu i).prod
    split
    · exact convex_univ
    · exact convex_Iio _
  · exact (ko.inter (isOpen_univ.prod isOpen_Ioi)).preimage f.continuous
  · exact (kc.inter (convex_univ.prod (convex_Ioi _))).linear_preimage f.toLinearEquiv.toLinearMap
  · refine ⟨f.symm (p,r/2),?_⟩
    rw [Set.mem_preimage,f.apply_symm_apply]
    exact ⟨by change ‖p-p‖ + r/2 < r; simp; linarith,Set.mem_univ _,half_pos hr⟩
  · exact fun z hz => top (f z) hz.1 (le_of_lt hz.2.2)

end OMA.S_neural_code_decomposable_convexity

open OMA.S_neural_code_decomposable_convexity

theorem OMA.solution : type_of% @OMA.S_neural_code_decomposable_convexity.main := by
  intro n C h0 φ ψ hdisj hφ hφ' hψ' hψ hdec hemb hamb
  have eq : ψ = ψ ∩ φᶜ := (Finset.inter_eq_left.mpr fun i hi =>
    Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hi)).symm
  obtain ⟨a,U,hu,cu,B,bo,bc,bn,hp⟩ :=
    thicken (restrict C φᶜ) ψ ⟨∅,h0,by simp⟩ ⟨ψ,hψ,eq⟩ hamb
  exact glue C h0 ψ φ hdisj.symm hψ hdec hemb U hu cu B bo bc bn hp
