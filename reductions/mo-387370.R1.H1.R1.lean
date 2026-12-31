import OMAReductions.R_mo_387370_R1
import Mathlib

-- Reduction mo-387370.R1.H1.R1
-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/387370

namespace OMA.R_mo_387370_R1_H1_R1
open OMA.S_mo_387370 NormedSpace Set
open scoped RealInnerProductSpace

lemma unit_norm (x : S3) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

lemma radial {u : EuclideanSpace ℝ (Fin 4)} (hu : u ≠ 0) :
    ∃ x : S3, u = ‖u‖ • x.val :=
  ⟨⟨normalize u,mem_sphere_zero_iff_norm.mpr (norm_normalize hu)⟩,
    (norm_smul_normalize u).symm⟩

lemma unit_ext {u v : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ x : S3, ⟪u,x.val⟫ = ⟪v,x.val⟫) : u = v := by
  apply ext_inner_right ℝ
  intro w
  by_cases hw : w = 0
  · simp [hw]
  obtain ⟨x, hx⟩ := radial hw
  rw [hx,real_inner_smul_right,real_inner_smul_right,h]

lemma linear_ext {f g : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (h : ∀ x : S3, f x = g x) : f = g := by
  apply LinearIsometryEquiv.ext
  intro x
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨y,hy⟩ := radial hz
  rw [hy,map_smul,map_smul,h y]

/-- Chordal distances determine the inner products of unit vectors.
The radial extension is characterized by all its scalar products. -/
lemma extend_action (f : S3 → S3) (onto : Function.Surjective f)
    (iso : ∀ x y, dist (f x) (f y) = dist x y) :
    ∃ L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ x : S3, L x = (f x).val := by
  have dot (x y : S3) : ⟪(f x).val,(f y).val⟫ = ⟪x.val,y.val⟫ := by
    have eq := iso x y
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm] at eq
    have e := congrArg (fun t : ℝ => t^2) eq
    simp only [norm_sub_sq_real,unit_norm] at e
    linarith
  have ex (u : EuclideanSpace ℝ (Fin 4)) : ∃ v : EuclideanSpace ℝ (Fin 4),
      ∀ y : S3, ⟪v,(f y).val⟫ = ⟪u,y.val⟫ := by
    by_cases h : u = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨x,hx⟩ := radial h
    refine ⟨‖u‖ • (f x).val,fun y => ?_⟩
    rw [real_inner_smul_left,dot,← real_inner_smul_left,hx.symm]
  choose T ht using ex
  have uniq {u v : EuclideanSpace ℝ (Fin 4)}
      (h : ∀ y : S3, ⟪v,(f y).val⟫ = ⟪u,y.val⟫) : T u = v := by
    apply unit_ext
    intro x
    obtain ⟨y,rfl⟩ := onto x
    exact (ht u y).trans (h y).symm
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := T
      map_add' := by
        intro u v
        apply uniq
        intro y
        rw [inner_add_left,ht,ht,inner_add_left]
      map_smul' := by
        intro c u
        change T (c • u) = c • T u
        apply uniq
        intro y
        rw [real_inner_smul_left,ht,real_inner_smul_left] }
  have agrees (x : S3) : L x = (f x).val := uniq (dot x)
  have normL : ∀ u, ‖L u‖ = ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    obtain ⟨x,hx⟩ := radial hu
    conv_lhs => rw [hx,map_smul,agrees,norm_smul,unit_norm,mul_one]
    exact Real.norm_of_nonneg (norm_nonneg _)
  let I : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := ⟨L,normL⟩
  exact ⟨I.toLinearIsometryEquiv rfl,agrees⟩

/-- Nonexpansion after one change of coordinates suffices. The inverse
element gives equality, and agreement on the sphere forces the group law. -/
lemma linearize {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) (h : S3 ≃ₜ S3)
    (small : ∀ (g : G) (x y : S3), dist (h (ρ g x)) (h (ρ g y)) ≤ dist (h x) (h y)) :
    ∃ σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      ∀ (g : G) (x : S3), (h (ρ g x)).val = σ g (h x) := by
  have eq (g : G) (x y : S3) :
      dist (h (ρ g x)) (h (ρ g y)) = dist (h x) (h y) := by
    apply le_antisymm (small g x y)
    have back := small g⁻¹ (ρ g x) (ρ g y)
    rwa [← Homeomorph.mul_apply (ρ g⁻¹) (ρ g) x,
      ← Homeomorph.mul_apply (ρ g⁻¹) (ρ g) y,← map_mul,inv_mul_cancel,
      map_one,Homeomorph.one_apply,Homeomorph.one_apply] at back
  have each (g : G) :
      ∃ L : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
        ∀ x : S3, L (h x) = (h (ρ g x)).val := by
    let f := (h.symm.trans (ρ g)).trans h
    have iso : ∀ x y, dist (f x) (f y) = dist x y := by
      intro x y
      change dist (h (ρ g (h.symm x))) (h (ρ g (h.symm y))) = _
      rw [eq,h.apply_symm_apply,h.apply_symm_apply]
    obtain ⟨L,hL⟩ := extend_action f f.surjective iso
    refine ⟨L,fun x => ?_⟩
    rw [hL]
    change (h (ρ g (h.symm (h x)))).val = _
    rw [h.symm_apply_apply]
  choose T ht using each
  let σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    { toFun := T
      map_one' := by
        apply linear_ext
        intro x
        obtain ⟨y,rfl⟩ := h.surjective x
        rw [ht,map_one]
        rfl
      map_mul' := by
        intro a b
        apply linear_ext
        intro x
        obtain ⟨y,rfl⟩ := h.surjective x
        change T (a*b) (h y) = T a (T b (h y))
        rw [ht,ht,ht,map_mul]
        rfl }
  exact ⟨σ,fun g x => (ht g x).symm⟩

/-- A closed set of permitted pairs of distances, meeting either
coordinate axis only at the origin, controls both directions. -/
lemma graph_homeo (K : Set (ℝ × ℝ)) (closed : IsClosed K)
    (axis : ∀ p ∈ K, p.1 = 0 ↔ p.2 = 0) (u v : S3 → S3)
    (ok : ∀ x y, (dist x (v y),dist (u x) y) ∈ K) :
    ∃ h : S3 ≃ₜ S3, ∀ x, h x = u x := by
  have inv (x y) : x = v y ↔ u x = y := by
    simpa only [dist_eq_zero] using axis _ (ok x y)
  let e : S3 ≃ S3 := ⟨u,v,fun x => ((inv x _).mpr rfl).symm,fun y => (inv _ y).mp rfl⟩
  have graph : IsClosed {p : S3 × S3 | u p.1 = p.2} := by
    have desc : {p : S3 × S3 | u p.1 = p.2} =
        ⋂ y : S3, {p : S3 × S3 | (dist p.1 (v y),dist p.2 y) ∈ K} := by
      ext ⟨x,z⟩
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · rintro rfl y
        exact ok x y
      · intro hyp
        have h := (axis _ (hyp z)).mpr (dist_self z)
        exact (inv x z).mp (dist_eq_zero.mp h)
    rw [desc]
    exact isClosed_iInter fun y => closed.preimage
      ((continuous_fst.dist (continuous_const (y := v y))).prodMk
        (continuous_snd.dist (continuous_const (y := y))))
  have cont : Continuous u := by
    rw [continuous_iff_isClosed]
    intro s hs
    have eq : u ⁻¹' s = Prod.fst '' ({p : S3 × S3 | u p.1 = p.2} ∩ Prod.snd ⁻¹' s) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,u x),⟨rfl,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨(h : u x = y),(hy : y ∈ s)⟩,rfl⟩
        exact h.symm ▸ hy
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (graph.inter (hs.preimage continuous_snd))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) cont,fun _ => rfl⟩

/-- The finite conditions use only u and v at the named points and u
at their translates. There is no regularity or bijectivity hypothesis
on these variables, and the choices need not agree between tests. -/
theorem finite_criterion {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) :
    (∃ (h : S3 ≃ₜ S3)
      (σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
      ∀ (g : G) (x : S3), (h (ρ g x)).val = σ g (h x)) ↔
    ∃ K : Set (ℝ × ℝ), IsClosed K ∧ (∀ p ∈ K, p.1 = 0 ↔ p.2 = 0) ∧
      ∀ F : Finset (S3 × S3), ∃ u v : S3 → S3, ∀ p ∈ F,
        (dist p.1 (v p.2), dist (u p.1) p.2) ∈ K ∧
        ∀ g, dist (u (ρ g p.1)) (u (ρ g p.2)) ≤ dist (u p.1) (u p.2) := by
  constructor
  · rintro ⟨h,σ,hσ⟩
    let D := fun p : S3 × S3 => (dist p.1 (h.symm p.2),dist (h p.1) p.2)
    have cc : Continuous D := by unfold D; fun_prop
    refine ⟨range D,(isCompact_range cc).isClosed,?_,?_⟩
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      change dist x (h.symm y) = 0 ↔ dist (h x) y = 0
      rw [dist_eq_zero,dist_eq_zero]
      exact h.toEquiv.eq_symm_apply
    · intro F
      refine ⟨h,h.symm,fun p _ => ⟨⟨p,rfl⟩,fun g => ?_⟩⟩
      rw [Subtype.dist_eq,Subtype.dist_eq,hσ,hσ,(σ g).isometry.dist_eq]
  · rintro ⟨K,cK,axis,localK⟩
    let T := fun p : S3 × S3 => {w : (S3 → S3) × (S3 → S3) |
      (dist p.1 (w.2 p.2), dist (w.1 p.1) p.2) ∈ K ∧
      ∀ g, dist (w.1 (ρ g p.1)) (w.1 (ρ g p.2)) ≤ dist (w.1 p.1) (w.1 p.2)}
    have tc (p : S3 × S3) : IsClosed (T p) := by
      unfold T
      rw [ofPred_and,ofPred_forall]
      refine IsClosed.inter ?_ (isClosed_iInter fun g => isClosed_le ?_ ?_)
      · apply IsClosed.preimage _ cK
        fun_prop
      · fun_prop
      · fun_prop
    have fp (F : Finset (S3 × S3)) : (univ ∩ ⋂ p ∈ F, T p).Nonempty := by
      obtain ⟨u,v,test⟩ := localK F
      exact ⟨(u,v),mem_univ _,mem_iInter.mpr fun p => mem_iInter.mpr fun hp => test p hp⟩
    obtain ⟨⟨u,v⟩,_,good⟩ := isCompact_univ.inter_iInter_nonempty T tc fp
    have pair (x y : S3) := mem_iInter.mp good (x,y)
    obtain ⟨h,hh⟩ := graph_homeo K cK axis u v (fun x y => (pair x y).1)
    refine ⟨h,linearize ρ h ?_⟩
    intro g x y
    simp only [hh]
    exact (pair x y).2 g

/-- Effective free actions that expand at least one distance. -/
def H1 : Prop :=
  ∀ (H : Subgroup (S3 ≃ₜ S3)) [Finite H],
    (∀ g : H, ∃ K, LipschitzWith K (g.val)) →
    (∃ (g : H) (x y : S3), dist x y < dist (g.val x) (g.val y)) →
    (∀ (g : H), g ≠ 1 → ∀ x : S3, g.val x ≠ x) →
    ∃ K : Set (ℝ × ℝ), IsClosed K ∧ (∀ p ∈ K, p.1 = 0 ↔ p.2 = 0) ∧
      ∀ F : Finset (S3 × S3), ∃ u v : S3 → S3, ∀ p ∈ F,
        (dist p.1 (v p.2), dist (u p.1) p.2) ∈ K ∧
        ∀ g : H, dist (u (g.val p.1)) (u (g.val p.2)) ≤ dist (u p.1) (u p.2)

/-- Effective actions with a nontrivial point stabilizer, again excluding
the nonexpanding case. -/
def H2 : Prop :=
  ∀ (H : Subgroup (S3 ≃ₜ S3)) [Finite H],
    (∀ g : H, ∃ K, LipschitzWith K (g.val)) →
    (∃ (g : H) (x y : S3), dist x y < dist (g.val x) (g.val y)) →
    (∃ (g : H), g ≠ 1 ∧ ∃ x : S3, g.val x = x) →
    ∃ K : Set (ℝ × ℝ), IsClosed K ∧ (∀ p ∈ K, p.1 = 0 ↔ p.2 = 0) ∧
      ∀ F : Finset (S3 × S3), ∃ u v : S3 → S3, ∀ p ∈ F,
        (dist p.1 (v p.2), dist (u p.1) p.2) ∈ K ∧
        ∀ g : H, dist (u (g.val p.1)) (u (g.val p.2)) ≤ dist (u p.1) (u p.2)

lemma necessary (ok : OMA.R_mo_387370_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro H hH lip _ _ <;>
    exact (finite_criterion H.subtype).mp (ok H H.subtype ⟨1⟩ lip)

theorem main : H1 → H2 → OMA.R_mo_387370_R1.H1 := by
  intro free fixed G _ _ ρ _ lip
  let H := ρ.range
  have : Finite H := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have reg (g : H) : ∃ K, LipschitzWith K g.val := by
    obtain ⟨a,rfl⟩ := ρ.rangeRestrict_surjective g
    exact lip a
  by_cases expands : ∃ (g : H) (x y : S3), dist x y < dist (g.val x) (g.val y)
  · have lin : ∃ (h : S3 ≃ₜ S3)
        (σ : H →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
        ∀ (g : H) (x : S3), (h (g.val x)).val = σ g (h x) := by
      apply (finite_criterion H.subtype).mpr
      by_cases stab : ∃ (g : H), g ≠ 1 ∧ ∃ x : S3, g.val x = x
      · exact fixed H reg expands stab
      · exact free H reg expands (fun g hg x hx => stab ⟨g,hg,x,hx⟩)
    obtain ⟨h,σ,hσ⟩ := lin
    exact ⟨h,σ.comp ρ.rangeRestrict,fun g x => hσ (ρ.rangeRestrict g) x⟩
  · refine ⟨Homeomorph.refl _,linearize ρ (Homeomorph.refl _) ?_⟩
    intro g x y
    exact le_of_not_gt fun gt => expands ⟨ρ.rangeRestrict g,x,y,gt⟩

end OMA.R_mo_387370_R1_H1_R1
