import OMAReductions.R_mo_510489_R1_H1_R1
import Mathlib

/-!
# From bounded-side extension to exterior extension
Credit: @Aranduil. Source: MathOverflow 510489.

This is a direct conditional proof. We use planar inversion to exchange
the two sides and an explicit Lipschitz perturbation of the identity to
move the marked point of the disk. For background on the classical inversion
argument see also https://github.com/alonamaloh/schoenflies-lean.
-/

open Set Metric Filter Bornology EuclideanGeometry
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section
namespace OutsideJordan

abbrev S := sphere (0 : Plane) 1
abbrev L (K : Set Plane) := K ∪ {x | x ∉ K ∧ IsBounded (connectedComponentIn Kᶜ x)}
abbrev R (K : Set Plane) := K ∪ {x | x ∉ K ∧ ¬ IsBounded (connectedComponentIn Kᶜ x)}
abbrev U (K : Set Plane) := L K \ K
abbrev V (K : Set Plane) := R K \ K

abbrev Inside := OMA.R_mo_510489_R1_H1_R1.H1
abbrev Jordan (C : Set Plane) := Nonempty (S ≃ₜ C)

variable {C D : Set Plane} {x a : Plane}


/-- The two open sides of a closed set, with no separation theorem assumed. -/
lemma mem_U : x ∈ U C ↔ x ∉ C ∧ IsBounded (connectedComponentIn Cᶜ x) := by
  change (_ ∨ _ ∧ _) ∧ _ ↔ _
  tauto

lemma mem_V : x ∈ V C ↔ x ∉ C ∧ ¬ IsBounded (connectedComponentIn Cᶜ x) := by
  change (_ ∨ _ ∧ _) ∧ _ ↔ _
  tauto

lemma UV : Disjoint (U C) (V C) := by
  rw [Set.disjoint_left]
  exact fun _ hu hv => (mem_V.mp hv).2 (mem_U.mp hu).2

lemma partition (h : x ∉ C) : x ∈ U C ∨ x ∈ V C := by
  simp only [mem_U,mem_V,h,not_false_eq_true,true_and,or_not]

lemma UV_open (closed : IsClosed C) : IsOpen (U C) ∧ IsOpen (V C) := by
  have aux (W : Set Plane) (P : Set Plane → Prop)
      (e : ∀ y, y ∈ W ↔ y ∉ C ∧ P (connectedComponentIn Cᶜ y)) : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨nx,px⟩ := (e x).mp hx
    refine ⟨connectedComponentIn Cᶜ x,?_,closed.isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn nx⟩
    intro y hy
    exact (e y).mpr ⟨connectedComponentIn_subset _ _ hy, by
      rw [← connectedComponentIn_eq hy]
      exact px⟩
  exact ⟨aux _ IsBounded (fun _ => mem_U),aux _ (fun s => ¬ IsBounded s) (fun _ => mem_V)⟩

lemma small_side (hx : ‖x‖ < 1) : x ∈ U S := by
  have nx : x ∉ S := fun h => hx.ne (mem_sphere_zero_iff_norm.mp h)
  refine mem_U.mpr ⟨nx,?_⟩
  have sub : connectedComponentIn Sᶜ x ⊆ {z | ‖z‖ < 1} ∪ {z | 1 < ‖z‖} := by
    intro y hy
    exact lt_or_gt_of_ne (fun e : ‖y‖ = 1 => connectedComponentIn_subset Sᶜ x hy
      (mem_sphere_zero_iff_norm.mpr e))
  have b := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_norm continuous_const)
      (isOpen_lt continuous_const continuous_norm)
      (Set.disjoint_left.mpr fun y h g => (not_lt.mpr (le_of_lt (show ‖y‖ < 1 from h))) (show 1 < ‖y‖ from g)) sub
      ⟨x,mem_connectedComponentIn nx,hx⟩
  exact (isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset
    (fun _ h => mem_closedBall_zero_iff.mpr (le_of_lt (b h)))

lemma large_side (hx : 1 < ‖x‖) : x ∈ V S := by
  have nx : x ∉ S := fun h => hx.ne' (mem_sphere_zero_iff_norm.mp h)
  refine mem_V.mpr ⟨nx,?_⟩
  let f : ℝ → Plane := fun t => t • x
  have big (t : ℝ) (ht : 1 ≤ t) : t < ‖f t‖ := by
    rw [show f t = t • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    nlinarith
  have sub : f '' Ici 1 ⊆ connectedComponentIn Sᶜ x := by
    apply (isPreconnected_Ici.image f (by unfold f; fun_prop)).subset_connectedComponentIn
    · exact ⟨1,mem_Ici.mpr le_rfl,one_smul ℝ x⟩
    rintro _ ⟨t,ht,rfl⟩
    exact fun h => (lt_of_le_of_lt ht (big t ht)).ne' (mem_sphere_zero_iff_norm.mp h)
  intro bounded
  obtain ⟨r,hr⟩ := bounded.subset_closedBall 0
  have g := mem_closedBall_zero_iff.mp (hr (sub ⟨max 1 r,mem_Ici.mpr (le_max_left _ _),rfl⟩))
  exact (big (max 1 r) (le_max_left _ _)).not_ge (g.trans (le_max_right _ _))

lemma unit_disk : L S = closedBall (0 : Plane) 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    by_contra! g
    have z := large_side g
    exact Set.disjoint_left.mp UV ⟨h,z.2⟩ z
  intro h
  rcases h.eq_or_lt with e|lt
  · exact Or.inl (mem_sphere_zero_iff_norm.mpr e)
  exact (small_side lt).1


/-- A chart of the closed disk matching the given boundary data. -/
abbrev Disk := closedBall (0 : Plane) 1
def rim (x : S) : Disk :=
  ⟨x,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.property).le⟩
def centerPt : Disk := ⟨0,by simp⟩
def bd (x : C) : L C := ⟨x,Or.inl x.property⟩

lemma chart (inside : Inside) (e : S ≃ₜ C) :
    ∃ F : Disk ≃ₜ L C, ∀ x : S, F (rim x) = bd (e x) := by
  obtain ⟨F,hF⟩ := inside (C := S) (D := C) ⟨Homeomorph.refl S⟩ ⟨e⟩ e
  refine ⟨(Homeomorph.setCongr unit_disk.symm).trans F,?_⟩
  intro x
  exact Subtype.ext (hF x)

lemma chart_mem (e : S ≃ₜ C) (F : Disk ≃ₜ L C) (hF : ∀ x : S, F (rim x) = bd (e x))
    (y : Disk) : (F y).val ∈ U C ↔ ‖y.val‖ < 1 := by
  constructor
  · intro u
    have le := mem_closedBall_zero_iff.mp y.property
    exact lt_of_le_of_ne le (fun eq => by
      let z : S := ⟨y.val,mem_sphere_zero_iff_norm.mpr eq⟩
      have h : F y = bd (e z) := hF z
      exact u.2 (by rw [h]; exact (e z).property))
  intro sm
  refine ⟨(F y).property, fun h => ?_⟩
  let z : C := ⟨(F y).val,h⟩
  have hz := hF (e.symm z)
  rw [e.apply_symm_apply] at hz
  have hy : rim (e.symm z) = y := F.injective hz
  rw [← hy] at sm
  exact sm.ne (mem_sphere_zero_iff_norm.mp (e.symm z).property)

lemma jordan_closed (h : Jordan C) : IsClosed C := by
  obtain ⟨e⟩ := h
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed

lemma chart_sides (inside : Inside) (h : Jordan C) :
    IsBounded (L C) ∧ IsConnected (U C) := by
  obtain ⟨e⟩ := h
  obtain ⟨F,hF⟩ := chart inside e
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨(isCompact_iff_compactSpace.mpr F.compactSpace).isBounded,?_⟩
  let B := ball (0 : Plane) 1
  let i : B → Disk := fun y => ⟨y, ball_subset_closedBall y.property⟩
  let f : B → Plane := fun y => (F (i y)).val
  have cont : Continuous f := by unfold f i; fun_prop
  have eB : f '' univ = U C := by
    ext y
    constructor
    · rintro ⟨t,_,rfl⟩
      exact (chart_mem e F hF (i t)).mpr (mem_ball_zero_iff.mp t.property)
    intro hy
    let v : L C := ⟨y,hy.1⟩
    let t := F.symm v
    have st : ‖t.val‖ < 1 := (chart_mem e F hF t).mp (by
      unfold t
      rw [F.apply_symm_apply]
      exact hy)
    refine ⟨⟨t.val,mem_ball_zero_iff.mpr st⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (F.apply_symm_apply v)
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp (isConnected_ball (by norm_num))
  rw [← eB]
  exact isConnected_univ.image _ cont.continuousOn

/-- Fix the unit circle pointwise while moving the center to any prescribed
interior point. The error from the identity is Lipschitz with constant ‖a‖. -/
lemma recenter (v : Disk) (hv : ‖v.val‖ < 1) :
    ∃ H : Disk ≃ₜ Disk, H centerPt = v ∧ ∀ x : S, H (rim x) = rim x := by
  let a := v.val
  let f : Plane → Plane := fun z => z + (1-‖z‖) • a
  let idL := ContinuousLinearEquiv.refl ℝ Plane
  have near : ApproximatesLinearOn f (idL : Plane →L[ℝ] Plane) univ ‖a‖₊ := by
    intro x _ y _
    change ‖f x - f y - (x-y)‖ ≤ ‖a‖ * ‖x-y‖
    have eq : f x - f y - (x-y) = (‖y‖-‖x‖) • a := by
      unfold f
      module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)
  have small : ‖a‖₊ < ‖(idL.symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    unfold idL
    rw [ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnnorm_id,inv_one]
    exact NNReal.coe_lt_coe.mp hv
  let T := near.toHomeomorph f (Or.inr small)
  have preserve (x : Plane) : x ∈ Disk ↔ T x ∈ Disk := by
    change x ∈ closedBall 0 1 ↔ f x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff]
    have diff := norm_le_norm_add_norm_sub (f x) x
    have ha : ‖a‖ < 1 := hv
    constructor
    · intro h
      have hh := norm_add_le x ((1-‖x‖) • a)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at hh
      unfold f
      nlinarith
    intro h
    by_contra! lt
    rw [show f x - x = (1-‖x‖) • a by unfold f; abel,
        norm_smul,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr lt)] at diff
    nlinarith
  refine ⟨T.subtype preserve,Subtype.ext ?_,?_⟩
  · change f 0 = a
    simp [f]
  intro z
  apply Subtype.ext
  change f z.val = z.val
  simp [f, mem_sphere_zero_iff_norm.mp z.property]

lemma marked_chart (inside : Inside) (e : S ≃ₜ C) (p : L C) (hp : p.val ∉ C) :
    ∃ F : Disk ≃ₜ L C, F centerPt = p ∧ ∀ x : S, F (rim x) = bd (e x) := by
  obtain ⟨F,hF⟩ := chart inside e
  have ha : ‖(F.symm p).val‖ < 1 := (chart_mem e F hF _).mp (by
    rw [F.apply_symm_apply]
    exact ⟨p.property,hp⟩)
  obtain ⟨H,h0,hH⟩ := recenter (F.symm p) ha
  exact ⟨H.trans F,by rw [Homeomorph.trans_apply,h0,F.apply_symm_apply],
    fun z => by rw [Homeomorph.trans_apply,hH,hF]⟩

lemma marked (inside : Inside) (hC : Jordan C) (e : C ≃ₜ D)
    (p : L C) (q : L D) (hp : p.val ∉ C) (hq : q.val ∉ D) :
    ∃ E : L C ≃ₜ L D, E p = q ∧ ∀ x : C, E (bd x) = bd (e x) := by
  obtain ⟨i⟩ := hC
  obtain ⟨F,hpF,hF⟩ := marked_chart inside i p hp
  obtain ⟨G,hqG,hG⟩ := marked_chart inside (i.trans e) q hq
  refine ⟨F.symm.trans G, ?_, ?_⟩
  · rw [Homeomorph.trans_apply,← hpF,F.symm_apply_apply,hqG]
  intro x
  have hh := hF (i.symm x)
  rw [i.apply_symm_apply] at hh
  rw [Homeomorph.trans_apply,← hh,F.symm_apply_apply,hG,Homeomorph.trans_apply,i.apply_symm_apply]

abbrev flipAt (a x : Plane) := inversion a 1 x
abbrev mirror (a : Plane) (C : Set Plane) := flipAt a ⁻¹' C

lemma flip_flip (a x : Plane) : flipAt a (flipAt a x) = x :=
  inversion_involutive a one_ne_zero x

lemma flip_cont (h : x ≠ a) : ContinuousAt (flipAt a) x :=
  continuousAt_const.inversion continuousAt_const continuousAt_id h

lemma mirror_ne (ha : a ∉ C) : a ∉ mirror a C := by
  change inversion a 1 a ∉ C
  rwa [inversion_self]

def mirrorHomeo (ha : a ∉ C) : C ≃ₜ mirror a C where
  toFun x := ⟨flipAt a x,by change flipAt a (flipAt a x) ∈ C;rw [flip_flip];exact x.property⟩
  invFun y := ⟨flipAt a y,y.property⟩
  left_inv x := Subtype.ext (flip_flip a x)
  right_inv y := Subtype.ext (flip_flip a y)
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro x
    exact (flip_cont (show x.val ≠ a from fun h => ha (h ▸ x.property))).comp
      continuous_subtype_val.continuousAt
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro x
    exact (flip_cont (show x.val ≠ a from fun h => mirror_ne ha (by simpa only [h] using x.property))).comp
      continuous_subtype_val.continuousAt

/-- The exterior after inversion, compactified by adding the center. -/
abbrev A (a : Plane) (C : Set Plane) := {y | y = a ∨ flipAt a y ∈ V C}
abbrev B (a : Plane) (C : Set Plane) := {y | y ≠ a ∧ flipAt a y ∈ U C}

lemma open_A (closed : IsClosed C) (bounded : IsBounded (L C)) (a : Plane) :
    IsOpen (A a C) := by
  rw [isOpen_iff_mem_nhds]
  intro y h
  by_cases eq : y = a
  · subst y
    have ev : ∀ᶠ z in 𝓝[≠] a, flipAt a z ∉ L C :=
      (tendsto_inversion_nhdsNE_center_cobounded (c := a) one_ne_zero)
        (isBounded_def.mp bounded)
    rw [eventually_nhdsWithin_iff] at ev
    change ∀ᶠ z in 𝓝 a, z = a ∨ flipAt a z ∈ V C
    filter_upwards [ev] with z hz
    by_cases e : z = a
    · exact Or.inl e
    have outside := hz e
    refine Or.inr (mem_V.mpr ⟨fun g => outside (Or.inl g),?_⟩)
    exact fun b => outside (Or.inr ⟨fun g => outside (Or.inl g),b⟩)
  exact mem_of_superset ((flip_cont eq).preimage_mem_nhds
    ((UV_open closed).2.mem_nhds (h.resolve_left eq))) (fun _ g => Or.inr g)

lemma open_B (closed : IsClosed C) (a : Plane) : IsOpen (B a C) := by
  rw [isOpen_iff_mem_nhds]
  intro y h
  have o : ({a}ᶜ : Set Plane) ∈ 𝓝 y := isClosed_singleton.isOpen_compl.mem_nhds h.1
  exact inter_mem o ((flip_cont h.1).preimage_mem_nhds ((UV_open closed).1.mem_nhds h.2))

lemma bounded_A (closed : IsClosed C) (ha : a ∈ U C) : IsBounded (A a C) := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ((UV_open closed).1.mem_nhds ha)
  apply (isBounded_closedBall (x := a) (r := ε⁻¹)).subset
  intro y hy
  rw [mem_closedBall]
  by_cases eq : y = a
  · rw [eq,dist_self];exact (inv_pos.mpr he).le
  by_contra! lt
  have sm : flipAt a y ∈ ball a ε := by
    rw [mem_ball,flipAt,dist_inversion_center,one_pow,one_div]
    exact (inv_lt_comm₀ (dist_pos.mpr eq) he).mpr lt
  exact Set.disjoint_left.mp UV (sub sm) (hy.resolve_left eq)

/-- The marked open set A is exactly the union of bounded components for the
reflected curve. This only needs connectedness of the bounded side there,
which follows from the given bounded-side extension. -/
lemma exchange (inside : Inside) (hc : Jordan C) (ha : a ∈ U C) :
    U (mirror a C) = A a C := by
  have closed := jordan_closed hc
  have opA := open_A closed (chart_sides inside hc).1 a
  have opB := open_B closed a
  have bdA := bounded_A closed ha
  have dj : Disjoint (A a C) (B a C) :=
    Set.disjoint_left.mpr fun _ h g =>
      Set.disjoint_left.mp UV g.2 (h.resolve_left g.1)
  have cover : (mirror a C)ᶜ ⊆ A a C ∪ B a C := by
    intro z hz
    by_cases e : z = a
    · exact Or.inl (Or.inl e)
    rcases partition (show flipAt a z ∉ C from hz) with u|v
    · exact Or.inr ⟨e,u⟩
    exact Or.inl (Or.inr v)
  have sub : A a C ⊆ U (mirror a C) := by
    intro z hz
    have out : z ∉ mirror a C := by
      rcases hz with rfl|v
      · exact mirror_ne ha.2
      exact v.2
    exact mem_U.mpr ⟨out,bdA.subset
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union opA opB dj
        ((connectedComponentIn_subset _ _).trans cover)
        ⟨z,mem_connectedComponentIn out,hz⟩)⟩
  have jc : Jordan (mirror a C) := ⟨hc.some.trans (mirrorHomeo ha.2)⟩
  have aA : a ∈ A a C := Or.inl rfl
  exact Set.Subset.antisymm ((chart_sides inside jc).2.isPreconnected.subset_left_of_subset_union
    opA opB dj (fun _ h => cover h.2) ⟨a,sub aA,aA⟩) sub

lemma pole (inside : Inside) (hc : Jordan C) (ha : a ∈ U C) :
    a ∈ U (mirror a C) := by
  rw [exchange inside hc ha]
  exact Or.inl rfl

lemma puncture (inside : Inside) (hc : Jordan C) (ha : a ∈ U C) (y : Plane) :
    y ∈ R C ↔ flipAt a y ∈ L (mirror a C) ∧ flipAt a y ≠ a := by
  have ne : y ∈ R C → y ≠ a := by
    rintro h rfl
    exact Set.disjoint_left.mp UV ha ⟨h,ha.2⟩
  have bdry : flipAt a y ∈ mirror a C ↔ y ∈ C := by
    change flipAt a (flipAt a y) ∈ C ↔ _
    rw [flip_flip]
  constructor
  · intro h
    have fne : flipAt a y ≠ a := fun e => ne h ((inversion_eq_center one_ne_zero).mp e)
    refine ⟨?_,fne⟩
    by_cases hy : y ∈ C
    · exact Or.inl (bdry.mpr hy)
    have u : flipAt a y ∈ U (mirror a C) := by
      rw [exchange inside hc ha]
      exact Or.inr (by rw [flip_flip]; exact ⟨h,hy⟩)
    exact u.1
  rintro ⟨h,e⟩
  by_cases hy : y ∈ C
  · exact Or.inl hy
  have u : flipAt a y ∈ U (mirror a C) := ⟨h,fun hc' => hy (bdry.mp hc')⟩
  rw [exchange inside hc ha] at u
  have v : flipAt a (flipAt a y) ∈ V C := u.resolve_left e
  rw [flip_flip] at v
  exact v.1

def extBd (x : C) : R C := ⟨x,Or.inl x.property⟩

lemma exterior_chart (inside : Inside) (hc : Jordan C) (ha : a ∈ U C)
    (p : L (mirror a C)) (hp : p.val = a) :
    ∃ G : R C ≃ₜ {z : L (mirror a C) // z ≠ p},
      ∀ x : C, (G (extBd x)).val = bd (mirrorHomeo ha.2 x) := by
  let Z := {z : L (mirror a C) // z ≠ p}
  have neq (z : Z) : z.val.val ≠ a :=
    fun e => z.property (Subtype.ext (e.trans hp.symm))
  let f : R C → Z := fun y =>
    ⟨⟨flipAt a y,(puncture inside hc ha y).mp y.property |>.1⟩, by
      intro e
      exact ((puncture inside hc ha y).mp y.property).2
        ((congrArg Subtype.val e).trans hp)⟩
  let g : Z → R C := fun z => ⟨flipAt a z.val.val, by
    apply (puncture inside hc ha _).mpr
    rw [flip_flip]
    exact ⟨z.val.property,neq z⟩⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro y
    have ne : y.val ≠ a := by
      intro e
      have h : a ∈ R C := e ▸ y.property
      exact Set.disjoint_left.mp UV ha ⟨h,ha.2⟩
    exact (flip_cont ne).comp continuous_subtype_val.continuousAt
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro z
    have proj : Continuous (fun u : Z => u.val) := continuous_subtype_val
    have d : ContinuousAt (fun u : Z => u.val.val) z := (continuous_subtype_val.comp proj).continuousAt
    exact ContinuousAt.comp (f := fun u : Z => u.val.val) (x := z) (g := flipAt a) (flip_cont (neq z)) d
  have l : Function.LeftInverse g f := fun y => Subtype.ext (flip_flip a y.val)
  have r : Function.RightInverse g f := fun z => Subtype.ext (Subtype.ext (flip_flip a z.val.val))
  exact ⟨⟨⟨f,g,l,r⟩,cf,cg⟩,fun x => rfl⟩

lemma outer (inside : Inside) (hc : Jordan C) (hd : Jordan D) (e : C ≃ₜ D) :
    ∃ G : R C ≃ₜ R D, ∀ x : C, (G (extBd x)).val = (e x).val := by
  obtain ⟨a,ha⟩ := (chart_sides inside hc).2.nonempty
  obtain ⟨b,hb⟩ := (chart_sides inside hd).2.nonempty
  let p : L (mirror a C) := ⟨a,(pole inside hc ha).1⟩
  let q : L (mirror b D) := ⟨b,(pole inside hd hb).1⟩
  obtain ⟨F,hF⟩ := exterior_chart inside hc ha p rfl
  obtain ⟨G,hG⟩ := exterior_chart inside hd hb q rfl
  let t := (mirrorHomeo ha.2).symm.trans (e.trans (mirrorHomeo hb.2))
  have jc : Jordan (mirror a C) := ⟨hc.some.trans (mirrorHomeo ha.2)⟩
  obtain ⟨E,key,hE⟩ := marked inside jc t p q (mirror_ne ha.2) (mirror_ne hb.2)
  have eq (z : L (mirror a C)) : z ≠ p ↔ E z ≠ q := by
    rw [← key,E.injective.ne_iff]
  let M := E.subtype (p := (· ≠ p)) (q := (· ≠ q)) eq
  refine ⟨(F.trans M).trans G.symm,?_⟩
  intro x
  have corr : M (F (extBd x)) = G (extBd (e x)) := by
    apply Subtype.ext
    change E (F (extBd x)).val = _
    rw [hF,hE,hG]
    simp only [t,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,corr,G.symm_apply_apply]
  rfl

end OutsideJordan
end

theorem OMA.solution : OMA.R_mo_510489_R1_H1_R1.H2 := by
  intro inside C D hc hd e
  exact OutsideJordan.outer inside hc hd e


