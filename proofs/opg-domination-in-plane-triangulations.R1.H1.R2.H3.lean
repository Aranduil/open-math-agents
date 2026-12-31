import OMAReductions.R_opg_domination_in_plane_triangulations_R1_H1_R2
-- Source: proofs/opg-domination-in-plane-triangulations.R1.H1.R2.H2.lean
-- Credit: @Zac0dev


/- The polygonal approximation and disk crossing lemmas are adapted from
   https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/PlanarL1
   under Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   The development below combines selected lemmas in one namespace and
   uses the edge set representation of a drawing. -/
namespace PlaneDrawing
open Set Metric

/- Trim each edge at its last exit from a small vertex disk. Join the
   trimmed endpoints inside disjoint open neighborhoods, and use radial
   segments inside the disks. A shortest segment chain has no loops. -/
structure Drawing {V : Type} (G : SimpleGraph V) where
  point : V → ℂ
  point_injective : Function.Injective point
  edge : ∀ u v, G.Adj u v → Path (point u) (point v)
  edge_injective : ∀ u v h, Function.Injective (edge u v h)
  interior_avoid : ∀ u v h (t : unitInterval) w,
    0<(t:ℝ) → (t:ℝ)<1 → edge u v h t ≠ point w
  interior_disjoint : ∀ u v h x y k (s t : unitInterval),
    0<(s:ℝ) → (s:ℝ)<1 → 0<(t:ℝ) → (t:ℝ)<1 →
    edge u v h s=edge x y k t → (u=x ∧ v=y) ∨ (u=y ∧ v=x)
namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

lemma point_on_edge_iff (u v : V) (h : G.Adj u v) (w : V) (t : unitInterval) :
    D.edge u v h t=D.point w ↔ (t=0 ∧ w=u) ∨ (t=1 ∧ w=v) := by
  constructor
  · intro he
    by_cases h0 : t=0
    · left
      refine ⟨h0,?_⟩
      rw [h0,Path.source] at he
      exact (D.point_injective he).symm
    by_cases h1 : t=1
    · right
      refine ⟨h1,?_⟩
      rw [h1,Path.target] at he
      exact (D.point_injective he).symm
    exact False.elim (D.interior_avoid u v h t w
      (lt_of_le_of_ne t.2.1 (by intro he; exact h0 (Subtype.ext he.symm)))
      (lt_of_le_of_ne t.2.2 (by intro he; exact h1 (Subtype.ext he))) he)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp

def excludedTimes (w : V) (d : G.Dart) : Set unitInterval :=
  {t | (w≠d.fst ∨ (1/3:ℝ)≤(t:ℝ)) ∧ (w≠d.snd ∨ (t:ℝ)≤(2/3:ℝ))}

lemma excludedTimes_closed (w : V) (d : G.Dart) : IsClosed (excludedTimes w d) := by
  have hu : IsClosed {t : unitInterval | w≠d.fst} := by
    by_cases h : w≠d.fst <;> simp [h]
  have hv : IsClosed {t : unitInterval | w≠d.snd} := by
    by_cases h : w≠d.snd <;> simp [h]
  exact (hu.union (isClosed_le continuous_const continuous_subtype_val)).inter
    (hv.union (isClosed_le continuous_subtype_val continuous_const))

lemma excludedTimes_avoid (w : V) (d : G.Dart) :
    D.point w ∉ D.edge d.fst d.snd d.adj '' excludedTimes w d := by
  rintro ⟨t,ht,he⟩
  rcases (D.point_on_edge_iff _ _ _ _ t).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases ht.1 with h | h
    · exact h rfl
    · norm_num at h
  · rcases ht.2 with h | h
    · exact h rfl
    · norm_num at h

variable [Fintype V]

def forbidden (w : V) : Set ℂ :=
  (⋃ v : {v : V // v≠w}, {D.point v.val}) ∪
    ⋃ d : G.Dart, D.edge d.fst d.snd d.adj '' excludedTimes w d

lemma forbidden_compact (w : V) : IsCompact (D.forbidden w) := by
  classical
  apply IsCompact.union
  · exact isCompact_iUnion (fun _ => isCompact_singleton)
  · exact isCompact_iUnion (fun d =>
      (excludedTimes_closed w d).isCompact.image (D.edge _ _ _).continuous)

omit [Fintype V] in
lemma forbidden_avoid (w : V) : D.point w ∉ D.forbidden w := by
  rintro (h | h)
  · obtain ⟨⟨v,hv⟩,he⟩ := mem_iUnion.mp h
    exact hv (D.point_injective (mem_singleton_iff.mp he).symm)
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    exact D.excludedTimes_avoid w d hd

lemma vertex_disk (w : V) :
    ∃ r>0, ∀ z ∈ D.forbidden w, r<dist (D.point w) z := by
  have hopen := (D.forbidden_compact w).isClosed.isOpen_compl
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen (D.point w) (D.forbidden_avoid w)
  refine ⟨r/2,half_pos hr,fun z hz => ?_⟩
  have hnot : ¬dist z (D.point w)<r := fun h => hball h hz
  rw [dist_comm] at hnot
  linarith

lemma uniform_vertex_disks :
    ∃ r>0, ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨1,by norm_num,fun w => isEmptyElim w⟩
  | inr h =>
    choose e he hs using D.vertex_disk
    let R := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty) e
    have hR : 0<R := (Finset.lt_inf'_iff _).mpr (fun w _ => he w)
    refine ⟨R/10,by positivity,fun w z hz => ?_⟩
    have hRw : R≤e w := Finset.inf'_le e (Finset.mem_univ w)
    have hz' := hs w z hz
    linarith

end Drawing

lemma path_lastExit {X : Type*} [MetricSpace X] {x y : X} (p : Path x y)
    {b r : ℝ} (hb : 0<b) (hr : 0<r)
    (hout : r<dist (p.extend b) x) :
    ∃ a : ℝ, 0<a ∧ a<b ∧ dist (p.extend a) x=r ∧
      ∀ t, a<t → t≤b → r<dist (p.extend t) x := by
  let S := Set.Icc 0 b ∩ {t : ℝ | dist (p.extend t) x≤r}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (p.continuous_extend.dist continuous_const) continuous_const)
  have h0 : (0:ℝ) ∈ S := by simp only [S,mem_inter_iff,mem_Icc,mem_ofPred_eq,
    Path.extend_zero,dist_self]; exact ⟨⟨le_rfl,hb.le⟩,hr.le⟩
  obtain ⟨a,ha,hamax⟩ := hS.exists_isGreatest ⟨0,h0⟩
  have hab : a<b := lt_of_le_of_ne ha.1.2 (by intro he; exact (not_le_of_gt hout) (he ▸ ha.2))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le
    (p.continuous_extend.dist continuous_const).continuousOn (⟨ha.2,hout.le⟩ :
      r ∈ Set.Icc (dist (p.extend a) x) (dist (p.extend b) x))
  have hta : t≤a := hamax ⟨⟨ha.1.1.trans ht.1,ht.2⟩,he.le⟩
  have har : dist (p.extend a) x=r := (le_antisymm hta ht.1) ▸ he
  have ha0 : 0<a := lt_of_le_of_ne ha.1.1 (by
    intro he
    rw [← he,Path.extend_zero,dist_self] at har
    exact hr.ne' har.symm)
  refine ⟨a,ha0,hab,har,fun t hat htb => ?_⟩
  by_contra! h
  exact (not_le_of_gt hat) (hamax ⟨⟨ha0.le.trans hat.le,htb⟩,h⟩)

lemma path_trimStart {X : Type*} [MetricSpace X] {x y : X} (p : Path x y)
    {b : unitInterval} {r : ℝ} (hb : 0<(b:ℝ)) (hr : 0<r)
    (hout : ∀ t : unitInterval, b≤t → r<dist (p t) x) :
    ∃ a : unitInterval, 0<(a:ℝ) ∧ a<b ∧ dist (p a) x=r ∧
      ∀ t : unitInterval, a<t → r<dist (p t) x := by
  have hb' : r<dist (p.extend b) x := by
    rw [p.extend_apply b.property]
    exact hout b le_rfl
  obtain ⟨a,ha0,hab,he,ht⟩ := path_lastExit p hb hr hb'
  let a' : unitInterval := ⟨a,ha0.le,hab.le.trans b.2.2⟩
  refine ⟨a',ha0,hab,?_,fun t hat => ?_⟩
  · change dist (p.extend (a':ℝ)) x=r at he
    rw [p.extend_apply a'.property] at he
    exact he
  · by_cases htb : t≤b
    · have ht' := ht t hat htb
      simpa only [p.extend_apply t.property] using ht'
    · exact hout t (le_of_not_ge htb)

namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

lemma edge_mem_forbidden (w : V) (d : G.Dart) (t : unitInterval)
    (h : t ∈ excludedTimes w d) :
    D.edge d.fst d.snd d.adj t ∈ D.forbidden w :=
  Or.inr (mem_iUnion.mpr ⟨d,⟨t,h,rfl⟩⟩)

lemma point_mem_forbidden (w v : V) (h : v≠w) : D.point v ∈ D.forbidden w :=
  Or.inl (mem_iUnion.mpr ⟨⟨v,h⟩,rfl⟩)

structure EdgeTrim (r : ℝ) (d : G.Dart) where
  first : unitInterval
  last : unitInterval
  first_pos : 0<(first:ℝ)
  first_lt : (first:ℝ)<1/3
  last_gt : (2/3:ℝ)<(last:ℝ)
  last_lt_one : (last:ℝ)<1
  first_sphere : dist (D.edge d.fst d.snd d.adj first) (D.point d.fst)=r
  last_sphere : dist (D.edge d.fst d.snd d.adj last) (D.point d.snd)=r
  after_first : ∀ t : unitInterval, first<t →
    r<dist (D.edge d.fst d.snd d.adj t) (D.point d.fst)
  before_last : ∀ t : unitInterval, t<last →
    r<dist (D.edge d.fst d.snd d.adj t) (D.point d.snd)

lemma edgeTrim_nonempty {r : ℝ} (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) (d : G.Dart) :
    Nonempty (D.EdgeTrim r d) := by
  let p := D.edge d.fst d.snd d.adj
  let b : unitInterval := ⟨1/3,by norm_num,by norm_num⟩
  have hleft : ∀ t : unitInterval, b≤t → r<dist (p t) (D.point d.fst) := by
    intro t ht
    have hfor := D.edge_mem_forbidden d.fst d t
      ⟨Or.inr ht,Or.inl d.fst_ne_snd⟩
    have hh := hsep d.fst (p t) hfor
    rw [dist_comm] at hh
    linarith
  have hright : ∀ t : unitInterval, b≤t → r<dist (p.symm t) (D.point d.snd) := by
    intro t ht
    let t' : unitInterval := ⟨1-(t:ℝ),by linarith [t.2.2],by linarith [t.2.1]⟩
    have he : p.symm t=p t' := rfl
    have hfor := D.edge_mem_forbidden d.snd d t'
      ⟨Or.inl d.snd_ne_fst,Or.inr (by dsimp [t']; change (1/3:ℝ)≤(t:ℝ) at ht; linarith)⟩
    have hh := hsep d.snd (p t') hfor
    rw [dist_comm,← he] at hh
    linarith
  obtain ⟨a,ha0,hab,ha,haafter⟩ := path_trimStart p (by norm_num : 0<(b:ℝ)) hr hleft
  obtain ⟨z,hz0,hzb,hz,hzafter⟩ := path_trimStart p.symm (by norm_num : 0<(b:ℝ)) hr hright
  let last : unitInterval := ⟨1-(z:ℝ),by linarith [z.2.2],by linarith [z.2.1]⟩
  refine ⟨⟨a,last,ha0,hab,?_,?_,ha,?_,haafter,?_⟩⟩
  · change (1/3:ℝ)>(z:ℝ) at hzb
    change (2/3:ℝ)<1-(z:ℝ)
    linarith
  · change 1-(z:ℝ)<1
    linarith
  · exact hz
  · intro t ht
    let t' : unitInterval := ⟨1-(t:ℝ),by linarith [t.2.2],by linarith [t.2.1]⟩
    have ht' : z<t' := by
      change (t:ℝ)<1-(z:ℝ) at ht
      change (z:ℝ)<1-(t:ℝ)
      linarith
    have he : p.symm t'=p t := by
      change p ⟨1-(1-(t:ℝ)),_⟩=p t
      congr 1
      apply Subtype.ext
      dsimp
      ring
    simpa only [he] using hzafter t' ht'

namespace EdgeTrim
variable {D} {r : ℝ} {d : G.Dart} (T : D.EdgeTrim r d)

lemma first_lt_last : T.first<T.last := by
  have h := T.first_lt
  have h' := T.last_gt
  change (T.first:ℝ)<(T.last:ℝ)
  linarith

lemma middle_outside (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (w : V) (t : unitInterval) (hft : T.first≤t) (htl : t≤T.last) :
    r≤dist (D.edge d.fst d.snd d.adj t) (D.point w) := by
  by_cases hw : w=d.fst
  · subst w
    rcases eq_or_lt_of_le hft with h | h
    · rw [← h,T.first_sphere]
    · exact (T.after_first t h).le
  by_cases hw' : w=d.snd
  · subst w
    rcases eq_or_lt_of_le htl with h | h
    · rw [h,T.last_sphere]
    · exact (T.before_last t h).le
  have hh := hsep w _ (D.edge_mem_forbidden w d t ⟨Or.inl hw,Or.inl hw'⟩)
  rw [dist_comm] at hh
  linarith

end EdgeTrim
end Drawing

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def PolygonallyJoined (S : Set E) (x y : E) : Prop :=
  Relation.ReflTransGen (fun a b => segment ℝ a b ⊆ S) x y

lemma polygonallyJoined_of_path {S : Set E} (hS : IsOpen S) {x y : E}
    (p : Path x y) (hp : Set.range p ⊆ S) : PolygonallyJoined S x y := by
  classical
  let A := {z | z ∈ S ∧ PolygonallyJoined S x z}
  let B := S \ A
  have hA : IsOpen A := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hS z hz.1
    refine ⟨r,hr,fun w hw => ⟨hball hw,?_⟩⟩
    exact hz.2.tail ((convex_ball z r).segment_subset (by simpa using hr) hw |>.trans hball)
  have hB : IsOpen B := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hS z hz.1
    refine ⟨r,hr,fun w hw => ⟨hball hw,fun hwA => hz.2 ⟨hz.1,?_⟩⟩⟩
    exact hwA.2.tail ((convex_ball z r).segment_subset hw (by simpa using hr) |>.trans hball)
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun z ha hb => hb.2 ha)
  have hu : Set.range p ⊆ A ∪ B := by
    intro z hz
    by_cases ha : z ∈ A
    · exact Or.inl ha
    · exact Or.inr ⟨hp hz,ha⟩
  have hne : (Set.range p ∩ A).Nonempty :=
    ⟨x,⟨0,p.source⟩,hp ⟨0,p.source⟩,Relation.ReflTransGen.refl⟩
  have hall := IsPreconnected.subset_left_of_subset_union hA hB hd hu hne
    (isPreconnected_range p.continuous)
  exact (hall ⟨1,p.target⟩).2

lemma finite_disjoint_open_neighborhoods {ι X : Type*} [Fintype ι] [MetricSpace X]
    (K F : ι → Set X) (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, IsClosed (F i))
    (hKF : ∀ i, Disjoint (K i) (F i)) (hKK : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ Disjoint (U i) (F i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  let O (i : ι) := F i ∪ ⋃ j : {j : ι // j≠i}, K j.val
  have hO (i : ι) : IsClosed (O i) :=
    (hF i).union (isClosed_iUnion_of_finite (fun j => (hK j).isClosed))
  have hKO (i : ι) : Disjoint (K i) (O i) := by
    apply Disjoint.union_right (hKF i)
    refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
    exact hKK j.property.symm
  choose r hr hd using fun i => (hKO i).exists_thickenings (hK i) (hO i)
  refine ⟨fun i => Metric.thickening (r i) (K i),?_,?_⟩
  · intro i
    refine ⟨Metric.isOpen_thickening,Metric.self_subset_thickening (hr i) _,?_⟩
    exact (hd i).mono_right ((show F i ⊆ O i from Set.subset_union_left).trans
      (Metric.self_subset_thickening (hr i) _))
  · intro i j hij
    have hji : K j ⊆ O i := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hx⟩)
    have hij' : K i ⊆ O j := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨i,hij⟩,hx⟩)
    rcases le_total (r j) (r i) with h | h
    · exact (hd i).mono_right ((Metric.thickening_mono h _).trans
        (Metric.thickening_subset_of_subset _ hji))
    · exact ((hd j).mono_right ((Metric.thickening_mono h _).trans
        (Metric.thickening_subset_of_subset _ hij'))).symm

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

lemma radial_segment_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} {r : ℝ} (hr : 0<r) (hy : dist y x=r)
    (hz : z ∈ segment ℝ x y) (hlo : r≤dist z x) : z=y := by
  rw [segment_eq_image' ℝ x y] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he : dist (x+t•(y-x)) x=t*r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    rw [← dist_eq_norm,hy]
  have ht1 : t=1 := le_antisymm ht.2 ((le_mul_iff_one_le_left hr).mp (by simpa [he] using hlo))
  simp [ht1]

lemma compact_segment_complex (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image' ℝ x y]
  exact isCompact_Icc.image (by fun_prop)

lemma radial_heads_intersect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y w z : E} {r : ℝ} (hr : 0<r) (hy : dist y x=r) (hw : dist w x=r)
    (hne : y≠w) (hz : z ∈ segment ℝ x y) (hz' : z ∈ segment ℝ x w) : z=x := by
  rw [segment_eq_image' ℝ x y] at hz
  rw [segment_eq_image' ℝ x w] at hz'
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨s,hs,he⟩ := hz'
  have hn := congrArg (fun q => dist q x) he
  simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg hs.1] at hn
  rw [← dist_eq_norm,← dist_eq_norm,hw,hy] at hn
  have hst : s=t := (mul_right_cancel₀ hr.ne' hn)
  subst s
  by_cases ht0 : t=0
  · simp [ht0]
  · have hvec := add_left_cancel he
    have hew := (smul_right_injective E ht0) hvec
    exact False.elim (hne (sub_left_inj.mp hew).symm)

def ForwardDart {V : Type} [LinearOrder V] (G : SimpleGraph V) :=
  {d : G.Dart // d.fst<d.snd}

namespace ForwardDart
variable {V : Type} [LinearOrder V] {G : SimpleGraph V}

instance [Fintype V] [DecidableRel G.Adj] : Fintype (ForwardDart G) :=
  inferInstanceAs (Fintype {d : G.Dart // d.fst<d.snd})
lemma eq_of_endpoints (d e : ForwardDart G)
    (h : (d.val.fst=e.val.fst ∧ d.val.snd=e.val.snd) ∨
      (d.val.fst=e.val.snd ∧ d.val.snd=e.val.fst)) : d=e := by
  rcases h with h | h
  · apply Subtype.ext
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2)
  · have hd := d.property
    rw [h.1,h.2] at hd
    exact False.elim (not_lt_of_gt e.property hd)
end ForwardDart

namespace Drawing
variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

namespace EdgeTrim
variable {D} {r : ℝ} {d : G.Dart} (T : D.EdgeTrim r d)
noncomputable def middle : Path (D.edge d.fst d.snd d.adj T.first)
    (D.edge d.fst d.snd d.adj T.last) :=
  (D.edge d.fst d.snd d.adj).subpath T.first T.last

lemma middle_range : Set.range T.middle=
    D.edge d.fst d.snd d.adj '' Set.Icc T.first T.last :=
  Path.range_subpath_of_le _ _ _ T.first_lt_last.le

lemma middle_compact : IsCompact (Set.range T.middle) :=
  isCompact_range T.middle.continuous

lemma middle_avoid_vertices (w : V) : D.point w ∉ Set.range T.middle := by
  rw [T.middle_range]
  rintro ⟨t,ht,he⟩
  exact D.interior_avoid _ _ _ t w (T.first_pos.trans_le ht.1)
    ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one) he

lemma middle_radial_head {e : G.Dart} (U : D.EdgeTrim r e) (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (hne : ¬ ((d.fst=e.fst ∧ d.snd=e.snd) ∨ (d.fst=e.snd ∧ d.snd=e.fst))) :
    Disjoint (Set.range T.middle)
      (segment ℝ (D.point e.fst) (D.edge e.fst e.snd e.adj U.first)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [T.middle_range] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he := radial_segment_boundary hr U.first_sphere hz'
    (T.middle_outside hr hsep e.fst t ht.1 ht.2)
  exact hne (D.interior_disjoint _ _ _ _ _ _ t U.first
    (T.first_pos.trans_le ht.1) ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one)
    U.first_pos (by linarith [U.first_lt]) he)

lemma middle_radial_tail {e : G.Dart} (U : D.EdgeTrim r e) (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    (hne : ¬ ((d.fst=e.fst ∧ d.snd=e.snd) ∨ (d.fst=e.snd ∧ d.snd=e.fst))) :
    Disjoint (Set.range T.middle)
      (segment ℝ (D.point e.snd) (D.edge e.fst e.snd e.adj U.last)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [T.middle_range] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have he := radial_segment_boundary hr U.last_sphere hz'
    (T.middle_outside hr hsep e.snd t ht.1 ht.2)
  exact hne (D.interior_disjoint _ _ _ _ _ _ t U.last
    (T.first_pos.trans_le ht.1) ((show (t:ℝ)≤T.last from ht.2).trans_lt T.last_lt_one)
    (by linarith [U.last_gt]) U.last_lt_one he)
end EdgeTrim

variable [Fintype V] [LinearOrder V] {D} {r : ℝ} (T : ∀ d : ForwardDart G, D.EdgeTrim r d.val)

omit [Fintype V] in
lemma forward_middles_disjoint : Pairwise (fun d e : ForwardDart G =>
    Disjoint (Set.range (T d).middle) (Set.range (T e).middle)) := by
  intro d e hde
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rw [(T d).middle_range] at hz
  rw [(T e).middle_range] at hz'
  obtain ⟨s,hs,rfl⟩ := hz
  obtain ⟨t,ht,he⟩ := hz'
  exact hde (ForwardDart.eq_of_endpoints d e (D.interior_disjoint _ _ _ _ _ _ s t
    ((T d).first_pos.trans_le hs.1) ((show (s:ℝ)≤(T d).last from hs.2).trans_lt (T d).last_lt_one)
    ((T e).first_pos.trans_le ht.1) ((show (t:ℝ)≤(T e).last from ht.2).trans_lt (T e).last_lt_one) he.symm))

noncomputable def middleObstacle (d : ForwardDart G) : Set ℂ :=
  Set.range D.point ∪ ⋃ e : {e : ForwardDart G // e≠d},
    (segment ℝ (D.point e.val.val.fst)
      (D.edge e.val.val.fst e.val.val.snd e.val.val.adj (T e.val).first)) ∪
    (segment ℝ (D.point e.val.val.snd)
      (D.edge e.val.val.fst e.val.val.snd e.val.val.adj (T e.val).last))

lemma middleObstacle_closed (d : ForwardDart G) : IsClosed (D.middleObstacle T d) := by
  classical
  exact (Set.finite_range D.point).isClosed.union (isClosed_iUnion_of_finite (fun e =>
    (compact_segment_complex _ _).isClosed.union (compact_segment_complex _ _).isClosed))

omit [Fintype V] in
lemma middleObstacle_disjoint (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) (d : ForwardDart G) :
    Disjoint (Set.range (T d).middle) (D.middleObstacle T d) := by
  apply Disjoint.union_right
  · apply Set.disjoint_left.mpr
    rintro z hz ⟨w,rfl⟩
    exact (T d).middle_avoid_vertices w hz
  · refine Set.disjoint_iUnion_right.mpr (fun e => ?_)
    have hne : ¬ ((d.val.fst=e.val.val.fst ∧ d.val.snd=e.val.val.snd) ∨
        (d.val.fst=e.val.val.snd ∧ d.val.snd=e.val.val.fst)) :=
      fun h => e.property (ForwardDart.eq_of_endpoints d e.val h).symm
    exact Disjoint.union_right ((T d).middle_radial_head (T e.val) hr hsep hne)
      ((T d).middle_radial_tail (T e.val) hr hsep hne)

lemma polygonal_middles (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z) :
    ∃ U : ForwardDart G → Set ℂ,
      (∀ d, IsOpen (U d) ∧ Disjoint (U d) (D.middleObstacle T d) ∧
        PolygonallyJoined (U d)
          (D.edge d.val.fst d.val.snd d.val.adj (T d).first)
          (D.edge d.val.fst d.val.snd d.val.adj (T d).last)) ∧
      Pairwise (fun d e => Disjoint (U d) (U e)) := by
  classical
  obtain ⟨U,hU,hd⟩ := finite_disjoint_open_neighborhoods
    (fun d => Set.range (T d).middle) (D.middleObstacle T)
    (fun d => (T d).middle_compact) (D.middleObstacle_closed T)
    (D.middleObstacle_disjoint T hr hsep) (D.forward_middles_disjoint T)
  exact ⟨U,fun d => ⟨(hU d).1,(hU d).2.2,
    polygonallyJoined_of_path (hU d).1 (T d).middle (hU d).2.1⟩,hd⟩

end Drawing
end PlaneDrawing
namespace PlaneDrawing
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SegmentChain (S : Set E) (x y : E) (length : ℕ) where
  vertex : ℕ → E
  start : vertex 0=x
  finish : vertex length=y
  segment_mem : ∀ i, i<length → segment ℝ (vertex i) (vertex (i+1)) ⊆ S

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def nil (x : E) : SegmentChain S x x 0 where
  vertex _ := x
  start := rfl
  finish := rfl
  segment_mem i hi := False.elim (Nat.not_lt_zero i hi)

noncomputable def append {z : E} (h : segment ℝ y z ⊆ S) : SegmentChain S x z (n+1) where
  vertex k := if k≤n then P.vertex k else z
  start := by simpa using P.start
  finish := by simp
  segment_mem i hi := by
    by_cases hin : i<n
    · simpa [hin.le,show i+1≤n by omega] using P.segment_mem i hin
    · have hie : i=n := by omega
      subst i
      simpa [P.finish] using h

noncomputable def eraseLoop (i j : ℕ) (hij : i<j) (hjn : j≤n)
    (heq : P.vertex i=P.vertex j) : SegmentChain S x y (n-j+i) where
  vertex k := if k≤ i then P.vertex k else P.vertex (k+j-i)
  start := by simpa using P.start
  finish := by
    rcases eq_or_lt_of_le hjn with rfl | hjn
    · simpa using heq.trans P.finish
    · have hle : ¬ n-j+i≤ i := by omega
      simp only [hle,ite_false]
      convert P.finish using 1
      all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        have he : i+1+j-i=j+1 := by omega
        rw [he,heq]
        exact P.segment_mem j (by omega)
      · have hgt : i<k := by omega
        simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false]
        have he : k+1+j-i=(k+j-i)+1 := by omega
        rw [he]
        exact P.segment_mem (k+j-i) (by omega)

noncomputable def shortcut (i j : ℕ) (hij : i<j) (hjn : j≤n)
    (hseg : segment ℝ (P.vertex i) (P.vertex j) ⊆ S) :
    SegmentChain S x y (n-j+i+1) where
  vertex k := if k≤ i then P.vertex k else P.vertex (k+j-i-1)
  start := by simpa using P.start
  finish := by
    simp only [show ¬ n-j+i+1≤ i by omega,ite_false]
    convert P.finish using 1
    all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        have he : i+1+j-i-1=j := by omega
        simpa [he] using hseg
      · have hgt : i<k := by omega
        simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false]
        have he : k+1+j-i-1=(k+j-i-1)+1 := by omega
        rw [he]
        exact P.segment_mem (k+j-i-1) (by omega)

noncomputable def shortcutAt (i j : ℕ) (hij : i<j) (hjn : j<n) (z : E)
    (hzi : z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)))
    (hzj : z ∈ segment ℝ (P.vertex j) (P.vertex (j+1))) :
    SegmentChain S x y (n-j+i+1) where
  vertex k := if k≤ i then P.vertex k else if k=i+1 then z else P.vertex (k+j-i-1)
  start := by simpa using P.start
  finish := by
    simp only [show ¬ n-j+i+1≤ i by omega,ite_false,show n-j+i+1≠i+1 by omega]
    convert P.finish using 1
    all_goals congr 1; omega
  segment_mem k hk := by
    by_cases hki : k< i
    · simpa [hki.le,show k+1≤ i by omega] using P.segment_mem k (by omega)
    · by_cases hke : k=i
      · subst k
        simp only [le_refl,ite_true,show ¬ i+1≤ i by omega,ite_false]
        exact ((convex_segment (P.vertex i) (P.vertex (i+1))).segment_subset
          (left_mem_segment ℝ _ _) hzi).trans (P.segment_mem i (by omega))
      · by_cases hke : k=i+1
        · subst k
          simp only [show ¬ i+1≤ i by omega,show ¬ i+1+1≤ i by omega,ite_false,
            ite_true,show ¬ i+1+1=i+1 by omega]
          have he : i+1+1+j-i-1=j+1 := by omega
          simpa [he] using ((convex_segment (P.vertex j) (P.vertex (j+1))).segment_subset
            hzj (right_mem_segment ℝ _ _)).trans (P.segment_mem j hjn)
        · have hgt : i+1<k := by omega
          simp only [show ¬ k≤ i by omega,show ¬ k+1≤ i by omega,ite_false,
            show k≠i+1 by omega,show k+1≠i+1 by omega]
          have he : k+1+j-i-1=(k+j-i-1)+1 := by omega
          rw [he]
          exact P.segment_mem (k+j-i-1) (by omega)
end SegmentChain

lemma PolygonallyJoined.exists_segmentChain {S : Set E} {x y : E}
    (h : PolygonallyJoined S x y) : ∃ n, Nonempty (SegmentChain S x y n) := by
  induction h with
  | refl => exact ⟨0,⟨SegmentChain.nil _⟩⟩
  | @tail y z h hyz ih =>
    obtain ⟨n,⟨P⟩⟩ := ih
    exact ⟨n+1,⟨P.append hyz⟩⟩

lemma collinear_segment_union {a b c : E} (h : Collinear ℝ ({a,b,c} : Set E)) :
    segment ℝ a c ⊆ segment ℝ a b ∪ segment ℝ b c := by
  by_cases hac : a=c
  · subst c
    simp only [segment_same,singleton_subset_iff,mem_union]
    exact Or.inl (left_mem_segment ℝ a b)
  have hb : b ∈ line[ℝ,a,c] := h.mem_affineSpan_of_mem_of_ne
    (by simp) (by simp) (by simp) hac
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  apply (openSegment_subset_iff_segment_subset (𝕜 := ℝ)
    (s := segment ℝ a b ∪ segment ℝ b c)
    (Or.inl (left_mem_segment ℝ a b)) (Or.inr (right_mem_segment ℝ b c))).mp
  intro z hz
  rcases openSegment_subset_union a c (⟨t,ht⟩ : b ∈ Set.range (AffineMap.lineMap a c : ℝ → E)) hz with
    hzb | hzb | hzb
  · exact Or.inl (hzb ▸ right_mem_segment ℝ a b)
  · exact Or.inl (openSegment_subset_segment ℝ a b hzb)
  · exact Or.inr (openSegment_subset_segment ℝ b c hzb)

lemma collinear_of_adjacent_overlap {a b c z : E}
    (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ b c) (hne : z≠b) :
    Collinear ℝ ({a,b,c} : Set E) := by
  have h₁ := (mem_segment_iff_wbtw.mp hz).collinear
  have h₂ := (mem_segment_iff_wbtw.mp hz').collinear
  have h₂' : Collinear ℝ ({c,b,z} : Set E) := by
    have hs : ({c,b,z} : Set E) = {b,z,c} := by
      ext w
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    rw [hs]
    exact h₂
  have hh := (h₁.collinear_insert_iff_of_ne (p₁:=c) (p₂:=b) (p₃:=z)
    (by simp) (by simp) hne.symm).mpr h₂'
  exact Collinear.subset (by
    intro w hw
    simp only [mem_insert_iff,mem_singleton_iff] at hw ⊢
    tauto) hh

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def IsMinimal (_P : SegmentChain S x y n) : Prop :=
  ∀ m, Nonempty (SegmentChain S x y m) → n ≤ m

def IsSimple : Prop :=
  Set.InjOn P.vertex (Set.Iic n) ∧
    ∀ i j, i<j → j<n → ∀ z,
      z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)) →
      z ∈ segment ℝ (P.vertex j) (P.vertex (j+1)) →
      j=i+1 ∧ z=P.vertex j

lemma minimal_vertex_injective (h : P.IsMinimal) : Set.InjOn P.vertex (Set.Iic n) := by
  intro i hi j hj heq
  change i ≤ n at hi
  change j ≤ n at hj
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hh := h (n-j+i) ⟨P.eraseLoop i j hij hj heq⟩
    omega
  · have hh := h (n-i+j) ⟨P.eraseLoop j i hji hi heq.symm⟩
    omega

lemma minimal_nonadjacent (h : P.IsMinimal) {i j : ℕ} (hij : i+1<j) (hjn : j<n) :
    Disjoint (segment ℝ (P.vertex i) (P.vertex (i+1)))
      (segment ℝ (P.vertex j) (P.vertex (j+1))) := by
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  have hh := h (n-j+i+1) ⟨P.shortcutAt i j (by omega) hjn z hzi hzj⟩
  omega

lemma minimal_adjacent (h : P.IsMinimal) {i : ℕ} (hi : i+1<n) {z : E}
    (hzi : z ∈ segment ℝ (P.vertex i) (P.vertex (i+1)))
    (hzj : z ∈ segment ℝ (P.vertex (i+1)) (P.vertex (i+1+1))) : z=P.vertex (i+1) := by
  by_contra hne
  have hcol := collinear_of_adjacent_overlap hzi hzj hne
  have hseg : segment ℝ (P.vertex i) (P.vertex (i+1+1)) ⊆ S :=
    (collinear_segment_union hcol).trans (Set.union_subset (P.segment_mem i (by omega))
      (P.segment_mem (i+1) hi))
  have hh := h (n-(i+1+1)+i+1) ⟨P.shortcut i (i+1+1) (by omega) (by omega) hseg⟩
  omega

lemma minimal_simple (h : P.IsMinimal) : P.IsSimple := by
  refine ⟨P.minimal_vertex_injective h,fun i j hij hjn z hzi hzj => ?_⟩
  by_cases heq : j=i+1
  · subst j
    exact ⟨rfl,P.minimal_adjacent h hjn hzi hzj⟩
  · exact False.elim (Set.disjoint_left.mp (P.minimal_nonadjacent h (by omega) hjn) hzi hzj)
end SegmentChain

lemma PolygonallyJoined.exists_simple_segmentChain {S : Set E} {x y : E}
    (h : PolygonallyJoined S x y) :
    ∃ n, ∃ P : SegmentChain S x y n, P.IsSimple := by
  classical
  let hh := h.exists_segmentChain
  let n := Nat.find hh
  let P := Classical.choice (Nat.find_spec hh)
  exact ⟨n,P,P.minimal_simple (fun m hm => Nat.find_min' hh hm)⟩

end PlaneDrawing

namespace PlaneDrawing
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma PolygonallyJoined.mono {S T : Set E} {x y : E}
    (h : PolygonallyJoined S x y) (hST : S ⊆ T) : PolygonallyJoined T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hab ih => exact ih.tail (hab.trans hST)

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def trace : Set E := {x} ∪ ⋃ i : Fin n, segment ℝ (P.vertex i) (P.vertex (i+1))

lemma trace_subset (hx : x ∈ S) : P.trace ⊆ S := by
  rintro z (rfl | hz)
  · exact hx
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact P.segment_mem i i.isLt hi

lemma vertex_mem_trace (i : ℕ) (hi : i ≤ n) : P.vertex i ∈ P.trace := by
  by_cases h0 : i=0
  · simp [h0,P.start,trace]
  · have hi' : i-1<n := by omega
    exact Or.inr (mem_iUnion.mpr ⟨⟨i-1,hi'⟩,by
      have he : i-1+1=i := by omega
      simpa only [he] using right_mem_segment ℝ (P.vertex (i-1)) (P.vertex i)⟩)

end SegmentChain

lemma radial_segment_dist_le {x y z : E} {r : ℝ} (hr : 0 ≤ r) (hy : dist y x=r)
    (hz : z ∈ segment ℝ x y) : dist z x ≤ r := by
  exact (convex_closedBall x r).segment_subset (by simpa using hr)
    (by simp [Metric.mem_closedBall,hy] : y ∈ closedBall x r) hz

namespace Drawing
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (D : Drawing G)
variable {r : ℝ} (T : ∀ d : ForwardDart G, D.EdgeTrim r d.val)

def portVertex (d : ForwardDart G) (b : Bool) : V := if b then d.val.snd else d.val.fst
noncomputable def port (d : ForwardDart G) (b : Bool) : ℂ :=
  D.edge d.val.fst d.val.snd d.val.adj (if b then (T d).last else (T d).first)
noncomputable def head (d : ForwardDart G) (b : Bool) : Set ℂ :=
  segment ℝ (D.point (portVertex d b)) (D.port T d b)

lemma port_sphere (d : ForwardDart G) (b : Bool) :
    dist (D.port T d b) (D.point (portVertex d b))=r := by
  cases b
  · exact (T d).first_sphere
  · exact (T d).last_sphere

lemma head_dist {d : ForwardDart G} {b : Bool} {z : ℂ} (hr : 0<r)
    (hz : z ∈ D.head T d b) : dist z (D.point (portVertex d b)) ≤ r :=
  radial_segment_dist_le hr.le (D.port_sphere T d b) hz

lemma ports_distinct {d e : ForwardDart G} (hde : d≠e) (b c : Bool) :
    D.port T d b ≠ D.port T e c := by
  intro he
  have h (d : ForwardDart G) (b : Bool) :
      0<((if b then (T d).last else (T d).first : unitInterval):ℝ) ∧
      ((if b then (T d).last else (T d).first : unitInterval):ℝ)<1 := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨(T d).first_pos,by linarith [(T d).first_lt]⟩
    · exact ⟨by linarith [(T d).last_gt],(T d).last_lt_one⟩
  exact hde (ForwardDart.eq_of_endpoints d e (D.interior_disjoint _ _ _ _ _ _ _ _
    (h d b).1 (h d b).2 (h e c).1 (h e c).2 he))

lemma heads_intersect (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {d e : ForwardDart G} (hde : d≠e) {b c : Bool} {z : ℂ}
    (hz : z ∈ D.head T d b) (hz' : z ∈ D.head T e c) :
    z=D.point (portVertex d b) ∧ z=D.point (portVertex e c) := by
  have heq : portVertex d b=portVertex e c := by
    by_contra hne
    have hfar := hsep (portVertex d b) (D.point (portVertex e c))
      (D.point_mem_forbidden _ _ (fun h => hne h.symm))
    have ht := dist_triangle (D.point (portVertex d b)) z (D.point (portVertex e c))
    have h₁ := D.head_dist T hr hz
    have h₂ := D.head_dist T hr hz'
    rw [dist_comm z (D.point (portVertex d b))] at h₁
    linarith
  have hw : dist (D.port T e c) (D.point (portVertex d b))=r :=
    heq ▸ D.port_sphere T e c
  have he : z=D.point (portVertex d b) := radial_heads_intersect hr
    (D.port_sphere T d b) hw (D.ports_distinct T hde b c) hz (by simpa [head,heq] using hz')
  exact ⟨he,he.trans (congrArg D.point heq)⟩

lemma vertex_mem_head (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {d : ForwardDart G} {b : Bool} {w : V} (hw : D.point w ∈ D.head T d b) :
    w=portVertex d b := by
  by_contra hne
  have hfar := hsep (portVertex d b) (D.point w) (D.point_mem_forbidden _ _ hne)
  have hn := D.head_dist T hr hw
  rw [dist_comm] at hn
  linarith

lemma head_mem_obstacle {d e : ForwardDart G} (hde : e≠d) (b : Bool) :
    D.head T e b ⊆ D.middleObstacle T d := by
  intro z hz
  apply Or.inr
  refine mem_iUnion.mpr ⟨⟨e,hde⟩,?_⟩
  cases b
  · exact Or.inl hz
  · exact Or.inr hz

noncomputable def edgeRegion (U : ForwardDart G → Set ℂ) (d : ForwardDart G) : Set ℂ :=
  U d ∪ (D.head T d false ∪ D.head T d true)

lemma region_joined {U : ForwardDart G → Set ℂ} (d : ForwardDart G)
    (h : PolygonallyJoined (U d) (D.port T d false) (D.port T d true)) :
    PolygonallyJoined (D.edgeRegion T U d) (D.point d.val.fst) (D.point d.val.snd) := by
  have h₁ : PolygonallyJoined (D.edgeRegion T U d) (D.point d.val.fst) (D.port T d false) :=
    Relation.ReflTransGen.single (fun _ hz => Or.inr (Or.inl hz))
  have h₂ : PolygonallyJoined (D.edgeRegion T U d) (D.port T d true) (D.point d.val.snd) :=
    Relation.ReflTransGen.single (fun _ hz => Or.inr (Or.inr (by
      simpa [head,portVertex,segment_symm] using hz)))
  exact (h₁.trans (h.mono Set.subset_union_left)).trans h₂

lemma region_vertex (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {U : ForwardDart G → Set ℂ} (hU : ∀ d, Disjoint (U d) (D.middleObstacle T d))
    {d : ForwardDart G} {w : V} (hw : D.point w ∈ D.edgeRegion T U d) :
    w=d.val.fst ∨ w=d.val.snd := by
  rcases hw with hw | hw | hw
  · exact False.elim (Set.disjoint_left.mp (hU d) hw (Or.inl ⟨w,rfl⟩))
  · exact Or.inl (D.vertex_mem_head T hr hsep hw)
  · exact Or.inr (D.vertex_mem_head T hr hsep hw)

lemma regions_intersect (hr : 0<r)
    (hsep : ∀ w z, z ∈ D.forbidden w → 5*r<dist (D.point w) z)
    {U : ForwardDart G → Set ℂ} (hU : ∀ d, Disjoint (U d) (D.middleObstacle T d))
    (hUU : Pairwise (fun d e => Disjoint (U d) (U e)))
    {d e : ForwardDart G} (hde : d≠e) {z : ℂ}
    (hz : z ∈ D.edgeRegion T U d) (hz' : z ∈ D.edgeRegion T U e) :
    (z=D.point d.val.fst ∨ z=D.point d.val.snd) ∧
      (z=D.point e.val.fst ∨ z=D.point e.val.snd) := by
  have leftHead (b : Bool) (hb : z ∈ D.head T d b) : z ∉ U e := by
    intro hu
    exact Set.disjoint_left.mp (hU e) hu (D.head_mem_obstacle T hde b hb)
  have rightHead (b : Bool) (hb : z ∈ D.head T e b) : z ∉ U d := by
    intro hu
    exact Set.disjoint_left.mp (hU d) hu (D.head_mem_obstacle T hde.symm b hb)
  rcases hz with hz | hz | hz <;> rcases hz' with hz' | hz' | hz'
  · exact False.elim (Set.disjoint_left.mp (hUU hde) hz hz')
  · exact False.elim (rightHead false hz' hz)
  · exact False.elim (rightHead true hz' hz)
  · exact False.elim (leftHead false hz hz')
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inl he.1,Or.inl he.2⟩
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inl he.1,Or.inr he.2⟩
  · exact False.elim (leftHead true hz hz')
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inr he.1,Or.inl he.2⟩
  · have he := D.heads_intersect T hr hsep hde hz hz'
    exact ⟨Or.inr he.1,Or.inr he.2⟩

end Drawing
end PlaneDrawing

namespace PlaneDrawing
open Set

namespace SegmentChain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

def mapSet (h : S ⊆ T) : SegmentChain T x y n where
  vertex := P.vertex
  start := P.start
  finish := P.finish
  segment_mem i hi := (P.segment_mem i hi).trans h

lemma mapSet_simple (h : S ⊆ T) (hP : P.IsSimple) : (P.mapSet h).IsSimple := hP
end SegmentChain

structure PLDrawing {V : Type} [LinearOrder V] (G : SimpleGraph V) where
  point : V → ℂ
  point_injective : Function.Injective point
  count : ForwardDart G → ℕ
  chain : ∀ d : ForwardDart G, SegmentChain Set.univ (point d.val.fst) (point d.val.snd) (count d)
  simple : ∀ d, (chain d).IsSimple
  on_vertex : ∀ d w, point w ∈ (chain d).trace → w=d.val.fst ∨ w=d.val.snd
  intersect : ∀ d e, d≠e → ∀ z, z ∈ (chain d).trace → z ∈ (chain e).trace →
    (z=point d.val.fst ∨ z=point d.val.snd) ∧ (z=point e.val.fst ∨ z=point e.val.snd)

lemma Drawing.polygonal {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (D : Drawing G) : ∃ P : PLDrawing G, P.point=D.point := by
  classical
  obtain ⟨r,hr,hsep⟩ := D.uniform_vertex_disks
  let T (d : ForwardDart G) : D.EdgeTrim r d.val :=
    Classical.choice (D.edgeTrim_nonempty hr hsep d.val)
  obtain ⟨U,hU,hUU⟩ := D.polygonal_middles T hr hsep
  have hj (d : ForwardDart G) := D.region_joined T d (hU d).2.2
  choose n P hP using fun d => (hj d).exists_simple_segmentChain
  have hstart (d : ForwardDart G) : D.point d.val.fst ∈ D.edgeRegion T U d :=
    Or.inr (Or.inl (left_mem_segment ℝ _ _))
  refine ⟨⟨D.point,D.point_injective,n,fun d => (P d).mapSet (Set.subset_univ _),
    fun d => (P d).mapSet_simple _ (hP d),?_,?_⟩,rfl⟩
  · intro d w hw
    apply D.region_vertex T hr hsep (fun d => (hU d).2.1)
    exact (P d).trace_subset (hstart d) hw
  · intro d e hde z hz hz'
    exact D.regions_intersect T hr hsep (fun d => (hU d).2.1) hUU hde
      ((P d).trace_subset (hstart d) hz) ((P e).trace_subset (hstart e) hz')

end PlaneDrawing
namespace PlaneDrawing
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y (n+1))

noncomputable def tail : SegmentChain S (P.vertex 1) y n where
  vertex i := P.vertex (i+1)
  start := rfl
  finish := P.finish
  segment_mem i hi := P.segment_mem (i+1) (by omega)

lemma tail_trace : P.trace=segment ℝ x (P.vertex 1) ∪ P.tail.trace := by
  apply Set.Subset.antisymm
  · rintro z (hz|hz)
    · have he : z=x := hz; subst z; exact Or.inl (left_mem_segment ℝ _ _)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      by_cases he : (i:ℕ)=0
      · exact Or.inl (by simpa only [he,zero_add,P.start] using hi)
      · apply Or.inr; apply Or.inr; apply Set.mem_iUnion.mpr
        refine ⟨⟨i-1,by omega⟩,?_⟩
        simpa only [tail,show (i:ℕ)-1+1=i by omega] using hi
  · rintro z (hz|hz)
    · apply Or.inr; apply Set.mem_iUnion.mpr
      exact ⟨⟨0,by omega⟩,by simpa only [zero_add,P.start] using hz⟩
    · rcases hz with hz|hz
      · have he : z=P.vertex 1 := hz; subst z
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨0,by omega⟩,
          by simpa only [zero_add,P.start] using right_mem_segment ℝ x (P.vertex 1)⟩)
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i+1,by omega⟩,hi⟩)

lemma tail_simple (hP : P.IsSimple) : P.tail.IsSimple := by
  constructor
  · intro i hi j hj he
    change i≤n at hi
    change j≤n at hj
    have he' := hP.1 (show i+1∈Iic (n+1) from Nat.add_le_add_right hi 1)
      (show j+1∈Iic (n+1) from Nat.add_le_add_right hj 1) he
    omega
  · intro i j hij hjn z hz hz'
    obtain ⟨he,hz⟩ := hP.2 (i+1) (j+1) (by omega) (by omega) z hz hz'
    exact ⟨by omega,hz⟩

lemma head_tail_intersection (hP : P.IsSimple) {z : E}
    (hz : z∈segment ℝ x (P.vertex 1)) (hz' : z∈P.tail.trace) : z=P.vertex 1 := by
  rcases hz' with hz'|hz'
  · exact hz'
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz'
    obtain ⟨he,he'⟩ := hP.2 0 (i+1) (by omega) (by omega) z (by simpa only [P.start,zero_add] using hz) hi
    simpa only [he,zero_add] using he'

lemma first_ne (hP : P.IsSimple) : P.vertex 1≠x := by
  intro he
  have hh := hP.1 (show 1∈Iic (n+1) from Nat.le_add_left 1 n) (show 0∈Iic (n+1) from Nat.zero_le _)
    (he.trans P.start.symm)
  omega

lemma start_not_tail (hP : P.IsSimple) : x∉P.tail.trace := by
  intro hx
  exact P.first_ne hP (P.head_tail_intersection hP (left_mem_segment ℝ _ _) hx).symm

lemma finish_not_first (P : SegmentChain S x y (n+1+1)) (hP : P.IsSimple) :
    y∉segment ℝ x (P.vertex 1) := by
  intro hy
  have hlast : y∈segment ℝ (P.vertex (n+1)) (P.vertex (n+1+1)) := by
    rw [P.finish]; exact right_mem_segment ℝ _ _
  obtain ⟨he,he'⟩ := hP.2 0 (n+1) (by omega) (by omega) y
    (by simpa only [P.start,zero_add] using hy) hlast
  have hi := hP.1 (show n+1+1∈Iic (n+1+1) from by simp)
    (show n+1∈Iic (n+1+1) from Nat.le_succ _) (P.finish.trans he')
  omega
end SegmentChain
end PlaneDrawing
namespace PlaneDrawing
open Set Metric Filter

lemma PolygonallyJoined.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x y : E} (h : PolygonallyJoined S x y) : PolygonallyJoined S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (by rw [segment_symm]; exact hab)).trans ih

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma SegmentChain.joined_trace {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n) :
    PolygonallyJoined P.trace x y := by
  have h : ∀ i, i≤n → PolygonallyJoined P.trace x (P.vertex i) := by
    intro i
    induction i with
    | zero => intro _; rw [P.start]; exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ?_
      intro z hz
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hz⟩)
  simpa only [P.finish] using h n le_rfl

namespace SegmentChain
variable {S : Set E} {x y : E} {n : ℕ} (P : SegmentChain S x y n)

lemma trace_compact : IsCompact P.trace := by
  apply isCompact_singleton.union
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image' ℝ]
  exact isCompact_Icc.image (by fun_prop)

end SegmentChain
namespace PLDrawing
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (P : PLDrawing G)

noncomputable def forward (u v : V) (h : G.Adj u v) : ForwardDart G := by
  classical
  exact if huv : u<v then ⟨⟨(u,v),h⟩,huv⟩ else
    ⟨⟨(v,u),h.symm⟩,lt_of_le_of_ne (le_of_not_gt huv) (Ne.symm h.ne)⟩

lemma forward_endpoints (u v : V) (h : G.Adj u v) :
    ((forward u v h).val.fst=u ∧ (forward u v h).val.snd=v) ∨
    ((forward u v h).val.fst=v ∧ (forward u v h).val.snd=u) := by
  classical
  by_cases huv : u<v <;> simp [forward,huv]

lemma forward_symm (u v : V) (h : G.Adj u v) : forward u v h=forward v u h.symm := by
  apply ForwardDart.eq_of_endpoints
  rcases forward_endpoints u v h with h₁|h₁ <;>
    rcases forward_endpoints v u h.symm with h₂|h₂
  · exact Or.inr ⟨h₁.1.trans h₂.2.symm,h₁.2.trans h₂.1.symm⟩
  · exact Or.inl ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  · exact Or.inl ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  · exact Or.inr ⟨h₁.1.trans h₂.2.symm,h₁.2.trans h₂.1.symm⟩

noncomputable def region (u v : V) : Set ℂ := by
  classical exact if h : G.Adj u v then (P.chain (forward u v h)).trace else ∅

lemma region_eq (u v : V) (h : G.Adj u v) :
    P.region u v=(P.chain (forward u v h)).trace := by simp [region,h]

lemma region_symm (u v : V) : P.region u v=P.region v u := by
  classical
  by_cases h : G.Adj u v
  · rw [P.region_eq u v h,P.region_eq v u h.symm,forward_symm]
  · simp [region,h,show ¬G.Adj v u from fun h' => h h'.symm]

lemma region_joined (u v : V) (h : G.Adj u v) :
    PolygonallyJoined (P.region u v) (P.point u) (P.point v) := by
  rw [P.region_eq u v h]
  rcases forward_endpoints u v h with he|he
  · simpa only [he.1,he.2] using (P.chain (forward u v h)).joined_trace
  · simpa only [he.1,he.2] using (P.chain (forward u v h)).joined_trace.symm

lemma region_start (u v : V) (h : G.Adj u v) : P.point u∈P.region u v := by
  rw [P.region_eq u v h]
  rcases forward_endpoints u v h with he|he
  · simpa only [(P.chain (forward u v h)).start,he.1] using (P.chain (forward u v h)).vertex_mem_trace 0 (Nat.zero_le _)
  · have hmem := (P.chain (forward u v h)).vertex_mem_trace (P.count (forward u v h)) le_rfl
    simpa only [(P.chain (forward u v h)).finish,he.2] using hmem

lemma region_end (u v : V) (h : G.Adj u v) : P.point v∈P.region u v := by
  rw [P.region_symm]; exact P.region_start v u h.symm

lemma region_vertex (u v : V) (h : G.Adj u v) (w : V) (hw : P.point w∈P.region u v) :
    w=u ∨ w=v := by
  rw [P.region_eq u v h] at hw
  have hh := P.on_vertex _ w hw
  rcases forward_endpoints u v h with he|he
  · simpa only [he.1,he.2] using hh
  · simpa only [he.1,he.2,or_comm] using hh

lemma region_intersect (u v w x : V) (huv : G.Adj u v) (hwx : G.Adj w x)
    (hne : ¬((u=w ∧ v=x) ∨ (u=x ∧ v=w))) {z : ℂ}
    (hz : z∈P.region u v) (hz' : z∈P.region w x) :
    (z=P.point u ∨ z=P.point v) ∧ (z=P.point w ∨ z=P.point x) := by
  rw [P.region_eq u v huv] at hz
  rw [P.region_eq w x hwx] at hz'
  have hfe : forward u v huv≠forward w x hwx := by
    intro he
    have h₁ := forward_endpoints u v huv
    rw [he] at h₁
    rcases h₁ with h₁|h₁ <;> rcases forward_endpoints w x hwx with h₂|h₂
    · exact hne (Or.inl ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩)
    · exact hne (Or.inr ⟨h₁.1.symm.trans h₂.1,h₁.2.symm.trans h₂.2⟩)
    · exact hne (Or.inr ⟨h₁.2.symm.trans h₂.2,h₁.1.symm.trans h₂.1⟩)
    · exact hne (Or.inl ⟨h₁.2.symm.trans h₂.2,h₁.1.symm.trans h₂.1⟩)
  have hi := P.intersect _ _ hfe z hz hz'
  rcases forward_endpoints u v huv with h₁|h₁ <;>
    rcases forward_endpoints w x hwx with h₂|h₂ <;>
    simpa only [h₁.1,h₁.2,h₂.1,h₂.2,or_comm] using hi

lemma region_compact (u v : V) : IsCompact (P.region u v) := by
  classical
  by_cases h : G.Adj u v
  · rw [P.region_eq u v h]; exact (P.chain _).trace_compact
  · simp only [region,dif_neg h]; exact isCompact_empty

end PLDrawing
end PlaneDrawing
namespace PlaneDrawing.PLDrawing
open Set
variable {V : Type} [LinearOrder V] {G : SimpleGraph V} (P : PLDrawing G)

def carrier (S : Set V) : Set ℂ :=
  (⋃ v : S, {P.point v.val}) ∪ ⋃ u : S, ⋃ v : S, P.region u.val v.val

lemma point_mem_carrier {S : Set V} {v : V} (hv : v∈S) : P.point v∈P.carrier S :=
  Or.inl (mem_iUnion.mpr ⟨⟨v,hv⟩,rfl⟩)

lemma region_mem_carrier {S : Set V} {u v : V} (hu : u∈S) (hv : v∈S) :
    P.region u v ⊆ P.carrier S := fun _ hz =>
  Or.inr (mem_iUnion.mpr ⟨⟨u,hu⟩,mem_iUnion.mpr ⟨⟨v,hv⟩,hz⟩⟩)

lemma carrier_mono {S T : Set V} (h : S ⊆ T) : P.carrier S ⊆ P.carrier T := by
  rintro z (hz|hz)
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    rcases hv with rfl
    exact P.point_mem_carrier (h v.property)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    exact P.region_mem_carrier (h u.property) (h v.property) hv

lemma carrier_compact [Finite V] (S : Set V) : IsCompact (P.carrier S) :=
  (isCompact_iUnion (fun _ => isCompact_singleton)).union
    (isCompact_iUnion (fun u => isCompact_iUnion (fun v => P.region_compact u.val v.val)))

lemma region_adj {u v : V} {z : ℂ} (hz : z∈P.region u v) : G.Adj u v := by
  classical
  by_contra h
  simp [region,h] at hz

lemma point_carrier_iff {S : Set V} {v : V} : P.point v∈P.carrier S ↔ v∈S := by
  constructor
  · rintro (hz|hz)
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hz
      exact P.point_injective (mem_singleton_iff.mp hw) ▸ w.property
    · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw⟩ := mem_iUnion.mp hu
      exact (P.region_vertex _ _ (P.region_adj hw) v hw).elim
        (fun he => he ▸ u.property) (fun he => he ▸ w.property)
  · exact P.point_mem_carrier

lemma region_carrier_intersection {S : Set V} {u v : V} (h : G.Adj u v)
    (hu : u∉S) {z : ℂ} (hz : z∈P.region u v) (hzS : z∈P.carrier S) :
    z=P.point v := by
  rcases hzS with hzS|hzS
  · obtain ⟨w,hw⟩ := mem_iUnion.mp hzS
    have he := mem_singleton_iff.mp hw
    rw [he] at hz
    rcases P.region_vertex _ _ h w.val hz with he'|he'
    · exact False.elim (hu (he' ▸ w.property))
    · exact he.trans (congrArg P.point he')
  · obtain ⟨w,hw⟩ := mem_iUnion.mp hzS
    obtain ⟨x,hx⟩ := mem_iUnion.mp hw
    have hne : ¬((u=w.val ∧ v=x.val) ∨ (u=x.val ∧ v=w.val)) := by
      rintro (he|he)
      · exact hu (he.1.symm ▸ w.property)
      · exact hu (he.1.symm ▸ x.property)
    rcases (P.region_intersect _ _ _ _ h (P.region_adj hx) hne hz hx).1 with he|he
    · have : P.point u∈P.carrier S := by rw [← he]; exact P.region_mem_carrier w.property x.property hx
      exact False.elim (hu ((P.point_carrier_iff).mp this))
    · exact he

lemma carrier_disjoint {S T : Set V} (h : Disjoint S T) :
    Disjoint (P.carrier S) (P.carrier T) := by
  rw [disjoint_left]
  intro z hz hz'
  rcases hz with hz|hz
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    rw [mem_singleton_iff.mp hv] at hz'
    exact disjoint_left.mp h v.property (P.point_carrier_iff.mp hz')
  · obtain ⟨u,hu⟩ := mem_iUnion.mp hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    have he := P.region_carrier_intersection (P.region_adj hv)
      (fun hu => disjoint_left.mp h u.property hu) hv hz'
    rw [he] at hz'
    exact disjoint_left.mp h v.property (P.point_carrier_iff.mp hz')

end PlaneDrawing.PLDrawing
namespace PlaneDrawing
open Complex Real

/- Lift the argument of a hypothetical nonvanishing difference of paths.
   The four boundary conditions give incompatible values of the lift.
   This gives the crossing obstruction used outside a vertex disk. -/
lemma rectangle_zero (F : C(unitInterval × unitInterval, ℂ))
    (hleft : ∀ t, (F (0,t)).re < 0)
    (hright : ∀ t, 0 < (F (1,t)).re)
    (hbottom : ∀ s, 0 < (F (s,0)).im)
    (htop : ∀ s, (F (s,1)).im < 0) :
    ∃ p, F p=0 := by
  by_contra! hn
  let cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe (2*π)
  let H : C(unitInterval × unitInterval, Real.Angle) :=
    ⟨fun p => (Complex.arg (F p) : Real.Angle), by
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (Complex.continuousAt_arg_coe_angle (hn p)).comp F.continuous.continuousAt⟩
  have left_cont : Continuous (fun t : unitInterval => Complex.arg (-F (0,t))+π) := by
    apply Continuous.add_const
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg (by
      left
      simpa using neg_pos.mpr (hleft t))).comp
      ((F.continuous.comp (continuous_const.prodMk continuous_id)).neg.continuousAt)
  let L : C(unitInterval, ℝ) := ⟨fun t => Complex.arg (-F (0,t))+π,left_cont⟩
  have hL (t : unitInterval) : H (0,t) = (L t : Real.Angle) := by
    dsimp [H,L]
    rw [Complex.arg_neg_coe_angle (hn _)]
    simp only [add_assoc,Real.Angle.coe_pi_add_coe_pi,add_zero]
  let θ := cov.liftHomotopy H L hL
  have θ_left : ∀ t, θ (0,t)=L t := cov.liftHomotopy_zero H L hL
  have θ_lifts (p : unitInterval × unitInterval) : (θ p : Real.Angle)=H p :=
    congr_fun (cov.liftHomotopy_lifts H L hL) p
  have arg_cont (f : C(unitInterval, ℂ)) (hf : ∀ t, f t ∈ Complex.slitPlane) :
      Continuous (fun t => Complex.arg (f t)) := by
    exact continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg (hf t)).comp f.continuous.continuousAt
  have bottom_cont : Continuous (fun s : unitInterval => Complex.arg (F (s,0))) := by
    apply arg_cont ⟨fun s => F (s,0),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    intro s
    exact Or.inr (ne_of_gt (hbottom s))
  have top_cont : Continuous (fun s : unitInterval => Complex.arg (F (s,1))) := by
    apply arg_cont ⟨fun s => F (s,1),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    intro s
    exact Or.inr (ne_of_lt (htop s))
  have right_cont : Continuous (fun t : unitInterval => Complex.arg (F (1,t))) := by
    apply arg_cont ⟨fun t => F (1,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    intro t
    exact Or.inl (hright t)
  have hbottom_eq : (fun s : unitInterval => θ (s,0)) = fun s => Complex.arg (F (s,0)) := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_id.prodMk continuous_const)) bottom_cont ?_ 0 ?_
    · exact funext fun s => θ_lifts (s,0)
    · rw [θ_left]
      dsimp [L]
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hbottom 0)]
      ring
  have hright_eq : (fun t : unitInterval => θ (1,t)) = fun t => Complex.arg (F (1,t)) := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_const.prodMk continuous_id)) right_cont ?_ 0 ?_
    · exact funext fun t => θ_lifts (1,t)
    · exact congr_fun hbottom_eq 1
  have htop_eq : (fun s : unitInterval => θ (s,1)) =
      fun s => Complex.arg (F (s,1))+2*π := by
    refine cov.eq_of_comp_eq
      (θ.continuous.comp (continuous_id.prodMk continuous_const)) (top_cont.add_const _) ?_ 0 ?_
    · funext s
      change (θ (s,1) : Real.Angle) = ((Complex.arg (F (s,1))+2*π : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
      exact θ_lifts (s,1)
    · rw [θ_left]
      dsimp [L]
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (htop 0)]
      ring
  have hb := congr_fun htop_eq 1
  have hr := congr_fun hright_eq 1
  have := Real.pi_pos
  linarith

lemma disk_re_lt_one {z : ℂ} (h : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
  have hre := Complex.re_le_norm z
  have hs := Complex.sq_norm_sub_sq_re z
  have hn := norm_nonneg z
  by_contra! hc
  have he : z.re=1 := by linarith
  have hi : z.im=0 := by nlinarith [sq_nonneg z.im]
  exact hne (Complex.ext (by simpa using he) (by simpa using hi))

lemma disk_im_lt_one {z : ℂ} (h : ‖z‖ ≤ 1) (hne : z ≠ Complex.I) : z.im < 1 := by
  have him := Complex.im_le_norm z
  have hs := Complex.sq_norm_sub_sq_im z
  have hn := norm_nonneg z
  by_contra! hc
  have he : z.im=1 := by linarith
  have hr : z.re=0 := by nlinarith [sq_nonneg z.re]
  exact hne (Complex.ext (by simpa using hr) (by simpa using he))

lemma disk_opposite_arcs_meet (f g : C(unitInterval, ℂ))
    (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ t, ‖g t‖ ≤ 1)
    (hf0 : f 0 = -1) (hf1 : f 1 = 1)
    (hg0 : g 0 = -Complex.I) (hg1 : g 1 = Complex.I) :
    ∃ s t, f s=g t := by
  by_contra! hn
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => f p.1-g p.2,(f.continuous.comp continuous_fst).sub
      (g.continuous.comp continuous_snd)⟩
  have hleft (t : unitInterval) : (F (0,t)).re < 0 := by
    have hne : -g t ≠ (1 : ℂ) := by
      intro he
      apply hn 0 t
      rw [hf0]
      exact (neg_eq_iff_eq_neg.mp he).symm
    have hh := disk_re_lt_one (z := -g t) (by simpa using hg t) hne
    dsimp [F]
    simp only [Complex.neg_re] at hh
    simp only [hf0,Complex.neg_re,Complex.one_re]
    linarith
  have hright (t : unitInterval) : 0 < (F (1,t)).re := by
    have hh := disk_re_lt_one (hg t) (by
      intro he
      exact hn 1 t (hf1.trans he.symm))
    dsimp [F]
    simp only [hf1,Complex.one_re]
    linarith
  have hbottom (s : unitInterval) : 0 < (F (s,0)).im := by
    have hne : -f s ≠ Complex.I := by
      intro he
      exact hn s 0 ((neg_eq_iff_eq_neg.mp he).trans hg0.symm)
    have hh := disk_im_lt_one (z := -f s) (by simpa using hf s) hne
    dsimp [F]
    simp only [hg0,Complex.neg_im,Complex.I_im] at *
    linarith
  have htop (s : unitInterval) : (F (s,1)).im < 0 := by
    have hh := disk_im_lt_one (hf s) (by
      intro he
      exact hn s 1 (he.trans hg1.symm))
    dsimp [F]
    simp only [hg1,Complex.I_im]
    linarith
  obtain ⟨⟨s,t⟩,h⟩ := rectangle_zero F hleft hright hbottom htop
  exact hn s t (sub_eq_zero.mp h)

end PlaneDrawing
namespace PlaneDrawing
open Complex Real Set

/- An explicit annular extension reduces arbitrary cyclic boundary endpoints
  to the already-proved cardinal-endpoint disk crossing obstruction. -/
noncomputable def annularConnector (a b : ℝ) :
    Path (Circle.exp a : ℂ) ((2 : ℂ) * (Circle.exp b : ℂ)) where
  toFun t := ((1 + (t : ℝ) : ℝ) : ℂ) *
    (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

lemma norm_annularConnector (a b : ℝ) (t : unitInterval) :
    ‖annularConnector a b t‖ = 1 + (t : ℝ) := by
  change ‖((1 + (t : ℝ) : ℝ) : ℂ) *
    (Circle.exp ((1 - (t : ℝ)) * a + (t : ℝ) * b) : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]

lemma annularConnector_disjoint {a a' b b' : ℝ}
    (ha : a < a') (ha' : a' - a < 2 * π)
    (hb : b < b') (hb' : b' - b < 2 * π) :
    Disjoint (range (annularConnector a b)) (range (annularConnector a' b')) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he : annularConnector a b s = annularConnector a' b' t := hs.trans ht.symm
  have hn := congrArg norm he
  rw [norm_annularConnector, norm_annularConnector] at hn
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  have hs0 := s.2.1
  have hs1 := s.2.2
  let u := (1 - (s : ℝ)) * a + (s : ℝ) * b
  let v := (1 - (s : ℝ)) * a' + (s : ℝ) * b'
  have huv : u < v := by
    dsimp [u,v]
    by_cases hz : (s : ℝ) = 0
    · simpa [hz] using ha
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs1))
        (mul_lt_mul_of_pos_left hb hp)
  have hspan : v - u < 2 * π := by
    dsimp [u,v]
    by_cases hz : (s : ℝ) = 0
    · simpa [hz] using ha'
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hz)
      have h₁ := mul_le_mul_of_nonneg_left ha'.le (sub_nonneg.mpr hs1)
      have h₂ := mul_lt_mul_of_pos_left hb' hp
      nlinarith
  have hrad : ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith : 0 < 1 + (s : ℝ)))
  have he' : Circle.exp u = Circle.exp v := by
    apply Subtype.ext
    exact mul_left_cancel₀ hrad he
  have heq := Circle.exp_injOn_Icc hspan
    (show u ∈ Icc u v from ⟨le_rfl,huv.le⟩)
    (show v ∈ Icc u v from ⟨huv.le,le_rfl⟩) he'
  exact (ne_of_lt huv) heq

lemma annularConnector_disk {a b : ℝ} {z : ℂ}
    (hz : z ∈ range (annularConnector a b)) (hn : ‖z‖ ≤ 1) :
    z = (Circle.exp a : ℂ) := by
  rcases hz with ⟨t,rfl⟩
  rw [norm_annularConnector] at hn
  have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
  subst t
  exact (annularConnector a b).source

lemma annularConnector_disjoint_disk {a b : ℝ} {S : Set ℂ}
    (hS : ∀ z ∈ S, ‖z‖ ≤ 1) (ha : (Circle.exp a : ℂ) ∉ S) :
    Disjoint (range (annularConnector a b)) S := by
  rw [Set.disjoint_left]
  intro z hz hzS
  exact ha ((annularConnector_disk hz (hS z hzS)) ▸ hzS)

lemma annular_extension_bound {a c : ℝ}
    (p : Path (Circle.exp a : ℂ) (Circle.exp c : ℂ))
    (hp : ∀ t, ‖p t‖ ≤ 1) (b d : ℝ) :
    ∀ t, ‖((annularConnector a b).symm.trans
      (p.trans (annularConnector c d))) t‖ ≤ 2 := by
  intro t
  have hm := Set.mem_range_self
    (f := ((annularConnector a b).symm.trans (p.trans (annularConnector c d)))) t
  rw [Path.trans_range, Path.symm_range, Path.trans_range] at hm
  rcases hm with hm | hm | hm
  · rcases hm with ⟨s,hs⟩
    rw [← hs, norm_annularConnector]
    linarith [s.2.2]
  · rcases hm with ⟨s,hs⟩
    rw [← hs]
    exact (hp s).trans (by norm_num)
  · rcases hm with ⟨s,hs⟩
    rw [← hs, norm_annularConnector]
    linarith [s.2.2]

lemma disk_cyclic_arcs_meet (a₀ a₁ a₂ a₃ : ℝ)
    (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hspan : a₃ < a₀ + 2 * π)
    (f : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ))
    (g : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ))
    (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1) :
    ∃ s t, f s = g t := by
  by_contra! hn
  have hfg : Disjoint (range f) (range g) := by
    rw [Set.disjoint_left]
    rintro z ⟨s,rfl⟩ ⟨t,ht⟩
    exact hn s t ht.symm
  let q₀ := annularConnector a₀ (-π)
  let q₁ := annularConnector a₁ (-π/2)
  let q₂ := annularConnector a₂ 0
  let q₃ := annularConnector a₃ (π/2)
  have hq₀₁ : Disjoint (range q₀) (range q₁) := by
    apply annularConnector_disjoint h₀₁ <;> linarith [Real.pi_pos]
  have hq₀₃ : Disjoint (range q₀) (range q₃) := by
    apply annularConnector_disjoint <;> linarith [Real.pi_pos]
  have hq₂₁ : Disjoint (range q₂) (range q₁) := by
    apply Disjoint.symm
    apply annularConnector_disjoint h₁₂ <;> linarith [Real.pi_pos]
  have hq₂₃ : Disjoint (range q₂) (range q₃) := by
    apply annularConnector_disjoint h₂₃ <;> linarith [Real.pi_pos]
  have hfg₀ : (Circle.exp a₀ : ℂ) ∉ range g := by
    exact fun hm => Set.disjoint_left.mp hfg f.source_mem_range hm
  have hfg₂ : (Circle.exp a₂ : ℂ) ∉ range g := by
    exact fun hm => Set.disjoint_left.mp hfg f.target_mem_range hm
  have hgf₁ : (Circle.exp a₁ : ℂ) ∉ range f := by
    exact fun hm => Set.disjoint_left.mp hfg hm g.source_mem_range
  have hgf₃ : (Circle.exp a₃ : ℂ) ∉ range f := by
    exact fun hm => Set.disjoint_left.mp hfg hm g.target_mem_range
  have hf' : ∀ z ∈ range f, ‖z‖ ≤ 1 := by rintro z ⟨s,rfl⟩; exact hf s
  have hg' : ∀ z ∈ range g, ‖z‖ ≤ 1 := by rintro z ⟨s,rfl⟩; exact hg s
  have hq₀g := annularConnector_disjoint_disk (b := -π) hg' hfg₀
  have hq₂g := annularConnector_disjoint_disk (b := 0) hg' hfg₂
  have hfq₁ := (annularConnector_disjoint_disk (b := -π/2) hf' hgf₁).symm
  have hfq₃ := (annularConnector_disjoint_disk (b := π/2) hf' hgf₃).symm
  let F := q₀.symm.trans (f.trans q₂)
  let G := q₁.symm.trans (g.trans q₃)
  have hFG : Disjoint (range F) (range G) := by
    simp only [F,G,Path.trans_range,Path.symm_range,
      Set.disjoint_union_left,Set.disjoint_union_right]
    exact ⟨⟨hq₀₁,hfq₁,hq₂₁⟩,⟨hq₀g,hfg,hq₂g⟩,hq₀₃,hfq₃,hq₂₃⟩
  let F' : C(unitInterval, ℂ) := ⟨fun s => F s / 2,by fun_prop⟩
  let G' : C(unitInterval, ℂ) := ⟨fun t => G t / 2,by fun_prop⟩
  have hF : ∀ s, ‖F' s‖ ≤ 1 := by
    intro s
    change ‖F s / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by norm_num)).mpr (annular_extension_bound f hf (-π) 0 s)
  have hG : ∀ s, ‖G' s‖ ≤ 1 := by
    intro s
    change ‖G s / 2‖ ≤ 1
    rw [norm_div, Complex.norm_ofNat]
    exact (div_le_one (by norm_num)).mpr
      (annular_extension_bound g hg (-π/2) (π/2) s)
  have hF₀ : F' 0 = -1 := by
    change F 0 / 2 = -1
    rw [F.source]
    simp [Circle.coe_exp]
  have hF₁ : F' 1 = 1 := by
    change F 1 / 2 = 1
    rw [F.target]
    simp
  have hG₀ : G' 0 = -Complex.I := by
    change G 0 / 2 = -Complex.I
    rw [G.source]
    simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.exp_neg_pi_div_two_mul_I]
    ring
  have hG₁ : G' 1 = Complex.I := by
    change G 1 / 2 = Complex.I
    rw [G.target]
    simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  obtain ⟨s,t,hst⟩ := disk_opposite_arcs_meet F' G' hF hG hF₀ hF₁ hG₀ hG₁
  have he : F s = G t := (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hst
  exact Set.disjoint_left.mp hFG (Set.mem_range_self s) (he ▸ Set.mem_range_self t)

open Set Real

noncomputable def exteriorToDisk (z : ℂ) : ℂ := star (z⁻¹)

lemma exteriorToDisk_injective : Function.Injective exteriorToDisk := by
  intro z w h
  exact inv_injective (star_injective h)

lemma exteriorToDisk_circle (a : ℝ) : exteriorToDisk (Circle.exp a : ℂ) = Circle.exp a := by
  change star ((Circle.exp a : ℂ)⁻¹) = _
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  exact star_star _

lemma exteriorToDisk_norm {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖exteriorToDisk z‖ ≤ 1 := by
  simp only [exteriorToDisk, norm_star, norm_inv]
  exact inv_le_one_of_one_le₀ hz

lemma exteriorToDisk_continuous_path {a b : ℂ} (p : Path a b)
    (hp : ∀ t, 1 ≤ ‖p t‖) : Continuous (fun t => exteriorToDisk (p t)) := by
  apply Continuous.star
  exact p.continuous.inv₀ (fun t => by
    intro h
    have := hp t
    norm_num [h] at this)

lemma exterior_cyclic_arcs_meet (a₀ a₁ a₂ a₃ : ℝ)
    (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hspan : a₃ < a₀ + 2 * π)
    (f : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ))
    (g : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ))
    (hf : ∀ s, 1 ≤ ‖f s‖) (hg : ∀ s, 1 ≤ ‖g s‖) :
    ∃ s t, f s = g t := by
  let F : Path (Circle.exp a₀ : ℂ) (Circle.exp a₂ : ℂ) :=
    ⟨⟨fun s => exteriorToDisk (f s), exteriorToDisk_continuous_path f hf⟩,
      by change exteriorToDisk (f 0) = _; rw [f.source, exteriorToDisk_circle], by change exteriorToDisk (f 1) = _; rw [f.target, exteriorToDisk_circle]⟩
  let G : Path (Circle.exp a₁ : ℂ) (Circle.exp a₃ : ℂ) :=
    ⟨⟨fun s => exteriorToDisk (g s), exteriorToDisk_continuous_path g hg⟩,
      by change exteriorToDisk (g 0) = _; rw [g.source, exteriorToDisk_circle], by change exteriorToDisk (g 1) = _; rw [g.target, exteriorToDisk_circle]⟩
  obtain ⟨s,t,h⟩ := disk_cyclic_arcs_meet a₀ a₁ a₂ a₃ h₀₁ h₁₂ h₂₃ hspan F G
    (fun s => exteriorToDisk_norm (hf s)) (fun t => exteriorToDisk_norm (hg t))
  exact ⟨s,t,exteriorToDisk_injective h⟩

lemma circle_exp_arg {z : ℂ} (hz : ‖z‖ = 1) : (Circle.exp (Complex.arg z) : ℂ) = z := by
  simpa only [Circle.coe_exp, hz, Complex.ofReal_one, one_mul]
    using Complex.norm_mul_exp_arg_mul_I z
open Set

lemma PolygonallyJoined.exists_path {S : Set ℂ} {x y : ℂ}
    (h : PolygonallyJoined S x y) (hx : x∈S) :
    ∃ p : Path x y, range p ⊆ S := by
  induction h with
  | refl => exact ⟨Path.refl x,by rintro z ⟨t,rfl⟩; exact hx⟩
  | @tail y z h hz ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p.trans (Path.segment y z),by rw [Path.trans_range,Path.range_segment]; exact union_subset hp hz⟩

end PlaneDrawing

open OMA.S_opg_domination_in_plane_triangulations
namespace PlaneDrawing
open Set
variable {V : Type} {G : SimpleGraph V}

/- Pass between unoriented edges in the statement and oriented paths.
   The reverse construction also permits an extra polygonal connection. -/
lemma toDrawing (hp : IsPlanar G) : Nonempty (Drawing G) := by
  obtain ⟨p, a, ip, ia, ends, hv, hd⟩ := hp
  let e := Complex.equivRealProdCLM.symm
  have orient (u v : V) (h : G.Adj u v) :
      ∃ f : unitInterval → unitInterval, Continuous f ∧ Function.Injective f ∧
        (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → (f t : ℝ) ∈ Ioo 0 1) ∧
        a ⟨s(u,v), h⟩ (f 0) = p u ∧ a ⟨s(u,v), h⟩ (f 1) = p v := by
    have he := ends ⟨s(u,v), h⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨id, continuous_id, Function.injective_id, fun _ h => h, h₁.symm, h₂.symm⟩
    · refine ⟨unitInterval.symm, by fun_prop, unitInterval.symm_involutive.injective,
        ?_, by simpa using h₁.symm, by simpa using h₂.symm⟩
      rintro t ⟨ht,ht'⟩
      change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
      constructor <;> linarith
  choose f cf fi fm f0 f1 using orient
  refine ⟨⟨e ∘ p, e.injective.comp ip, fun u v h =>
    ⟨⟨fun t => e (a ⟨s(u,v), h⟩ (f u v h t)),
      e.continuous.comp ((a _).continuous.comp (cf u v h))⟩,
      congrArg e (f0 u v h), congrArg e (f1 u v h)⟩,
    fun u v h => e.injective.comp ((ia ⟨s(u,v),h⟩).comp (fi u v h)), ?_, ?_⟩⟩
  · intro u v h t w h1 h2 he
    exact hv _ _ (fm u v h t ⟨h1,h2⟩) w (e.injective he)
  · intro u v h x y k s t h1 h2 h3 h4 he
    apply Sym2.eq_iff.mp
    by_contra hn
    exact hd ⟨s(u,v),h⟩ ⟨s(x,y),k⟩ (fun hh => hn (congrArg Subtype.val hh))
      _ _ (fm u v h s ⟨h1,h2⟩) (fm x y k t ⟨h3,h4⟩) (e.injective he)

lemma join_inj {x y z : ℂ} {p : Path x y} {q : Path y z}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (meet : ∀ w ∈ range p, w ∈ range q → w = y) : Function.Injective (p.trans q) := by
  have aux (a b : unitInterval) (h : p a = q b) : (b : ℝ) = 0 := by
    have h' := meet (q b) ⟨a,h⟩ ⟨b,rfl⟩
    rw [hq (h'.trans q.source.symm)]
    rfl
  intro s t he
  rw [Path.trans_apply, Path.trans_apply] at he
  apply Subtype.ext
  split_ifs at he with hs ht ht
  · have hh := congrArg Subtype.val (hp he)
    dsimp at hh
    linarith
  · have hh := aux _ _ he
    dsimp at hh
    linarith
  · have hh := aux _ _ he.symm
    dsimp at hh
    linarith
  · have hh := congrArg Subtype.val (hq he)
    dsimp at hh
    linarith

lemma SegmentChain.arc {S : Set ℂ} {x y : ℂ} {n : ℕ}
    (P : SegmentChain S x y (n+1)) (hs : P.IsSimple) :
    ∃ p : Path x y, Function.Injective p ∧ range p = P.trace := by
  induction n generalizing x with
  | zero =>
    have h := P.first_ne hs
    rw [show P.vertex 1 = y from P.finish] at h
    refine ⟨Path.segment x y, Path.segment_injective_of_ne h.symm, ?_⟩
    rw [Path.range_segment, P.tail_trace]
    have hx : P.tail.trace = {P.vertex 1} := by simp [SegmentChain.trace]
    rw [hx, show P.vertex 1 = y from P.finish, union_eq_self_of_subset_right
      (singleton_subset_iff.mpr (right_mem_segment ℝ x y))]
  | succ n ih =>
    obtain ⟨p,hp,rp⟩ := ih P.tail (P.tail_simple hs)
    refine ⟨(Path.segment x (P.vertex 1)).trans p, join_inj
      (Path.segment_injective_of_ne (P.first_ne hs).symm) hp ?_, ?_⟩
    · rw [Path.range_segment,rp]
      exact fun _ ha hb => P.head_tail_intersection hs ha hb
    · rw [Path.trans_range,Path.range_segment,rp,P.tail_trace]

lemma planar_of_regions (p : V → ℂ) (ip : Function.Injective p) (R : V → V → Set ℂ)
    (join : ∀ u v, G.Adj u v → PolygonallyJoined (R u v) (p u) (p v))
    (vert : ∀ u v, G.Adj u v → ∀ w, p w ∈ R u v → w = u ∨ w = v)
    (meet : ∀ u v w x, G.Adj u v → G.Adj w x → s(u,v) ≠ s(w,x) →
      ∀ z, z ∈ R u v → z ∈ R w x → z ∈ range p) : IsPlanar G := by
  classical
  have pick (d : G.edgeSet) : ∃ u v, G.Adj u v ∧ d.val = s(u,v) := by
    rcases d with ⟨d,hd⟩
    induction d using Sym2.inductionOn with
    | _ u v => exact ⟨u,v,hd,rfl⟩
  choose u v h he using pick
  have arc (d : G.edgeSet) : ∃ q : Path (p (u d)) (p (v d)),
      Function.Injective q ∧ range q ⊆ R (u d) (v d) := by
    obtain ⟨n,P,hs⟩ := (join _ _ (h d)).exists_simple_segmentChain
    cases n with
    | zero => exact ((h d).ne (ip (P.start.symm.trans P.finish))).elim
    | succ n =>
      obtain ⟨q,hq,heq⟩ := P.arc hs
      exact ⟨q,hq,heq.subset.trans (P.trace_subset (by
        simpa [P.start] using P.segment_mem 0 (by omega) (left_mem_segment ℝ _ _)))⟩
  choose q iq rq using arc
  have avoid (d : G.edgeSet) (t : unitInterval) (ht : (t : ℝ) ∈ Ioo 0 1) :
      q d t ∉ range p := by
    rintro ⟨w, hw⟩
    rcases vert _ _ (h d) w (hw.symm ▸ rq d (mem_range_self t)) with rfl|rfl
    · exact ht.1.ne (congrArg Subtype.val (iq d ((q d).source.trans hw)))
    · exact ht.2.ne' (congrArg Subtype.val (iq d ((q d).target.trans hw)))
  let e := Complex.equivRealProdCLM
  refine ⟨e ∘ p, fun d => ⟨e ∘ q d, e.continuous.comp (q d).continuous⟩,
    e.injective.comp ip, fun d => e.injective.comp (iq d), ?_, ?_, ?_⟩
  · intro d
    rw [he d, Sym2.map_mk]
    simp
  · intro d t ht w hw
    exact avoid d t ht ⟨w, (e.injective hw).symm⟩
  · intro d f hne a b ha hb hab
    apply avoid d a ha
    apply meet _ _ _ _ (h d) (h f) (fun h' => hne (Subtype.ext
      ((he d).trans (h'.trans (he f).symm)))) _ (rq d (mem_range_self a))
    rw [show q d a = q f b from e.injective hab]
    exact rq f (mem_range_self b)

namespace PLDrawing
variable [LinearOrder V] (P : PLDrawing G)

def free : Set ℂ := (P.carrier univ)ᶜ

lemma addable (ht : IsTriangulation G) {a b : V} (hne : a ≠ b)
    (hj : PolygonallyJoined (insert (P.point a) (insert (P.point b) P.free))
      (P.point a) (P.point b)) : G.Adj a b := by
  classical
  by_contra hn
  apply ht.2 a b hne hn
  let S := insert (P.point a) (insert (P.point b) P.free)
  let R (u v : V) := if G.Adj u v then P.region u v else S
  have split (u v : V) (h : (G ⊔ SimpleGraph.edge a b).Adj u v) :
      (G.Adj u v ∧ R u v = P.region u v) ∨
      (s(u,v) = s(a,b) ∧ R u v = S) := by
    by_cases hu : G.Adj u v
    · exact Or.inl ⟨hu, if_pos hu⟩
    · exact Or.inr ⟨Sym2.eq_iff.mpr ((SimpleGraph.edge_adj _ _ _ _).mp
        (Or.resolve_left h hu)).1, if_neg hu⟩
  have aux (z : ℂ) (hz : z ∈ S) (hc : z ∈ P.carrier univ) :
      z = P.point a ∨ z = P.point b := by
    rcases hz with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (h hc).elim
  have inter (u v : V) (z : ℂ) (hz : z ∈ S) (hv : z ∈ P.region u v) :
      z ∈ range P.point := by
    rcases aux z hz (P.region_mem_carrier (mem_univ _) (mem_univ _) hv) with rfl|rfl
    all_goals exact mem_range_self _
  refine planar_of_regions P.point P.point_injective R ?_ ?_ ?_
  · intro u v h
    rcases split u v h with ⟨hu,he⟩|⟨hu,he⟩ <;> rw [he]
    · exact P.region_joined _ _ hu
    · rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hj
      · exact hj.symm
  · intro u v h w hw
    rcases split u v h with ⟨hu,he⟩|⟨hu,he⟩ <;> rw [he] at hw
    · exact P.region_vertex _ _ hu w hw
    · have hh := (aux _ hw (P.point_mem_carrier (mem_univ _))).imp
        (fun hh => P.point_injective hh) (fun hh => P.point_injective hh)
      rcases Sym2.eq_iff.mp hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
  · intro u v w x h k he z hz hw
    rcases split u v h with ⟨hu,eu⟩|⟨hu,eu⟩ <;>
      rcases split w x k with ⟨hv,ev⟩|⟨hv,ev⟩ <;> rw [eu] at hz <;> rw [ev] at hw
    · rcases (P.region_intersect u v w x hu hv (mt Sym2.eq_iff.mpr he) hz hw).1 with rfl|rfl
      all_goals exact mem_range_self _
    · exact inter _ _ _ hw hz
    · exact inter _ _ _ hz hw
    · exact (he (hu.trans hv.symm)).elim

end PLDrawing

open Metric Filter
open scoped Topology

lemma radial_unique {x a b c : ℂ} (hb : b ∈ segment ℝ x a)
    (hc : c ∈ segment ℝ x a) (he : dist b x = dist c x) : b = c := by
  by_cases ha : x = a
  · simp [← ha] at hb hc
    exact hb.trans hc.symm
  rw [segment_eq_image_lineMap] at hb hc
  obtain ⟨u,hu,rfl⟩ := hb
  obtain ⟨v,hv,rfl⟩ := hc
  rw [dist_lineMap_left, dist_lineMap_left, Real.norm_of_nonneg hu.1,
    Real.norm_of_nonneg hv.1] at he
  rw [mul_right_cancel₀ (dist_ne_zero.mpr ha) he]

def OneRay (x : ℂ) (A : Set ℂ) : Prop :=
  ∃ a : ℂ, a ≠ x ∧ segment ℝ x a ⊆ A ∧
    ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ segment ℝ x a

lemma chain_rays {S : Set ℂ} {x y : ℂ} {n : ℕ} (P : SegmentChain S x y (n+1))
    (hs : P.IsSimple) :
    OneRay x P.trace ∧ OneRay y P.trace ∧
    ∀ z ∈ P.trace, ∃ a b : ℂ, ∀ᶠ w in 𝓝 z,
      w ∈ P.trace → w ∈ segment ℝ z a ∪ segment ℝ z b := by
  have first : OneRay x P.trace := by
    refine ⟨P.vertex 1, P.first_ne hs, by rw [P.tail_trace]; exact subset_union_left, ?_⟩
    filter_upwards [P.tail.trace_compact.isClosed.isOpen_compl.mem_nhds (P.start_not_tail hs)]
      with w hw h
    exact (P.tail_trace ▸ h : w ∈ segment ℝ x (P.vertex 1) ∪ P.tail.trace).resolve_right hw
  have split (a b z : ℂ) (hz : z ∈ segment ℝ a b) :
      segment ℝ a b ⊆ segment ℝ z a ∪ segment ℝ z b := by
    rw [segment_symm ℝ z a]
    exact collinear_segment_union (mem_segment_iff_wbtw.mp hz).collinear
  refine ⟨first, ?_⟩
  clear first
  induction n generalizing x with
  | zero =>
    have h : P.trace = segment ℝ x y := by
      have hx : P.tail.trace = {P.vertex 1} := by simp [SegmentChain.trace]
      rw [P.tail_trace, hx, show P.vertex 1 = y from P.finish, union_eq_self_of_subset_right
        (singleton_subset_iff.mpr (right_mem_segment ℝ x y))]
    rw [h]
    have hn := (P.first_ne hs).symm
    rw [show P.vertex 1 = y from P.finish] at hn
    refine ⟨⟨x,hn, by rw [segment_symm], Eventually.of_forall fun w hw => ?_⟩,
      fun z hz => ⟨x,y,Eventually.of_forall fun _ h => split x y z hz h⟩⟩
    rwa [segment_symm]
  | succ n ih =>
    have ho : IsOpen (segment ℝ x (P.vertex 1))ᶜ := (compact_segment_complex _ _).isClosed.isOpen_compl
    obtain ⟨⟨a,ha,asub,ah⟩,rest⟩ := ih P.tail (P.tail_simple hs)
    rw [P.tail_trace]
    constructor
    · refine ⟨a,ha,asub.trans subset_union_right,?_⟩
      filter_upwards [ho.mem_nhds (P.finish_not_first hs), ah] with w hw hw' h
      exact hw' (h.resolve_left hw)
    intro z hz
    by_cases hl : z ∈ segment ℝ x (P.vertex 1)
    · by_cases hr : z ∈ P.tail.trace
      · have he := P.head_tail_intersection hs hl hr
        subst z
        have ht : OneRay (P.vertex 1) P.tail.trace := by
          refine ⟨P.tail.vertex 1, P.tail.first_ne (P.tail_simple hs), ?_, ?_⟩
          · rw [P.tail.tail_trace]; exact subset_union_left
          · filter_upwards [P.tail.tail.trace_compact.isClosed.isOpen_compl.mem_nhds
              (P.tail.start_not_tail (P.tail_simple hs))] with w hw h
            rw [P.tail.tail_trace] at h
            exact h.resolve_right hw
        obtain ⟨b,_,_,hb⟩ := ht
        refine ⟨x,b,?_⟩
        filter_upwards [hb] with w hw h
        rw [segment_symm ℝ (P.vertex 1) x]
        exact h.imp_right hw
      · refine ⟨x,P.vertex 1,?_⟩
        filter_upwards [P.tail.trace_compact.isClosed.isOpen_compl.mem_nhds hr] with w hw h
        exact split x _ _ hl (h.resolve_right hw)
    · obtain ⟨b,c,hbc⟩ := rest z (hz.resolve_left hl)
      refine ⟨b,c,?_⟩
      filter_upwards [ho.mem_nhds hl,hbc] with w hw hw' h
      exact hw' (h.resolve_left hw)

open Real

noncomputable def around (x : ℂ) (r t : ℝ) : ℂ :=
  x + r • (Circle.exp t : ℂ)

lemma around_dist (x : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist (around x r t) x = r := by
  simp [around,dist_eq_norm,abs_of_pos hr]

lemma around_surj {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x = r) :
    ∃ t ∈ Ioc (-π) π, around x r t = y := by
  let z := r⁻¹ • (y - x)
  have hz : ‖z‖ = 1 := by
    rw [dist_eq_norm] at hy
    simp [z,hy,abs_of_pos hr,hr.ne']
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩,?_⟩
  rw [around, circle_exp_arg hz, show z = r⁻¹ • (y - x) from rfl, smul_inv_smul₀ hr.ne',add_sub_cancel]

lemma around_inj {x : ℂ} {r a b : ℝ} (hr : 0 < r)
    (hb : b - a ≤ 2*π) : InjOn (around x r) (Ioc a b) := by
  intro t ht u hu he
  exact Circle.exp_injOn_Ioc hb ht hu (Subtype.ext
    (smul_right_injective ℂ hr.ne' (add_left_cancel he)))

lemma circle_cut {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x = r) :
    IsPreconnected (sphere x r \ {y}) := by
  obtain ⟨a,⟨ha,ha'⟩,rfl⟩ := around_surj hr hy
  have eq : around x r '' Ioo a (a + 2*π) = sphere x r \ {around x r a} := by
    ext z
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      refine ⟨around_dist _ hr _,?_⟩
      intro he
      have h := around_inj (x:=x) (a:=a) (b:=a+2*π) hr (by linarith)
      have hh : around x r (a+2*π) = around x r a := by rw [around,Circle.exp_add_two_pi]; rfl
      exact ht'.ne (h ⟨ht,ht'.le⟩ ⟨by linarith,le_rfl⟩ ((mem_singleton_iff.mp he).trans hh.symm))
    · rintro ⟨hs,hn⟩
      obtain ⟨b,⟨hb,hb'⟩,rfl⟩ := around_surj hr (mem_sphere.mp hs)
      have hne : b ≠ a := fun he => hn (by rw [he]; rfl)
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨b+2*π,⟨by linarith, by linarith⟩,by rw [around,Circle.exp_add_two_pi];rfl⟩
      · exact ⟨b,⟨h,by linarith⟩,rfl⟩
  rw [← eq]
  exact isPreconnected_Ioo.image _ (by unfold around; fun_prop)

/- A circle that meets the open set and its exterior must meet the
   boundary in at least two points, since a punctured circle is connected. -/
lemma fill_circle {x : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ} (ho : IsOpen U)
    (hm : ∃ z ∈ U, dist z x = r) {y : ℂ} (hy : dist y x = r) (hyu : y ∉ U)
    (h : ∀ z ∈ closure U, z ∉ U → dist z x = r → z ≠ y → ∀ w ∈ closure U,
      w ∉ U → dist w x = r → w ≠ y → z = w) : y ∈ closure U := by
  by_contra hn
  obtain ⟨z,hz,hzx⟩ := hm
  have bad (A : Set ℂ) (hc : IsPreconnected A) (hza : z ∈ A) (hya : y ∈ A) :
      ∃ w ∈ A, w ∈ closure U ∧ w ∉ U := by
    by_contra! he
    exact hyu (hc.subset_of_closure_inter_subset ho ⟨z,hza,hz⟩
      (fun w hw => he w hw.2 hw.1) hya)
  obtain ⟨w,hw,hwu,hwn⟩ := bad (sphere x r)
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) x r) hzx hy
  have hwy : w ≠ y := by rintro rfl; contradiction
  obtain ⟨v,⟨hv,hvw⟩,hvu,hvn⟩ := bad _ (circle_cut hr hw)
    ⟨hzx,fun hh => hwn ((mem_singleton_iff.mp hh) ▸ hz)⟩ ⟨hy,hwy.symm⟩
  exact hvw (h v hvu hvn hv (by rintro rfl; contradiction) w hwu hwn hw hwy)

namespace PLDrawing
variable [LinearOrder V] [Fintype V] (P : PLDrawing G)

lemma near_carrier (x : ℂ) :
    ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ →
      y = x ∨ ∃ u v, x ∈ P.region u v ∧ y ∈ P.region u v := by
  have close (s : Set ℂ) (hs : IsClosed s) : ∀ᶠ y in 𝓝 x, y ∈ s → x ∈ s := by
    by_cases h : x ∈ s
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy h'
    exact (hy h').elim
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u, y ∈ ({P.point u} : Set ℂ) → x ∈ ({P.point u} : Set ℂ) :=
    eventually_all.mpr fun u => close _ isClosed_singleton
  have h2 : ∀ᶠ y in 𝓝 x, ∀ u v, y ∈ P.region u v → x ∈ P.region u v :=
    eventually_all.mpr fun u => eventually_all.mpr fun v => close _ (P.region_compact u v).isClosed
  filter_upwards [h1,h2] with y hv he h
  rcases h with h|h
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    exact .inl ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp (hv _ hu)).symm)
  · obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hw⟩ := mem_iUnion.mp hu
    exact .inr ⟨u,v,he _ _ hw,hw⟩

lemma near_edge {u v : V} {x : ℂ} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v) :
    ∃ a b : ℂ, ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ →
      y ∈ segment ℝ x a ∪ segment ℝ x b := by
  have h := P.region_adj hx
  obtain ⟨a,b,hab⟩ : ∃ a b : ℂ, ∀ᶠ y in 𝓝 x, y ∈ P.region u v →
      y ∈ segment ℝ x a ∪ segment ℝ x b := by
    rw [P.region_eq _ _ h] at hx ⊢
    have aux {a b : ℂ} {n} (Q : SegmentChain univ a b n) (hh : Q.IsSimple) (hne : a ≠ b)
        (hx : x ∈ Q.trace) : ∃ s t : ℂ, ∀ᶠ y in 𝓝 x, y ∈ Q.trace →
        y ∈ segment ℝ x s ∪ segment ℝ x t := by
      cases n with
      | zero => exact (hne (Q.start.symm.trans Q.finish)).elim
      | succ n => exact (chain_rays Q hh).2.2 x hx
    exact aux _ (P.simple _) (P.point_injective.ne (forward u v h).val.adj.ne) hx
  refine ⟨a,b,?_⟩
  filter_upwards [P.near_carrier x, hab] with y hy hw hm
  apply hw
  rcases hy hm with rfl|⟨w,t,hx',hy'⟩
  · exact hx
  by_cases he : (u=w ∧ v=t) ∨ (u=t ∧ v=w)
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hy'
    · rwa [P.region_symm]
  exact ((P.region_intersect _ _ _ _ h (P.region_adj hx') he hx hx').1.elim hu hv).elim

lemma free_open : IsOpen P.free := (P.carrier_compact univ).isClosed.isOpen_compl

lemma rim {p x : ℂ} (hx : x ∈ closure (pathComponentIn P.free p))
    (hn : x ∉ pathComponentIn P.free p) : x ∈ P.carrier univ := by
  by_contra h
  obtain ⟨w,hw,hw'⟩ := (closure_inter_open_nonempty_iff
    (P.free_open.pathComponentIn x)).mp ⟨x,hx,mem_pathComponentIn_self h⟩
  exact hn (JoinedIn.trans hw (JoinedIn.symm hw'))

/- In the interior of a simple polygonal edge there are at most two
   local rays, even at a bend. Every sufficiently small circle must meet
   the incident face. Both intersections with the drawing therefore
   belong to the closure of that face. -/
lemma spread {p u v x} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    ∀ᶠ y in 𝓝 x, y ∈ P.carrier univ → y ∈ closure (pathComponentIn P.free p) := by
  let U := pathComponentIn P.free p
  have nx : x ∉ U := fun h =>
    (pathComponentIn_subset h) (P.region_mem_carrier (mem_univ _) (mem_univ _) hx)
  obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp hc 1 one_pos
  have dz := dist_pos.mpr (show z ≠ x by rintro rfl; contradiction)
  obtain ⟨a,b,h⟩ := P.near_edge hx hu hv
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds x hδ,ball_mem_nhds x dz] with y hy hy' hcy
  by_cases he : y = x
  · rwa [he]
  have hr := dist_pos.mpr he
  have hU : IsPreconnected U := (isPathConnected_pathComponentIn (JoinedIn.source_mem hz)).isConnected.isPreconnected
  obtain ⟨z',hz',hd⟩ := Metric.mem_closure_iff.mp hc _ hr
  have hm := hU.intermediate_value hz' hz (f:=fun w => dist w x)
    (by fun_prop) (show dist y x ∈ Icc (dist z' x) (dist z x) from
      ⟨(by rw [dist_comm]; exact hd.le), le_of_lt hy'⟩)
  refine fill_circle hr (P.free_open.pathComponentIn p) hm rfl
    (fun h' => pathComponentIn_subset h' hcy) ?_
  intro i hi ni di iy j hj nj dj jy
  have h1 := hδ' (show dist i x < δ by rw [di];exact hy) (P.rim hi ni)
  have h2 := hδ' (show dist j x < δ by rw [dj];exact hy) (P.rim hj nj)
  rcases hδ' hy hcy with h3|h3
  · exact radial_unique (h1.resolve_left fun h => iy (radial_unique h h3 di))
      (h2.resolve_left fun h => jy (radial_unique h h3 dj)) (di.trans dj.symm)
  · exact radial_unique (h1.resolve_right fun h => iy (radial_unique h h3 di))
      (h2.resolve_right fun h => jy (radial_unique h h3 dj)) (di.trans dj.symm)

omit [Fintype V] in
lemma edge_data {u v : V} (h : G.Adj u v) :
    OneRay (P.point u) (P.region u v) ∧
    ∃ q : Path (P.point u) (P.point v), Function.Injective q ∧ range q = P.region u v := by
  have aux {a b : ℂ} {n} (C : SegmentChain univ a b n) (hs : C.IsSimple) (hn : a ≠ b) :
      OneRay a C.trace ∧ OneRay b C.trace ∧
      ∃ q : Path a b, Function.Injective q ∧ range q = C.trace := by
    cases n with
    | zero => exact (hn (C.start.symm.trans C.finish)).elim
    | succ n => exact ⟨(chain_rays C hs).1, (chain_rays C hs).2.1, C.arc hs⟩
  rw [P.region_eq _ _ h]
  let d := forward u v h
  obtain ⟨l,r,q,iq,rq⟩ := aux (P.chain d) (P.simple d) (P.point_injective.ne d.val.adj.ne)
  rcases forward_endpoints u v h with hh|hh
  · refine ⟨by simpa only [d,hh.1] using l, q.cast (congrArg P.point hh.1.symm)
      (congrArg P.point hh.2.symm),iq,rq⟩
  · refine ⟨by simpa only [d,hh.2] using r, q.symm.cast (congrArg P.point hh.2.symm)
      (congrArg P.point hh.1.symm),iq.comp unitInterval.symm_involutive.injective,?_⟩
    exact q.symm_range.trans rq

/- Incidence with the face is now both open and closed along the
   interior of the edge. Taking the closure recovers its endpoints. -/
lemma touches {u v : V} {p x : ℂ} (hx : x ∈ P.region u v)
    (hu : x ≠ P.point u) (hv : x ≠ P.point v)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    P.region u v ⊆ closure (pathComponentIn P.free p) := by
  let A := P.region u v \ {P.point u,P.point v}
  let B := closure (pathComponentIn P.free p)
  obtain ⟨q,iq,rq⟩ := (P.edge_data (P.region_adj hx)).2
  have eq : q '' Ioo 0 1 = A := by
    ext y
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      refine ⟨rq ▸ mem_range_self _, ?_⟩
      rintro (h|h)
      · exact ht.ne' (iq (h.trans q.source.symm))
      · exact ht'.ne (iq ((mem_singleton_iff.mp h).trans q.target.symm))
    · rintro ⟨hy,hn⟩
      rw [← rq] at hy
      obtain ⟨t,rfl⟩ := hy
      exact ⟨t,⟨lt_of_le_of_ne (show 0 ≤ t from bot_le) (fun h => hn
        (.inl (by rw [← h,q.source]))), lt_of_le_of_ne (show t ≤ 1 from le_top)
          (fun h => hn (.inr (by rw [h,q.target];rfl)))⟩,rfl⟩
  have con : IsPreconnected A := eq ▸ isPreconnected_Ioo.image _ q.continuous.continuousOn
  have hA : A ⊆ B := by
    intro y hy
    suffices x ∈ B ↔ y ∈ B from this.mp hc
    refine con.induction₂ (fun z w => z ∈ B ↔ w ∈ B) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ⟨hx,by simp [hu,hv]⟩ hy
    intro z hz
    by_cases h : z ∈ B
    · have hh := P.spread hz.1 (fun e => hz.2 (.inl e)) (fun e => hz.2 (.inr e)) h
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw'
      exact iff_of_true h (hw (P.region_mem_carrier (mem_univ _) (mem_univ _) hw'.1))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds h)] with w hw
      exact iff_of_false h hw
  rw [← rq]
  rintro _ ⟨t,rfl⟩
  apply closure_minimal hA isClosed_closure
  rw [← eq]
  apply mem_closure_image q.continuous.continuousAt
  rw [closure_Ioo (by exact zero_ne_one)]
  exact ⟨bot_le,le_top⟩

lemma rays (u : V) :
    ∀ᶠ z in 𝓝 (P.point u), z ∈ P.carrier univ → z ≠ P.point u →
      ∃ v, G.Adj u v ∧ z ∈ P.region u v := by
  filter_upwards [P.near_carrier (P.point u)] with z hz h hn
  obtain ⟨v,w,hv,hw⟩ := (hz h).resolve_left hn
  rcases P.region_vertex _ _ (P.region_adj hv) _ hv with rfl|rfl
  · exact ⟨w,P.region_adj hv,hw⟩
  · rw [P.region_symm] at hw
    exact ⟨v,P.region_adj hw,hw⟩

lemma can_reach {p : ℂ} {u : V} (h : P.point u ∈ closure (pathComponentIn P.free p)) :
    PolygonallyJoined (insert (P.point u) P.free) (P.point u) p := by
  have aux (v : G.neighborSet u) : ∀ᶠ z in 𝓝 (P.point u), z ∈ P.free →
      ∀ w ∈ segment ℝ (P.point u) z, w ∈ P.region u v.val → w = P.point u := by
    obtain ⟨a,ha,hs,he⟩ := (P.edge_data v.property).1
    obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp he
    have da := dist_pos.mpr ha
    filter_upwards [ball_mem_nhds _ hδ,ball_mem_nhds _ da] with z hz hz' hf w hw hwr
    have h₁ := radial_segment_dist_le (show 0 ≤ dist z (P.point u) from dist_nonneg) rfl hw
    have h₂ := hδ' (lt_of_le_of_lt h₁ hz) hwr
    have hn : z ≠ P.point u := fun e => hf (e.symm ▸ P.point_mem_carrier (mem_univ _))
    have dz := dist_pos.mpr hn
    have hv : dist z (P.point u) ∈ Icc (dist (P.point u) (P.point u)) (dist a (P.point u)) :=
      ⟨by simp,le_of_lt hz'⟩
    obtain ⟨b,hb,db⟩ := (convex_segment (𝕜:=ℝ) (P.point u) a).isPreconnected.intermediate_value
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (f:=fun t => dist t (P.point u))
      (by fun_prop) hv
    have nb : z ≠ b := fun e => hf (P.region_mem_carrier (mem_univ _) (mem_univ _)
      (hs (e.symm ▸ hb)))
    have hwb : w ∈ segment ℝ (P.point u) b := by
      obtain ⟨c,hc,dc⟩ := (convex_segment (𝕜:=ℝ) (P.point u) b).isPreconnected.intermediate_value
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (f:=fun t => dist t (P.point u))
        (by fun_prop) (show dist w (P.point u) ∈ _ from
          ⟨by simp, by exact h₁.trans db.ge⟩)
      have hh := (convex_segment (𝕜:=ℝ) (P.point u) a).segment_subset (left_mem_segment ℝ _ _) hb hc
      rwa [radial_unique h₂ hh dc.symm]
    exact radial_heads_intersect dz rfl db nb hw hwb
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (P.rays u)
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr aux)
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp h _ (lt_min hr hs)
  rw [dist_comm] at hd
  have hf := pathComponentIn_subset hz
  have seg : segment ℝ (P.point u) z ⊆ insert (P.point u) P.free := by
    intro w hw
    by_cases he : w = P.point u
    · exact .inl he
    right
    intro hcar
    have hw' := radial_segment_dist_le dist_nonneg rfl hw
    obtain ⟨v,hv,hv'⟩ := hr' (lt_of_le_of_lt hw' (lt_min_iff.mp hd).1) hcar he
    exact he (hs' (lt_min_iff.mp hd).2 ⟨v,hv⟩ hf w hw hv')
  obtain ⟨q,hq⟩ := JoinedIn.symm hz
  have hp := polygonallyJoined_of_path P.free_open q (by rintro _ ⟨t,rfl⟩;exact hq t)
  have hseg : PolygonallyJoined (insert (P.point u) P.free) (P.point u) z := .single seg
  exact Relation.ReflTransGen.trans hseg (hp.mono (subset_insert _ _))

lemma cofacial (ht : IsTriangulation G) {p : ℂ} {u v : V} (hne : u ≠ v)
    (hu : P.point u ∈ closure (pathComponentIn P.free p))
    (hv : P.point v ∈ closure (pathComponentIn P.free p)) : G.Adj u v := by
  apply P.addable ht hne
  exact ((P.can_reach hu).mono (insert_subset_insert (subset_insert _ _))).trans
    ((P.can_reach hv).symm.mono (subset_insert _ _))

lemma vertex_on {S : Set V} {x p : ℂ} (hx : x ∈ P.carrier S)
    (hc : x ∈ closure (pathComponentIn P.free p)) :
    ∃ v ∈ S, P.point v ∈ closure (pathComponentIn P.free p) := by
  rcases hx with hx|hx
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    exact ⟨v,v.property,(mem_singleton_iff.mp hv) ▸ hc⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hu
  by_cases h : x = P.point u
  · exact ⟨u,u.property,h ▸ hc⟩
  by_cases k : x = P.point v
  · exact ⟨v,v.property,k ▸ hc⟩
  exact ⟨u,u.property,P.touches hv h k hc (P.region_start _ _ (P.region_adj hv))⟩

/- A partition without edges across it splits the compact drawing into
   two disjoint compact sets. A closest pair gives a common face. -/
include P in
lemma cut (ht : IsTriangulation G) (S : Set V)
    (closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    (a b : V) (ha : a ∈ S) : b ∈ S := by
  by_contra hb
  let A := P.carrier S
  let B := P.carrier Sᶜ
  have dis : Disjoint A B := P.carrier_disjoint disjoint_compl_right
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := ((P.carrier_compact S).prod (P.carrier_compact Sᶜ)).exists_isMinOn
    ⟨(P.point a,P.point b),P.point_mem_carrier ha,P.point_mem_carrier hb⟩
    (f:=fun t => dist t.1 t.2) (by fun_prop)
  have mn (u v : ℂ) (hu : u ∈ A) (hv : v ∈ B) : dist x y ≤ dist u v :=
    hm (show (u,v) ∈ A ×ˢ B from ⟨hu,hv⟩)
  have pos := dist_pos.mpr (show x ≠ y by rintro rfl;exact disjoint_left.mp dis hx hy)
  let f := (AffineMap.lineMap x y : ℝ → ℂ)
  have cf : Continuous f := by unfold f; fun_prop
  have free_seg : f '' Ioo 0 1 ⊆ P.free := by
    rintro _ ⟨t,⟨ht₁,ht₂⟩,rfl⟩
    have na : f t ∉ A := by
      intro h
      have h' := mn _ _ h hy
      rw [show f t = AffineMap.lineMap x y t from rfl,dist_lineMap_right,Real.norm_of_nonneg (by linarith)] at h'
      nlinarith
    have nb : f t ∉ B := by
      intro h
      have h' := mn _ _ hx h
      rw [show f t = AffineMap.lineMap x y t from rfl,dist_left_lineMap,Real.norm_of_nonneg ht₁.le] at h'
      nlinarith
    rintro (h|h)
    · obtain ⟨u,hu⟩ := mem_iUnion.mp h
      rw [mem_singleton_iff.mp hu] at na nb
      exact nb (P.point_mem_carrier (fun h => na (P.point_mem_carrier h)))
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := mem_iUnion.mp hu
    by_cases h : u.val ∈ S
    · exact na (P.region_mem_carrier h (closed _ h _ (P.region_adj hv)) hv)
    · exact nb (P.region_mem_carrier (S:=Sᶜ) h (fun h' => h (closed _ h' _ (P.region_adj hv).symm)) hv)
  obtain ⟨t,ht'⟩ := exists_between (show (0:ℝ) < 1 from zero_lt_one)
  have sub := ((convex_Ioo (0:ℝ) 1).isPathConnected ⟨t,ht'⟩).image cf
  have sub' := sub.subset_pathComponentIn (mem_image_of_mem f ht') free_seg
  have mem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      f s ∈ closure (pathComponentIn P.free (f t)) := by
    apply closure_mono sub'
    apply mem_closure_image cf.continuousAt
    rwa [closure_Ioo zero_ne_one]
  obtain ⟨u,hu,he⟩ := P.vertex_on hx (p:=f t) (by simpa [f] using mem 0 (by simp))
  obtain ⟨v,hv,hf⟩ := P.vertex_on hy (p:=f t) (by simpa [f] using mem 1 (by simp))
  exact hv (closed _ hu _ (P.cofacial ht (fun he => hv (he ▸ hu)) he hf))

/- A sufficiently small circle meets every incident edge once. Its
   intersection points determine the cyclic order of the neighbors. -/
structure Star (u : V) where
  r : ℝ
  pos : 0 < r
  θ : V → ℝ
  bounds : ∀ v, θ v ∈ Ioc (-π) π
  far : ∀ z ∈ P.carrier {u}ᶜ, r < dist z (P.point u)
  hit : ∀ v, G.Adj u v → around (P.point u) r (θ v) ∈ P.region u v
  unique : ∀ v, G.Adj u v → ∀ z ∈ P.region u v,
    dist z (P.point u) = r → z = around (P.point u) r (θ v)
  cover : ∀ z ∈ P.carrier univ, dist z (P.point u) = r →
    ∃ v, G.Adj u v ∧ z ∈ P.region u v

lemma star_exists (u : V) : Nonempty (P.Star u) := by
  classical
  have aux (v : V) : ∀ᶠ z in 𝓝 (P.point u), ∀ w ∈ P.region u v, z ∈ P.region u v →
      dist w (P.point u) = dist z (P.point u) → w = z := by
    by_cases h : G.Adj u v
    · obtain ⟨a,_,_,he⟩ := (P.edge_data h).1
      obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp he
      filter_upwards [ball_mem_nhds _ hr] with z hz w hw hw' hd
      exact radial_unique (hb (hd.trans_lt hz) hw) (hb hz hw') hd
    · exact Eventually.of_forall fun _ _ hw => (h (P.region_adj hw)).elim
  have hn : P.point u ∉ P.carrier {u}ᶜ := by simp [P.point_carrier_iff]
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (((eventually_all.mpr aux).and (P.rays u)).and
      ((P.carrier_compact _).isClosed.isOpen_compl.eventually_mem hn))
  obtain ⟨r,hr,hr'⟩ := exists_between hδ
  have far (z : ℂ) (hz : z ∈ P.carrier {u}ᶜ) : r < dist z (P.point u) :=
    lt_of_not_ge fun h => (hb (h.trans_lt hr')).2 hz
  have port (v : V) : ∃ a ∈ Ioc (-π) π, G.Adj u v →
      around (P.point u) r a ∈ P.region u v := by
    by_cases h : G.Adj u v
    · obtain ⟨q,_,hq⟩ := (P.edge_data h).2
      have hf := far _ (P.point_mem_carrier (show v ∈ ({u}ᶜ : Set V) from h.ne.symm))
      obtain ⟨z,hz,hz'⟩ := (isPreconnected_range q.continuous).intermediate_value
        (mem_range_self (0:unitInterval)) (mem_range_self (1:unitInterval))
        (f:=fun w => dist w (P.point u)) (by fun_prop)
        (show r ∈ _ from ⟨by simpa using hr.le,by simpa using hf.le⟩)
      obtain ⟨a,ha,ha'⟩ := around_surj hr hz'
      exact ⟨a,ha,fun _ => ha'.symm ▸ hq.subset hz⟩
    · exact ⟨π,⟨by linarith [pi_pos],le_rfl⟩,fun h' => (h h').elim⟩
  choose θ ht hp using port
  refine ⟨⟨r,hr,θ,ht,far,hp,?_,?_⟩⟩
  · intro v h z hz hd
    exact ((hb (hd.trans_lt hr')).1.1 v _ (hp v h) hz
      ((around_dist _ hr _).trans hd.symm)).symm
  · intro z hz hd
    exact (hb (hd.trans_lt hr')).1.2 hz (dist_pos.mp (hd.symm ▸ hr))

namespace Star
variable {P} {u : V} (D : P.Star u)
noncomputable def pt (a : V) := around (P.point u) D.r (D.θ a)

omit [Fintype V] in
lemma dist_pt (a : V) : dist (D.pt a) (P.point u) = D.r := around_dist _ D.pos _

omit [Fintype V] in
lemma no_vertex (a b : V) : D.pt a ≠ P.point b := by
  intro h
  have he := D.dist_pt a
  rw [h] at he
  by_cases hb : b = u
  · rw [hb,dist_self] at he
    exact D.pos.ne he
  · exact (D.far _ (P.point_mem_carrier hb)).ne he.symm

omit [Fintype V] in
lemma inj {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (h : D.pt a = D.pt b) : a = b := by
  by_contra hn
  have h' : D.pt a ∈ P.region u b := h.symm ▸ D.hit b hb
  exact ((P.region_intersect u a u b ha hb (by grind [SimpleGraph.Adj.ne]) (D.hit a ha) h').1.elim
    (D.no_vertex a u) (D.no_vertex a a))

lemma interval {a b : V} {s t : ℝ}
    (ht : IsTriangulation G) (ha : G.Adj u a) (hb : G.Adj u b) (hn : a ≠ b)
    (hs : s < t) (hsa : around (P.point u) D.r s = D.pt a)
    (htb : around (P.point u) D.r t = D.pt b)
    (gap : ∀ r ∈ Ioo s t, ∀ v, G.Adj u v → around (P.point u) D.r r ≠ D.pt v) :
    G.Adj a b := by
  let f := around (P.point u) D.r
  have cf : Continuous f := by unfold f around; fun_prop
  have sub : f '' Ioo s t ⊆ P.free := by
    rintro _ ⟨r,hr,rfl⟩ hz
    obtain ⟨v,hv,hv'⟩ := D.cover _ hz (around_dist _ D.pos r)
    exact gap _ hr v hv (D.unique _ hv _ hv' (around_dist _ D.pos _))
  obtain ⟨w,hw⟩ := exists_between hs
  have pc := ((convex_Ioo s t).isPathConnected ⟨w,hw⟩).image cf
  have he := pc.subset_pathComponentIn (mem_image_of_mem f hw) sub
  have rim' (r : ℝ) (hr : r ∈ Icc s t) :
      f r ∈ closure (pathComponentIn P.free (f w)) := by
    apply closure_mono he
    apply mem_closure_image cf.continuousAt
    rwa [closure_Ioo hs.ne]
  have h1 := rim' s (left_mem_Icc.mpr hs.le)
  have h2 := rim' t (right_mem_Icc.mpr hs.le)
  rw [show f s = _ from hsa] at h1
  rw [show f t = _ from htb] at h2
  exact P.cofacial ht hn
    (P.touches (D.hit _ ha) (D.no_vertex a u) (D.no_vertex a a) h1 (P.region_end _ _ ha))
    (P.touches (D.hit _ hb) (D.no_vertex b u) (D.no_vertex b b) h2 (P.region_end _ _ hb))

lemma spoke {a : V} (ha : G.Adj u a) :
    JoinedIn (P.region u a \ ball (P.point u) D.r) (D.pt a) (P.point a) := by
  obtain ⟨q,_,rq⟩ := (P.edge_data ha).2
  have far := D.far _ (P.point_mem_carrier (show a ∈ ({u}ᶜ : Set V) from ha.ne.symm))
  obtain ⟨t,_,ht,hd,hf⟩ := path_trimStart q (b:=1) (by norm_num) D.pos (by
    intro s hs
    rw [show s = 1 from le_antisymm le_top hs, q.target]
    exact far)
  have he := D.unique _ ha _ (rq.subset (mem_range_self t)) hd
  refine ⟨(q.subpath t 1).cast he.symm q.target.symm,fun s => ?_⟩
  have hm := mem_range_self (f:=q.subpath t 1) s
  rw [q.range_subpath_of_le t 1 ht.le] at hm
  obtain ⟨w,hw,he'⟩ := hm
  change q.subpath t 1 s ∈ _
  rw [← he']
  refine ⟨rq.subset (mem_range_self w),?_⟩
  change ¬ dist (q w) (P.point u) < D.r
  apply not_lt.mpr
  rcases hw.1.eq_or_lt with rfl|h
  · exact hd.ge
  · exact (hf w h).le

def fan (S : Set V) := P.carrier S ∪ ⋃ a : S, P.region u a.val

lemma outside {a b : V} {S : Set V} (ha : G.Adj u a) (hb : G.Adj u b)
    (ha' : a ∈ S) (hb' : b ∈ S) (hu : u ∉ S)
    (hj : JoinedIn (P.carrier S) (P.point a) (P.point b)) :
    JoinedIn (fan (P:=P) (u:=u) S \ ball (P.point u) D.r) (D.pt a) (D.pt b) := by
  have inc (v : V) (hv : v ∈ S) : P.region u v ⊆ fan (P:=P) (u:=u) S :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨v,hv⟩,h⟩)
  refine ((D.spoke ha).mono (sdiff_subset_sdiff_left (inc _ ha'))).trans
    ((hj.mono ?_).trans ((D.spoke hb).symm.mono (sdiff_subset_sdiff_left (inc _ hb'))))
  intro z hz
  exact ⟨Or.inl hz,not_lt.mpr (D.far _ (P.carrier_mono
    (show S ⊆ {u}ᶜ by rintro v hv rfl; contradiction) hz)).le⟩

omit [Fintype V] in
lemma fans {S T : Set V} (hs : u ∉ S) (ht : u ∉ T) (hd : Disjoint S T)
    {z : ℂ} (hz : z ∈ fan (P:=P) (u:=u) S) (hz' : z ∈ fan (P:=P) (u:=u) T) :
    z = P.point u := by
  rcases hz with hz|hz <;> rcases hz' with ht'|ht'
  · exact (disjoint_left.mp (P.carrier_disjoint hd) hz ht').elim
  · obtain ⟨v,hv⟩ := mem_iUnion.mp ht'
    have he := P.region_carrier_intersection (P.region_adj hv) hs hv hz
    exact (disjoint_left.mp hd (P.point_carrier_iff.mp (he ▸ hz)) v.property).elim
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    have he := P.region_carrier_intersection (P.region_adj hv) ht hv ht'
    exact (disjoint_left.mp hd v.property (P.point_carrier_iff.mp (he ▸ ht'))).elim
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨b,hb⟩ := mem_iUnion.mp ht'
    have ne : a.val ≠ b.val := fun e => disjoint_left.mp hd (e ▸ a.property) b.property
    have hm := P.region_intersect _ _ _ _ (P.region_adj ha) (P.region_adj hb)
      (by rintro (⟨_,h⟩|⟨h,_⟩); exact ne h; exact (P.region_adj hb).ne h) ha hb
    rcases hm.1 with h|h
    · exact h
    · exact hm.2.resolve_right fun h' => ne (P.point_injective (h.symm.trans h'))

lemma cross {a b c d : V} {S T : Set V}
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) (hd : G.Adj u d)
    (ha' : a ∈ S) (hb' : b ∈ T) (hc' : c ∈ S) (hd' : d ∈ T)
    (hs : u ∉ S) (ht : u ∉ T) (hst : Disjoint S T)
    (h1 : JoinedIn (P.carrier S) (P.point a) (P.point c))
    (h2 : JoinedIn (P.carrier T) (P.point b) (P.point d))
    {i j k l : ℝ} (hi : i < j) (hj : j < k) (hk : k < l) (hl : l < i + 2 * π)
    (ei : around (P.point u) D.r i = D.pt a)
    (ej : around (P.point u) D.r j = D.pt b)
    (ek : around (P.point u) D.r k = D.pt c)
    (el : around (P.point u) D.r l = D.pt d) : False := by
  obtain ⟨f,hf⟩ := D.outside ha hc ha' hc' hs h1
  obtain ⟨g,hg⟩ := D.outside hb hd hb' hd' ht h2
  let F (z : ℂ) := D.r⁻¹ • (z - P.point u)
  have cf : Continuous F := by unfold F; fun_prop
  have fi : Function.Injective F := (smul_right_injective ℂ (inv_ne_zero D.pos.ne')).comp
    (fun _ _ h => sub_left_injective h)
  have fe (t : ℝ) : (Circle.exp t : ℂ) = F (around (P.point u) D.r t) := by
    unfold F around
    rw [add_sub_cancel_left,inv_smul_smul₀ D.pos.ne']
  have fn (z : ℂ) (hz : z ∉ ball (P.point u) D.r) : 1 ≤ ‖F z‖ := by
    have h : D.r ≤ dist z (P.point u) := not_lt.mp hz
    rw [dist_eq_norm] at h
    simpa [F, norm_smul,abs_of_pos D.pos] using (one_le_inv_mul₀ D.pos).mpr h
  obtain ⟨s,t,h⟩ := exterior_cyclic_arcs_meet i j k l hi hj hk hl
    ((f.map cf).cast ((fe i).trans (congrArg F ei)) ((fe k).trans (congrArg F ek)))
    ((g.map cf).cast ((fe j).trans (congrArg F ej)) ((fe l).trans (congrArg F el)))
    (fun s => fn (f s) (hf s).2) (fun t => fn (g t) (hg t).2)
  have he : f s = g t := fi h
  have hu := fans hs ht hst (hf s).1 (he.symm ▸ (hg t).1)
  exact (hf s).2 (hu.symm ▸ mem_ball_self D.pos)

noncomputable def turn (a v : V) : ℝ :=
  if D.θ a < D.θ v then D.θ v else D.θ v + 2*π

omit [Fintype V] in
lemma turn_range (a v : V) : D.turn a v ∈ Ioc (D.θ a) (D.θ a + 2*π) := by
  have ⟨ha,hb⟩ := D.bounds a
  have ⟨hc,hd⟩ := D.bounds v
  unfold turn
  split <;> constructor <;> linarith

omit [Fintype V] in
lemma at_turn (a v : V) : around (P.point u) D.r (D.turn a v) = D.pt v := by
  unfold turn
  split
  · rfl
  · rw [around,Circle.exp_add_two_pi];rfl

omit [Fintype V] in
lemma inj_turn (a : V) {b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b = D.turn a c) : b = c := by
  apply D.inj hb hc
  rw [← D.at_turn a b, ← D.at_turn a c, h]

omit [Fintype V] in
lemma turn_end (a : V) : D.turn a a = D.θ a + 2*π := by simp [turn]

omit [Fintype V] in
lemma turn_lt {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    D.turn a b < D.θ a + 2*π :=
  lt_of_le_of_ne (D.turn_range a b).2 fun h =>
    hn (D.inj_turn a hb ha (h.trans (D.turn_end a).symm))

omit [Fintype V] in
lemma shift (a b c : V) : D.turn b c =
    (if D.turn a b < D.turn a c then D.turn a c else D.turn a c + 2*π) -
      (D.turn a b - D.θ b) := by
  have ⟨hb,hb'⟩ := D.bounds b
  have ⟨hc,hc'⟩ := D.bounds c
  unfold turn
  split_ifs <;> linarith

def Next (a b : V) : Prop :=
  G.Adj u a ∧ G.Adj u b ∧ a ≠ b ∧ ∀ v, G.Adj u v → D.turn a b ≤ D.turn a v

lemma next_adj (ht : IsTriangulation G) {a b : V} (h : D.Next a b) : G.Adj a b := by
  refine D.interval ht h.1 h.2.1 h.2.2.1 (D.turn_range a b).1 rfl (D.at_turn _ _) ?_
  intro t ht' v hv he
  have he' := around_inj (x:=P.point u) (a:=D.θ a) (b:=D.θ a + 2*π) D.pos
    (by linarith) ⟨ht'.1,ht'.2.le.trans (D.turn_range a b).2⟩ (D.turn_range a v)
    (he.trans (D.at_turn a v).symm)
  exact ht'.2.not_ge (he'.symm ▸ h.2.2.2 v hv)

omit [Fintype V] in
lemma next_of {a b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b < D.turn a c)
    (he : ∀ v, G.Adj u v → D.turn a b < D.turn a v → D.turn a c ≤ D.turn a v) :
    D.Next b c := by
  refine ⟨hb,hc,fun e => h.ne (e ▸ rfl),fun v hv => ?_⟩
  rw [D.shift a b c,D.shift a b v,if_pos h]
  split
  · gcongr; exact he v hv (by assumption)
  · have h1 := (D.turn_range a c).2
    have h2 := (D.turn_range a v).1
    linarith

omit [Fintype V] in
lemma before {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    D.Next b a ↔ ∀ v, G.Adj u v → v ≠ a → D.turn a v ≤ D.turn a b := by
  constructor
  · intro h v hv hn'
    by_contra! hh
    have hh' := h.2.2.2 v hv
    rw [D.shift a b a,D.shift a b v,if_pos hh, D.turn_end,if_pos (D.turn_lt ha hb hn)] at hh'
    linarith [D.turn_lt ha hv hn']
  · intro h
    refine D.next_of (a:=a) hb ha (by rw [D.turn_end];exact D.turn_lt ha hb hn) ?_
    intro v hv h'
    by_cases e : v = a
    · rw [e]
    · exact (h'.not_ge (h v hv e)).elim

lemma first_last {a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hn : b ≠ a) :
    (∃ c, D.Next a c) ∧ (∃ c, D.Next c a) := by
  let A := {v | G.Adj u v ∧ v ≠ a}
  have ne : A.Nonempty := ⟨b,hb,hn⟩
  obtain ⟨c,⟨hc,cn⟩,hm⟩ := Set.exists_min_image A (D.turn a) (Set.toFinite _) ne
  obtain ⟨d,⟨hd,dn⟩,hx⟩ := Set.exists_max_image A (D.turn a) (Set.toFinite _) ne
  refine ⟨⟨c,ha,hc,cn.symm,?_⟩,d,(D.before ha hd dn).mpr (fun v hv h => hx v ⟨hv,h⟩)⟩
  intro v hv
  by_cases e : v = a
  · rw [e,D.turn_end]; exact (D.turn_range _ _).2
  exact hm v ⟨hv,e⟩

lemma walk {a b c : V} (hb : G.Adj u b) (hc : G.Adj u c)
    (h : D.turn a b ≤ D.turn a c) (Q : V → Prop) (hq : Q b)
    (step : ∀ v w, D.Next v w → D.turn a b ≤ D.turn a v → D.turn a v < D.turn a w →
      D.turn a w ≤ D.turn a c → Q v → Q w) : Q c := by
  by_contra hn
  let A := {v | G.Adj u v ∧ D.turn a b ≤ D.turn a v ∧ D.turn a v ≤ D.turn a c ∧ ¬ Q v}
  obtain ⟨w,⟨hw,hbw,hwc,hnw⟩,hm⟩ := Set.exists_min_image A (D.turn a)
    (Set.toFinite _) ⟨c,hc,h,le_rfl,hn⟩
  have hbw' := lt_of_le_of_ne hbw (fun he => hnw (D.inj_turn a hb hw he ▸ hq))
  let B := {v | G.Adj u v ∧ D.turn a v < D.turn a w}
  obtain ⟨v,⟨hv,hvw⟩,hx⟩ := Set.exists_max_image B (D.turn a)
    (Set.toFinite _) ⟨b,hb,hbw'⟩
  have hbv := hx b ⟨hb,hbw'⟩
  apply hnw
  refine step v w (D.next_of hv hw hvw ?_) hbv hvw hwc ?_
  · exact fun x hy hh => le_of_not_gt (fun h' => hh.not_ge (hx x ⟨hy,h'⟩))
  · by_contra h'
    exact hvw.not_ge (hm _ ⟨hv,hbv,hvw.le.trans hwc,h'⟩)

lemma path_link (ht : IsTriangulation G) {a b x y : V} (h : D.Next a b ∨ D.Next b a)
    (hx : G.Adj u x) (hy : G.Adj u y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    JoinedIn (P.carrier {v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}) (P.point x) (P.point y) := by
  have ha : G.Adj u a := h.elim (fun h => h.1) (fun h => h.2.1)
  let S := {v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}
  have aux (i j : V) (hi : i ∈ S) (hj : j ∈ S) (hij : D.turn a i ≤ D.turn a j) :
      JoinedIn (P.carrier S) (P.point i) (P.point j) := by
    have good (w : V) (hw : G.Adj u w) (hl : D.turn a i ≤ D.turn a w)
        (hr : D.turn a w ≤ D.turn a j) : w ∈ S := by
      refine ⟨hw,?_,?_⟩
      · rintro rfl
        rw [D.turn_end] at hr
        exact (D.turn_lt ha hj.1 hj.2.1).not_ge hr
      · rintro rfl
        rcases h with h|h
        · exact hi.2.2 (D.inj_turn a hi.1 hw (le_antisymm hl (h.2.2.2 _ hi.1)))
        · have he := (D.before ha hw h.2.2.1).mp h _ hj.1 hj.2.1
          exact hj.2.2 (D.inj_turn a hj.1 hw (le_antisymm he hr))
    refine D.walk hi.1 hj.1 hij (fun v => JoinedIn (P.carrier S) (P.point i) (P.point v))
      (JoinedIn.refl (P.point_mem_carrier hi)) ?_
    intro v w hvw hl hlt hr hpath
    have e := D.next_adj ht hvw
    obtain ⟨p,hp⟩ := (P.region_joined v w e).exists_path (P.region_start v w e)
    exact hpath.trans ⟨p,fun t => P.region_mem_carrier
      (good v hvw.1 hl (hlt.le.trans hr)) (good w hvw.2.1 (hl.trans hlt.le) hr)
      (hp (mem_range_self t))⟩
  rcases le_total (D.turn a x) (D.turn a y) with hh|hh
  · exact aux x y ⟨hx,hxa,hxb⟩ ⟨hy,hya,hyb⟩ hh
  · exact (aux y x ⟨hy,hya,hyb⟩ ⟨hx,hxa,hxb⟩ hh).symm

end Star

variable {P}
def Face (D : ∀ u, P.Star u) (u a b : V) := (D u).Next a b ∨ (D u).Next b a
namespace Face
variable {D : ∀ u, P.Star u} {u a b : V}
omit [Fintype V] in
lemma swap (h : Face D u a b) : Face D u b a := Or.symm h
omit [Fintype V] in
lemma fst (h : Face D u a b) : G.Adj u a := h.elim (fun h => h.1) (fun h => h.2.1)
lemma adj (h : Face D u a b) (ht : IsTriangulation G) : G.Adj a b :=
  h.elim ((D u).next_adj ht) (fun h => ((D u).next_adj ht h).symm)

/- If a and b are consecutive at u but u and b are separated at a,
   the two neighbors on either side of u at a are joined in the link
   of u avoiding a and b. That path would cross the edge from u to b. -/
lemma flip (h : Face D u a b) (ht : IsTriangulation G) : Face D a u b := by
  have ha := h.fst.symm
  have hb := h.adj ht
  have hu := h.swap.fst
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (D a).first_last ha hb hu.ne.symm
  by_contra hn
  have nx : x ≠ b := fun e => hn (.inl (e ▸ hx))
  have ny : y ≠ b := fun e => hn (.inr (e ▸ hy))
  have ax := hx.2.1
  have ay := hy.1
  have ux := (D a).next_adj ht hx
  have uy := ((D a).next_adj ht hy).symm
  have path := (D u).path_link ht h ux uy ax.ne.symm nx ay.ne.symm ny
  have e1 := lt_of_le_of_ne (hx.2.2.2 _ hb) (fun e => nx ((D a).inj_turn u ax hb e))
  have e2 := lt_of_le_of_ne (((D a).before ha ay uy.ne.symm).mp hy _ hb hu.ne.symm)
    (fun e => ny ((D a).inj_turn u hb ay e).symm)
  obtain ⟨p,hp⟩ := (P.region_joined u b hu).exists_path (P.region_start _ _ hu)
  let S : Set V := {u,b}
  have hh : JoinedIn (P.carrier S) (P.point u) (P.point b) :=
    ⟨p,fun t => P.region_mem_carrier (by simp [S]) (by simp [S]) (hp (mem_range_self t))⟩
  refine (D a).cross (T:={v | G.Adj u v ∧ v ≠ a ∧ v ≠ b}) ha ax hb ay (show u ∈ S by simp [S]) ⟨ux,ax.ne.symm,nx⟩
    (show b ∈ S by simp [S]) ⟨uy,ay.ne.symm,ny⟩ ?_ ?_ ?_ hh path
    ((D a).turn_range u x).1 e1 e2 ((D a).turn_lt ha ay uy.ne.symm) rfl
    ((D a).at_turn _ _) ((D a).at_turn _ _) ((D a).at_turn _ _)
  · simp [S,ha.ne,hb.ne]
  · exact fun hz => hz.2.1 rfl
  · apply disjoint_left.mpr
    rintro z hz hz'
    rcases (show z = u ∨ z = b from hz) with rfl|rfl
    · exact hz'.1.ne rfl
    · exact hz'.2.2 rfl

end Face

variable (D : ∀ u, P.Star u)

omit [Fintype V] in
lemma next_unique {u a b c : V} (h : (D u).Next a b) (k : (D u).Next a c) : b = c :=
  (D u).inj_turn a h.2.1 k.2.1 (le_antisymm (h.2.2.2 c k.2.1) (k.2.2.2 b h.2.1))

omit [Fintype V] in
lemma prev_unique {u a b c : V} (h : (D u).Next b a) (k : (D u).Next c a) : b = c :=
  (D u).inj_turn a h.1 k.1 (le_antisymm
    (((D u).before k.2.1 k.1 k.2.2.1).mp k _ h.1 h.2.2.1)
    (((D u).before h.2.1 h.1 h.2.2.1).mp h _ k.1 k.2.2.1))

include P in
lemma small_cut (ht : IsTriangulation G) {S : Finset V} (hn : S.card < Fintype.card V)
    (hne : S.Nonempty) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  by_contra! h
  have hc : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S :=
    fun a ha b hab => Classical.byContradiction fun hb => h a ha b hb hab
  obtain ⟨a,ha⟩ := hne
  have hh : (Finset.univ : Finset V) ⊆ S := fun b _ => P.cut ht S hc a b ha
  exact hn.not_ge (by simpa using Finset.card_le_card hh)

lemma next_exists (ht : IsTriangulation G) (hn : 3 ≤ Fintype.card V) {u a : V}
    (ha : G.Adj u a) : (∃ c, (D u).Next a c) ∧ (∃ c, (D u).Next c a) := by
  obtain ⟨x,hx,b,hb,e⟩ := P.small_cut ht (S:={u,a}) (by simp [ha.ne];omega)
    ⟨u,by simp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx hb
  rcases hx with rfl|rfl
  · exact (D _).first_last ha e hb.2
  obtain ⟨⟨c,hc⟩,_⟩ := (D _).first_last ha.symm e hb.1
  exact (D _).first_last ha ((D _).next_adj ht hc) hc.2.1.ne.symm

lemma saturated {u a b : V} (h : Face D u a b)
    (uniq : ∀ v, Face D u a v → v = b) (v : V) (hv : G.Adj u v) :
    v = a ∨ v = b := by
  by_cases he : v = a
  · exact .inl he
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := (D u).first_last h.fst hv he
  have ex := uniq x (.inl hx)
  have ey := uniq y (.inr hy)
  subst x y
  exact .inr ((D u).inj_turn a hv h.swap.fst (le_antisymm
    (((D u).before h.fst h.swap.fst hy.2.2.1).mp hy _ hv he) (hx.2.2.2 _ hv)))

lemma two_faces (ht : IsTriangulation G) (hn : 3 < Fintype.card V) {u a : V}
    (ha : G.Adj u a) :
    ∃ b c, b ≠ c ∧ Face D u a b ∧ Face D u a c ∧
      ∀ v, Face D u a v → v = b ∨ v = c := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := next_exists D ht hn.le ha
  have all (v : V) (h : Face D u a v) : v = b ∨ v = c :=
    h.imp (fun h' => next_unique D h' hb) (fun h' => prev_unique D h' hc)
  refine ⟨b,c,?_,.inl hb,.inr hc,all⟩
  rintro rfl
  have h : Face D u a b := .inl hb
  have uniq (v : V) (hv : Face D u a v) : v = b := (all v hv).elim id id
  have hu := saturated D h uniq
  have ha' := saturated D (h.flip ht) (fun v hv => uniq v (hv.flip ht))
  have hb' := saturated D (h.swap.flip ht) (by
    intro v hv
    rcases hu _ (hv.flip ht).swap.fst with he|he
    · exact he
    · exact ((hv.flip ht).adj ht).ne (he.symm) |>.elim)
  obtain ⟨x,hx,y,hy,he⟩ := P.small_cut ht (S:={u,a,b}) (by
    have h1 := Finset.card_insert_le u ({a,b} : Finset V)
    have h2 := Finset.card_insert_le a ({b} : Finset V)
    simp only [Finset.card_singleton] at h2
    omega) ⟨u,by simp⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl
  · exact hy (.inr (hu _ he))
  · exact hy ((ha' _ he).imp_right Or.inr)
  · exact hy ((hb' _ he).imp_right Or.inl)

include D in
lemma degree_lower (ht : IsTriangulation G) (hn : 3 ≤ Fintype.card V) (u : V) :
    2 ≤ (G.neighborSet u).ncard := by
  obtain ⟨v,hv,a,_,he⟩ := P.small_cut ht (S:={u}) (by simp;omega) ⟨u,by simp⟩
  obtain rfl := Finset.mem_singleton.mp hv
  obtain ⟨b,hb⟩ := (next_exists D ht hn he).1
  have hsub : ({a,b} : Set V) ⊆ G.neighborSet v :=
    insert_subset he (singleton_subset_iff.mpr hb.2.1)
  simpa [hb.2.2.1] using Set.ncard_le_ncard hsub


section GraphBridge

omit [Fintype V] in
lemma joinedIn_carrier_of_walk {S : Set V} {a c : V} (w : G.Walk a c)
    (hS : ∀ v ∈ w.support, v ∈ S) :
    JoinedIn (P.carrier S) (P.point a) (P.point c) := by
  induction w with
  | nil => exact JoinedIn.refl (P.point_mem_carrier (hS _ (by simp)))
  | @cons u v c hadj w' ih =>
    have hu : u ∈ S := hS u (by simp)
    have hv : v ∈ S := hS v (by simp)
    obtain ⟨p, hp⟩ := (P.region_joined u v hadj).exists_path (P.region_start u v hadj)
    have hstep : JoinedIn (P.carrier S) (P.point u) (P.point v) :=
      ⟨p, fun t => P.region_mem_carrier hu hv (hp (mem_range_self t))⟩
    exact hstep.trans (ih (fun x hx => hS x (by simp [hx])))

omit [Fintype V] in
lemma Star.next_turn_lt {u : V} (Du : P.Star u) {r a b : V}
    (hr : G.Adj u r) (h : Du.Next a b) (har : a ≠ r) :
    Du.turn r a < Du.turn r b := by
  by_contra hle
  push Not at hle
  have hlt : Du.turn r b < Du.turn r a :=
    lt_of_le_of_ne hle (fun he => h.2.2.1 (Du.inj_turn r h.2.1 h.1 he).symm)
  have h1 := Du.shift r a b
  have h2 := Du.shift r a r
  rw [if_neg hlt.not_gt] at h1
  have hlt_r : Du.turn r a < Du.turn r r := by
    rw [Du.turn_end]
    exact Du.turn_lt hr h.1 har
  rw [if_pos hlt_r, Du.turn_end] at h2
  have hrange := (Du.turn_range r b).1
  have hmin := h.2.2.2 r hr
  linarith

omit [Fintype V] in
lemma Star.cycle6_next_or_prev {u : V} (Du : P.Star u) {n : Fin 6 → V}
    (hinj : Function.Injective n)
    (hface : ∀ k : Fin 6, Du.Next (n k) (n (k + 1)) ∨ Du.Next (n (k + 1)) (n k)) :
    (∀ k : Fin 6, Du.Next (n k) (n (k + 1))) ∨
    (∀ k : Fin 6, Du.Next (n (k + 1)) (n k)) := by
  have huniq : ∀ {a b c : V}, Du.Next a b → Du.Next a c → b = c := by
    intro a b c h k
    exact Du.inj_turn a h.2.1 k.2.1 (le_antisymm (h.2.2.2 c k.2.1) (k.2.2.2 b h.2.1))
  have hpuniq : ∀ {a b c : V}, Du.Next b a → Du.Next c a → b = c := by
    intro a b c h k
    exact Du.inj_turn a h.1 k.1 (le_antisymm
      (((Du.before k.2.1 k.1 k.2.2.1).mp k) _ h.1 h.2.2.1)
      (((Du.before h.2.1 h.1 h.2.2.1).mp h) _ k.1 k.2.2.1))
  have step_fwd : ∀ k : Fin 6, Du.Next (n k) (n (k + 1)) → Du.Next (n (k + 1)) (n (k + 2)) := by
    intro k hk
    rcases hface (k + 1) with hf | hb
    · simpa [add_assoc] using hf
    · have heq := hpuniq hk (by simpa [add_assoc] using hb)
      have hne : k ≠ k + 2 := by fin_cases k <;> decide
      exact (hne (hinj heq)).elim
  have step_bwd : ∀ k : Fin 6, Du.Next (n (k + 1)) (n k) → Du.Next (n (k + 2)) (n (k + 1)) := by
    intro k hk
    rcases hface (k + 1) with hf | hb
    · have heq := huniq hk (by simpa [add_assoc] using hf)
      have hne : k ≠ k + 2 := by fin_cases k <;> decide
      exact (hne (hinj heq)).elim
    · simpa [add_assoc] using hb
  rcases hface 0 with h0 | h0
  · left
    have h1 := step_fwd 0 h0
    have h2 := step_fwd 1 h1
    have h3 := step_fwd 2 h2
    have h4 := step_fwd 3 h3
    have h5 := step_fwd 4 h4
    intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · right
    have h1 := step_bwd 0 h0
    have h2 := step_bwd 1 h1
    have h3 := step_bwd 2 h2
    have h4 := step_bwd 3 h3
    have h5 := step_bwd 4 h4
    intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

omit [Fintype V] in
lemma Star.cycle6_angles_inc {u : V} (Du : P.Star u) {n : Fin 6 → V}
    (hinj : Function.Injective n)
    (hnext : ∀ k : Fin 6, Du.Next (n k) (n (k + 1))) :
    let ang : Fin 6 → ℝ := fun k => if k = 0 then Du.θ (n 0) else Du.turn (n 0) (n k)
    (∀ k : Fin 6, around (P.point u) Du.r (ang k) = Du.pt (n k)) ∧
    (∀ a b : Fin 6, a < b → ang a < ang b) ∧
    (∀ k : Fin 6, ang k < ang 0 + 2 * Real.pi) := by
  intro ang
  have hadj : ∀ k : Fin 6, G.Adj u (n k) := fun k => (hnext k).1
  have h01 : Du.θ (n 0) < Du.turn (n 0) (n 1) := (Du.turn_range (n 0) (n 1)).1
  have h12 : Du.turn (n 0) (n 1) < Du.turn (n 0) (n 2) :=
    Du.next_turn_lt (hadj 0) (hnext 1) (fun h => by cases hinj h)
  have h23 : Du.turn (n 0) (n 2) < Du.turn (n 0) (n 3) :=
    Du.next_turn_lt (hadj 0) (hnext 2) (fun h => by cases hinj h)
  have h34 : Du.turn (n 0) (n 3) < Du.turn (n 0) (n 4) :=
    Du.next_turn_lt (hadj 0) (hnext 3) (fun h => by cases hinj h)
  have h45 : Du.turn (n 0) (n 4) < Du.turn (n 0) (n 5) :=
    Du.next_turn_lt (hadj 0) (hnext 4) (fun h => by cases hinj h)
  have h5_lt : Du.turn (n 0) (n 5) < Du.θ (n 0) + 2 * Real.pi :=
    Du.turn_lt (hadj 0) (hadj 5) (fun h => by cases hinj h)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    dsimp [ang]
    split_ifs with hk
    · subst hk; rfl
    · exact Du.at_turn (n 0) (n k)
  · intro a b hab
    dsimp [ang]
    fin_cases a <;> fin_cases b <;> simp_all <;> linarith
  · intro k
    dsimp [ang]
    fin_cases k <;> simp_all <;> linarith [Real.pi_pos]

private lemma fin6_neg_lt {a b : Fin 6} (ha : a ≠ 0) (hab : a < b) : -b < -a := by
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

private lemma fin6_neg_pos {a : Fin 6} (ha : a ≠ 0) : (0 : Fin 6) < -a := by
  fin_cases a <;> simp_all <;> decide

private lemma fin6_neg_add_one (k : Fin 6) : -(k + 1) + 1 = -k := by
  fin_cases k <;> decide

lemma star_cross_walk (D : ∀ v, P.Star v) {u : V} {n : Fin 6 → V}
    (hinj : Function.Injective n)
    (hface : ∀ k : Fin 6, Face D u (n k) (n (k + 1)))
    {i0 i1 i2 i3 : Fin 6} (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3)
    {S T : Set V} (huS : u ∉ S) (huT : u ∉ T) (hST : Disjoint S T)
    (wS : G.Walk (n i0) (n i2)) (hwS : ∀ v ∈ wS.support, v ∈ S)
    (wT : G.Walk (n i1) (n i3)) (hwT : ∀ v ∈ wT.support, v ∈ T) : False := by
  have hadj : ∀ k : Fin 6, G.Adj u (n k) := fun k => (hface k).fst
  have hjS := P.joinedIn_carrier_of_walk wS hwS
  have hjT := P.joinedIn_carrier_of_walk wT hwT
  have h0S : n i0 ∈ S := hwS _ (by simp)
  have h2S : n i2 ∈ S := hwS _ (by simp)
  have h1T : n i1 ∈ T := hwT _ (by simp)
  have h3T : n i3 ∈ T := hwT _ (by simp)
  rcases (D u).cycle6_next_or_prev hinj hface with hfwd | hbwd
  · obtain ⟨hat, hinc, hlt2pi⟩ := (D u).cycle6_angles_inc hinj hfwd
    set ang : Fin 6 → ℝ := fun k => if k = 0 then (D u).θ (n 0) else (D u).turn (n 0) (n k)
    have h0le : ang 0 ≤ ang i0 := by
      by_cases hi0 : i0 = 0
      · subst hi0; exact le_rfl
      · exact (hinc 0 i0 (Fin.pos_of_ne_zero hi0)).le
    exact (D u).cross (hadj i0) (hadj i1) (hadj i2) (hadj i3)
      h0S h1T h2S h3T huS huT hST hjS hjT
      (hinc i0 i1 h01) (hinc i1 i2 h12) (hinc i2 i3 h23) (lt_of_lt_of_le (hlt2pi i3) (by linarith))
      (hat i0) (hat i1) (hat i2) (hat i3)
  · let m : Fin 6 → V := fun k => n (-k)
    have hm_inj : Function.Injective m := fun a b h => neg_inj.mp (hinj h)
    have hm_next : ∀ k : Fin 6, (D u).Next (m k) (m (k + 1)) := by
      intro k
      have hk := hbwd (-(k + 1))
      rw [fin6_neg_add_one] at hk
      exact hk
    obtain ⟨hat, hinc, hlt2pi⟩ := (D u).cycle6_angles_inc hm_inj hm_next
    set ang : Fin 6 → ℝ := fun k => if k = 0 then (D u).θ (m 0) else (D u).turn (m 0) (m k)
    have hat' : ∀ k : Fin 6, around (P.point u) (D u).r (ang (-k)) = (D u).pt (n k) := by
      intro k; simpa [m] using hat (-k)
    have hi1_ne : i1 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i0) h01).ne'
    have hi2_ne : i2 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i0) (h01.trans h12)).ne'
    have hi3_ne : i3 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i0) ((h01.trans h12).trans h23)).ne'
    by_cases hi0 : i0 = 0
    · subst hi0
      have hneg0 : -(0 : Fin 6) = 0 := rfl
      exact (D u).cross (hadj 0) (hadj i3) (hadj i2) (hadj i1)
        h0S h3T h2S h1T huS huT hST hjS hjT.symm
        (hinc 0 (-i3) (fin6_neg_pos hi3_ne))
        (hinc (-i3) (-i2) (fin6_neg_lt hi2_ne h23))
        (hinc (-i2) (-i1) (fin6_neg_lt hi1_ne h12))
        (hlt2pi (-i1))
        (by simpa [hneg0] using hat' 0) (hat' i3) (hat' i2) (hat' i1)
    · have hle : ang 0 ≤ ang (-i3) := (hinc 0 (-i3) (fin6_neg_pos hi3_ne)).le
      exact (D u).cross (hadj i3) (hadj i2) (hadj i1) (hadj i0)
        h3T h2S h1T h0S huT huS hST.symm hjT.symm hjS.symm
        (hinc (-i3) (-i2) (fin6_neg_lt hi2_ne h23))
        (hinc (-i2) (-i1) (fin6_neg_lt hi1_ne h12))
        (hinc (-i1) (-i0) (fin6_neg_lt hi0 h01))
        (lt_of_lt_of_le (hlt2pi (-i0)) (by linarith))
        (hat' i3) (hat' i2) (hat' i1) (hat' i0)

lemma star_cycle6 (D : ∀ v, P.Star v) (ht : IsTriangulation G) (hn : 3 ≤ Fintype.card V)
    {u a b : V} (hdeg : (G.neighborSet u).ncard = 6) (hface : Face D u a b) :
    ∃ c : Fin 6 → V, c 0 = a ∧ c 1 = b ∧ Function.Injective c ∧
      (∀ k : Fin 6, Face D u (c k) (c (k + 1))) ∧
      (∀ w, G.Adj u w ↔ ∃ k : Fin 6, c k = w) := by
  classical
  -- Construct forward successor f around u using Next
  let f : V → V := fun v =>
    if hv : G.Adj u v then ((next_exists D ht hn hv).1).choose else v
  have hf_next : ∀ {v : V}, G.Adj u v → (D u).Next v (f v) := by
    intro v hv
    dsimp [f]
    rw [dif_pos hv]
    exact ((next_exists D ht hn hv).1).choose_spec
  have hf_adj : ∀ k : ℕ, ∀ {v : V}, G.Adj u v → G.Adj u (f^[k] v) := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact (hf_next (ih hv)).2.1
  have huniq : ∀ {x y z : V}, (D u).Next x y → (D u).Next x z → y = z :=
    fun h k => next_unique D h k
  -- Every neighbor of u is in the forward orbit of a
  have hreach : ∀ {v : V}, G.Adj u v → ∃ k : ℕ, f^[k] a = v := by
    intro v hv
    have ha : G.Adj u a := hface.fst
    by_cases hva : v = a
    · exact ⟨0, hva.symm⟩
    have h1 := hf_next ha
    have hle : (D u).turn a (f a) ≤ (D u).turn a v := h1.2.2.2 v hv
    refine (D u).walk h1.2.1 hv hle (fun w => ∃ k : ℕ, f^[k] a = w) ⟨1, rfl⟩ ?_
    rintro x y hxy _ _ _ ⟨k, rfl⟩
    have hfx : f (f^[k] a) = y := huniq (hf_next (hf_adj k ha)) hxy
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hfx]⟩
  -- Since ncard = 6, the first 6 iterates are pairwise distinct and f^[6] a = a
  have hcard_nb : (Finset.univ.filter (fun w => G.Adj u w)).card = 6 := by
    simpa [Set.ncard_eq_toFinset_card', SimpleGraph.neighborSet] using hdeg
  have ha : G.Adj u a := hface.fst
  -- Minimal positive period m of a under f
  have hper_ex : ∃ m : ℕ, 0 < m ∧ f^[m] a = a := by
    -- By pigeonhole on Fin 7 -> Finset.univ.filter (G.Adj u ·)
    have hlt : (Finset.univ.filter (fun w => G.Adj u w)).card < Fintype.card (Fin 7) := by
      rw [hcard_nb, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin 7 => (⟨f^[k.val] a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_adj k.val ha⟩⟩ :
        {w // w ∈ Finset.univ.filter (fun w => G.Adj u w)})) (by rw [Fintype.card_coe]; exact hlt)
    have heq' : f^[i.val] a = f^[j.val] a := congrArg Subtype.val heq
    -- f is injective on neighbors of u via prev_unique
    have hf_inj : ∀ {x y : V}, G.Adj u x → G.Adj u y → f x = f y → x = y := by
      intro x y hx hy hxy
      exact prev_unique D (hf_next hx) (hxy ▸ hf_next hy)
    have hcancel : ∀ k {x y : V}, G.Adj u x → G.Adj u y → f^[k] x = f^[k] y → x = y := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; exact h
      | succ k ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih hx hy (hf_inj (hf_adj k hx) (hf_adj k hy) h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hlt'
    · refine ⟨j.val - i.val, by omega, ?_⟩
      apply hcancel i.val (hf_adj _ ha) ha
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt'.le, heq']
    · refine ⟨i.val - j.val, by omega, ?_⟩
      apply hcancel j.val (hf_adj _ ha) ha
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt'.le, heq'.symm]
  let m := Nat.find hper_ex
  have hm_pos : 0 < m := (Nat.find_spec hper_ex).1
  have hm_eq : f^[m] a = a := (Nat.find_spec hper_ex).2
  have hm_min : ∀ k < m, 0 < k → f^[k] a ≠ a := fun k hk hpos =>
    fun h => Nat.find_min hper_ex hk ⟨hpos, h⟩
  -- Every f^[k] a = f^[k % m] a
  have hmod : ∀ k : ℕ, f^[k] a = f^[k % m] a := by
    intro k
    have hdiv : ∀ q r : ℕ, f^[m * q + r] a = f^[r] a := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have : m * (q + 1) + r = m * q + r + m := by ring
        rw [this, Function.iterate_add_apply, hm_eq, ih]
    conv_lhs => rw [← Nat.div_add_mod k m]
    exact hdiv (k / m) (k % m)
  -- The map Fin m -> neighbors of u is bijective!
  have hinj_m : Function.Injective (fun k : Fin m => f^[k.val] a) := by
    intro i j hij
    by_contra hne
    have hf_inj : ∀ {x y : V}, G.Adj u x → G.Adj u y → f x = f y → x = y :=
      fun hx hy hxy => prev_unique D (hf_next hx) (hxy ▸ hf_next hy)
    have hcancel : ∀ k {x y : V}, G.Adj u x → G.Adj u y → f^[k] x = f^[k] y → x = y := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; exact h
      | succ k ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih hx hy (hf_inj (hf_adj k hx) (hf_adj k hy) h)
    dsimp only at hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · apply hm_min (j.val - i.val) (by omega) (by omega)
      apply hcancel i.val (hf_adj _ ha) ha
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
      exact hij.symm
    · apply hm_min (i.val - j.val) (by omega) (by omega)
      apply hcancel j.val (hf_adj _ ha) ha
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
      exact hij
  have hm6 : m = 6 := by
    have himg : (Finset.univ.image (fun k : Fin m => f^[k.val] a)) =
        Finset.univ.filter (fun w => G.Adj u w) := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩; exact hf_adj k.val ha
      · intro hw
        obtain ⟨k, rfl⟩ := hreach hw
        exact ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, (hmod k).symm⟩
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hinj_m, Finset.card_univ, Fintype.card_fin, hcard_nb] at hcard
    exact hcard
  have hmod6 : ∀ k : ℕ, f^[k] a = f^[k % 6] a := fun k => by rw [← hm6]; exact hmod k
  have hinj6 : Function.Injective (fun k : Fin 6 => f^[k.val] a) := by
    intro i j hij
    have h := hinj_m (a₁ := ⟨i.val, hm6.symm ▸ i.isLt⟩) (a₂ := ⟨j.val, hm6.symm ▸ j.isLt⟩) hij
    exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
  have hnext_c : ∀ k : Fin 6, (D u).Next (f^[k.val] a) (f^[(k + 1).val] a) := by
    intro k
    have hstep := hf_next (hf_adj k.val ha)
    have hval : f^[(k + 1).val] a = f (f^[k.val] a) := by
      rw [← Function.iterate_succ_apply' f k.val a]
      have : (k + 1).val = (k.val + 1) % 6 := rfl
      rw [this, ← hmod6 (k.val + 1)]
    rwa [hval]
  rcases hface with hfwd | hbwd
  · refine ⟨fun k => f^[k.val] a, rfl, ?_, hinj6, fun k => Or.inl (hnext_c k), ?_⟩
    · exact (huniq hfwd (hf_next ha)).symm
    · intro w
      constructor
      · intro hw
        obtain ⟨k, rfl⟩ := hreach hw
        exact ⟨⟨k % 6, Nat.mod_lt k (by omega)⟩, (hmod6 k).symm⟩
      · rintro ⟨k, rfl⟩; exact hf_adj k.val ha
  · refine ⟨fun k => f^[(-k).val] a, rfl, ?_, fun i j h => neg_inj.mp (hinj6 h), ?_, ?_⟩
    · have h5 : f^[5] a = b := by
        have hstep := hnext_c 5
        have : (5 + 1 : Fin 6).val = 0 := rfl
        rw [this] at hstep
        exact prev_unique D hstep hbwd
      exact h5
    · intro k
      right
      have hstep := hnext_c (-(k + 1))
      rw [fin6_neg_add_one] at hstep
      exact hstep
    · intro w
      constructor
      · intro hw
        obtain ⟨k, rfl⟩ := hreach hw
        refine ⟨-⟨k % 6, Nat.mod_lt k (by omega)⟩, ?_⟩
        dsimp only
        rw [neg_neg]
        exact (hmod6 k).symm
      · rintro ⟨k, rfl⟩; exact hf_adj (-k).val ha

end GraphBridge

end PLDrawing

structure TriSystem {V : Type} [Fintype V] (G : SimpleGraph V) where
  face : V → V → V → Prop
  face_swap : ∀ {u a b}, face u a b → face u b a
  face_fst : ∀ {u a b}, face u a b → G.Adj u a
  face_adj : ∀ {u a b}, face u a b → G.Adj a b
  face_flip : ∀ {u a b}, face u a b → face a u b
  two_faces : ∀ {u a}, G.Adj u a →
    ∃ b c, b ≠ c ∧ face u a b ∧ face u a c ∧ ∀ v, face u a v → v = b ∨ v = c
  cycle6 : ∀ {u a b : V}, (G.neighborSet u).ncard = 6 → face u a b →
    ∃ c : Fin 6 → V, c 0 = a ∧ c 1 = b ∧ Function.Injective c ∧
      (∀ k : Fin 6, face u (c k) (c (k + 1))) ∧
      (∀ w, G.Adj u w ↔ ∃ k : Fin 6, c k = w)
  cross_walk : ∀ {u : V} {n : Fin 6 → V},
    Function.Injective n →
    (∀ k : Fin 6, face u (n k) (n (k + 1))) →
    ∀ {i0 i1 i2 i3 : Fin 6}, i0 < i1 → i1 < i2 → i2 < i3 →
    ∀ {S T : Set V}, u ∉ S → u ∉ T → Disjoint S T →
    (wS : G.Walk (n i0) (n i2)) → (∀ v ∈ wS.support, v ∈ S) →
    (wT : G.Walk (n i1) (n i3)) → (∀ v ∈ wT.support, v ∈ T) → False

theorem mkTriSystem {V : Type} [Fintype V] (G : SimpleGraph V)
    (ht : OMA.S_opg_domination_in_plane_triangulations.IsTriangulation G)
    (hn : 3 < Fintype.card V) : Nonempty (TriSystem G) := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨d⟩ := PlaneDrawing.toDrawing ht.1
  obtain ⟨P, _⟩ := d.polygonal
  let D (u : V) := Classical.choice (P.star_exists u)
  refine ⟨{
    face := PLDrawing.Face D
    face_swap := fun h => h.swap
    face_fst := fun h => h.fst
    face_adj := fun h => h.adj ht
    face_flip := fun h => h.flip ht
    two_faces := fun ha => PLDrawing.two_faces D ht hn ha
    cycle6 := fun hdeg hface => PLDrawing.star_cycle6 D ht hn.le hdeg hface
    cross_walk := ?_
  }⟩
  intro u n hinj hface i0 i1 i2 i3 h01 h12 h23 S T huS huT hST wS hwS wT hwT
  exact PLDrawing.star_cross_walk D hinj hface h01 h12 h23 huS huT hST wS hwS wT hwT

end PlaneDrawing


namespace H3Geom

open SimpleGraph Finset
open scoped Classical

open PlaneDrawing (TriSystem)

/-! ### Part 1: Triangular lattice geometry -/

abbrev Lat := ℤ × ℤ

def dir : Fin 6 → Lat
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (-1, 0)
  | ⟨4, _⟩ => (0, -1)
  | ⟨5, _⟩ => (1, -1)

def hexNorm (u : Lat) : ℕ :=
  max u.1.natAbs (max u.2.natAbs (u.1 + u.2).natAbs)

def Q (u : Lat) : ℤ := u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2

def ldet (u v : Lat) : ℤ := u.1 * v.2 - u.2 * v.1

def ip2 (u v : Lat) : ℤ := 2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2

lemma hexNorm_zero : hexNorm (0, 0) = 0 := by decide

lemma hexNorm_eq_zero_iff {u : Lat} : hexNorm u = 0 ↔ u = (0, 0) := by
  rcases u with ⟨a, b⟩
  simp only [hexNorm, Nat.max_eq_zero_iff, Int.natAbs_eq_zero, Prod.mk.injEq]
  omega

lemma hexNorm_neg (u : Lat) : hexNorm (-u) = hexNorm u := by
  rcases u with ⟨a, b⟩
  change max (-a).natAbs (max (-b).natAbs (-a + -b).natAbs) = _
  have h1 : (-a + -b).natAbs = (a + b).natAbs := by
    rw [show -a + -b = -(a + b) by ring, Int.natAbs_neg]
  simp [hexNorm, Int.natAbs_neg, h1]

lemma hexNorm_add_le (u v : Lat) : hexNorm (u + v) ≤ hexNorm u + hexNorm v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  change max (a + c).natAbs (max (b + d).natAbs ((a + c) + (b + d)).natAbs) ≤
    max a.natAbs (max b.natAbs (a + b).natAbs) + max c.natAbs (max d.natAbs (c + d).natAbs)
  have h1 : (a + c).natAbs ≤ a.natAbs + c.natAbs := Int.natAbs_add_le a c
  have h2 : (b + d).natAbs ≤ b.natAbs + d.natAbs := Int.natAbs_add_le b d
  have h3 : ((a + c) + (b + d)).natAbs ≤ (a + b).natAbs + (c + d).natAbs := by
    rw [show (a + c) + (b + d) = (a + b) + (c + d) by ring]
    exact Int.natAbs_add_le _ _
  omega

lemma hexNorm_sub_le (u v : Lat) : hexNorm (u - v) ≤ hexNorm u + hexNorm v := by
  rw [sub_eq_add_neg]
  exact (hexNorm_add_le u (-v)).trans (by rw [hexNorm_neg])

lemma hexNorm_dir (k : Fin 6) : hexNorm (dir k) = 1 := by
  fin_cases k <;> decide

lemma dir_add_three (k : Fin 6) : dir (k + 3) = -dir k := by
  fin_cases k <;> decide

lemma dir_succ_sub (k : Fin 6) : dir (k + 1) - dir k = dir (k + 2) := by
  fin_cases k <;> decide

lemma dir_inj : Function.Injective dir := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [dir] at h <;> rfl

lemma fst_abs_le_hexNorm (u : Lat) : u.1.natAbs ≤ hexNorm u := le_max_left _ _

lemma snd_abs_le_hexNorm (u : Lat) : u.2.natAbs ≤ hexNorm u :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma sum_abs_le_hexNorm (u : Lat) : (u.1 + u.2).natAbs ≤ hexNorm u :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma hexNorm_le_abs_add (u : Lat) : hexNorm u ≤ u.1.natAbs + u.2.natAbs := by
  rcases u with ⟨a, b⟩
  have h := Int.natAbs_add_le a b
  simp only [hexNorm]
  omega

lemma finite_hexBall (r : ℕ) : ({u : Lat | hexNorm u ≤ r} : Set Lat).Finite := by
  refine ((Set.finite_Icc (-(r : ℤ)) (r : ℤ)).prod (Set.finite_Icc (-(r : ℤ)) (r : ℤ))).subset ?_
  intro u hu
  have h1 := fst_abs_le_hexNorm u
  have h2 := snd_abs_le_hexNorm u
  simp only [Set.mem_setOf_eq] at hu
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

noncomputable def hexBall (r : ℕ) : Finset Lat :=
  (finite_hexBall r).toFinset

lemma mem_hexBall {r : ℕ} {u : Lat} : u ∈ hexBall r ↔ hexNorm u ≤ r := by
  simp only [hexBall, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

lemma card_hexBall_le (r : ℕ) : (hexBall r).card ≤ (2 * r + 1) * (2 * r + 1) := by
  have hsub : hexBall r ⊆ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
    intro u hu
    rw [mem_hexBall] at hu
    have h1 := fst_abs_le_hexNorm u
    have h2 := snd_abs_le_hexNorm u
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc (hexBall r).card
      ≤ (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).card :=
        Finset.card_le_card hsub
    _ = (Finset.Icc (-(r : ℤ)) (r : ℤ)).card * (Finset.Icc (-(r : ℤ)) (r : ℤ)).card :=
        Finset.card_product _ _
    _ = (2 * r + 1) * (2 * r + 1) := by
        rw [Int.card_Icc]
        have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
        rw [this]

lemma Q_nonneg (u : Lat) : 0 ≤ Q u := by
  rcases u with ⟨a, b⟩
  dsimp [Q]
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

lemma Q_pos_of_ne_zero {u : Lat} (hu : u ≠ (0, 0)) : 0 < Q u := by
  rcases u with ⟨a, b⟩
  dsimp [Q]
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Prod.ext h.1 h.2)
  rcases this with h | h
  · have : a ^ 2 > 0 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (a + 2 * b)]
  · have : b ^ 2 > 0 := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (2 * a + b)]

lemma Q_ge_of_hexNorm (u : Lat) : 3 * ((hexNorm u : ℤ) ^ 2) ≤ 4 * Q u := by
  rcases u with ⟨a, b⟩
  dsimp [Q]
  have h1 : a ^ 2 = (a.natAbs : ℤ) ^ 2 := (Int.natAbs_sq a).symm
  have h2 : b ^ 2 = (b.natAbs : ℤ) ^ 2 := (Int.natAbs_sq b).symm
  have h3 : (a + b) ^ 2 = ((a + b).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (a + b)).symm
  have ha : 3 * a ^ 2 ≤ 4 * (a ^ 2 + a * b + b ^ 2) := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : 3 * b ^ 2 ≤ 4 * (a ^ 2 + a * b + b ^ 2) := by nlinarith [sq_nonneg (2 * a + b)]
  have hab : 3 * (a + b) ^ 2 ≤ 4 * (a ^ 2 + a * b + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hm : (hexNorm (a, b) : ℤ) = a.natAbs ∨ (hexNorm (a, b) : ℤ) = b.natAbs ∨
      (hexNorm (a, b) : ℤ) = (a + b).natAbs := by
    simp only [hexNorm]
    omega
  rcases hm with h | h | h <;> rw [h] <;> nlinarith

lemma Q_le_hexNorm_sq (u : Lat) : Q u ≤ (hexNorm u : ℤ) ^ 2 := by
  rcases u with ⟨a, b⟩
  dsimp [Q]
  have h1 : (a.natAbs : ℤ) ≤ hexNorm (a, b) := by exact_mod_cast fst_abs_le_hexNorm (a, b)
  have h2 : (b.natAbs : ℤ) ≤ hexNorm (a, b) := by exact_mod_cast snd_abs_le_hexNorm (a, b)
  have h3 : ((a + b).natAbs : ℤ) ≤ hexNorm (a, b) := by exact_mod_cast sum_abs_le_hexNorm (a, b)
  have ha : a ^ 2 ≤ (hexNorm (a, b) : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]; nlinarith [Int.natCast_nonneg a.natAbs]
  have hb : b ^ 2 ≤ (hexNorm (a, b) : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]; nlinarith [Int.natCast_nonneg b.natAbs]
  have hab : (a + b) ^ 2 ≤ (hexNorm (a, b) : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]; nlinarith [Int.natCast_nonneg (a + b).natAbs]
  nlinarith

lemma ip2_sq_add_three_det_sq (u v : Lat) :
    (ip2 u v) ^ 2 + 3 * (ldet u v) ^ 2 = 4 * Q u * Q v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  dsimp [ip2, ldet, Q]
  ring

lemma Q_add (u v : Lat) : Q (u + v) = Q u + ip2 u v + Q v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  change (a + c) ^ 2 + (a + c) * (b + d) + (b + d) ^ 2 = _
  dsimp [Q, ip2]
  ring

lemma Q_sub (u v : Lat) : Q (u - v) = Q u - ip2 u v + Q v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  change (a - c) ^ 2 + (a - c) * (b - d) + (b - d) ^ 2 = _
  dsimp [Q, ip2]
  ring

/-! ### Part 2: Linear isometries of the triangular lattice -/

def rot1 (u : Lat) : Lat := (-u.2, u.1 + u.2)

def rot (k : Fin 6) (u : Lat) : Lat := rot1^[k.val] u

def refl0 (u : Lat) : Lat := (u.1 + u.2, -u.2)

def linIso (o : Bool) (k : Fin 6) (u : Lat) : Lat :=
  if o then refl0 (rot k u) else rot k u

lemma rot1_dir (j : Fin 6) : rot1 (dir j) = dir (j + 1) := by
  fin_cases j <;> decide

lemma rot1_add (u v : Lat) : rot1 (u + v) = rot1 u + rot1 v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  ext <;> simp [rot1] <;> ring

lemma rot1_zero : rot1 (0, 0) = (0, 0) := by decide

lemma rot1_neg (u : Lat) : rot1 (-u) = -rot1 u := by
  rcases u with ⟨a, b⟩; ext <;> simp [rot1]; ring

lemma hexNorm_rot1 (u : Lat) : hexNorm (rot1 u) = hexNorm u := by
  rcases u with ⟨a, b⟩
  change max (-b).natAbs (max (a + b).natAbs (-b + (a + b)).natAbs) =
    max a.natAbs (max b.natAbs (a + b).natAbs)
  rw [Int.natAbs_neg, show -b + (a + b) = a by ring]
  omega

lemma rot_add (k : Fin 6) (u v : Lat) : rot k (u + v) = rot k u + rot k v := by
  unfold rot
  generalize k.val = m
  induction m with
  | zero => simp
  | succ m ih => simp [Function.iterate_succ_apply', ih, rot1_add]

lemma rot_zero (k : Fin 6) : rot k (0, 0) = (0, 0) := by
  unfold rot
  generalize k.val = m
  induction m with
  | zero => simp
  | succ m ih => simp [Function.iterate_succ_apply', ih, rot1_zero]

lemma rot_dir (k j : Fin 6) : rot k (dir j) = dir (j + k) := by
  fin_cases k <;> fin_cases j <;> decide

lemma hexNorm_rot (k : Fin 6) (u : Lat) : hexNorm (rot k u) = hexNorm u := by
  unfold rot
  generalize k.val = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hexNorm_rot1, ih]

lemma rot_rot (k₁ k₂ : Fin 6) (u : Lat) : rot k₁ (rot k₂ u) = rot (k₁ + k₂) u := by
  rcases u with ⟨a, b⟩
  fin_cases k₁ <;> fin_cases k₂ <;> simp [rot, rot1]

lemma refl0_add (u v : Lat) : refl0 (u + v) = refl0 u + refl0 v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  ext <;> simp [refl0] <;> ring

lemma refl0_zero : refl0 (0, 0) = (0, 0) := by decide

lemma refl0_dir (j : Fin 6) : refl0 (dir j) = dir (-j) := by
  fin_cases j <;> decide

lemma hexNorm_refl0 (u : Lat) : hexNorm (refl0 u) = hexNorm u := by
  rcases u with ⟨a, b⟩
  change max (a + b).natAbs (max (-b).natAbs ((a + b) + -b).natAbs) =
    max a.natAbs (max b.natAbs (a + b).natAbs)
  rw [Int.natAbs_neg, show (a + b) + -b = a by ring]
  omega

lemma refl0_refl0 (u : Lat) : refl0 (refl0 u) = u := by
  rcases u with ⟨a, b⟩; ext <;> simp [refl0]

lemma linIso_add (o : Bool) (k : Fin 6) (u v : Lat) :
    linIso o k (u + v) = linIso o k u + linIso o k v := by
  cases o <;> simp [linIso, rot_add, refl0_add]

lemma linIso_sub (o : Bool) (k : Fin 6) (u v : Lat) :
    linIso o k (u - v) = linIso o k u - linIso o k v := by
  have h := linIso_add o k (u - v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma linIso_zero (o : Bool) (k : Fin 6) : linIso o k (0, 0) = (0, 0) := by
  cases o <;> simp [linIso, rot_zero, refl0_zero]

lemma hexNorm_linIso (o : Bool) (k : Fin 6) (u : Lat) :
    hexNorm (linIso o k u) = hexNorm u := by
  cases o <;> simp [linIso, hexNorm_rot, hexNorm_refl0]

lemma linIso_dir (o : Bool) (k j : Fin 6) :
    linIso o k (dir j) = dir (if o then -(j + k) else j + k) := by
  cases o <;> simp [linIso, rot_dir, refl0_dir]

lemma linIso_comp (o₁ o₂ : Bool) (k₁ k₂ : Fin 6) :
    ∃ (o₃ : Bool) (k₃ : Fin 6), ∀ u, linIso o₁ k₁ (linIso o₂ k₂ u) = linIso o₃ k₃ u := by
  have hrr : ∀ (k : Fin 6) (u : Lat), rot k (refl0 u) = refl0 (rot (-k) u) := by
    intro k ⟨a, b⟩
    fin_cases k <;> simp [rot, rot1, refl0, show (-1 : Fin 6) = 5 by decide,
      show (-2 : Fin 6) = 4 by decide, show (-3 : Fin 6) = 3 by decide,
      show (-4 : Fin 6) = 2 by decide, show (-5 : Fin 6) = 1 by decide]
  cases o₁ <;> cases o₂
  · exact ⟨false, k₁ + k₂, fun u => by simp [linIso, rot_rot]⟩
  · exact ⟨true, -k₁ + k₂, fun u => by simp [linIso, hrr, rot_rot]⟩
  · exact ⟨true, k₁ + k₂, fun u => by simp [linIso, rot_rot]⟩
  · exact ⟨false, -k₁ + k₂, fun u => by simp [linIso, hrr, refl0_refl0, rot_rot]⟩

lemma linIso_inv (o : Bool) (k : Fin 6) :
    ∃ (o' : Bool) (k' : Fin 6),
      (∀ u, linIso o' k' (linIso o k u) = u) ∧ (∀ u, linIso o k (linIso o' k' u) = u) := by
  cases o
  · refine ⟨false, -k, fun u => ?_, fun u => ?_⟩
    · simp only [linIso, Bool.false_eq_true, ↓reduceIte, rot_rot, neg_add_cancel]; rfl
    · simp only [linIso, Bool.false_eq_true, ↓reduceIte, rot_rot, add_neg_cancel]; rfl
  · refine ⟨true, k, fun u => ?_, fun u => ?_⟩
    all_goals
      rcases u with ⟨a, b⟩
      fin_cases k <;> simp [linIso, rot, rot1, refl0]

lemma linIso_eq_of_basis (o : Bool) (k : Fin 6) {u : Lat} :
    linIso o k u = u.1 • linIso o k (dir 0) + u.2 • linIso o k (dir 1) := by
  rcases u with ⟨a, b⟩
  ext <;> cases o <;> fin_cases k <;> simp [linIso, rot, rot1, refl0, dir] <;> ring

/-! ### Part 3: Local 6-cycles, frame transport, and developing map -/

section DevMap

variable {V : Type} [Fintype V] {G : SimpleGraph V} (T : TriSystem G)

noncomputable def stepFace (u a b : V) : V :=
  if h : ∃ c, c ≠ a ∧ T.face u b c then h.choose else b

lemma stepFace_spec {u a b : V} (hf : T.face u a b) :
    stepFace T u a b ≠ a ∧ T.face u b (stepFace T u a b) := by
  have hba : G.Adj u b := T.face_fst (T.face_swap hf)
  obtain ⟨c₁, c₂, hne, hf₁, hf₂, _⟩ := T.two_faces hba
  have hex : ∃ c, c ≠ a ∧ T.face u b c := by
    by_cases h1 : c₁ = a
    · exact ⟨c₂, by subst h1; exact hne.symm, hf₂⟩
    · exact ⟨c₁, h1, hf₁⟩
  dsimp [stepFace]
  rw [dif_pos hex]
  exact hex.choose_spec

lemma stepFace_unique {u a b c : V} (hf : T.face u a b) (hne : c ≠ a) (hfc : T.face u b c) :
    c = stepFace T u a b := by
  have hba : G.Adj u b := T.face_fst (T.face_swap hf)
  obtain ⟨c₁, c₂, h12, hf₁, hf₂, hall⟩ := T.two_faces hba
  obtain ⟨hs_ne, hs_f⟩ := stepFace_spec T hf
  have hfa : T.face u b a := T.face_swap hf
  rcases hall a hfa with rfl | rfl
  · have hc : c = c₂ := (hall c hfc).resolve_left hne
    have hs : stepFace T u a b = c₂ := (hall _ hs_f).resolve_left hs_ne
    exact hc.trans hs.symm
  · have hc : c = c₁ := (hall c hfc).resolve_right hne
    have hs : stepFace T u a b = c₁ := (hall _ hs_f).resolve_right hs_ne
    exact hc.trans hs.symm

noncomputable def ring6 (u a b : V) : Fin 6 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => stepFace T u a b
  | ⟨3, _⟩ => stepFace T u b (stepFace T u a b)
  | ⟨4, _⟩ => stepFace T u (stepFace T u a b) (stepFace T u b (stepFace T u a b))
  | ⟨5, _⟩ => stepFace T u (stepFace T u b (stepFace T u a b))
      (stepFace T u (stepFace T u a b) (stepFace T u b (stepFace T u a b)))

lemma ring6_eq_cycle6 {u a b : V} (hdeg : (G.neighborSet u).ncard = 6) (hf : T.face u a b) :
    (ring6 T u a b 0 = a) ∧ (ring6 T u a b 1 = b) ∧
    Function.Injective (ring6 T u a b) ∧
    (∀ k : Fin 6, T.face u (ring6 T u a b k) (ring6 T u a b (k + 1))) ∧
    (∀ w, G.Adj u w ↔ ∃ k : Fin 6, ring6 T u a b k = w) := by
  obtain ⟨c, hc0, hc1, hinj, hfc, hnb⟩ := T.cycle6 hdeg hf
  have h2 : c 2 = ring6 T u a b 2 := by
    have h01 : T.face u (c 0) (c 1) := hfc 0
    rw [hc0, hc1] at h01
    have h12 : T.face u b (c 2) := by simpa [hc1] using hfc 1
    have hne : c 2 ≠ a := fun h => by have := hinj (h.trans hc0.symm); cases this
    exact stepFace_unique T h01 hne h12
  have h3 : c 3 = ring6 T u a b 3 := by
    have h12 : T.face u (c 1) (c 2) := hfc 1
    rw [hc1, h2] at h12
    have h23 : T.face u (ring6 T u a b 2) (c 3) := by simpa [h2] using hfc 2
    have hne : c 3 ≠ b := fun h => by have := hinj (h.trans hc1.symm); cases this
    exact stepFace_unique T h12 hne h23
  have h4 : c 4 = ring6 T u a b 4 := by
    have h23 : T.face u (c 2) (c 3) := hfc 2
    rw [h2, h3] at h23
    have h34 : T.face u (ring6 T u a b 3) (c 4) := by simpa [h3] using hfc 3
    have hne : c 4 ≠ ring6 T u a b 2 := fun h => by have := hinj (h.trans h2.symm); cases this
    exact stepFace_unique T h23 hne h34
  have h5 : c 5 = ring6 T u a b 5 := by
    have h34 : T.face u (c 3) (c 4) := hfc 3
    rw [h3, h4] at h34
    have h45 : T.face u (ring6 T u a b 4) (c 5) := by simpa [h4] using hfc 4
    have hne : c 5 ≠ ring6 T u a b 3 := fun h => by have := hinj (h.trans h3.symm); cases this
    exact stepFace_unique T h34 hne h45
  have hfun : ring6 T u a b = c := by
    funext k
    fin_cases k
    · exact hc0.symm
    · exact hc1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
    · exact h5.symm
  rw [hfun]
  exact ⟨hc0, hc1, hinj, hfc, hnb⟩

lemma ring6_unique {u a b : V} {c : Fin 6 → V}
    (hf : T.face u a b) (h0 : c 0 = a) (h1 : c 1 = b) (hinj : Function.Injective c)
    (hfc : ∀ k : Fin 6, T.face u (c k) (c (k + 1))) :
    c = ring6 T u a b := by
  have h2 : c 2 = ring6 T u a b 2 := by
    have h12 : T.face u b (c 2) := by simpa [h1] using hfc 1
    have hne : c 2 ≠ a := fun h => by have := hinj (h.trans h0.symm); cases this
    exact stepFace_unique T hf hne h12
  have h3 : c 3 = ring6 T u a b 3 := by
    have h12 : T.face u b (ring6 T u a b 2) := by simpa [h1, h2] using hfc 1
    have h23 : T.face u (ring6 T u a b 2) (c 3) := by simpa [h2] using hfc 2
    have hne : c 3 ≠ b := fun h => by have := hinj (h.trans h1.symm); cases this
    exact stepFace_unique T h12 hne h23
  have h4 : c 4 = ring6 T u a b 4 := by
    have h23 : T.face u (ring6 T u a b 2) (ring6 T u a b 3) := by simpa [h2, h3] using hfc 2
    have h34 : T.face u (ring6 T u a b 3) (c 4) := by simpa [h3] using hfc 3
    have hne : c 4 ≠ ring6 T u a b 2 := fun h => by have := hinj (h.trans h2.symm); cases this
    exact stepFace_unique T h23 hne h34
  have h5 : c 5 = ring6 T u a b 5 := by
    have h34 : T.face u (ring6 T u a b 3) (ring6 T u a b 4) := by simpa [h3, h4] using hfc 3
    have h45 : T.face u (ring6 T u a b 4) (c 5) := by simpa [h4] using hfc 4
    have hne : c 5 ≠ ring6 T u a b 3 := fun h => by have := hinj (h.trans h3.symm); cases this
    exact stepFace_unique T h34 hne h45
  funext k; fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma ring6_shift {u a b : V} (hdeg : (G.neighborSet u).ncard = 6) (hf : T.face u a b)
    (j : Fin 6) :
    ring6 T u (ring6 T u a b j) (ring6 T u a b (j + 1)) = fun k => ring6 T u a b (k + j) := by
  obtain ⟨_, _, hinj, hfc, _⟩ := ring6_eq_cycle6 T hdeg hf
  symm
  apply ring6_unique T (hfc j) (by simp) (by simp [add_comm])
  · intro x y h; exact add_right_cancel (hinj h)
  · intro k; simpa [add_assoc, add_comm, add_left_comm] using hfc (k + j)

lemma ring6_rev {u a b : V} (hdeg : (G.neighborSet u).ncard = 6) (hf : T.face u a b) :
    ring6 T u b a = fun k => ring6 T u a b (1 - k) := by
  obtain ⟨h0, h1, hinj, hfc, _⟩ := ring6_eq_cycle6 T hdeg hf
  symm
  apply ring6_unique T (T.face_swap hf) (by simpa using h1) (by simpa using h0)
  · intro x y h
    have := hinj h
    exact sub_right_inj.mp this
  · intro k
    have hk := T.face_swap (hfc (1 - (k + 1)))
    have heq : 1 - (k + 1) + 1 = 1 - k := by fin_cases k <;> decide
    rw [heq] at hk
    exact hk

/-- An oriented frame `(u, a, b)` represents `u` at `(p, q)`, `a` at `(p+1, q)`, `b` at `(p, q+1)`. -/
abbrev Frame (V : Type) := V × V × V

def Frame.Valid (F : Frame V) : Prop := T.face F.1 F.2.1 F.2.2

noncomputable def shiftR (F : Frame V) : Frame V :=
  let r := ring6 T F.2.1 F.2.2 F.1
  (F.2.1, r 4, r 5)

noncomputable def shiftL (F : Frame V) : Frame V :=
  let r := ring6 T F.1 F.2.1 F.2.2
  (r 3, F.1, r 2)

noncomputable def shiftU (F : Frame V) : Frame V :=
  let r := ring6 T F.2.2 F.1 F.2.1
  (F.2.2, r 2, r 3)

noncomputable def shiftD (F : Frame V) : Frame V :=
  let r := ring6 T F.1 F.2.1 F.2.2
  (r 4, r 5, F.1)

lemma shiftR_valid {F : Frame V} (hV : F.Valid T) (ha : (G.neighborSet F.2.1).ncard = 6) :
    (shiftR T F).Valid T := by
  have hfa : T.face F.2.1 F.2.2 F.1 := T.face_swap (T.face_flip hV)
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T ha hfa
  exact hfc 4

lemma shiftU_valid {F : Frame V} (hV : F.Valid T) (hb : (G.neighborSet F.2.2).ncard = 6) :
    (shiftU T F).Valid T := by
  have hfb : T.face F.2.2 F.1 F.2.1 := T.face_flip (T.face_swap hV)
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T hb hfb
  exact hfc 2

lemma shiftL_valid {F : Frame V} (hV : F.Valid T) (hu : (G.neighborSet F.1).ncard = 6) :
    (shiftL T F).Valid T := by
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T hu hV
  exact T.face_flip (T.face_swap (hfc 2))

lemma shiftD_valid {F : Frame V} (hV : F.Valid T) (hu : (G.neighborSet F.1).ncard = 6) :
    (shiftD T F).Valid T := by
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T hu hV
  exact T.face_swap (T.face_flip (hfc 4))

lemma shiftL_shiftR {F : Frame V} (hV : F.Valid T) (ha : (G.neighborSet F.2.1).ncard = 6) :
    shiftL T (shiftR T F) = F := by
  rcases F with ⟨u, a, b⟩
  dsimp only [Frame.Valid] at hV ha
  have hfa : T.face a b u := T.face_swap (T.face_flip hV)
  have hsh := ring6_shift T ha hfa 4
  change ring6 T a (ring6 T a b u 4) (ring6 T a b u 5) = fun k => ring6 T a b u (k + 4) at hsh
  obtain ⟨h0, h1, _, _, _⟩ := ring6_eq_cycle6 T ha hfa
  simp only [shiftL, shiftR]
  rw [hsh]
  simp only [show (3 : Fin 6) + 4 = 1 by decide, show (2 : Fin 6) + 4 = 0 by decide, h0, h1]

lemma shiftR_shiftL {F : Frame V} (hV : F.Valid T) (hu : (G.neighborSet F.1).ncard = 6) :
    shiftR T (shiftL T F) = F := by
  rcases F with ⟨u, a, b⟩
  dsimp only [Frame.Valid] at hV hu
  have hsh := ring6_shift T hu hV 2
  change ring6 T u (ring6 T u a b 2) (ring6 T u a b 3) = fun k => ring6 T u a b (k + 2) at hsh
  obtain ⟨h0, h1, _, _, _⟩ := ring6_eq_cycle6 T hu hV
  simp only [shiftR, shiftL]
  rw [hsh]
  simp only [show (4 : Fin 6) + 2 = 0 by decide, show (5 : Fin 6) + 2 = 1 by decide, h0, h1]

lemma shiftD_shiftU {F : Frame V} (hV : F.Valid T) (hb : (G.neighborSet F.2.2).ncard = 6) :
    shiftD T (shiftU T F) = F := by
  rcases F with ⟨u, a, b⟩
  dsimp only [Frame.Valid] at hV hb
  have hfb : T.face b u a := T.face_flip (T.face_swap hV)
  have hsh := ring6_shift T hb hfb 2
  change ring6 T b (ring6 T b u a 2) (ring6 T b u a 3) = fun k => ring6 T b u a (k + 2) at hsh
  obtain ⟨h0, h1, _, _, _⟩ := ring6_eq_cycle6 T hb hfb
  simp only [shiftD, shiftU]
  rw [hsh]
  simp only [show (4 : Fin 6) + 2 = 0 by decide, show (5 : Fin 6) + 2 = 1 by decide, h0, h1]

lemma shiftU_shiftD {F : Frame V} (hV : F.Valid T) (hu : (G.neighborSet F.1).ncard = 6) :
    shiftU T (shiftD T F) = F := by
  rcases F with ⟨u, a, b⟩
  dsimp only [Frame.Valid] at hV hu
  have hsh := ring6_shift T hu hV 4
  change ring6 T u (ring6 T u a b 4) (ring6 T u a b 5) = fun k => ring6 T u a b (k + 4) at hsh
  obtain ⟨h0, h1, _, _, _⟩ := ring6_eq_cycle6 T hu hV
  simp only [shiftU, shiftD]
  rw [hsh]
  simp only [show (2 : Fin 6) + 4 = 0 by decide, show (3 : Fin 6) + 4 = 1 by decide, h0, h1]

lemma shiftU_shiftR {F : Frame V} (hV : F.Valid T)
    (ha : (G.neighborSet F.2.1).ncard = 6)
    (hb : (G.neighborSet F.2.2).ncard = 6)
    (hc : (G.neighborSet (shiftR T F).2.2).ncard = 6) :
    shiftU T (shiftR T F) = shiftR T (shiftU T F) := by
  rcases F with ⟨u, a, b⟩
  dsimp only [Frame.Valid, shiftR] at hV ha hb hc
  have hfa : T.face a b u := T.face_swap (T.face_flip hV)
  have hfb : T.face b u a := T.face_flip (T.face_swap hV)
  obtain ⟨ha0, ha1, hainj, hafc, _⟩ := ring6_eq_cycle6 T ha hfa
  obtain ⟨hb0, hb1, hbinj, hbfc, _⟩ := ring6_eq_cycle6 T hb hfb
  set ra := ring6 T a b u
  set rb := ring6 T b u a
  set c := ra 5
  have hfac : T.face a c b := by simpa [ra, c, ha0] using hafc 5
  have hcb_eq : rb 2 = c := by
    have h12 : T.face b u a := hfb
    have hfc_b : T.face b a c := T.face_flip (T.face_swap hfac)
    have hne : c ≠ u := fun h => by have := hainj (h.trans ha1.symm); cases this
    have h2' : T.face b a (rb 2) := by simpa [hb1] using hbfc 1
    have hne2 : rb 2 ≠ u := fun h => by have := hbinj (h.trans hb0.symm); cases this
    exact (stepFace_unique T h12 hne2 h2').trans (stepFace_unique T h12 hne hfc_b).symm
  have hfa4 : T.face a (ra 4) c := by simpa [ra, c] using hafc 4
  have hfc_start : T.face c a (ra 4) := T.face_flip (T.face_swap hfa4)
  set rc := ring6 T c a (ra 4)
  obtain ⟨hc0, hc1, hcinj, hcfc, _⟩ := ring6_eq_cycle6 T hc hfc_start
  have hrc5 : rc 5 = b := by
    have hfac' : T.face c a b := T.face_flip hfac
    have hb_ne : b ≠ ra 4 := fun h => by have := hainj (h.symm.trans ha0.symm); cases this
    have h5_ne : rc 5 ≠ ra 4 := fun h => by have := hcinj (h.trans hc1.symm); cases this
    have h5_f : T.face c a (rc 5) := T.face_swap (by simpa [rc, hc0] using hcfc 5)
    have hfa_c : T.face c (ra 4) a := T.face_swap hfc_start
    exact (stepFace_unique T hfa_c h5_ne h5_f).trans (stepFace_unique T hfa_c hb_ne hfac').symm
  have hrc4 : rc 4 = rb 3 := by
    have hfb23 : T.face b c (rb 3) := by simpa [hcb_eq] using hbfc 2
    have hfc_b3 : T.face c b (rb 3) := T.face_flip hfb23
    have hb3_ne : rb 3 ≠ a := fun h => by have := hbinj (h.trans hb1.symm); cases this
    have h4_ne : rc 4 ≠ a := fun h => by have := hcinj (h.trans hc0.symm); cases this
    have h4_f : T.face c b (rc 4) := T.face_swap (by simpa [rc, hrc5] using hcfc 4)
    have hcab : T.face c a b := by simpa [rc, hc0, hrc5] using T.face_swap (hcfc 5)
    exact (stepFace_unique T hcab h4_ne h4_f).trans (stepFace_unique T hcab hb3_ne hfc_b3).symm
  have hsh := ring6_shift T hc hfc_start 4
  change ring6 T c (rc 4) (rc 5) = fun k => rc (k + 4) at hsh
  rw [hrc4, hrc5] at hsh
  change (c, rc 2, rc 3) = (rb 2, ring6 T (rb 2) (rb 3) b 4, ring6 T (rb 2) (rb 3) b 5)
  rw [hcb_eq, hsh]
  simp only [show (4 : Fin 6) + 4 = 2 by decide, show (5 : Fin 6) + 4 = 3 by decide]

lemma shiftD_shiftR {F : Frame V} (hV : F.Valid T)
    (hu : (G.neighborSet F.1).ncard = 6)
    (ha : (G.neighborSet F.2.1).ncard = 6)
    (hdr : (G.neighborSet (shiftD T F).2.1).ncard = 6) :
    shiftD T (shiftR T F) = shiftR T (shiftD T F) := by
  set F' := shiftD T F
  have hV' : F'.Valid T := shiftD_valid T hV hu
  have hUF' : shiftU T F' = F := shiftU_shiftD T hV hu
  have hb' : F'.2.2 = F.1 := rfl
  have hsr22 : (shiftR T F').2.2 = F.2.1 := by
    have h1 : (shiftU T (shiftR T F')).1 = (shiftR T F').2.2 := rfl
    have hfa : T.face F'.2.1 F'.2.2 F'.1 := T.face_swap (T.face_flip hV')
    have hsh := ring6_shift T hu hV 4
    change ring6 T F.1 (ring6 T F.1 F.2.1 F.2.2 4) (ring6 T F.1 F.2.1 F.2.2 5) =
      fun k => ring6 T F.1 F.2.1 F.2.2 (k + 4) at hsh
    obtain ⟨h0, h1, hinj, hfc, _⟩ := ring6_eq_cycle6 T hu hV
    -- Direct from shiftU (shiftR F') = shiftR (shiftU F') once we know deg of (shiftR F').2.2!
    -- Wait: (shiftR F').2.2 = ring6 F'.2.1 F.1 F'.1 5, which is F.2.1!
    -- Let's prove (shiftR F').2.2 = F.2.1 directly!
    have hF1 : F'.1 = ring6 T F.1 F.2.1 F.2.2 4 := rfl
    have hF21 : F'.2.1 = ring6 T F.1 F.2.1 F.2.2 5 := rfl
    have hf50 : T.face F.1 (ring6 T F.1 F.2.1 F.2.2 5) F.2.1 := by simpa [h0] using hfc 5
    have hfa_f : T.face F'.2.1 F.1 F.2.1 := T.face_flip (by simpa [hF21] using hf50)
    have hne1 : F.2.1 ≠ F'.1 := fun h => by
      have := hinj (h0.trans (h.trans hF1))
      cases this
    obtain ⟨ha0, ha1, hainj, hafc, _⟩ := ring6_eq_cycle6 T hdr hfa
    have h5f : T.face F'.2.1 F.1 (ring6 T F'.2.1 F.1 F'.1 5) := by
      have hstep := hafc 5
      rw [show (5 + 1 : Fin 6) = 0 by decide, ha0] at hstep
      exact T.face_swap (by simpa [hb'] using hstep)
    have h5ne : ring6 T F'.2.1 F.1 F'.1 5 ≠ F'.1 := fun h => by
      have := hainj (h.trans ha1.symm)
      cases this
    have hstart : T.face F'.2.1 F'.1 F.1 := T.face_swap hfa
    exact (stepFace_unique T hstart h5ne h5f).trans (stepFace_unique T hstart hne1 hfa_f).symm
  have hc' : (G.neighborSet (shiftR T F').2.2).ncard = 6 := hsr22 ▸ ha
  have hcomm := shiftU_shiftR T hV' hdr (hb' ▸ hu) hc'
  rw [hUF'] at hcomm
  have hret := shiftD_shiftU T (shiftR_valid T hV' hdr) hc'
  rw [hcomm] at hret
  exact hret

lemma shiftU_shiftL {F : Frame V} (hV : F.Valid T)
    (hu : (G.neighborSet F.1).ncard = 6)
    (hb : (G.neighborSet F.2.2).ncard = 6)
    (hlb : (G.neighborSet (shiftL T F).2.2).ncard = 6) :
    shiftU T (shiftL T F) = shiftL T (shiftU T F) := by
  set F' := shiftL T F
  have hV' : F'.Valid T := shiftL_valid T hV hu
  have hRF' : shiftR T F' = F := shiftR_shiftL T hV hu
  have ha' : F'.2.1 = F.1 := rfl
  have hc' : (shiftR T F').2.2 = F.2.2 := by rw [hRF']
  have hcomm := shiftU_shiftR T hV' (ha' ▸ hu) hlb (hc' ▸ hb)
  rw [hRF'] at hcomm
  have h21 : (shiftU T F').2.1 = F.2.2 := by
    have hfst := congrArg Prod.fst hcomm
    exact hfst.symm
  have hret := shiftL_shiftR T (shiftU_valid T hV' hlb) (h21 ▸ hb)
  rw [← hcomm] at hret
  exact hret.symm

lemma shiftD_shiftL {F : Frame V} (hV : F.Valid T)
    (hu : (G.neighborSet F.1).ncard = 6)
    (hd : (G.neighborSet (shiftD T F).1).ncard = 6)
    (hdlb : (G.neighborSet (shiftL T (shiftD T F)).2.2).ncard = 6) :
    shiftD T (shiftL T F) = shiftL T (shiftD T F) := by
  set F' := shiftD T F
  have hV' : F'.Valid T := shiftD_valid T hV hu
  have hUF' : shiftU T F' = F := shiftU_shiftD T hV hu
  have hcomm := shiftU_shiftL T hV' hd hu hdlb
  rw [hUF'] at hcomm
  have hret := shiftD_shiftU T (shiftL_valid T hV' hd) hdlb
  rw [hcomm] at hret
  exact hret

def iterZ {α : Type*} (f g : α → α) : ℤ → α → α
  | Int.ofNat n, a => f^[n] a
  | Int.negSucc n, a => g^[n + 1] a

def R_rad : ℕ := 100000

section BallDev

def InDeg (G : SimpleGraph V) (x : V) (K : ℕ) (v : V) : Prop :=
  ∃ p : G.Walk x v, p.length ≤ K

omit [Fintype V] in
lemma deg6_of_inDeg {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {v : V} (hK : K ≤ R_rad) (hv : InDeg G x K v) :
    (G.neighborSet v).ncard = 6 := by
  obtain ⟨p, hp⟩ := hv
  exact hdeg v p (hp.trans hK)

omit [Fintype V] in
lemma inDeg_mono {x : V} {K₁ K₂ : ℕ} {v : V} (h : K₁ ≤ K₂) (hv : InDeg G x K₁ v) :
    InDeg G x K₂ v := by
  obtain ⟨p, hp⟩ := hv
  exact ⟨p, hp.trans h⟩

omit [Fintype V] in
lemma inDeg_step {x : V} {K : ℕ} {u v : V} (hu : InDeg G x K u) (hadj : G.Adj u v) :
    InDeg G x (K + 1) v := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p.concat hadj, by simpa [SimpleGraph.Walk.length_concat] using Nat.add_le_add_right hp 1⟩

def GoodFrame (x : V) (K : ℕ) (F : Frame V) : Prop := F.Valid T ∧ InDeg G x K F.1

lemma goodFrame_deg1 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K ≤ R_rad) :
    (G.neighborSet F.1).ncard = 6 := deg6_of_inDeg hdeg hK hG.2

lemma goodFrame_deg21 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K + 1 ≤ R_rad) :
    (G.neighborSet F.2.1).ncard = 6 :=
  deg6_of_inDeg hdeg hK (inDeg_step hG.2 (T.face_fst hG.1))

lemma goodFrame_deg22 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K + 1 ≤ R_rad) :
    (G.neighborSet F.2.2).ncard = 6 :=
  deg6_of_inDeg hdeg hK (inDeg_step hG.2 (T.face_fst (T.face_swap hG.1)))

lemma goodFrame_shiftR {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K + 1 ≤ R_rad) :
    GoodFrame T x (K + 1) (shiftR T F) :=
  ⟨shiftR_valid T hG.1 (goodFrame_deg21 T hdeg hG hK), inDeg_step hG.2 (T.face_fst hG.1)⟩

lemma goodFrame_shiftU {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K + 1 ≤ R_rad) :
    GoodFrame T x (K + 1) (shiftU T F) :=
  ⟨shiftU_valid T hG.1 (goodFrame_deg22 T hdeg hG hK),
    inDeg_step hG.2 (T.face_fst (T.face_swap hG.1))⟩

lemma goodFrame_shiftL {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K ≤ R_rad) :
    GoodFrame T x (K + 1) (shiftL T F) := by
  have hu := goodFrame_deg1 T hdeg hG hK
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T hu hG.1
  exact ⟨shiftL_valid T hG.1 hu, inDeg_step hG.2 (T.face_fst (hfc 3))⟩

lemma goodFrame_shiftD {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hG : GoodFrame T x K F) (hK : K ≤ R_rad) :
    GoodFrame T x (K + 1) (shiftD T F) := by
  have hu := goodFrame_deg1 T hdeg hG hK
  obtain ⟨_, _, _, hfc, _⟩ := ring6_eq_cycle6 T hu hG.1
  exact ⟨shiftD_valid T hG.1 hu, inDeg_step hG.2 (T.face_fst (hfc 4))⟩

noncomputable def frame (F₀ : Frame V) (u : Lat) : Frame V :=
  iterZ (shiftU T) (shiftD T) u.2 (iterZ (shiftR T) (shiftL T) u.1 F₀)

noncomputable def phi (F₀ : Frame V) (u : Lat) : V := (frame T F₀ u).1

lemma iterZ_good_horiz {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) (p : ℤ)
    (hp : p.natAbs ≤ 99500) : GoodFrame T x p.natAbs (iterZ (shiftR T) (shiftL T) p F₀) := by
  cases p with
  | ofNat n =>
    simp only [iterZ, Int.ofNat_eq_natCast, Int.natAbs_natCast] at hp ⊢
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact goodFrame_shiftR T hdeg (ih (by omega)) (by dsimp [R_rad]; omega)
  | negSucc n =>
    simp only [iterZ, Int.natAbs_negSucc] at hp ⊢
    induction n with
    | zero => exact goodFrame_shiftL T hdeg h0 (by dsimp [R_rad]; omega)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact goodFrame_shiftL T hdeg (ih (by omega)) (by dsimp [R_rad]; omega)

lemma iterZ_good_vert {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hF : GoodFrame T x K F) (q : ℤ)
    (hq : K + q.natAbs ≤ 99500) :
    GoodFrame T x (K + q.natAbs) (iterZ (shiftU T) (shiftD T) q F) := by
  cases q with
  | ofNat n =>
    simp only [iterZ, Int.ofNat_eq_natCast, Int.natAbs_natCast] at hq ⊢
    induction n with
    | zero => simpa using hF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact goodFrame_shiftU T hdeg (ih (by omega)) (by dsimp [R_rad]; omega)
  | negSucc n =>
    simp only [iterZ, Int.natAbs_negSucc] at hq ⊢
    induction n with
    | zero => exact goodFrame_shiftD T hdeg hF (by dsimp [R_rad]; omega)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact goodFrame_shiftD T hdeg (ih (by omega)) (by dsimp [R_rad]; omega)

lemma frame_good {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : u.1.natAbs + u.2.natAbs ≤ 99500) :
    GoodFrame T x (u.1.natAbs + u.2.natAbs) (frame T F₀ u) :=
  iterZ_good_vert T hdeg (iterZ_good_horiz T hdeg h0 u.1 (by omega)) u.2 hu

lemma iterZ_step_U {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hF : GoodFrame T x K F) (q : ℤ)
    (hq : K + q.natAbs ≤ 99450) :
    iterZ (shiftU T) (shiftD T) (q + 1) F = shiftU T (iterZ (shiftU T) (shiftD T) q F) := by
  cases q with
  | ofNat n =>
    change (shiftU T)^[n + 1] F = shiftU T ((shiftU T)^[n] F)
    exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    cases n with
    | zero =>
      change F = shiftU T (shiftD T F)
      exact (shiftU_shiftD T hF.1 (goodFrame_deg1 T hdeg hF (by dsimp [R_rad]; omega))).symm
    | succ m =>
      have hG := iterZ_good_vert T hdeg hF (Int.negSucc m) (by
        simp only [Int.natAbs_negSucc] at hq ⊢; omega)
      change (shiftD T)^[m + 1] F = shiftU T ((shiftD T)^[m + 2] F)
      rw [Function.iterate_succ_apply' (shiftD T) (m + 1) F]
      exact (shiftU_shiftD T hG.1 (goodFrame_deg1 T hdeg hG (by dsimp [R_rad]; omega))).symm

lemma iterZ_step_D {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {K : ℕ} {F : Frame V} (hF : GoodFrame T x K F) (q : ℤ)
    (hq : K + q.natAbs ≤ 99400) :
    iterZ (shiftU T) (shiftD T) (q - 1) F = shiftD T (iterZ (shiftU T) (shiftD T) q F) := by
  have hG := iterZ_good_vert T hdeg hF (q - 1) (by omega)
  have h1 := iterZ_step_U T hdeg hF (q - 1) (by omega)
  rw [sub_add_cancel] at h1
  rw [h1]
  exact (shiftD_shiftU T hG.1 (goodFrame_deg22 T hdeg hG (by dsimp [R_rad]; omega))).symm

lemma iterZ_step_R {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) (p : ℤ)
    (hp : p.natAbs ≤ 99450) :
    iterZ (shiftR T) (shiftL T) (p + 1) F₀ = shiftR T (iterZ (shiftR T) (shiftL T) p F₀) := by
  cases p with
  | ofNat n =>
    change (shiftR T)^[n + 1] F₀ = shiftR T ((shiftR T)^[n] F₀)
    exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    cases n with
    | zero =>
      change F₀ = shiftR T (shiftL T F₀)
      exact (shiftR_shiftL T h0.1 (goodFrame_deg1 T hdeg h0 (by dsimp [R_rad]; omega))).symm
    | succ m =>
      have hG := iterZ_good_horiz T hdeg h0 (Int.negSucc m) (by
        simp only [Int.natAbs_negSucc] at hp ⊢; omega)
      change (shiftL T)^[m + 1] F₀ = shiftR T ((shiftL T)^[m + 2] F₀)
      rw [Function.iterate_succ_apply' (shiftL T) (m + 1) F₀]
      exact (shiftR_shiftL T hG.1 (goodFrame_deg1 T hdeg hG (by dsimp [R_rad]; omega))).symm

lemma iterZ_step_L {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) (p : ℤ)
    (hp : p.natAbs ≤ 99400) :
    iterZ (shiftR T) (shiftL T) (p - 1) F₀ = shiftL T (iterZ (shiftR T) (shiftL T) p F₀) := by
  have hG := iterZ_good_horiz T hdeg h0 (p - 1) (by omega)
  have h1 := iterZ_step_R T hdeg h0 (p - 1) (by omega)
  rw [sub_add_cancel] at h1
  rw [h1]
  exact (shiftL_shiftR T hG.1 (goodFrame_deg21 T hdeg hG (by dsimp [R_rad]; omega))).symm

lemma frame_add_dir1 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : u.1.natAbs + u.2.natAbs ≤ 99400) :
    frame T F₀ (u + dir 1) = shiftU T (frame T F₀ u) := by
  rcases u with ⟨p, q⟩
  change iterZ (shiftU T) (shiftD T) (q + 1) (iterZ (shiftR T) (shiftL T) (p + 0) F₀) = _
  rw [add_zero]
  exact iterZ_step_U T hdeg (iterZ_good_horiz T hdeg h0 p (by omega)) q (by omega)

lemma frame_add_dir4 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : u.1.natAbs + u.2.natAbs ≤ 99400) :
    frame T F₀ (u + dir 4) = shiftD T (frame T F₀ u) := by
  rcases u with ⟨p, q⟩
  change iterZ (shiftU T) (shiftD T) (q + -1) (iterZ (shiftR T) (shiftL T) (p + 0) F₀) = _
  rw [add_zero, ← sub_eq_add_neg]
  exact iterZ_step_D T hdeg (iterZ_good_horiz T hdeg h0 p (by omega)) q hu

lemma frame_add_dir0 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : u.1.natAbs + u.2.natAbs ≤ 99400) :
    frame T F₀ (u + dir 0) = shiftR T (frame T F₀ u) := by
  rcases u with ⟨p, q⟩
  change iterZ (shiftU T) (shiftD T) (q + 0) (iterZ (shiftR T) (shiftL T) (p + 1) F₀) =
    shiftR T (iterZ (shiftU T) (shiftD T) q (iterZ (shiftR T) (shiftL T) p F₀))
  rw [add_zero, iterZ_step_R T hdeg h0 p (by omega)]
  set F := iterZ (shiftR T) (shiftL T) p F₀
  have hF : GoodFrame T x p.natAbs F := iterZ_good_horiz T hdeg h0 p (by omega)
  cases q with
  | ofNat n =>
    simp only [iterZ, Int.ofNat_eq_natCast, Int.natAbs_natCast] at hu ⊢
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (shiftU T) n, Function.iterate_succ_apply' (shiftU T) n,
        ih (by omega)]
      have hG := iterZ_good_vert T hdeg hF (n : ℤ) (by simp; omega)
      change shiftU T (shiftR T _) = shiftR T (shiftU T _)
      exact shiftU_shiftR T hG.1
        (goodFrame_deg21 T hdeg hG (by dsimp [R_rad]; omega))
        (goodFrame_deg22 T hdeg hG (by dsimp [R_rad]; omega))
        (goodFrame_deg22 T hdeg (goodFrame_shiftR T hdeg hG (by dsimp [R_rad]; omega))
          (by dsimp [R_rad]; omega))
  | negSucc n =>
    simp only [iterZ, Int.natAbs_negSucc] at hu ⊢
    induction n with
    | zero =>
      change shiftD T (shiftR T F) = shiftR T (shiftD T F)
      have hFD := goodFrame_shiftD T hdeg hF (by dsimp [R_rad]; omega)
      exact shiftD_shiftR T hF.1
        (goodFrame_deg1 T hdeg hF (by dsimp [R_rad]; omega))
        (goodFrame_deg21 T hdeg hF (by dsimp [R_rad]; omega))
        (goodFrame_deg21 T hdeg hFD (by dsimp [R_rad]; omega))
    | succ n ih =>
      rw [Function.iterate_succ_apply' (shiftD T) (n + 1),
        Function.iterate_succ_apply' (shiftD T) (n + 1), ih (by omega)]
      have hG := iterZ_good_vert T hdeg hF (Int.negSucc n) (by simp; omega)
      have hGD := goodFrame_shiftD T hdeg hG (by dsimp [R_rad]; omega)
      exact shiftD_shiftR T hG.1
        (goodFrame_deg1 T hdeg hG (by dsimp [R_rad]; omega))
        (goodFrame_deg21 T hdeg hG (by dsimp [R_rad]; omega))
        (goodFrame_deg21 T hdeg hGD (by dsimp [R_rad]; omega))

lemma frame_add_dir3 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : u.1.natAbs + u.2.natAbs ≤ 99390) :
    frame T F₀ (u + dir 3) = shiftL T (frame T F₀ u) := by
  have hu' : (u + dir 3).1.natAbs + (u + dir 3).2.natAbs ≤ 99400 := by
    rcases u with ⟨p, q⟩; simp only [dir, Prod.fst_add, Prod.snd_add]; omega
  have h1 := frame_add_dir0 T hdeg h0 hu'
  have hsum : u + dir 3 + dir 0 = u := by rcases u with ⟨p, q⟩; ext <;> simp [dir]
  rw [hsum] at h1
  have hG := frame_good T hdeg h0 (u := u + dir 3) (hu'.trans (by decide))
  rw [h1]
  exact (shiftL_shiftR T hG.1 (goodFrame_deg21 T hdeg hG (by dsimp [R_rad]; exact (Nat.add_le_add_right hu' 1).trans (by decide)))).symm

lemma phi_ring6 {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat}
    (hu : hexNorm u ≤ 49000) :
    (fun k : Fin 6 => phi T F₀ (u + dir k)) =
      ring6 T (frame T F₀ u).1 (frame T F₀ u).2.1 (frame T F₀ u).2.2 := by
  have hbox : u.1.natAbs + u.2.natAbs ≤ 98000 := by
    have := fst_abs_le_hexNorm u; have := snd_abs_le_hexNorm u; omega
  have hG := frame_good T hdeg h0 (u := u) (hbox.trans (by decide))
  have hdeg_u := goodFrame_deg1 T hdeg hG (by dsimp [R_rad]; omega)
  obtain ⟨hr0, hr1, _, _, _⟩ := ring6_eq_cycle6 T hdeg_u hG.1
  funext k
  fin_cases k
  · change (frame T F₀ (u + dir 0)).1 = ring6 T (frame T F₀ u).1 (frame T F₀ u).2.1 (frame T F₀ u).2.2 0
    rw [frame_add_dir0 T hdeg h0 (by omega), hr0]; rfl
  · change (frame T F₀ (u + dir 1)).1 = ring6 T (frame T F₀ u).1 (frame T F₀ u).2.1 (frame T F₀ u).2.2 1
    rw [frame_add_dir1 T hdeg h0 (by omega), hr1]; rfl
  · have h2 : u + dir 2 = u + dir 3 + dir 1 := by rcases u with ⟨p, q⟩; ext <;> simp [dir]
    change (frame T F₀ (u + dir 2)).1 = _
    have hbox3 : (u + dir 3).1.natAbs + (u + dir 3).2.natAbs ≤ 99400 := by
      rcases u with ⟨p, q⟩; simp only [dir, Prod.fst_add, Prod.snd_add]; omega
    rw [h2, frame_add_dir1 T hdeg h0 hbox3, frame_add_dir3 T hdeg h0 (by omega)]
    rfl
  · change (frame T F₀ (u + dir 3)).1 = _
    rw [frame_add_dir3 T hdeg h0 (by omega)]; rfl
  · change (frame T F₀ (u + dir 4)).1 = _
    rw [frame_add_dir4 T hdeg h0 (by omega)]; rfl
  · have h5 : u + dir 5 = u + dir 4 + dir 0 := by rcases u with ⟨p, q⟩; ext <;> simp [dir]
    change (frame T F₀ (u + dir 5)).1 = _
    have hbox4 : (u + dir 4).1.natAbs + (u + dir 4).2.natAbs ≤ 99400 := by
      rcases u with ⟨p, q⟩; simp only [dir, Prod.fst_add, Prod.snd_add]; omega
    rw [h5, frame_add_dir0 T hdeg h0 hbox4, frame_add_dir4 T hdeg h0 (by omega)]
    rfl

lemma phi_star {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) {u : Lat} (hu : hexNorm u ≤ 49000) :
    Function.Injective (fun k : Fin 6 => phi T F₀ (u + dir k)) ∧
    (∀ k : Fin 6, T.face (phi T F₀ u) (phi T F₀ (u + dir k)) (phi T F₀ (u + dir (k + 1)))) ∧
    (∀ w, G.Adj (phi T F₀ u) w ↔ ∃ k : Fin 6, phi T F₀ (u + dir k) = w) := by
  have hbox : u.1.natAbs + u.2.natAbs ≤ 99500 := by
    have := fst_abs_le_hexNorm u; have := snd_abs_le_hexNorm u; omega
  have hG := frame_good T hdeg h0 (u := u) hbox
  have hdeg_u := goodFrame_deg1 T hdeg hG (by dsimp [R_rad]; omega)
  obtain ⟨_, _, hinj, hfc, hnb⟩ := ring6_eq_cycle6 T hdeg_u hG.1
  have hreq := phi_ring6 T hdeg h0 hu
  refine ⟨?_, ?_, ?_⟩
  · rw [hreq]; exact hinj
  · intro k
    have := hfc k
    have h1 := congrFun hreq k
    have h2 := congrFun hreq (k + 1)
    rw [h1, h2]
    exact this
  · intro w
    change G.Adj (frame T F₀ u).1 w ↔ _
    rw [hnb w]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [congrFun hreq k]; exact hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← congrFun hreq k]; exact hk⟩

end BallDev

/-! ### Part 4: Local Hex Covering `HexCov`, Affine Isometries, Rotations & Pure Reflections -/

structure HexCov {V : Type} [Fintype V] (G : SimpleGraph V) (T : TriSystem G)
    (psi : Lat → V) (B : ℕ) : Prop where
  inj : ∀ u, hexNorm u ≤ B → Function.Injective (fun k : Fin 6 => psi (u + dir k))
  face : ∀ u, hexNorm u ≤ B → ∀ k : Fin 6, T.face (psi u) (psi (u + dir k)) (psi (u + dir (k + 1)))
  adj : ∀ u, hexNorm u ≤ B → ∀ w, G.Adj (psi u) w ↔ ∃ k : Fin 6, psi (u + dir k) = w

lemma phi_hexCov {x : V}
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6)
    {F₀ : Frame V} (h0 : GoodFrame T x 0 F₀) : HexCov G T (phi T F₀) 49000 :=
  ⟨fun _ hu => (phi_star T hdeg h0 hu).1,
   fun _ hu => (phi_star T hdeg h0 hu).2.1,
   fun _ hu => (phi_star T hdeg h0 hu).2.2⟩

end DevMap

section CovTheory

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : TriSystem G}

lemma HexCov.mono {psi : Lat → V} {B₁ B₂ : ℕ} (h : HexCov G T psi B₂) (hle : B₁ ≤ B₂) :
    HexCov G T psi B₁ :=
  ⟨fun u hu => h.inj u (hu.trans hle),
   fun u hu => h.face u (hu.trans hle),
   fun u hu => h.adj u (hu.trans hle)⟩

lemma HexCov.adj_dir {psi : Lat → V} {B : ℕ} (h : HexCov G T psi B) {u : Lat} (hu : hexNorm u ≤ B)
    (k : Fin 6) : G.Adj (psi u) (psi (u + dir k)) :=
  (h.adj u hu _).mpr ⟨k, rfl⟩

lemma HexCov.comp_rot {psi : Lat → V} {B : ℕ} (h : HexCov G T psi B) (r : Fin 6) :
    HexCov G T (fun u => psi (rot r u)) B := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu a b hab
    dsimp only at hab
    rw [rot_add, rot_add, rot_dir, rot_dir] at hab
    exact add_right_cancel (h.inj (rot r u) (by rw [hexNorm_rot]; exact hu) hab)
  · intro u hu k
    rw [rot_add, rot_add, rot_dir, rot_dir]
    have heq : k + 1 + r = k + r + 1 := by abel
    rw [heq]
    exact h.face (rot r u) (by rw [hexNorm_rot]; exact hu) (k + r)
  · intro u hu w
    rw [h.adj (rot r u) (by rw [hexNorm_rot]; exact hu) w]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - r, ?_⟩
      rw [rot_add, rot_dir, sub_add_cancel]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k + r, ?_⟩
      rw [← rot_dir, ← rot_add]
      exact hk

lemma HexCov.comp_shift {psi : Lat → V} {B S : ℕ} (h : HexCov G T psi B) {u₀ : Lat}
    (hs : hexNorm u₀ ≤ S) (hSB : S ≤ B) : HexCov G T (fun u => psi (u + u₀)) (B - S) := by
  have hbnd : ∀ u, hexNorm u ≤ B - S → hexNorm (u + u₀) ≤ B := fun u hu => by
    have := hexNorm_add_le u u₀; omega
  refine ⟨?_, ?_, ?_⟩
  · intro u hu a b hab
    dsimp only at hab
    rw [add_right_comm u (dir a) u₀, add_right_comm u (dir b) u₀] at hab
    exact h.inj (u + u₀) (hbnd u hu) hab
  · intro u hu k
    rw [add_right_comm u (dir k) u₀, add_right_comm u (dir (k + 1)) u₀]
    exact h.face (u + u₀) (hbnd u hu) k
  · intro u hu w
    rw [h.adj (u + u₀) (hbnd u hu) w]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [add_right_comm]; exact hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← add_right_comm]; exact hk⟩

/-- Build a graph walk from a non-empty list of adjacent lattice points in `hexBall B`. -/
lemma HexCov.walk_of_list {psi : Lat → V} {B : ℕ} (h : HexCov G T psi B) :
    ∀ (l : List Lat) (a b : Lat),
      l.head? = some a → l.getLast? = some b →
      (∀ u ∈ l, hexNorm u ≤ B) →
      l.IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) →
      ∃ w : G.Walk (psi a) (psi b), ∀ v ∈ w.support, ∃ u ∈ l, psi u = v := by
  intro l
  induction l with
  | nil => intro a b hh; simp at hh
  | cons x xs ih =>
    intro a b hh hl hball hch
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      exact ⟨x, List.mem_cons_self .., hv.symm⟩
    | cons y ys =>
      rw [List.isChain_cons_cons] at hch
      obtain ⟨⟨k, rfl⟩, hch'⟩ := hch
      have hl' : ((x + dir k) :: ys).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hl
      obtain ⟨w', hw'⟩ := ih (x + dir k) b rfl hl'
        (fun u hu => hball u (List.mem_cons_of_mem _ hu)) hch'
      have hadj : G.Adj (psi x) (psi (x + dir k)) :=
        h.adj_dir (hball x (List.mem_cons_self ..)) k
      refine ⟨SimpleGraph.Walk.cons hadj w', ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact ⟨x, List.mem_cons_self .., rfl⟩
      · obtain ⟨u, hu, rfl⟩ := hw' v hv'
        exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩

lemma hexNorm_zero_val : hexNorm (0 : Lat) = 0 := by decide

lemma int_natAbs_between {x y : ℤ} {n j : ℕ} (hj : j ≤ n) :
    (x + (j : ℤ) * y).natAbs ≤ max x.natAbs (x + (n : ℤ) * y).natAbs := by
  have hjn : (j : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hj
  have h0j : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hmain : |x + (j : ℤ) * y| ≤ max |x| |x + (n : ℤ) * y| := by
    have hx1 : -|x| ≤ x := neg_abs_le x
    have hx2 : x ≤ |x| := le_abs_self x
    have hn1 : -|x + (n : ℤ) * y| ≤ x + (n : ℤ) * y := neg_abs_le _
    have hn2 : x + (n : ℤ) * y ≤ |x + (n : ℤ) * y| := le_abs_self _
    have hm1 : |x| ≤ max |x| |x + (n : ℤ) * y| := le_max_left _ _
    have hm2 : |x + (n : ℤ) * y| ≤ max |x| |x + (n : ℤ) * y| := le_max_right _ _
    by_cases hy : 0 ≤ y
    · have h1 : 0 ≤ (j : ℤ) * y := mul_nonneg h0j hy
      have h2 : (j : ℤ) * y ≤ (n : ℤ) * y := mul_le_mul_of_nonneg_right hjn hy
      rw [abs_le]
      constructor <;> linarith
    · have hy' : y ≤ 0 := le_of_not_ge hy
      have h1 : (j : ℤ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0j hy'
      have h2 : (n : ℤ) * y ≤ (j : ℤ) * y := mul_le_mul_of_nonpos_right hjn hy'
      rw [abs_le]
      constructor <;> linarith
  have hcast : ((x + (j : ℤ) * y).natAbs : ℤ) ≤ max (x.natAbs : ℤ) ((x + (n : ℤ) * y).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs]
    exact hmain
  exact_mod_cast hcast

lemma hexNorm_add_smul_le (u v : Lat) {n j : ℕ} (hj : j ≤ n) :
    hexNorm (u + ((j : ℤ) * v.1, (j : ℤ) * v.2)) ≤
      max (hexNorm u) (hexNorm (u + ((n : ℤ) * v.1, (n : ℤ) * v.2))) := by
  rcases u with ⟨p, q⟩; rcases v with ⟨a, b⟩
  simp only [hexNorm, Prod.fst_add, Prod.snd_add]
  have ha := int_natAbs_between (x := p) (y := a) hj
  have hb := int_natAbs_between (x := q) (y := b) hj
  have hc := int_natAbs_between (x := p + q) (y := a + b) hj
  have hlin : p + (j : ℤ) * a + (q + (j : ℤ) * b) = (p + q) + (j : ℤ) * (a + b) := by ring
  have hlin' : p + (n : ℤ) * a + (q + (n : ℤ) * b) = (p + q) + (n : ℤ) * (a + b) := by ring
  rw [hlin, hlin']
  refine max_le ?_ (max_le ?_ ?_)
  · exact le_trans ha (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact le_trans hb (max_le_max (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact le_trans hc (max_le_max (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma rot_neg_lat (k : Fin 6) (u : Lat) : rot k (-u) = -rot k u := by
  unfold rot; generalize k.val = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rot1_neg]

lemma rot_zero_val (k : Fin 6) : rot k (0 : Lat) = 0 := rot_zero k

lemma refl0_neg_lat (u : Lat) : refl0 (-u) = -refl0 u := by
  rcases u with ⟨a, b⟩; ext <;> (simp [refl0]; try ring)

lemma rot_refl0_eq (k : Fin 6) (u : Lat) : rot k (refl0 u) = refl0 (rot (-k) u) := by
  rcases u with ⟨a, b⟩
  fin_cases k <;> simp [rot, rot1, refl0,
    show (-1 : Fin 6) = 5 by decide, show (-2 : Fin 6) = 4 by decide,
    show (-3 : Fin 6) = 3 by decide, show (-4 : Fin 6) = 2 by decide,
    show (-5 : Fin 6) = 1 by decide]

lemma linIso_comp_eq (o₁ o₂ : Bool) (k₁ k₂ : Fin 6) (u : Lat) :
    linIso o₁ k₁ (linIso o₂ k₂ u) =
      linIso (xor o₁ o₂) (if o₂ then k₂ - k₁ else k₂ + k₁) u := by
  cases o₁ <;> cases o₂
  · simp [linIso, rot_rot, add_comm]
  · simp [linIso, rot_refl0_eq, rot_rot, sub_eq_add_neg, add_comm]
  · simp [linIso, rot_rot, add_comm]
  · simp [linIso, rot_refl0_eq, refl0_refl0, rot_rot, sub_eq_add_neg, add_comm]

def affIso (o : Bool) (k : Fin 6) (c u : Lat) : Lat := linIso o k u + c

lemma affIso_add_dir (o : Bool) (k : Fin 6) (c u : Lat) (j : Fin 6) :
    affIso o k c (u + dir j) = affIso o k c u + dir (if o then -(j + k) else j + k) := by
  dsimp [affIso]
  rw [linIso_add, linIso_dir, add_right_comm]

lemma affIso_comp (o₁ : Bool) (k₁ : Fin 6) (c₁ : Lat) (o₂ : Bool) (k₂ : Fin 6) (c₂ : Lat) (u : Lat) :
    affIso o₁ k₁ c₁ (affIso o₂ k₂ c₂ u) =
      affIso (xor o₁ o₂) (if o₂ then k₂ - k₁ else k₂ + k₁) (linIso o₁ k₁ c₂ + c₁) u := by
  dsimp [affIso]
  rw [linIso_add, linIso_comp_eq, add_assoc]

lemma affIso_inv (o : Bool) (k : Fin 6) (c : Lat) :
    ∃ (o' : Bool) (k' : Fin 6) (c' : Lat),
      hexNorm c' = hexNorm c ∧
      (∀ u, affIso o' k' c' (affIso o k c u) = u) ∧
      (∀ u, affIso o k c (affIso o' k' c' u) = u) := by
  cases o
  · refine ⟨false, -k, -(rot (-k) c), ?_, ?_, ?_⟩
    · rw [hexNorm_neg, hexNorm_rot]
    · intro u; dsimp [affIso, linIso]
      rw [rot_add, rot_rot, neg_add_cancel]
      change u + rot (-k) c + -(rot (-k) c) = u
      exact add_neg_cancel_right _ _
    · intro u; dsimp [affIso, linIso]
      rw [rot_add, rot_neg_lat, rot_rot, rot_rot, add_neg_cancel]
      change u + -c + c = u
      exact neg_add_cancel_right _ _
  · refine ⟨true, k, -(refl0 (rot k c)), ?_, ?_, ?_⟩
    · rw [hexNorm_neg, hexNorm_refl0, hexNorm_rot]
    · intro u; dsimp [affIso, linIso]
      rw [rot_add, refl0_add, rot_refl0_eq, refl0_refl0, rot_rot, neg_add_cancel]
      change u + refl0 (rot k c) + -(refl0 (rot k c)) = u
      exact add_neg_cancel_right _ _
    · intro u; dsimp [affIso, linIso]
      rw [rot_add, rot_neg_lat, refl0_add, refl0_neg_lat, rot_refl0_eq, rot_refl0_eq,
        refl0_refl0, refl0_refl0, rot_rot, rot_rot, neg_add_cancel]
      change u + -c + c = u
      exact neg_add_cancel_right _ _

def ValidIso (psi : Lat → V) (M : ℕ) (o : Bool) (k : Fin 6) (c : Lat) : Prop :=
  ∀ u : Lat, hexNorm u ≤ M → psi (affIso o k c u) = psi u

lemma iso_agree_star {psi : Lat → V} {B : ℕ} (hcov : HexCov G T psi B)
    {o : Bool} {k : Fin 6} {c u : Lat}
    (hu : hexNorm u ≤ B) (hgu : hexNorm (affIso o k c u) ≤ B)
    (hpt : psi (affIso o k c u) = psi u)
    {j₀ : Fin 6}
    (ha : psi (affIso o k c (u + dir j₀)) = psi (u + dir j₀))
    (hb : psi (affIso o k c (u + dir (j₀ + 1))) = psi (u + dir (j₀ + 1))) :
    ∀ j : Fin 6, psi (affIso o k c (u + dir j)) = psi (u + dir j) := by
  have hinj1 := hcov.inj u hu
  have hfc1 := hcov.face u hu
  have hinj2 := hcov.inj (affIso o k c u) hgu
  have hfc2 := hcov.face (affIso o k c u) hgu
  have h1 := ring6_unique T (hfc1 j₀) (c := fun m => psi (u + dir (j₀ + m)))
    (by simp) (by simp) (fun a b h => add_left_cancel (hinj1 h))
    (fun m => by simpa [add_assoc] using hfc1 (j₀ + m))
  have h2 : (fun m : Fin 6 => psi (affIso o k c (u + dir (j₀ + m)))) =
      ring6 T (psi u) (psi (u + dir j₀)) (psi (u + dir (j₀ + 1))) := by
    apply ring6_unique T (hfc1 j₀) (by simpa using ha) (by simpa using hb)
    · intro a b hab
      dsimp only at hab
      rw [affIso_add_dir, affIso_add_dir] at hab
      have heq := hinj2 hab
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
      · exact add_left_cancel (add_right_cancel heq)
      · exact add_left_cancel (add_right_cancel (neg_inj.mp heq))
    · intro m
      rw [affIso_add_dir, affIso_add_dir, ← hpt]
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : j₀ + (m + 1) + k = j₀ + m + k + 1 := by abel
        rw [heq]
        exact hfc2 (j₀ + m + k)
      · simp only [↓reduceIte]
        have heq : -(j₀ + (m + 1) + k) + 1 = -(j₀ + m + k) := by abel
        have hstep := T.face_swap (hfc2 (-(j₀ + (m + 1) + k)))
        rw [heq] at hstep
        exact hstep
  have hcomb := h2.trans h1.symm
  intro j
  have := congrFun hcomb (j - j₀)
  simpa [add_sub_cancel] using this

lemma iso_agree_step {psi : Lat → V} {B : ℕ} (hcov : HexCov G T psi B)
    {o : Bool} {k : Fin 6} {c u : Lat}
    (hu : hexNorm u + 1 ≤ B) (hgu : hexNorm (affIso o k c u) + 1 ≤ B)
    (hpt : psi (affIso o k c u) = psi u)
    (h0' : psi (affIso o k c (u + dir 0)) = psi (u + dir 0))
    (h1' : psi (affIso o k c (u + dir 1)) = psi (u + dir 1))
    (s : Fin 6) :
    psi (affIso o k c (u + dir s)) = psi (u + dir s) ∧
    psi (affIso o k c (u + dir s + dir 0)) = psi (u + dir s + dir 0) ∧
    psi (affIso o k c (u + dir s + dir 1)) = psi (u + dir s + dir 1) := by
  have hall := iso_agree_star hcov (by omega) (by omega) hpt h0' h1'
  have hu' : hexNorm (u + dir s) ≤ B := by
    have := hexNorm_add_le u (dir s); rw [hexNorm_dir] at this; omega
  have hgu' : hexNorm (affIso o k c (u + dir s)) ≤ B := by
    rw [affIso_add_dir]
    have := hexNorm_add_le (affIso o k c u) (dir (if o then -(s + k) else s + k))
    rw [hexNorm_dir] at this; omega
  have heq1 : u + dir s + dir (s + 2) = u + dir (s + 1) := by
    rw [add_assoc, ← dir_succ_sub s, add_sub_cancel]
  have heq2 : u + dir s + dir (s + 3) = u := by
    rw [add_assoc, dir_add_three s, add_neg_cancel, add_zero]
  have hs23 : s + 2 + 1 = s + 3 := by fin_cases s <;> decide
  have hall' := iso_agree_star hcov hu' hgu' (hall s) (j₀ := s + 2)
    (by rw [heq1]; exact hall (s + 1))
    (by rw [hs23, heq2]; exact hpt)
  exact ⟨hall s, hall' 0, hall' 1⟩

lemma iso_agree_ball {psi : Lat → V} {B M C : ℕ} (hcov : HexCov G T psi B)
    (hBMC : 2 * M + C + 2 ≤ B)
    {o : Bool} {k : Fin 6} {c u₀ : Lat}
    (hc : hexNorm c ≤ C) (hu₀ : hexNorm u₀ ≤ M)
    (hpt : psi (affIso o k c u₀) = psi u₀)
    (h0' : psi (affIso o k c (u₀ + dir 0)) = psi (u₀ + dir 0))
    (h1' : psi (affIso o k c (u₀ + dir 1)) = psi (u₀ + dir 1)) :
    ValidIso psi M o k c := by
  have hstep_ok : ∀ w : Lat, w.1.natAbs ≤ M → w.2.natAbs ≤ M →
      hexNorm w + 1 ≤ B ∧ hexNorm (affIso o k c w) + 1 ≤ B := by
    intro w hw1 hw2
    have hwn : hexNorm w ≤ 2 * M := by
      rcases w with ⟨a, b⟩; simp only [hexNorm] at *; omega
    have hgwn : hexNorm (affIso o k c w) ≤ 2 * M + C := by
      dsimp [affIso]
      have := hexNorm_add_le (linIso o k w) c
      rw [hexNorm_linIso] at this; omega
    omega
  have hwalk : ∀ (n : ℕ) (w : Lat), w.1.natAbs ≤ M → w.2.natAbs ≤ M →
      (w - u₀).1.natAbs + (w - u₀).2.natAbs = n →
      psi (affIso o k c w) = psi w ∧
      psi (affIso o k c (w + dir 0)) = psi (w + dir 0) ∧
      psi (affIso o k c (w + dir 1)) = psi (w + dir 1) := by
    intro n
    induction n with
    | zero =>
      intro w _ _ h0w
      have hw : w = u₀ := by
        rcases w with ⟨a, b⟩; rcases u₀ with ⟨a₀, b₀⟩
        simp only [Prod.fst_sub, Prod.snd_sub] at h0w
        ext <;> omega
      subst hw; exact ⟨hpt, h0', h1'⟩
    | succ n ih =>
      intro w hw1 hw2 hdist
      have hu01 : u₀.1.natAbs ≤ M := (fst_abs_le_hexNorm u₀).trans hu₀
      have hu02 : u₀.2.natAbs ≤ M := (snd_abs_le_hexNorm u₀).trans hu₀
      rcases w with ⟨a, b⟩; rcases u₀ with ⟨a₀, b₀⟩
      simp only [Prod.fst_sub, Prod.snd_sub] at hdist
      by_cases ha : a > a₀
      · set w' : Lat := (a - 1, b)
        have hw'1 : w'.1.natAbs ≤ M := by dsimp [w']; omega
        have hw'2 : w'.2.natAbs ≤ M := hw2
        have hdist' : (w' - (a₀, b₀)).1.natAbs + (w' - (a₀, b₀)).2.natAbs = n := by
          change (a - 1 - a₀).natAbs + (b - b₀).natAbs = n; omega
        obtain ⟨hp', h0p, h1p⟩ := ih w' hw'1 hw'2 hdist'
        obtain ⟨hb1, hb2⟩ := hstep_ok w' hw'1 hw'2
        have heq : w' + dir 0 = (a, b) := by ext <;> (dsimp [w', dir]; omega)
        rw [← heq]; exact iso_agree_step hcov hb1 hb2 hp' h0p h1p 0
      · by_cases ha' : a < a₀
        · set w' : Lat := (a + 1, b)
          have hw'1 : w'.1.natAbs ≤ M := by dsimp [w']; omega
          have hw'2 : w'.2.natAbs ≤ M := hw2
          have hdist' : (w' - (a₀, b₀)).1.natAbs + (w' - (a₀, b₀)).2.natAbs = n := by
            change (a + 1 - a₀).natAbs + (b - b₀).natAbs = n; omega
          obtain ⟨hp', h0p, h1p⟩ := ih w' hw'1 hw'2 hdist'
          obtain ⟨hb1, hb2⟩ := hstep_ok w' hw'1 hw'2
          have heq : w' + dir 3 = (a, b) := by ext <;> (dsimp [w', dir]; omega)
          rw [← heq]; exact iso_agree_step hcov hb1 hb2 hp' h0p h1p 3
        · have haeq : a = a₀ := by omega
          by_cases hb : b > b₀
          · set w' : Lat := (a, b - 1)
            have hw'1 : w'.1.natAbs ≤ M := hw1
            have hw'2 : w'.2.natAbs ≤ M := by dsimp [w']; omega
            have hdist' : (w' - (a₀, b₀)).1.natAbs + (w' - (a₀, b₀)).2.natAbs = n := by
              change (a - a₀).natAbs + (b - 1 - b₀).natAbs = n; omega
            obtain ⟨hp', h0p, h1p⟩ := ih w' hw'1 hw'2 hdist'
            obtain ⟨hb1, hb2⟩ := hstep_ok w' hw'1 hw'2
            have heq : w' + dir 1 = (a, b) := by ext <;> (dsimp [w', dir]; omega)
            rw [← heq]; exact iso_agree_step hcov hb1 hb2 hp' h0p h1p 1
          · set w' : Lat := (a, b + 1)
            have hb' : b < b₀ := by omega
            have hw'1 : w'.1.natAbs ≤ M := hw1
            have hw'2 : w'.2.natAbs ≤ M := by dsimp [w']; omega
            have hdist' : (w' - (a₀, b₀)).1.natAbs + (w' - (a₀, b₀)).2.natAbs = n := by
              change (a - a₀).natAbs + (b + 1 - b₀).natAbs = n; omega
            obtain ⟨hp', h0p, h1p⟩ := ih w' hw'1 hw'2 hdist'
            obtain ⟨hb1, hb2⟩ := hstep_ok w' hw'1 hw'2
            have heq : w' + dir 4 = (a, b) := by ext <;> (dsimp [w', dir]; omega)
            rw [← heq]; exact iso_agree_step hcov hb1 hb2 hp' h0p h1p 4
  intro u hu
  exact (hwalk ((u - u₀).1.natAbs + (u - u₀).2.natAbs) u
    ((fst_abs_le_hexNorm u).trans hu) ((snd_abs_le_hexNorm u).trans hu) rfl).1

lemma collision_gives_iso {psi : Lat → V} {B M D : ℕ} (hcov : HexCov G T psi B)
    (hBMD : 2 * M + 2 * D + 2 ≤ B) (hDM : D ≤ M)
    {u₁ u₂ : Lat} (hu₁ : hexNorm u₁ ≤ D) (hu₂ : hexNorm u₂ ≤ D)
    (hcol : psi u₁ = psi u₂) :
    ∃ (o : Bool) (k : Fin 6) (c : Lat),
      affIso o k c u₁ = u₂ ∧ hexNorm c ≤ 2 * D ∧ ValidIso psi M o k c := by
  have hu₁B : hexNorm u₁ ≤ B := by omega
  have hu₂B : hexNorm u₂ ≤ B := by omega
  have hadj0 : G.Adj (psi u₂) (psi (u₁ + dir 0)) := by
    rw [← hcol]; exact hcov.adj_dir hu₁B 0
  obtain ⟨k₀, hk₀⟩ := (hcov.adj u₂ hu₂B _).mp hadj0
  have hface01 : T.face (psi u₂) (psi (u₂ + dir k₀)) (psi (u₁ + dir 1)) := by
    rw [← hcol, hk₀]; exact hcov.face u₁ hu₁B 0
  have hfc2 := hcov.face u₂ hu₂B
  have hinj2 := hcov.inj u₂ hu₂B
  have hadj_nb : G.Adj (psi u₂) (psi (u₂ + dir k₀)) := hcov.adj_dir hu₂B k₀
  obtain ⟨b, c', hne, hfb, hfc', hall⟩ := T.two_faces hadj_nb
  have hplus : T.face (psi u₂) (psi (u₂ + dir k₀)) (psi (u₂ + dir (k₀ + 1))) := hfc2 k₀
  have hminus : T.face (psi u₂) (psi (u₂ + dir k₀)) (psi (u₂ + dir (k₀ - 1))) := by
    have := T.face_swap (hfc2 (k₀ - 1))
    rwa [sub_add_cancel] at this
  have hne_pm : psi (u₂ + dir (k₀ + 1)) ≠ psi (u₂ + dir (k₀ - 1)) := fun h => by
    have heq := hinj2 h
    have : (k₀ + 1 : Fin 6) ≠ k₀ - 1 := by fin_cases k₀ <;> decide
    exact this heq
  have hor : psi (u₁ + dir 1) = psi (u₂ + dir (k₀ + 1)) ∨
      psi (u₁ + dir 1) = psi (u₂ + dir (k₀ - 1)) := by
    have h1 := hall _ hplus
    have h2 := hall _ hminus
    have h3 := hall _ hface01
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact absurd (h1.trans h2.symm) hne_pm
    · exact absurd (h1.trans h2.symm) hne_pm
    · left; exact h3.trans h1.symm
    · right; exact h3.trans h2.symm
    · right; exact h3.trans h2.symm
    · left; exact h3.trans h1.symm
    · exact absurd (h1.trans h2.symm) hne_pm
    · exact absurd (h1.trans h2.symm) hne_pm
  rcases hor with hpos | hneg
  · set c := u₂ - linIso false k₀ u₁
    have hcu : affIso false k₀ c u₁ = u₂ := by dsimp [affIso, c]; abel
    have hc : hexNorm c ≤ 2 * D := by
      dsimp [c]
      have := hexNorm_add_le u₂ (-linIso false k₀ u₁)
      rw [hexNorm_neg, hexNorm_linIso] at this
      simpa [sub_eq_add_neg] using this.trans (by omega)
    have hval := iso_agree_ball hcov hBMD hc (hu₁.trans hDM)
      (by rw [hcu]; exact hcol.symm)
      (by rw [affIso_add_dir, hcu]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact hk₀)
      (by rw [affIso_add_dir, hcu]; simp only [Bool.false_eq_true, ↓reduceIte, add_comm 1 k₀]; exact hpos.symm)
    exact ⟨false, k₀, c, hcu, hc, hval⟩
  · set k' : Fin 6 := -k₀
    set c := u₂ - linIso true k' u₁
    have hcu : affIso true k' c u₁ = u₂ := by dsimp [affIso, c]; abel
    have hc : hexNorm c ≤ 2 * D := by
      dsimp [c]
      have := hexNorm_add_le u₂ (-linIso true k' u₁)
      rw [hexNorm_neg, hexNorm_linIso] at this
      simpa [sub_eq_add_neg] using this.trans (by omega)
    have h0dir : -(0 + k') = k₀ := by dsimp [k']; abel
    have h1dir : -(1 + k') = k₀ - 1 := by dsimp [k']; abel
    have hval := iso_agree_ball hcov hBMD hc (hu₁.trans hDM)
      (by rw [hcu]; exact hcol.symm)
      (by rw [affIso_add_dir, hcu]; simp only [↓reduceIte, h0dir]; exact hk₀)
      (by rw [affIso_add_dir, hcu]; simp only [↓reduceIte, h1dir]; exact hneg.symm)
    exact ⟨true, k', c, hcu, hc, hval⟩

lemma ValidIso.comp {psi : Lat → V} {B M C : ℕ} (hcov : HexCov G T psi B)
    (hBMC : 2 * M + C + 2 ≤ B) (hCM : C + 1 ≤ M)
    {o₁ o₂ : Bool} {k₁ k₂ : Fin 6} {c₁ c₂ : Lat}
    (hv₁ : ValidIso psi M o₁ k₁ c₁) (hv₂ : ValidIso psi M o₂ k₂ c₂)
    (hc₂ : hexNorm c₂ ≤ C)
    (hc12 : hexNorm (linIso o₁ k₁ c₂ + c₁) ≤ C) :
    ValidIso psi M (xor o₁ o₂) (if o₂ then k₂ - k₁ else k₂ + k₁) (linIso o₁ k₁ c₂ + c₁) := by
  have hpt : ∀ z : Lat, hexNorm z ≤ 1 →
      psi (affIso (xor o₁ o₂) (if o₂ then k₂ - k₁ else k₂ + k₁) (linIso o₁ k₁ c₂ + c₁) z) = psi z := by
    intro z hz
    rw [← affIso_comp]
    have hgz : hexNorm (affIso o₂ k₂ c₂ z) ≤ M := by
      dsimp [affIso]
      have := hexNorm_add_le (linIso o₂ k₂ z) c₂
      rw [hexNorm_linIso] at this; omega
    rw [hv₁ _ hgz, hv₂ _ (by omega)]
  exact iso_agree_ball hcov hBMC hc12 (by rw [hexNorm_zero_val]; omega)
    (hpt 0 (by rw [hexNorm_zero_val]; omega))
    (hpt (0 + dir 0) (by rw [zero_add, hexNorm_dir]))
    (hpt (0 + dir 1) (by rw [zero_add, hexNorm_dir]))

lemma ValidIso.symm {psi : Lat → V} {B M C : ℕ} (hcov : HexCov G T psi B)
    (hBMC : 2 * M + C + 2 ≤ B) (hCM : C + 1 ≤ M)
    {o : Bool} {k : Fin 6} {c : Lat}
    (hv : ValidIso psi M o k c) (hc : hexNorm c ≤ C) :
    ∃ (o' : Bool) (k' : Fin 6) (c' : Lat),
      hexNorm c' = hexNorm c ∧
      (∀ u, affIso o' k' c' (affIso o k c u) = u) ∧
      (∀ u, affIso o k c (affIso o' k' c' u) = u) ∧
      ValidIso psi M o' k' c' := by
  obtain ⟨o', k', c', hnc, hL, hR⟩ := affIso_inv o k c
  have hpt : ∀ z : Lat, hexNorm z ≤ 1 → psi (affIso o' k' c' z) = psi z := by
    intro z hz
    have hgz : hexNorm (affIso o' k' c' z) ≤ M := by
      dsimp [affIso]
      have := hexNorm_add_le (linIso o' k' z) c'
      rw [hexNorm_linIso, hnc] at this; omega
    have h1 := hv (affIso o' k' c' z) hgz
    rw [hR z] at h1
    exact h1.symm
  refine ⟨o', k', c', hnc, hL, hR, iso_agree_ball hcov hBMC (hnc.le.trans hc)
    (by rw [hexNorm_zero_val]; omega)
    (hpt 0 (by rw [hexNorm_zero_val]; omega))
    (hpt (0 + dir 0) (by rw [zero_add, hexNorm_dir]))
    (hpt (0 + dir 1) (by rw [zero_add, hexNorm_dir]))⟩

lemma no_fixed_point {psi : Lat → V} {B M : ℕ} (hcov : HexCov G T psi B)
    (hMB : M + 1 ≤ B) {o : Bool} {k : Fin 6} {c u : Lat}
    (hv : ValidIso psi M o k c) (hu : hexNorm u + 1 ≤ M)
    (hfix : affIso o k c u = u) (hne : ¬(o = false ∧ k = 0)) : False := by
  have huB : hexNorm u ≤ B := by omega
  have hdir_ne : ∃ j : Fin 6, (if o then -(j + k) else j + k) ≠ j := by
    cases o
    · refine ⟨0, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact fun hk => hne ⟨rfl, hk⟩
    · refine ⟨if k = 0 then 1 else 0, ?_⟩
      fin_cases k <;> decide
  obtain ⟨j, hj⟩ := hdir_ne
  have h1 : hexNorm (u + dir j) ≤ M := by
    have := hexNorm_add_le u (dir j); rw [hexNorm_dir] at this; omega
  have heq := hv (u + dir j) h1
  rw [affIso_add_dir, hfix] at heq
  exact hj (hcov.inj u huB heq)

lemma no_adj_map {psi : Lat → V} {B M : ℕ} (hcov : HexCov G T psi B)
    (hMB : M ≤ B) {o : Bool} {k : Fin 6} {c u : Lat}
    (hv : ValidIso psi M o k c) (hu : hexNorm u ≤ M)
    (j : Fin 6) (hmap : affIso o k c u = u + dir j) : False := by
  have heq := hv u hu
  rw [hmap] at heq
  have hadj := hcov.adj_dir (hu.trans hMB) j
  rw [heq] at hadj
  exact G.ne_of_adj hadj rfl

lemma no_rotation {psi : Lat → V} {B M : ℕ} (hcov : HexCov G T psi B)
    (hMB : M + 1 ≤ B) {k : Fin 6} {c : Lat}
    (hk : k ≠ 0) (hc : hexNorm c + 2 ≤ M)
    (hv : ValidIso psi M false k c) : False := by
  rcases c with ⟨a, b⟩
  have hcb : a.natAbs ≤ hexNorm (a, b) ∧ b.natAbs ≤ hexNorm (a, b) ∧
      (a + b).natAbs ≤ hexNorm (a, b) :=
    ⟨fst_abs_le_hexNorm (a, b), snd_abs_le_hexNorm (a, b), by simp [hexNorm]⟩
  fin_cases k
  · exact hk rfl
  · -- k = 1: rot 1 (p, q) = (-q, p + q), fixed point (-b, a + b)
    apply no_fixed_point hcov hMB hv (u := (-b, a + b))
    · simp only [hexNorm] at *; omega
    · ext <;> simp [affIso, linIso, rot, rot1]
    · decide
  · -- k = 2: rot 2 (p, q) = (-p - q, p)
    set r := (a - b) % 3
    set t := (a - b) / 3
    have hdiv : 3 * t + r = a - b := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr | hr | hr
    · apply no_fixed_point hcov hMB hv (u := (t, t + b))
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1] <;> omega
      · decide
    · apply no_adj_map hcov (by omega) hv (u := (t, t + b)) (j := 0)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
    · apply no_adj_map hcov (by omega) hv (u := (t + 1, t + b)) (j := 1)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
  · -- k = 3: rot 3 (p, q) = (-p, -q)
    set ra := a % 2; set ta := a / 2
    set rb := b % 2; set tb := b / 2
    have hda : 2 * ta + ra = a := by omega
    have hdb : 2 * tb + rb = b := by omega
    have hra : ra = 0 ∨ ra = 1 := by omega
    have hrb : rb = 0 ∨ rb = 1 := by omega
    rcases hra with hra | hra <;> rcases hrb with hrb | hrb
    · apply no_fixed_point hcov hMB hv (u := (ta, tb))
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1] <;> omega
      · decide
    · apply no_adj_map hcov (by omega) hv (u := (ta, tb)) (j := 1)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
    · apply no_adj_map hcov (by omega) hv (u := (ta, tb)) (j := 0)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
    · apply no_adj_map hcov (by omega) hv (u := (ta + 1, tb)) (j := 2)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
  · -- k = 4: rot 4 (p, q) = (q, -p - q)
    set r := (2 * a + b) % 3
    set t := (2 * a + b) / 3
    have hdiv : 3 * t + r = 2 * a + b := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr | hr | hr
    · apply no_fixed_point hcov hMB hv (u := (t, t - a))
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1] <;> omega
      · decide
    · apply no_adj_map hcov (by omega) hv (u := (t, t - a)) (j := 1)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
    · apply no_adj_map hcov (by omega) hv (u := (t + 1, t + 1 - a)) (j := 4)
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, rot, rot1, dir] <;> omega
  · -- k = 5: rot 5 (p, q) = (p + q, -p), fixed point (a + b, -a)
    apply no_fixed_point hcov hMB hv (u := (a + b, -a))
    · simp only [hexNorm] at *; omega
    · ext <;> (simp [affIso, linIso, rot, rot1]; try ring)
    · decide

lemma no_pure_reflection {psi : Lat → V} {B M : ℕ} (hcov : HexCov G T psi B)
    (hMB : M + 1 ≤ B) {k : Fin 6} {c : Lat}
    (hc : hexNorm c + 2 ≤ M)
    (hv : ValidIso psi M true k c)
    (hinv : affIso true k c (affIso true k c 0) = 0) : False := by
  have hcase : ∀ (r : Fin 6), (k + r + r = 0 ∨ k + r + r = 3) → False := by
    intro r hr
    let psi' : Lat → V := fun u => psi (rot r u)
    have hcov' : HexCov G T psi' B := hcov.comp_rot r
    set c' := rot (-r) c
    set k' := k + r + r
    have hconj : ∀ u, rot r (affIso true k' c' u) = affIso true k c (rot r u) := by
      intro u
      dsimp [affIso, linIso, c', k']
      rw [rot_add, rot_rot, add_neg_cancel, rot_refl0_eq, rot_rot, rot_rot]
      have h0 : rot 0 c = c := rfl
      rw [h0]
      congr 2
      congr 1; abel
    have hv' : ValidIso psi' M true k' c' := by
      intro u hu
      dsimp [psi']
      rw [hconj u]
      exact hv (rot r u) (by rw [hexNorm_rot]; exact hu)
    have hc' : hexNorm c' + 2 ≤ M := by rw [hexNorm_rot]; exact hc
    have hinv' : affIso true k' c' (affIso true k' c' 0) = 0 := by
      have h0 : rot r (affIso true k' c' (affIso true k' c' 0)) = rot r 0 := by
        rw [hconj, hconj, rot_zero_val, hinv]
      have := congrArg (rot (-r)) h0
      rw [rot_rot, rot_rot, neg_add_cancel] at this
      exact this
    rcases c' with ⟨a, b⟩
    have hcb : a.natAbs ≤ hexNorm (a, b) ∧ b.natAbs ≤ hexNorm (a, b) ∧
        (a + b).natAbs ≤ hexNorm (a, b) :=
      ⟨fst_abs_le_hexNorm (a, b), snd_abs_le_hexNorm (a, b), by simp [hexNorm]⟩
    rcases hr with hk0 | hk3
    · rw [hk0] at hv' hinv'
      have h2ab : 2 * a + b = 0 := by
        have := congrArg Prod.fst hinv'
        simp [affIso, linIso, refl0, rot] at this; omega
      apply no_fixed_point hcov' hMB hv' (u := (0, -a))
      · simp only [hexNorm] at *; omega
      · ext <;> simp [affIso, linIso, refl0, rot] <;> omega
      · decide
    · rw [hk3] at hv' hinv'
      have hb0 : b = 0 := by
        have := congrArg Prod.snd hinv'
        simp [affIso, linIso, refl0, rot, rot1] at this; omega
      set ra := a % 2; set ta := a / 2
      have hda : 2 * ta + ra = a := by omega
      have hra : ra = 0 ∨ ra = 1 := by omega
      rcases hra with hra | hra
      · apply no_fixed_point hcov' hMB hv' (u := (ta, 0))
        · simp only [hexNorm] at *; omega
        · ext <;> simp [affIso, linIso, refl0, rot, rot1] <;> omega
        · decide
      · apply no_adj_map hcov' (by omega) hv' (u := (ta, 0)) (j := 0)
        · simp only [hexNorm] at *; omega
        · ext <;> (simp [affIso, linIso, refl0, rot, rot1, dir]; omega)
  fin_cases k
  · exact hcase 0 (by decide)
  · exact hcase 1 (by decide)
  · exact hcase 2 (by decide)
  · exact hcase 0 (by decide)
  · exact hcase 1 (by decide)
  · exact hcase 2 (by decide)

lemma trans_hexNorm_ge_three {psi : Lat → V} {B M : ℕ} (hcov : HexCov G T psi B)
    (hMB : M ≤ B) (hM1 : 1 ≤ M) {τ : Lat} (hne : τ ≠ 0)
    (hv : ValidIso psi M false 0 τ) : 3 ≤ hexNorm τ := by
  by_contra hlt
  push Not at hlt
  have h1 : hexNorm τ = 1 ∨ hexNorm τ = 2 := by
    have hpos : hexNorm τ ≠ 0 := fun h0 => hne (hexNorm_eq_zero_iff.mp h0)
    omega
  rcases h1 with h1 | h2
  · have hdir : ∃ j : Fin 6, τ = dir j := by
      rcases τ with ⟨p, q⟩
      simp only [hexNorm] at h1
      have hp : p = -1 ∨ p = 0 ∨ p = 1 := by omega
      have hq : q = -1 ∨ q = 0 ∨ q = 1 := by omega
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · omega
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · omega
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · omega
    obtain ⟨j, rfl⟩ := hdir
    exact no_adj_map hcov hMB hv (u := 0) (by rw [hexNorm_zero_val]; omega) j
      (by simp [affIso, linIso, rot])
  · have hsum : ∃ j₁ j₂ : Fin 6, j₂ ≠ j₁ + 3 ∧ τ = dir j₁ + dir j₂ := by
      rcases τ with ⟨p, q⟩
      simp only [hexNorm] at h2
      have hp : p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by omega
      have hq : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact ⟨3, 3, by decide, rfl⟩
      · exact ⟨3, 2, by decide, rfl⟩
      · exact ⟨2, 2, by decide, rfl⟩
      · omega
      · exact ⟨3, 4, by decide, rfl⟩
      · omega
      · omega
      · exact ⟨2, 1, by decide, rfl⟩
      · exact ⟨4, 4, by decide, rfl⟩
      · omega
      · omega
      · omega
      · exact ⟨1, 1, by decide, rfl⟩
      · exact ⟨4, 5, by decide, rfl⟩
      · omega
      · omega
      · exact ⟨0, 1, by decide, rfl⟩
      · omega
      · exact ⟨5, 5, by decide, rfl⟩
      · exact ⟨0, 5, by decide, rfl⟩
      · exact ⟨0, 0, by decide, rfl⟩
      · omega
      · omega
    obtain ⟨j₁, j₂, hne3, rfl⟩ := hsum
    have heq := hv 0 (by rw [hexNorm_zero_val]; omega)
    have h0' : psi (dir j₁ + dir j₂) = psi (dir j₁ + dir (j₁ + 3)) := by
      rw [dir_add_three, add_neg_cancel]
      simpa [affIso, linIso, rot] using heq
    exact hne3 (hcov.inj (dir j₁) (by rw [hexNorm_dir]; omega) h0')

/-! ### Part 5: Eliminating ALL Glide Reflections (Mobius strips and Klein bottles) -/

def smulLat (z : ℤ) (v : Lat) : Lat := (z * v.1, z * v.2)

lemma smulLat_zero (v : Lat) : smulLat 0 v = 0 := by ext <;> simp [smulLat]
lemma smulLat_one (v : Lat) : smulLat 1 v = v := by ext <;> simp [smulLat]
lemma smulLat_add (z₁ z₂ : ℤ) (v : Lat) : smulLat (z₁ + z₂) v = smulLat z₁ v + smulLat z₂ v := by
  ext <;> simp [smulLat, add_mul]
lemma smulLat_neg (z : ℤ) (v : Lat) : smulLat (-z) v = smulLat z (-v) := by
  ext <;> simp [smulLat]

lemma hexNorm_smulLat (z : ℤ) (v : Lat) : hexNorm (smulLat z v) = z.natAbs * hexNorm v := by
  rcases v with ⟨a, b⟩
  simp only [smulLat, hexNorm]
  have h1 : (z * a).natAbs = z.natAbs * a.natAbs := Int.natAbs_mul z a
  have h2 : (z * b).natAbs = z.natAbs * b.natAbs := Int.natAbs_mul z b
  have h3 : (z * a + z * b).natAbs = z.natAbs * (a + b).natAbs := by
    rw [← mul_add, Int.natAbs_mul]
  rw [h1, h2, h3, Nat.mul_max_mul_left, Nat.mul_max_mul_left]

lemma ValidIso.add_trans {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {τ₁ τ₂ : Lat} (h₁ : ValidIso psi 15000 false 0 τ₁) (h₂ : ValidIso psi 15000 false 0 τ₂)
    (hτ₂ : hexNorm τ₂ ≤ 14000) (hsum : hexNorm (τ₁ + τ₂) ≤ 14000) :
    ValidIso psi 15000 false 0 (τ₁ + τ₂) := by
  have hc := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega) h₁ h₂ hτ₂
    (by simpa [linIso, rot, add_comm] using hsum)
  simpa [linIso, rot, add_comm] using hc

lemma ValidIso.neg_trans {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {τ : Lat} (hτ : ValidIso psi 15000 false 0 τ) (hbn : hexNorm τ ≤ 14000) :
    ValidIso psi 15000 false 0 (-τ) := by
  obtain ⟨o', k', c', _, hL, _, hv'⟩ :=
    ValidIso.symm hcov (M := 15000) (C := 14000) (by omega) (by omega) hτ hbn
  have h0 : affIso o' k' c' τ = 0 := by simpa [affIso, linIso, rot] using hL 0
  have hdir0 : affIso o' k' c' (τ + dir 0) = dir 0 := by
    have := hL (dir 0); simpa [affIso, linIso, rot, add_comm] using this
  have hdir1 : affIso o' k' c' (τ + dir 1) = dir 1 := by
    have := hL (dir 1); simpa [affIso, linIso, rot, add_comm] using this
  have heq_f : ∀ u, affIso o' k' c' u = affIso false 0 (-τ) u := by
    intro u
    have h1 := hL (u - τ)
    have h2 : affIso false 0 τ (u - τ) = u := by dsimp [affIso, linIso, rot]; abel
    rw [h2] at h1
    rw [h1]; dsimp [affIso, linIso, rot]; abel
  intro u hu
  rw [← heq_f u]
  exact hv' u hu

lemma ValidIso.add_nat_smul_trans {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {u v : Lat} (hu : ValidIso psi 15000 false 0 u) (hv : ValidIso psi 15000 false 0 v)
    (hbu : hexNorm u ≤ 14000) (hbv : hexNorm v ≤ 14000) :
    ∀ n : ℕ, hexNorm (u + smulLat (n : ℤ) v) ≤ 14000 →
      ValidIso psi 15000 false 0 (u + smulLat (n : ℤ) v) := by
  intro n
  have hstep : ∀ j ≤ n, hexNorm (u + smulLat (n : ℤ) v) ≤ 14000 →
      ValidIso psi 15000 false 0 (u + smulLat (j : ℤ) v) := by
    intro j
    induction j with
    | zero => intro _ _; simpa [smulLat_zero] using hu
    | succ j ih =>
      intro hle hbn
      have hprev := ih (by omega) hbn
      have hcur_bn : hexNorm (u + smulLat ((j + 1 : ℕ) : ℤ) v) ≤ 14000 := by
        have := hexNorm_add_smul_le u v hle
        change hexNorm (u + smulLat ((j + 1 : ℕ) : ℤ) v) ≤
          max (hexNorm u) (hexNorm (u + smulLat (n : ℤ) v)) at this
        omega
      have heq : u + smulLat ((j + 1 : ℕ) : ℤ) v = v + (u + smulLat (j : ℤ) v) := by
        ext <;> simp [smulLat] <;> ring
      have hprev_bn : hexNorm (u + smulLat (j : ℤ) v) ≤ 14000 := by
        have := hexNorm_add_smul_le u v (by omega : j ≤ n)
        change hexNorm (u + smulLat (j : ℤ) v) ≤
          max (hexNorm u) (hexNorm (u + smulLat (n : ℤ) v)) at this
        omega
      rw [heq]
      exact ValidIso.add_trans hcov hv hprev hprev_bn (by rwa [← heq])
  exact hstep n le_rfl

lemma ValidIso.add_zsmul_trans {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {u v : Lat} (hu : ValidIso psi 15000 false 0 u) (hv : ValidIso psi 15000 false 0 v)
    (hbu : hexNorm u ≤ 14000) (hbv : hexNorm v ≤ 14000)
    (z : ℤ) (hbn : hexNorm (u + smulLat z v) ≤ 14000) :
    ValidIso psi 15000 false 0 (u + smulLat z v) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    exact ValidIso.add_nat_smul_trans hcov hu hv hbu hbv z hbn
  · set m : ℕ := (-z).toNat
    have hm : z = -(m : ℤ) := by omega
    rw [hm, smulLat_neg] at hbn ⊢
    exact ValidIso.add_nat_smul_trans hcov hu (ValidIso.neg_trans hcov hv hbv)
      hbu (by rw [hexNorm_neg]; exact hbv) m hbn

lemma ValidIso.trans_comp_glide {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c τ : Lat}
    (hτ : ValidIso psi 15000 false 0 τ) (hg : ValidIso psi 15000 true k c)
    (hc : hexNorm c ≤ 14000) (hsum : hexNorm (c + τ) ≤ 14000) :
    ValidIso psi 15000 true k (c + τ) := by
  have h1 := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega) hτ hg hc
    (by simpa [linIso, rot] using hsum)
  simpa [linIso, rot] using h1

lemma ValidIso.add_nat_smul_glide {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c v : Lat}
    (hg : ValidIso psi 15000 true k c) (hv : ValidIso psi 15000 false 0 v)
    (hbc : hexNorm c ≤ 14000) (hbv : hexNorm v ≤ 14000) :
    ∀ n : ℕ, hexNorm (c + smulLat (n : ℤ) v) ≤ 14000 →
      ValidIso psi 15000 true k (c + smulLat (n : ℤ) v) := by
  intro n
  have hstep : ∀ j ≤ n, hexNorm (c + smulLat (n : ℤ) v) ≤ 14000 →
      ValidIso psi 15000 true k (c + smulLat (j : ℤ) v) := by
    intro j
    induction j with
    | zero => intro _ _; simpa [smulLat_zero] using hg
    | succ j ih =>
      intro hle hbn
      have hprev := ih (by omega) hbn
      have hprev_bn : hexNorm (c + smulLat (j : ℤ) v) ≤ 14000 := by
        have := hexNorm_add_smul_le c v (by omega : j ≤ n)
        change hexNorm (c + smulLat (j : ℤ) v) ≤
          max (hexNorm c) (hexNorm (c + smulLat (n : ℤ) v)) at this
        omega
      have hcur_bn : hexNorm (c + smulLat ((j + 1 : ℕ) : ℤ) v) ≤ 14000 := by
        have := hexNorm_add_smul_le c v hle
        change hexNorm (c + smulLat ((j + 1 : ℕ) : ℤ) v) ≤
          max (hexNorm c) (hexNorm (c + smulLat (n : ℤ) v)) at this
        omega
      have heq : c + smulLat ((j + 1 : ℕ) : ℤ) v = (c + smulLat (j : ℤ) v) + v := by
        ext <;> simp [smulLat] <;> ring
      rw [heq]
      exact ValidIso.trans_comp_glide hcov hv hprev hprev_bn (by rwa [← heq])
  exact hstep n le_rfl

lemma ValidIso.add_zsmul_glide {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c v : Lat}
    (hg : ValidIso psi 15000 true k c) (hv : ValidIso psi 15000 false 0 v)
    (hbc : hexNorm c ≤ 14000) (hbv : hexNorm v ≤ 14000)
    (z : ℤ) (hbn : hexNorm (c + smulLat z v) ≤ 14000) :
    ValidIso psi 15000 true k (c + smulLat z v) := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    exact ValidIso.add_nat_smul_glide hcov hg hv hbc hbv z hbn
  · set m : ℕ := (-z).toNat
    have hm : z = -(m : ℤ) := by omega
    rw [hm, smulLat_neg] at hbn ⊢
    exact ValidIso.add_nat_smul_glide hcov hg (ValidIso.neg_trans hcov hv hbv)
      hbc (by rw [hexNorm_neg]; exact hbv) m hbn

lemma ValidIso.glide_sq {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c : Lat} (hg : ValidIso psi 15000 true k c) (hc : hexNorm c ≤ 7000) :
    ValidIso psi 15000 false 0 (linIso true k c + c) := by
  have hsum : hexNorm (linIso true k c + c) ≤ 14000 := by
    have := hexNorm_add_le (linIso true k c) c
    rw [hexNorm_linIso] at this; omega
  have h1 := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega) hg hg (by omega) hsum
  simpa using h1

lemma ValidIso.conj_trans_by_glide {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c τ : Lat}
    (hg : ValidIso psi 15000 true k c) (hτ : ValidIso psi 15000 false 0 τ)
    (hc : hexNorm c ≤ 3500) (hτb : hexNorm τ ≤ 6500) :
    ValidIso psi 15000 false 0 (linIso true k τ) := by
  have hginv : ValidIso psi 15000 true k (-(linIso true k c)) := by
    have h1 := ValidIso.symm hcov (M := 15000) (C := 14000) (by omega) (by omega) hg (by omega)
    obtain ⟨o', k', c', _, hL, _, hv'⟩ := h1
    have heq : ∀ u, affIso o' k' c' u = affIso true k (-(linIso true k c)) u := by
      intro u
      have h2 := hL (affIso true k (-(linIso true k c)) u)
      have h3 : affIso true k c (affIso true k (-(linIso true k c)) u) = u := by
        rw [affIso_comp]
        simp only [Bool.xor_self, ↓reduceIte, sub_self, affIso, linIso, rot]
        have hrr : linIso true k (-(linIso true k c)) = -c := by
          dsimp [linIso]
          rw [rot_neg_lat, refl0_neg_lat, rot_refl0_eq, refl0_refl0, rot_rot, neg_add_cancel]
          rfl
        change u + (linIso true k (-(linIso true k c)) + c) = u
        rw [hrr, neg_add_cancel, add_zero]
      rw [h3] at h2
      exact h2
    intro u hu; rw [← heq u]; exact hv' u hu
  have hstep1 : ValidIso psi 15000 true k (-(linIso true k c) + τ) :=
    ValidIso.trans_comp_glide hcov hτ hginv
      (by rw [hexNorm_neg, hexNorm_linIso]; omega)
      (by have := hexNorm_add_le (-(linIso true k c)) τ; rw [hexNorm_neg, hexNorm_linIso] at this; omega)
  have hnorm1 : hexNorm (-(linIso true k c) + τ) ≤ 14000 := by
    have := hexNorm_add_le (-(linIso true k c)) τ
    rw [hexNorm_neg, hexNorm_linIso] at this; omega
  have hcalc : linIso true k (-(linIso true k c) + τ) + c = linIso true k τ := by
    rw [linIso_add]
    have hrr : linIso true k (-(linIso true k c)) = -c := by
      dsimp [linIso]
      rw [rot_neg_lat, refl0_neg_lat, rot_refl0_eq, refl0_refl0, rot_rot, neg_add_cancel]
      rfl
    rw [hrr]; abel
  have hstep2 := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega)
    hg hstep1 hnorm1 (by rw [hcalc, hexNorm_linIso]; omega)
  simpa [hcalc] using hstep2

lemma glide_same_dir {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k₁ k₂ : Fin 6} {c₁ c₂ : Lat}
    (hg₁ : ValidIso psi 15000 true k₁ c₁) (hg₂ : ValidIso psi 15000 true k₂ c₂)
    (hc₁ : hexNorm c₁ ≤ 3500) (hc₂ : hexNorm c₂ ≤ 7000) : k₂ = k₁ := by
  have hsum : hexNorm (linIso true k₁ c₂ + c₁) ≤ 14000 := by
    have := hexNorm_add_le (linIso true k₁ c₂) c₁; rw [hexNorm_linIso] at this; omega
  have hcomp := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega)
    hg₁ hg₂ (by omega) hsum
  simp only [Bool.xor_self, ↓reduceIte] at hcomp
  by_contra hne
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr hne
  exact no_rotation hcov (by omega) hsub (by omega) hcomp

lemma no_zero_glide {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {k : Fin 6} {c : Lat} (hg : ValidIso psi 15000 true k c) (hc : hexNorm c ≤ 14000)
    (h0 : linIso true k c + c = 0) : False := by
  apply no_pure_reflection hcov (by omega) (by omega) hg
  rw [affIso_comp]
  simp only [Bool.xor_self, ↓reduceIte, sub_self, h0]
  rfl

lemma hexNorm_of_two_fst_add_snd_eq_zero {z : Lat} (h : 2 * z.1 + z.2 = 0) :
    hexNorm z = z.2.natAbs := by
  rcases z with ⟨a, b⟩; simp only [hexNorm] at *; omega

lemma hexNorm_of_snd_eq_zero {z : Lat} (h : z.2 = 0) :
    hexNorm z = z.1.natAbs := by
  rcases z with ⟨a, b⟩; simp only [hexNorm] at *; omega

lemma zsmul_div_of_min {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {v : Lat} {m : ℕ} (hm_pos : 0 < m)
    (hm_val : ValidIso psi 15000 false 0 (smulLat (m : ℤ) v))
    (hm_bn : hexNorm (smulLat (m : ℤ) v) ≤ 14000)
    (hm_min : ∀ n : ℕ, 0 < n → n < m → ¬ValidIso psi 15000 false 0 (smulLat (n : ℤ) v))
    {N : ℤ} (hN_val : ValidIso psi 15000 false 0 (smulLat N v))
    (hN_bn : hexNorm (smulLat N v) ≤ 14000) :
    (m : ℤ) ∣ N := by
  set q : ℤ := N / (m : ℤ)
  set r : ℤ := N % (m : ℤ)
  have hdiv : N = q * (m : ℤ) + r := (Int.ediv_mul_add_emod N (m : ℤ)).symm
  have hr_nn : 0 ≤ r := Int.emod_nonneg N (by omega)
  have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos N (by omega)
  set rn : ℕ := r.toNat
  have hrn : (rn : ℤ) = r := by omega
  have hreq : smulLat (rn : ℤ) v = smulLat N v + smulLat (-q) (smulLat (m : ℤ) v) := by
    ext <;> simp [smulLat, hrn, hdiv] <;> ring
  have hrbn : hexNorm (smulLat (rn : ℤ) v) ≤ 14000 := by
    rw [hexNorm_smulLat]
    rw [hexNorm_smulLat] at hm_bn
    have : (rn : ℤ).natAbs ≤ (m : ℤ).natAbs := by omega
    exact le_trans (Nat.mul_le_mul_right _ this) hm_bn
  have hr_val : ValidIso psi 15000 false 0 (smulLat (rn : ℤ) v) := by
    rw [hreq]
    exact ValidIso.add_zsmul_trans hcov hN_val hm_val hN_bn hm_bn (-q) (by rwa [← hreq])
  have hr0 : rn = 0 := by
    by_contra hrne
    exact hm_min rn (by omega) (by omega) hr_val
  refine ⟨q, ?_⟩
  nlinarith

lemma list_range_map_chain (f : ℕ → Lat) (len : ℕ)
    (hstep : ∀ i < len, ∃ k : Fin 6, f (i + 1) = f i + dir k) :
    ((List.range (len + 1)).map f).IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact hstep i (by omega)

/-- Helper: horizontal segment `[(p0, q), (p0+1, q), ..., (p0+len, q)]`. -/
def horizSeg (p0 q : ℤ) (len : ℕ) : List Lat :=
  (List.range (len + 1)).map (fun i : ℕ => (p0 + (i : ℤ), q))

lemma horizSeg_head (p0 q : ℤ) (len : ℕ) : (horizSeg p0 q len).head? = some (p0, q) := by
  simp [horizSeg, List.range_succ_eq_map]

lemma horizSeg_last (p0 q : ℤ) (len : ℕ) :
    (horizSeg p0 q len).getLast? = some (p0 + (len : ℤ), q) := by
  rw [horizSeg, List.getLast?_map, List.getLast?_range]
  simp

lemma horizSeg_mem (p0 q : ℤ) (len : ℕ) (u : Lat) :
    u ∈ horizSeg p0 q len ↔ ∃ i ≤ len, u = (p0 + (i : ℤ), q) := by
  rw [horizSeg, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr (by omega), rfl⟩

lemma horizSeg_chain (p0 q : ℤ) (len : ℕ) :
    (horizSeg p0 q len).IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) :=
  list_range_map_chain (fun i : ℕ => (p0 + (i : ℤ), q)) len (fun i _ =>
    ⟨0, by ext <;> (simp [dir]; try omega)⟩)

/-- Type 1 canonical glide reflection elimination (`k = 0`, `b₀ ∈ {0, 1}`, `0 < 2a₀ + b₀ ≤ 6000`). -/
lemma no_glide_type1 {psi : Lat → V} (hcov : HexCov G T psi 45000)
    (hex : ∃ a b : ℤ, (b = 0 ∨ b = 1) ∧ 0 < 2 * a + b ∧ 2 * a + b ≤ 6000 ∧
      ValidIso psi 15000 true 0 (a, b)) : False := by
  classical
  let P : ℕ → Prop := fun L => 0 < L ∧ ∃ a b : ℤ, (b = 0 ∨ b = 1) ∧ 2 * a + b = (L : ℤ) ∧
    ValidIso psi 15000 true 0 (a, b)
  have hPex : ∃ L, P L := by
    obtain ⟨a, b, hb, hpos, _, hv⟩ := hex
    exact ⟨(2 * a + b).toNat, by omega, a, b, hb, by omega, hv⟩
  let L : ℕ := Nat.find hPex
  have hPL : P L := Nat.find_spec hPex
  have hLmin : ∀ L' < L, ¬P L' := fun L' hlt => Nat.find_min hPex hlt
  have hL_le : L ≤ 6000 := by
    obtain ⟨a, b, hb, hpos, hle, hv⟩ := hex
    have := Nat.find_min' hPex (m := (2 * a + b).toNat) ⟨by omega, a, b, hb, by omega, hv⟩
    omega
  obtain ⟨hL_pos, a₀, b₀, hb₀, hLab, hg₀⟩ := hPL
  have hc₀_bn : hexNorm (a₀, b₀) ≤ 3005 := by
    simp only [hexNorm]; omega
  have hsq : ValidIso psi 15000 false 0 ((L : ℤ), 0) := by
    have h1 := ValidIso.glide_sq hcov hg₀ (by omega)
    have heq : linIso true 0 (a₀, b₀) + (a₀, b₀) = ((L : ℤ), 0) := by
      ext <;> simp [linIso, refl0, rot] <;> omega
    rwa [heq] at h1
  have hL3 : 3 ≤ L := by
    have hge := trans_hexNorm_ge_three hcov (by omega) (by omega)
      (τ := ((L : ℤ), 0)) (by intro h; have := congrArg Prod.fst h; simp at this; omega) hsq
    simp only [hexNorm] at hge; omega
  -- Minimal positive horizontal period m!
  let Qm : ℕ → Prop := fun m => 0 < m ∧ ValidIso psi 15000 false 0 (smulLat (m : ℤ) (1, 0))
  have hQm_ex : ∃ m, Qm m := ⟨L, hL_pos, by simpa [smulLat] using hsq⟩
  let m : ℕ := Nat.find hQm_ex
  have hm_spec : Qm m := Nat.find_spec hQm_ex
  have hm_min : ∀ n, 0 < n → n < m → ¬ValidIso psi 15000 false 0 (smulLat (n : ℤ) (1, 0)) :=
    fun n hp hlt hv => Nat.find_min hQm_ex hlt ⟨hp, hv⟩
  have hm_le : m ≤ L := Nat.find_min' hQm_ex ⟨hL_pos, by simpa [smulLat] using hsq⟩
  have hm_bn : hexNorm (smulLat (m : ℤ) (1, 0)) ≤ 14000 := by
    simp only [smulLat, hexNorm]; omega
  have hdivL : (m : ℤ) ∣ (L : ℤ) :=
    zsmul_div_of_min hcov hm_spec.1 hm_spec.2 hm_bn hm_min
      (by simpa [smulLat] using hsq) (by simp only [smulLat, hexNorm]; omega)
  obtain ⟨kL, hkL⟩ := hdivL
  have hkL_pos : 0 < kL := by nlinarith
  have hm_eq_L : m = L := by
    by_cases hkeven : kL % 2 = 0
    · set s : ℤ := kL / 2
      have hs : kL = 2 * s := by omega
      have hbn_end : hexNorm ((a₀, b₀) + smulLat (-s) (smulLat (m : ℤ) (1, 0))) ≤ 14000 := by
        simp only [smulLat, hexNorm, Prod.fst_add, Prod.snd_add]
        have : a₀ + -s * ((m : ℤ) * 1) = a₀ - s * (m : ℤ) := by ring
        have h2 : 2 * (a₀ - s * (m : ℤ)) + b₀ = 0 := by nlinarith
        omega
      have hpure := ValidIso.add_zsmul_glide hcov hg₀ hm_spec.2 (by omega) hm_bn (-s) hbn_end
      exfalso
      apply no_zero_glide hcov hpure hbn_end
      ext <;> simp [linIso, refl0, rot, smulLat] <;> nlinarith
    · by_cases hk1 : kL = 1
      · nlinarith
      · have hk3 : 3 ≤ kL := by omega
        have h2m_lt : 2 * m < L := by
          have : (2 : ℤ) * (m : ℤ) < (L : ℤ) := by nlinarith [hm_spec.1]
          omega
        have hbn_sh : hexNorm ((a₀, b₀) + smulLat (-1) (smulLat (m : ℤ) (1, 0))) ≤ 14000 := by
          simp only [smulLat, hexNorm, Prod.fst_add, Prod.snd_add]; omega
        have hsh := ValidIso.add_zsmul_glide hcov hg₀ hm_spec.2 (by omega) hm_bn (-1) hbn_sh
        have heq_sh : (a₀, b₀) + smulLat (-1) (smulLat (m : ℤ) (1, 0)) = (a₀ - (m : ℤ), b₀) := by
          ext <;> simp [smulLat] <;> ring
        rw [heq_sh] at hsh
        exfalso
        apply hLmin (L - 2 * m) (by omega)
        refine ⟨by omega, a₀ - (m : ℤ), b₀, hb₀, ?_, hsh⟩
        omega
  -- Perpendicular gap lemma: EVERY translation τ with hexNorm τ ≤ 6500 has τ.2 = 0 ∨ 4 ≤ τ.2.natAbs!
  have hperp : ∀ τ : Lat, hexNorm τ ≤ 6500 → ValidIso psi 15000 false 0 τ →
      τ.2 = 0 ∨ 4 ≤ τ.2.natAbs := by
    intro τ hτb hτv
    have hconj := ValidIso.conj_trans_by_glide hcov hg₀ hτv (by omega) hτb
    have hsum_bn : hexNorm (τ + linIso true 0 τ) ≤ 14000 := by
      have := hexNorm_add_le τ (linIso true 0 τ); rw [hexNorm_linIso] at this; omega
    have hsum_v := ValidIso.add_trans hcov hτv hconj (by rw [hexNorm_linIso]; omega) hsum_bn
    have hsum_eq : τ + linIso true 0 τ = smulLat (2 * τ.1 + τ.2) (1, 0) := by
      rcases τ with ⟨t1, t2⟩; ext <;> simp [linIso, refl0, rot, smulLat] <;> ring
    rw [hsum_eq] at hsum_v hsum_bn
    have hdiv := zsmul_div_of_min hcov hm_spec.1 hm_spec.2 hm_bn hm_min hsum_v hsum_bn
    obtain ⟨r, hr⟩ := hdiv
    rw [hm_eq_L] at hr
    have hreven : r % 2 = 0 := by
      by_contra hrodd
      set s : ℤ := (1 + r) / 2
      have hs : 1 + r = 2 * s := by omega
      have htg_bn : hexNorm ((a₀, b₀) + τ) ≤ 14000 := by
        have := hexNorm_add_le (a₀, b₀) τ; omega
      have htg := ValidIso.trans_comp_glide hcov hτv hg₀ (by omega) htg_bn
      have hL_v : ValidIso psi 15000 false 0 (smulLat (L : ℤ) (1, 0)) := by
        simpa [hm_eq_L] using hm_spec.2
      have hL_bn : hexNorm (smulLat (L : ℤ) (1, 0)) ≤ 14000 := by
        simpa [hm_eq_L] using hm_bn
      set z := (a₀, b₀) + τ + smulLat (-s) (smulLat (L : ℤ) (1, 0))
      have hz_zero : 2 * z.1 + z.2 = 0 := by
        simp only [z, smulLat, Prod.fst_add, Prod.snd_add]; nlinarith
      have hz2 : z.2 = b₀ + τ.2 := by simp [z, smulLat]
      have hend_bn : hexNorm z ≤ 14000 := by
        rw [hexNorm_of_two_fst_add_snd_eq_zero hz_zero, hz2]
        have hτ2 : τ.2.natAbs ≤ 6500 := (snd_abs_le_hexNorm τ).trans hτb
        omega
      have hpure := ValidIso.add_zsmul_glide hcov htg hL_v htg_bn hL_bn (-s) hend_bn
      apply no_zero_glide hcov hpure hend_bn
      change (z.1 + z.2 + z.1, -z.2 + z.2) = (0, 0)
      ext <;> (dsimp; omega)
    set s : ℤ := r / 2
    have hs : r = 2 * s := by omega
    have hL_v : ValidIso psi 15000 false 0 (smulLat (L : ℤ) (1, 0)) := by
      simpa [hm_eq_L] using hm_spec.2
    have hL_bn : hexNorm (smulLat (L : ℤ) (1, 0)) ≤ 14000 := by
      simpa [hm_eq_L] using hm_bn
    set z := τ + smulLat (-s) (smulLat (L : ℤ) (1, 0))
    have hz_zero : 2 * z.1 + z.2 = 0 := by
      simp only [z, smulLat, Prod.fst_add, Prod.snd_add]; nlinarith
    have hz2 : z.2 = τ.2 := by simp [z, smulLat]
    have hz_bn : hexNorm z ≤ 14000 := by
      rw [hexNorm_of_two_fst_add_snd_eq_zero hz_zero, hz2]
      have hτ2 : τ.2.natAbs ≤ 6500 := (snd_abs_le_hexNorm τ).trans hτb
      omega
    have hz_v := ValidIso.add_zsmul_trans hcov hτv hL_v (by omega) hL_bn (-s) hz_bn
    by_cases h0 : τ.2 = 0
    · left; exact h0
    · right
      have hzne : z ≠ 0 := fun h => h0 (by rw [← hz2, h]; rfl)
      have hge3 := trans_hexNorm_ge_three hcov (by omega) (by omega) hzne hz_v
      rw [hexNorm_of_two_fst_add_snd_eq_zero hz_zero, hz2] at hge3
      have heven : τ.2 % 2 = 0 := by omega
      omega
  -- Helper: any collision between u₁, u₂ (hexNorm ≤ 3100) gives either a valid translation τ = u₂ - u₁
  -- or a valid k=0 glide reflection (a', b') with (a', b') - (a₀, b₀) = τ a valid translation!
  have hcol_class : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 3100 → hexNorm u₂ ≤ 3100 →
      psi u₁ = psi u₂ →
      (ValidIso psi 15000 false 0 (u₂ - u₁) ∧ hexNorm (u₂ - u₁) ≤ 6200) ∨
      (∃ a' b' : ℤ, affIso true 0 (a', b') u₁ = u₂ ∧ ValidIso psi 15000 true 0 (a', b') ∧
        hexNorm (a', b') ≤ 6200 ∧
        ValidIso psi 15000 false 0 ((a', b') - (a₀, b₀)) ∧
        hexNorm ((a', b') - (a₀, b₀)) ≤ 9500) := by
    intro u₁ u₂ hu₁ hu₂ hcol
    obtain ⟨o, k, c, hmap, hcbn, hv⟩ :=
      collision_gives_iso hcov (M := 15000) (D := 3100) (by omega) (by omega) hu₁ hu₂ hcol
    cases o
    · have hk0 : k = 0 := by
        by_contra hne
        exact no_rotation hcov (by omega) hne (by omega) hv
      subst hk0
      have hc_eq : c = u₂ - u₁ := by
        have := hmap; dsimp [affIso, linIso, rot] at this; exact eq_sub_of_add_eq' this
      left; rw [← hc_eq]; exact ⟨hv, hcbn⟩
    · have hk0 : k = 0 := glide_same_dir hcov hg₀ hv (by omega) (by omega)
      subst hk0
      rcases c with ⟨a', b'⟩
      -- Note (a', b') - (a₀, b₀) = γ' ∘ γ₀⁻¹? Wait: γ'(γ₀⁻¹(u)) = refl0(refl0(u) - refl0(c₀)) + c' = u + (c' - c₀)!!
      have hdiff_bn : hexNorm ((a', b') - (a₀, b₀)) ≤ 9500 := by
        have := hexNorm_add_le (a', b') (-(a₀, b₀))
        rw [hexNorm_neg] at this; simpa [sub_eq_add_neg] using this.trans (by omega)
      have hginv : ValidIso psi 15000 true 0 (-(linIso true 0 (a₀, b₀))) := by
        obtain ⟨o', k', c', _, hL, _, hv'⟩ :=
          ValidIso.symm hcov (M := 15000) (C := 14000) (by omega) (by omega) hg₀ (by omega)
        have heq : ∀ u, affIso o' k' c' u = affIso true 0 (-(linIso true 0 (a₀, b₀))) u := by
          intro u
          have h2 := hL (affIso true 0 (-(linIso true 0 (a₀, b₀))) u)
          have h3 : affIso true 0 (a₀, b₀) (affIso true 0 (-(linIso true 0 (a₀, b₀))) u) = u := by
            rw [affIso_comp]
            simp only [Bool.xor_self, ↓reduceIte, sub_self, affIso, linIso, rot,
              Function.iterate_zero, id_eq]
            have hrr : refl0 (-refl0 (a₀, b₀)) = -(a₀, b₀) := by rw [refl0_neg_lat, refl0_refl0]
            change u + (refl0 (-refl0 (a₀, b₀)) + (a₀, b₀)) = u
            rw [hrr, neg_add_cancel, add_zero]
          rw [h3] at h2; exact h2
        intro u hu; rw [← heq u]; exact hv' u hu
      have hcomp_eq : linIso true 0 (-(linIso true 0 (a₀, b₀))) + (a', b') = (a', b') - (a₀, b₀) := by
        dsimp [linIso, rot]; rw [refl0_neg_lat, refl0_refl0]; ext <;> (simp; ring)
      have hdiff_v := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega)
        hv hginv (by rw [hexNorm_neg, hexNorm_linIso]; omega) (by rw [hcomp_eq]; omega)
      simp only [Bool.xor_self, ↓reduceIte, sub_self, hcomp_eq] at hdiff_v
      right
      exact ⟨a', b', hmap, hv, hcbn, hdiff_v, hdiff_bn⟩
  -- Also tighten perpendicular gap up to hexNorm ≤ 9500? Wait: check hexNorm((a', b') - (a₀, b₀))!
  -- Actually in Type 1, u₁, u₂ have |q| ≤ 2 and 0 ≤ p ≤ a₀ ≤ 3000, wait: what if (a', b') has
  -- |b' - b₀| ≤ 3? Then τ = (a', b') - (a₀, b₀) could have hexNorm ≤ 9500, and in `hperp`,
  -- τ.1 + τ.2 might reach 9500, so τ + refl0 τ could reach 19000 > 14000!
  -- WAIT A SECOND!! CHECK: in `hcol_class`, u₁ = (p₁, q₁), u₂ = (p₂, q₂) with 0 ≤ p₁, p₂ ≤ a₀ ≤ 3000, |q₁|, |q₂| ≤ 2!
  -- So a' = p₂ - p₁ - q₁ has |a'| ≤ 3002, and b' = q₁ + q₂ has |b'| ≤ 4!
  -- So a' - a₀ = p₂ - p₁ - q₁ - a₀ has |a' - a₀| ≤ 6002, and b' - b₀ has |b' - b₀| ≤ 5!
  -- So hexNorm((a', b') - (a₀, b₀)) ≤ 6007 ≤ 6500!!
  -- Even better: just compute hexNorm directly on the walk vertices (0 ≤ p ≤ a₀, 0 ≤ q ≤ 2)!
  -- Split b₀ = 0 (Type 1a) vs b₀ = 1 (Type 1b)!
  rcases hb₀ with rfl | rfl
  · -- TYPE 1a: b₀ = 0, L = 2 * a₀ ≥ 3 ⇒ a₀ ≥ 2.
    have ha₀2 : 2 ≤ a₀ := by omega
    set n₁ : ℕ := (a₀ - 2).toNat
    set n₂ : ℕ := a₀.toNat
    let l₁ : List Lat := horizSeg 1 0 n₁
    let l₂ : List Lat := horizSeg 0 1 n₂
    have h₁_head : l₁.head? = some (dir 0) := by
      simpa [l₁, dir] using horizSeg_head 1 0 n₁
    have h₁_last : l₁.getLast? = some (affIso true 0 (a₀, 0) (dir 3)) := by
      rw [horizSeg_last]
      congr 1; ext <;> (simp [affIso, linIso, refl0, rot, dir, n₁]; try omega)
    have h₂_head : l₂.head? = some (dir 1) := by
      simpa [l₂, dir] using horizSeg_head 0 1 n₂
    have h₂_last : l₂.getLast? = some (affIso true 0 (a₀, 0) (dir 5)) := by
      rw [horizSeg_last]
      congr 1; ext <;> (simp [affIso, linIso, refl0, rot, dir, n₂]; try omega)
    have h₁_ball : ∀ u ∈ l₁, hexNorm u ≤ 3100 := by
      intro u hu; rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      simp only [hexNorm]; omega
    have h₂_ball : ∀ u ∈ l₂, hexNorm u ≤ 3100 := by
      intro u hu; rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      simp only [hexNorm]; omega
    obtain ⟨w₁, hw₁⟩ := hcov.walk_of_list l₁ _ _ h₁_head h₁_last
      (fun u hu => (h₁_ball u hu).trans (by decide)) (horizSeg_chain 1 0 n₁)
    obtain ⟨w₂, hw₂⟩ := hcov.walk_of_list l₂ _ _ h₂_head h₂_last
      (fun u hu => (h₂_ball u hu).trans (by decide)) (horizSeg_chain 0 1 n₂)
    have hg3 : psi (affIso true 0 (a₀, 0) (dir 3)) = psi (dir 3) :=
      hg₀ (dir 3) (by rw [hexNorm_dir]; omega)
    have hg5 : psi (affIso true 0 (a₀, 0) (dir 5)) = psi (dir 5) :=
      hg₀ (dir 5) (by rw [hexNorm_dir]; omega)
    let wS : G.Walk (psi (0 + dir 0)) (psi (0 + dir 3)) :=
      w₁.copy (by simp) (by simpa using hg3)
    let wT : G.Walk (psi (0 + dir 1)) (psi (0 + dir 5)) :=
      w₂.copy (by simp) (by simpa using hg5)
    let S : Set V := {v | ∃ u ∈ l₁, psi u = v}
    let Tset : Set V := {v | ∃ u ∈ l₂, psi u = v}
    have h0S : psi 0 ∉ S := by
      rintro ⟨u, hu, heq⟩
      rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      rcases hcol_class 0 (1 + (i : ℤ), 0) (by rw [hexNorm_zero_val]; omega)
        (h₁_ball _ (by rw [horizSeg_mem]; exact ⟨i, hi, rfl⟩)) heq.symm with
        ⟨hτv, _⟩ | ⟨a', b', hmap, hgv, _, _, _⟩
      · have hsub : (1 + (i : ℤ), 0) - 0 = smulLat ((i + 1 : ℕ) : ℤ) (1, 0) := by
          ext <;> simp [smulLat] <;> omega
        rw [hsub] at hτv
        exact hm_min (i + 1) (by omega) (by omega) hτv
      · have hab' : a' = 1 + (i : ℤ) ∧ b' = 0 := by
          have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
          simp [affIso, linIso, refl0, rot] at h1 h2; omega
        apply hLmin (2 * (i + 1)) (by omega)
        exact ⟨by omega, a', b', Or.inl hab'.2, by omega, hgv⟩
    have h0T : psi 0 ∉ Tset := by
      rintro ⟨u, hu, heq⟩
      rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      rcases hcol_class 0 (0 + (i : ℤ), 1) (by rw [hexNorm_zero_val]; omega)
        (h₂_ball _ (by rw [horizSeg_mem]; exact ⟨i, hi, rfl⟩)) heq.symm with
        ⟨hτv, hτb⟩ | ⟨a', b', hmap, _, _, hdv, _⟩
      · have h := hperp _ (by omega) hτv; simp at h
      · have hab' : a' = (i : ℤ) ∧ b' = 1 := by
          have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
          simp [affIso, linIso, refl0, rot] at h1 h2; omega
        have hdb : hexNorm ((a', b') - (a₀, 0)) ≤ 6500 := by
          simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
        have h := hperp _ hdb hdv; simp [hab'.2] at h
    have hST : Disjoint S Tset := by
      rw [Set.disjoint_left]
      rintro v ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      rw [horizSeg_mem] at hu₁ hu₂
      obtain ⟨i₁, hi₁, rfl⟩ := hu₁
      obtain ⟨i₂, hi₂, rfl⟩ := hu₂
      rcases hcol_class _ _ (h₁_ball _ (by rw [horizSeg_mem]; exact ⟨i₁, hi₁, rfl⟩))
        (h₂_ball _ (by rw [horizSeg_mem]; exact ⟨i₂, hi₂, rfl⟩)) heq.symm with
        ⟨hτv, hτb⟩ | ⟨a', b', hmap, _, _, hdv, _⟩
      · have h := hperp _ (by omega) hτv; simp at h
      · have hab' : a' = (i₂ : ℤ) - (1 + (i₁ : ℤ)) ∧ b' = 1 := by
          have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
          simp [affIso, linIso, refl0, rot] at h1 h2; omega
        have hdb : hexNorm ((a', b') - (a₀, 0)) ≤ 6500 := by
          simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
        have h := hperp _ hdb hdv; simp [hab'.2] at h
    exact T.cross_walk (hcov.inj 0 (by rw [hexNorm_zero_val]; omega))
      (hcov.face 0 (by rw [hexNorm_zero_val]; omega))
      (i0 := 0) (i1 := 1) (i2 := 3) (i3 := 5) (by decide) (by decide) (by decide)
      h0S h0T hST wS (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₁ v hv)
      wT (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₂ v hv)
  · -- TYPE 1b: b₀ = 1, L = 2 * a₀ + 1 ≥ 3 ⇒ a₀ ≥ 1.
    have ha₀1 : 1 ≤ a₀ := by omega
    set n₁ : ℕ := (a₀ - 1).toNat
    set n₂ : ℕ := a₀.toNat
    let l₁ : List Lat := horizSeg 1 0 n₁
    let l₂ : List Lat := (0, 1) :: horizSeg 0 2 n₂
    have h₁_head : l₁.head? = some (dir 0) := by simpa [l₁, dir] using horizSeg_head 1 0 n₁
    have h₁_last : l₁.getLast? = some (affIso true 0 (a₀, 1) (dir 2)) := by
      rw [horizSeg_last]
      congr 1; ext <;> (simp [affIso, linIso, refl0, rot, dir, n₁]; try omega)
    have h₂_head : l₂.head? = some (dir 1) := rfl
    have h₂_last : l₂.getLast? = some (affIso true 0 (a₀, 1) (dir 5)) := by
      rw [show l₂ = (0, 1) :: horizSeg 0 2 n₂ from rfl, List.getLast?_cons, horizSeg_last]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      ext <;> (simp [affIso, linIso, refl0, rot, dir, n₂]; try omega)
    have h₂_chain : l₂.IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) := by
      have hne : ∃ xs, horizSeg 0 2 n₂ = (0, 2) :: xs := by
        refine ⟨(List.range n₂).map (fun i => (0 + ((i + 1 : ℕ) : ℤ), 2)), ?_⟩
        simp [horizSeg, List.range_succ_eq_map]
      obtain ⟨xs, hxs⟩ := hne
      dsimp only [l₂]
      rw [hxs, List.isChain_cons_cons]
      refine ⟨⟨1, by ext <;> simp [dir]⟩, ?_⟩
      rw [← hxs]
      exact horizSeg_chain 0 2 n₂
    have h₁_ball : ∀ u ∈ l₁, hexNorm u ≤ 3100 := by
      intro u hu; rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      simp only [hexNorm]; omega
    have h₂_ball : ∀ u ∈ l₂, hexNorm u ≤ 3100 := by
      intro u hu
      simp only [l₂, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · simp [hexNorm]
      · rw [horizSeg_mem] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
        simp only [hexNorm]; omega
    obtain ⟨w₁, hw₁⟩ := hcov.walk_of_list l₁ _ _ h₁_head h₁_last
      (fun u hu => (h₁_ball u hu).trans (by decide)) (horizSeg_chain 1 0 n₁)
    obtain ⟨w₂, hw₂⟩ := hcov.walk_of_list l₂ _ _ h₂_head h₂_last
      (fun u hu => (h₂_ball u hu).trans (by decide)) h₂_chain
    have hg2 : psi (affIso true 0 (a₀, 1) (dir 2)) = psi (dir 2) :=
      hg₀ (dir 2) (by rw [hexNorm_dir]; omega)
    have hg5 : psi (affIso true 0 (a₀, 1) (dir 5)) = psi (dir 5) :=
      hg₀ (dir 5) (by rw [hexNorm_dir]; omega)
    let wS : G.Walk (psi (0 + dir 0)) (psi (0 + dir 2)) :=
      w₁.copy (by simp) (by simpa using hg2)
    let wT : G.Walk (psi (0 + dir 1)) (psi (0 + dir 5)) :=
      w₂.copy (by simp) (by simpa using hg5)
    let S : Set V := {v | ∃ u ∈ l₁, psi u = v}
    let Tset : Set V := {v | ∃ u ∈ l₂, psi u = v}
    have h0S : psi 0 ∉ S := by
      rintro ⟨u, hu, heq⟩
      rw [horizSeg_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
      rcases hcol_class 0 (1 + (i : ℤ), 0) (by rw [hexNorm_zero_val]; omega)
        (h₁_ball _ (by rw [horizSeg_mem]; exact ⟨i, hi, rfl⟩)) heq.symm with
        ⟨hτv, _⟩ | ⟨a', b', hmap, _, _, hdv, _⟩
      · have hsub : (1 + (i : ℤ), 0) - 0 = smulLat ((i + 1 : ℕ) : ℤ) (1, 0) := by
          ext <;> simp [smulLat] <;> omega
        rw [hsub] at hτv
        exact hm_min (i + 1) (by omega) (by omega) hτv
      · have hab' : a' = 1 + (i : ℤ) ∧ b' = 0 := by
          have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
          simp [affIso, linIso, refl0, rot] at h1 h2; omega
        have hdb : hexNorm ((a', b') - (a₀, 1)) ≤ 6500 := by
          simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
        have h := hperp _ hdb hdv; simp [hab'.2] at h
    have h0T : psi 0 ∉ Tset := by
      rintro ⟨u, hu, heq⟩
      simp only [l₂, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · have hadj := hcov.adj_dir (u := 0) (by rw [hexNorm_zero_val]; omega) 1
        simp only [zero_add, dir] at hadj
        rw [heq] at hadj; exact G.ne_of_adj hadj rfl
      · rw [horizSeg_mem] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
        rcases hcol_class 0 (0 + (i : ℤ), 2) (by rw [hexNorm_zero_val]; omega)
          (h₂_ball _ (by simp only [l₂, List.mem_cons]; right; rw [horizSeg_mem]; exact ⟨i, hi, rfl⟩))
          heq.symm with ⟨hτv, hτb⟩ | ⟨a', b', hmap, _, _, hdv, _⟩
        · have h := hperp _ (by omega) hτv; simp at h
        · have hab' : a' = (i : ℤ) ∧ b' = 2 := by
            have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
            simp [affIso, linIso, refl0, rot] at h1 h2; omega
          have hdb : hexNorm ((a', b') - (a₀, 1)) ≤ 6500 := by
            simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
          have h := hperp _ hdb hdv; simp [hab'.2] at h
    have hST : Disjoint S Tset := by
      rw [Set.disjoint_left]
      rintro v ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      rw [horizSeg_mem] at hu₁; obtain ⟨i₁, hi₁, rfl⟩ := hu₁
      simp only [l₂, List.mem_cons] at hu₂
      rcases hu₂ with rfl | hu₂'
      · rcases hcol_class (1 + (i₁ : ℤ), 0) (0, 1)
          (h₁_ball _ (by rw [horizSeg_mem]; exact ⟨i₁, hi₁, rfl⟩))
          (by simp [hexNorm]) heq.symm with ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, _, _, _⟩
        · have h := hperp _ (by omega) hτv; simp at h
        · have hab' : a' = -(1 + (i₁ : ℤ)) ∧ b' = 1 := by
            have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
            simp [affIso, linIso, refl0, rot] at h1 h2; omega
          -- Flip sign by taking inverse of (a', b')? No: refl0((a', 1)) has glide length -(2*i₁ + 1)!
          -- Wait: (a', 1) has 2*a' + 1 = -(2*i₁ + 1) ∈ [-(2*a₀ - 1), -1]!
          -- Compose with (L, 0) = (2*a₀ + 1, 0): new a'' = a' + L has 2*a'' + 1 = 2*a' + 1 + 2*L? NO:
          -- (a', 1) composed with (L, 0) changes 2*a' + 1 by +2*L (too big!).
          -- INSTEAD: take INVERSE of γ' = (true, 0, (a', 1))!!
          -- What is γ'⁻¹(p, q)?!
          -- γ'(p, q) = (p + q + a', -q + 1), so γ'⁻¹(p, q) = (p + q - a' - 1, -q + 1)!!
          -- ITS b-VALUE IS STILL 1, AND ITS GLIDE LENGTH IS 2*(-a' - 1) + 1 = -(2*a' + 1) = 2*i₁ + 1!!
          -- AND 0 < 2*i₁ + 1 ≤ 2*(a₀ - 1) + 1 = 2*a₀ - 1 < 2*a₀ + 1 = L!!
          have hginv : ValidIso psi 15000 true 0 (-a' - 1, 1) := by
            obtain ⟨o', k', c', _, hL, _, hv'⟩ :=
              ValidIso.symm hcov (M := 15000) (C := 14000) (by omega) (by omega) hgv
                (by simp only [hexNorm]; omega)
            have heq' : ∀ u, affIso o' k' c' u = affIso true 0 (-a' - 1, 1) u := by
              intro u
              have h2 := hL (affIso true 0 (-a' - 1, 1) u)
              have h3 : affIso true 0 (a', b') (affIso true 0 (-a' - 1, 1) u) = u := by
                rcases u with ⟨p, q⟩
                ext <;> simp [affIso, linIso, refl0, rot, hab'.2] <;> ring
              rw [h3] at h2; exact h2
            intro u hu; rw [← heq' u]; exact hv' u hu
          apply hLmin (2 * i₁ + 1) (by omega)
          exact ⟨by omega, -a' - 1, 1, Or.inr rfl, by omega, hginv⟩
      · rw [horizSeg_mem] at hu₂'; obtain ⟨i₂, hi₂, rfl⟩ := hu₂'
        rcases hcol_class (1 + (i₁ : ℤ), 0) (0 + (i₂ : ℤ), 2)
          (h₁_ball _ (by rw [horizSeg_mem]; exact ⟨i₁, hi₁, rfl⟩))
          (h₂_ball _ (by simp only [l₂, List.mem_cons]; right; rw [horizSeg_mem]; exact ⟨i₂, hi₂, rfl⟩))
          heq.symm with ⟨hτv, hτb⟩ | ⟨a', b', hmap, _, _, hdv, _⟩
        · have h := hperp _ (by omega) hτv; simp at h
        · have hab' : a' = (i₂ : ℤ) - (1 + (i₁ : ℤ)) ∧ b' = 2 := by
            have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
            simp [affIso, linIso, refl0, rot] at h1 h2; omega
          have hdb : hexNorm ((a', b') - (a₀, 1)) ≤ 6500 := by
            simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
          have h := hperp _ hdb hdv; simp [hab'.2] at h
    exact T.cross_walk (hcov.inj 0 (by rw [hexNorm_zero_val]; omega))
      (hcov.face 0 (by rw [hexNorm_zero_val]; omega))
      (i0 := 0) (i1 := 1) (i2 := 2) (i3 := 5) (by decide) (by decide) (by decide)
      h0S h0T hST wS (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₁ v hv)
      wT (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₂ v hv)

/-- Zigzag walk along `f = 2p + q` for Type 2:
    `zigStart (p0, q0) n` alternates `+dir 1` (if start_f_even) or `+dir 2` (if start_f_odd).
    Concretely:
    - `zigA n`: length `2*n + 1` vertices starting at `(0, 1)` [f=1]:
        `idx 2j = (-j, 2j+1)` [f=1], `idx 2j+1 = (-j-1, 2j+2)` [f=0].
    - `zigB n`: length `2*n + 1` vertices starting at `(1, 0)` [f=2]:
        `idx 2j = (1-j, 2j)` [f=2], `idx 2j+1 = (1-j, 2j+1)` [f=3]. -/
def zigPt1 (i : ℕ) : Lat := (-(((i + 1) / 2 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ))
def zigPt2 (i : ℕ) : Lat := (1 - ((i / 2 : ℕ) : ℤ), (i : ℤ))

def zigList1 (len : ℕ) : List Lat := (List.range (len + 1)).map zigPt1
def zigList2 (len : ℕ) : List Lat := (List.range (len + 1)).map zigPt2

lemma zigList1_head (len : ℕ) : (zigList1 len).head? = some (dir 1) := by
  simp [zigList1, List.range_succ_eq_map, zigPt1, dir]

lemma zigList1_last (len : ℕ) : (zigList1 len).getLast? = some (zigPt1 len) := by
  rw [zigList1, List.getLast?_map, List.getLast?_range]
  simp

lemma zigList1_mem (len : ℕ) (u : Lat) : u ∈ zigList1 len ↔ ∃ i ≤ len, u = zigPt1 i := by
  rw [zigList1, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr (by omega), rfl⟩

lemma zigList1_chain (len : ℕ) :
    (zigList1 len).IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) :=
  list_range_map_chain zigPt1 len (fun i _ => by
    by_cases he : i % 2 = 0
    · exact ⟨2, by ext <;> (simp [zigPt1, dir]; try omega)⟩
    · exact ⟨1, by ext <;> (simp [zigPt1, dir]; try omega)⟩)

lemma zigList2_head (len : ℕ) : (zigList2 len).head? = some (dir 0) := by
  simp [zigList2, List.range_succ_eq_map, zigPt2, dir]

lemma zigList2_last (len : ℕ) : (zigList2 len).getLast? = some (zigPt2 len) := by
  rw [zigList2, List.getLast?_map, List.getLast?_range]
  simp

lemma zigList2_mem (len : ℕ) (u : Lat) : u ∈ zigList2 len ↔ ∃ i ≤ len, u = zigPt2 i := by
  rw [zigList2, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr (by omega), rfl⟩

lemma zigList2_chain (len : ℕ) :
    (zigList2 len).IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) :=
  list_range_map_chain zigPt2 len (fun i _ => by
    by_cases he : i % 2 = 0
    · exact ⟨1, by ext <;> (simp [zigPt2, dir]; try omega)⟩
    · exact ⟨2, by ext <;> (simp [zigPt2, dir]; try omega)⟩)

lemma linIso_true3 (u : Lat) : linIso true 3 u = (-u.1 - u.2, u.2) := by
  rcases u with ⟨p, q⟩; ext <;> (simp [linIso, refl0, rot, rot1]; try ring)

lemma glide_type2_diff_bn {a₀ : ℤ} {b₀ : ℕ} (hb₀ : b₀ ≤ 2000)
    (hab₀ : 2 * a₀ + (b₀ : ℤ) = 0 ∨ 2 * a₀ + (b₀ : ℤ) = 1)
    {u₁ u₂ : Lat} {a' b' : ℤ}
    (h1a : 0 ≤ u₁.2) (h1b : u₁.2 ≤ (b₀ : ℤ)) (h1f : (2 * u₁.1 + u₁.2).natAbs ≤ 3)
    (h2a : 0 ≤ u₂.2) (h2b : u₂.2 ≤ (b₀ : ℤ)) (h2f : (2 * u₂.1 + u₂.2).natAbs ≤ 3)
    (hmap : affIso true 3 (a', b') u₁ = u₂) :
    hexNorm ((a', b') - (a₀, (b₀ : ℤ))) ≤ 4500 ∧
    2 * ((a', b') - (a₀, (b₀ : ℤ))).1 + ((a', b') - (a₀, (b₀ : ℤ))).2 =
      (2 * u₁.1 + u₁.2) + (2 * u₂.1 + u₂.2) - (2 * a₀ + (b₀ : ℤ)) ∧
    b' = u₂.2 - u₁.2 := by
  dsimp [affIso] at hmap; rw [linIso_true3] at hmap
  have hfst := congrArg Prod.fst hmap; have hsnd := congrArg Prod.snd hmap
  simp only [Prod.fst_add, Prod.snd_add] at hfst hsnd
  refine ⟨?_, ?_, by omega⟩
  · simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
  · simp only [Prod.fst_sub, Prod.snd_sub]; omega

lemma no_glide_type2a {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {a₀ : ℤ} {b₀ : ℕ} (hb₀_le : b₀ ≤ 2000) (hb₀_ge2 : 2 ≤ b₀) (hab0 : 2 * a₀ + (b₀ : ℤ) = 0)
    (hg₀ : ValidIso psi 15000 true 3 (a₀, (b₀ : ℤ)))
    (hbmin : ∀ B' < b₀, ¬(0 < B' ∧ ∃ a : ℤ, (2 * a + (B' : ℤ) = 0 ∨ 2 * a + (B' : ℤ) = 1) ∧
      ValidIso psi 15000 true 3 (a, (B' : ℤ))))
    (hm_min : ∀ n, 0 < n → n < b₀ → ¬ValidIso psi 15000 false 0 (smulLat (n : ℤ) (-1, 2)))
    (hperp : ∀ τ : Lat, hexNorm τ ≤ 4500 → ValidIso psi 15000 false 0 τ →
      2 * τ.1 + τ.2 = 0 ∨ 6 ≤ (2 * τ.1 + τ.2).natAbs)
    (hcol_class : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 2005 → hexNorm u₂ ≤ 2005 →
      psi u₁ = psi u₂ →
      (ValidIso psi 15000 false 0 (u₂ - u₁) ∧ hexNorm (u₂ - u₁) ≤ 4010) ∨
      (∃ a' b' : ℤ, affIso true 3 (a', b') u₁ = u₂ ∧ ValidIso psi 15000 true 3 (a', b') ∧
        hexNorm (a', b') ≤ 4010))
    (hglide_diff : ∀ (a' b' : ℤ), ValidIso psi 15000 true 3 (a', b') →
      hexNorm (a', b') ≤ 4010 → hexNorm ((a', b') - (a₀, (b₀ : ℤ))) ≤ 6500 →
      ValidIso psi 15000 false 0 ((a', b') - (a₀, (b₀ : ℤ)))) : False := by
  let l₁ : List Lat := zigList1 (b₀ - 2)
  let l₂ : List Lat := zigList2 b₀
  have h₁_head : l₁.head? = some (dir 1) := zigList1_head (b₀ - 2)
  have h₁_last : l₁.getLast? = some (affIso true 3 (a₀, (b₀ : ℤ)) (dir 4)) := by
    rw [zigList1_last]
    congr 1; dsimp [affIso]; rw [linIso_true3]
    ext <;> (simp [zigPt1, dir]; try omega)
  have h₂_head : l₂.head? = some (dir 0) := zigList2_head b₀
  have h₂_last : l₂.getLast? = some (affIso true 3 (a₀, (b₀ : ℤ)) (dir 3)) := by
    rw [zigList2_last]
    congr 1; dsimp [affIso]; rw [linIso_true3]
    ext <;> (simp [zigPt2, dir]; try omega)
  have h₁_prop : ∀ u ∈ l₁, hexNorm u ≤ 2005 ∧ 1 ≤ u.2 ∧ u.2 ≤ (b₀ : ℤ) - 1 ∧
      (2 * u.1 + u.2 = 0 ∨ 2 * u.1 + u.2 = 1) := by
    intro u hu; rw [zigList1_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
    simp only [zigPt1, hexNorm]; omega
  have h₂_prop : ∀ u ∈ l₂, hexNorm u ≤ 2005 ∧ 0 ≤ u.2 ∧ u.2 ≤ (b₀ : ℤ) ∧
      (2 * u.1 + u.2 = 2 ∨ 2 * u.1 + u.2 = 3) := by
    intro u hu; rw [zigList2_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
    simp only [zigPt2, hexNorm]; omega
  obtain ⟨w₁, hw₁⟩ := hcov.walk_of_list l₁ _ _ h₁_head h₁_last
    (fun u hu => (h₁_prop u hu).1.trans (by decide)) (zigList1_chain (b₀ - 2))
  obtain ⟨w₂, hw₂⟩ := hcov.walk_of_list l₂ _ _ h₂_head h₂_last
    (fun u hu => (h₂_prop u hu).1.trans (by decide)) (zigList2_chain b₀)
  have hg4 : psi (affIso true 3 (a₀, (b₀ : ℤ)) (dir 4)) = psi (dir 4) :=
    hg₀ (dir 4) (by rw [hexNorm_dir]; omega)
  have hg3 : psi (affIso true 3 (a₀, (b₀ : ℤ)) (dir 3)) = psi (dir 3) :=
    hg₀ (dir 3) (by rw [hexNorm_dir]; omega)
  let wS : G.Walk (psi (0 + dir 0)) (psi (0 + dir 3)) :=
    w₂.copy (by simp) (by simpa using hg3)
  let wT : G.Walk (psi (0 + dir 1)) (psi (0 + dir 4)) :=
    w₁.copy (by simp) (by simpa using hg4)
  let S : Set V := {v | ∃ u ∈ l₂, psi u = v}
  let Tset : Set V := {v | ∃ u ∈ l₁, psi u = v}
  have h0S : psi 0 ∉ S := by
    rintro ⟨u, hu, heq⟩
    obtain ⟨hubn, hu2a, hu2b, huf⟩ := h₂_prop u hu
    rcases hcol_class 0 u (by rw [hexNorm_zero_val]; omega) hubn heq.symm with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      rw [sub_zero] at hp; omega
    · obtain ⟨hdbn, hdf, _⟩ := glide_type2_diff_bn hb₀_le (Or.inl hab0)
        (by simp) (by simp) (by simp) hu2a hu2b (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hdf
      rw [hdf] at hp; omega
  have h0T : psi 0 ∉ Tset := by
    rintro ⟨u, hu, heq⟩
    obtain ⟨hubn, hu2a, hu2b, huf⟩ := h₁_prop u hu
    rcases hcol_class 0 u (by rw [hexNorm_zero_val]; omega) hubn heq.symm with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      rw [sub_zero] at hp
      have hf0 : 2 * u.1 + u.2 = 0 := by omega
      have ht_eq : u - 0 = smulLat ((u.2 / 2).toNat : ℤ) (-1, 2) := by
        rw [sub_zero]; ext <;> (simp [smulLat]; omega)
      rw [ht_eq] at hτv
      exact hm_min (u.2 / 2).toNat (by omega) (by omega) hτv
    · obtain ⟨hdbn, hdf, hb'⟩ := glide_type2_diff_bn hb₀_le (Or.inl hab0)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hdf
      rw [hdf] at hp
      have hf0 : 2 * u.1 + u.2 = 0 := by omega
      have hb'_eq : b' = u.2 := by simpa using hb'
      have hab' : 2 * a' + b' = 0 := by
        dsimp [affIso] at hmap; rw [linIso_true3] at hmap
        have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
        simp at h1 h2; omega
      apply hbmin b'.toNat (by omega)
      refine ⟨by omega, a', Or.inl (by omega), ?_⟩
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ b')] using hgv
  have hST : Disjoint S Tset := by
    rw [Set.disjoint_left]
    rintro v ⟨u₂, hu₂, rfl⟩ ⟨u₁, hu₁, heq⟩
    obtain ⟨hu1bn, hu1a, hu1b, hu1f⟩ := h₁_prop u₁ hu₁
    obtain ⟨hu2bn, hu2a, hu2b, hu2f⟩ := h₂_prop u₂ hu₂
    rcases hcol_class u₁ u₂ hu1bn hu2bn heq with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      simp only [Prod.fst_sub, Prod.snd_sub] at hp; omega
    · obtain ⟨hdbn, hdf, _⟩ := glide_type2_diff_bn hb₀_le (Or.inl hab0)
        (by omega) (by omega) (by omega) hu2a hu2b (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      rw [hdf] at hp; omega
  exact T.cross_walk (hcov.inj 0 (by rw [hexNorm_zero_val]; omega))
    (hcov.face 0 (by rw [hexNorm_zero_val]; omega))
    (i0 := 0) (i1 := 1) (i2 := 3) (i3 := 4) (by decide) (by decide) (by decide)
    h0S h0T hST wS (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₂ v hv)
    wT (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₁ v hv)

lemma no_glide_type2b {psi : Lat → V} (hcov : HexCov G T psi 45000)
    {a₀ : ℤ} {b₀ : ℕ} (hb₀_le : b₀ ≤ 2000) (hb₀_ge3 : 3 ≤ b₀) (hab1 : 2 * a₀ + (b₀ : ℤ) = 1)
    (hg₀ : ValidIso psi 15000 true 3 (a₀, (b₀ : ℤ)))
    (hbmin : ∀ B' < b₀, ¬(0 < B' ∧ ∃ a : ℤ, (2 * a + (B' : ℤ) = 0 ∨ 2 * a + (B' : ℤ) = 1) ∧
      ValidIso psi 15000 true 3 (a, (B' : ℤ))))
    (hm_min : ∀ n, 0 < n → n < b₀ → ¬ValidIso psi 15000 false 0 (smulLat (n : ℤ) (-1, 2)))
    (hperp : ∀ τ : Lat, hexNorm τ ≤ 4500 → ValidIso psi 15000 false 0 τ →
      2 * τ.1 + τ.2 = 0 ∨ 6 ≤ (2 * τ.1 + τ.2).natAbs)
    (hcol_class : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 2005 → hexNorm u₂ ≤ 2005 →
      psi u₁ = psi u₂ →
      (ValidIso psi 15000 false 0 (u₂ - u₁) ∧ hexNorm (u₂ - u₁) ≤ 4010) ∨
      (∃ a' b' : ℤ, affIso true 3 (a', b') u₁ = u₂ ∧ ValidIso psi 15000 true 3 (a', b') ∧
        hexNorm (a', b') ≤ 4010))
    (hglide_diff : ∀ (a' b' : ℤ), ValidIso psi 15000 true 3 (a', b') →
      hexNorm (a', b') ≤ 4010 → hexNorm ((a', b') - (a₀, (b₀ : ℤ))) ≤ 6500 →
      ValidIso psi 15000 false 0 ((a', b') - (a₀, (b₀ : ℤ)))) : False := by
  let l₁ : List Lat := zigList1 (b₀ - 2)
  let l₂ : List Lat := zigList2 (b₀ - 1)
  have h₁_head : l₁.head? = some (dir 1) := zigList1_head (b₀ - 2)
  have h₁_last : l₁.getLast? = some (affIso true 3 (a₀, (b₀ : ℤ)) (dir 5)) := by
    rw [zigList1_last]
    congr 1; dsimp [affIso]; rw [linIso_true3]
    ext <;> (simp [zigPt1, dir]; try omega)
  have h₂_head : l₂.head? = some (dir 0) := zigList2_head (b₀ - 1)
  have h₂_last : l₂.getLast? = some (affIso true 3 (a₀, (b₀ : ℤ)) (dir 4)) := by
    rw [zigList2_last]
    congr 1; dsimp [affIso]; rw [linIso_true3]
    ext <;> (simp [zigPt2, dir]; try omega)
  have h₁_prop : ∀ u ∈ l₁, hexNorm u ≤ 2005 ∧ 1 ≤ u.2 ∧ u.2 ≤ (b₀ : ℤ) - 1 ∧
      (2 * u.1 + u.2 = 0 ∨ 2 * u.1 + u.2 = 1) := by
    intro u hu; rw [zigList1_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
    simp only [zigPt1, hexNorm]; omega
  have h₂_prop : ∀ u ∈ l₂, hexNorm u ≤ 2005 ∧ 0 ≤ u.2 ∧ u.2 ≤ (b₀ : ℤ) - 1 ∧
      (2 * u.1 + u.2 = 2 ∨ 2 * u.1 + u.2 = 3) := by
    intro u hu; rw [zigList2_mem] at hu; obtain ⟨i, hi, rfl⟩ := hu
    simp only [zigPt2, hexNorm]; omega
  obtain ⟨w₁, hw₁⟩ := hcov.walk_of_list l₁ _ _ h₁_head h₁_last
    (fun u hu => (h₁_prop u hu).1.trans (by decide)) (zigList1_chain (b₀ - 2))
  obtain ⟨w₂, hw₂⟩ := hcov.walk_of_list l₂ _ _ h₂_head h₂_last
    (fun u hu => (h₂_prop u hu).1.trans (by decide)) (zigList2_chain (b₀ - 1))
  have hg5 : psi (affIso true 3 (a₀, (b₀ : ℤ)) (dir 5)) = psi (dir 5) :=
    hg₀ (dir 5) (by rw [hexNorm_dir]; omega)
  have hg4 : psi (affIso true 3 (a₀, (b₀ : ℤ)) (dir 4)) = psi (dir 4) :=
    hg₀ (dir 4) (by rw [hexNorm_dir]; omega)
  let wS : G.Walk (psi (0 + dir 0)) (psi (0 + dir 4)) :=
    w₂.copy (by simp) (by simpa using hg4)
  let wT : G.Walk (psi (0 + dir 1)) (psi (0 + dir 5)) :=
    w₁.copy (by simp) (by simpa using hg5)
  let S : Set V := {v | ∃ u ∈ l₂, psi u = v}
  let Tset : Set V := {v | ∃ u ∈ l₁, psi u = v}
  have h0S : psi 0 ∉ S := by
    rintro ⟨u, hu, heq⟩
    obtain ⟨hubn, hu2a, hu2b, huf⟩ := h₂_prop u hu
    rcases hcol_class 0 u (by rw [hexNorm_zero_val]; omega) hubn heq.symm with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      rw [sub_zero] at hp; omega
    · obtain ⟨hdbn, hdf, _⟩ := glide_type2_diff_bn hb₀_le (Or.inr hab1)
        (by simp) (by simp) (by simp) hu2a (by omega) (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hdf
      rw [hdf] at hp; omega
  have h0T : psi 0 ∉ Tset := by
    rintro ⟨u, hu, heq⟩
    obtain ⟨hubn, hu2a, hu2b, huf⟩ := h₁_prop u hu
    rcases hcol_class 0 u (by rw [hexNorm_zero_val]; omega) hubn heq.symm with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      rw [sub_zero] at hp
      have hf0 : 2 * u.1 + u.2 = 0 := by omega
      have ht_eq : u - 0 = smulLat ((u.2 / 2).toNat : ℤ) (-1, 2) := by
        rw [sub_zero]; ext <;> (simp [smulLat]; omega)
      rw [ht_eq] at hτv
      exact hm_min (u.2 / 2).toNat (by omega) (by omega) hτv
    · obtain ⟨hdbn, hdf, hb'⟩ := glide_type2_diff_bn hb₀_le (Or.inr hab1)
        (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at hdf
      rw [hdf] at hp
      have hf1 : 2 * u.1 + u.2 = 1 := by omega
      have hb'_eq : b' = u.2 := by simpa using hb'
      have hab' : 2 * a' + b' = 1 := by
        dsimp [affIso] at hmap; rw [linIso_true3] at hmap
        have h1 := congrArg Prod.fst hmap; have h2 := congrArg Prod.snd hmap
        simp at h1 h2; omega
      apply hbmin b'.toNat (by omega)
      refine ⟨by omega, a', Or.inr (by omega), ?_⟩
      simpa [Int.toNat_of_nonneg (by omega : 0 ≤ b')] using hgv
  have hST : Disjoint S Tset := by
    rw [Set.disjoint_left]
    rintro v ⟨u₂, hu₂, rfl⟩ ⟨u₁, hu₁, heq⟩
    obtain ⟨hu1bn, hu1a, hu1b, hu1f⟩ := h₁_prop u₁ hu₁
    obtain ⟨hu2bn, hu2a, hu2b, hu2f⟩ := h₂_prop u₂ hu₂
    rcases hcol_class u₁ u₂ hu1bn hu2bn heq with
      ⟨hτv, hτb⟩ | ⟨a', b', hmap, hgv, hcbn⟩
    · have hp := hperp _ (by omega) hτv
      simp only [Prod.fst_sub, Prod.snd_sub] at hp; omega
    · obtain ⟨hdbn, hdf, _⟩ := glide_type2_diff_bn hb₀_le (Or.inr hab1)
        (by omega) (by omega) (by omega) hu2a (by omega) (by omega) hmap
      have hp := hperp _ hdbn (hglide_diff a' b' hgv hcbn (by omega))
      rw [hdf] at hp; omega
  exact T.cross_walk (hcov.inj 0 (by rw [hexNorm_zero_val]; omega))
    (hcov.face 0 (by rw [hexNorm_zero_val]; omega))
    (i0 := 0) (i1 := 1) (i2 := 4) (i3 := 5) (by decide) (by decide) (by decide)
    h0S h0T hST wS (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₂ v hv)
    wT (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hw₁ v hv)

/-- Type 2 canonical glide reflection elimination (`k = 3`, `2a₀ + b₀ ∈ {0, 1}`, `0 < b₀ ≤ 2000`). -/
lemma no_glide_type2 {psi : Lat → V} (hcov : HexCov G T psi 45000)
    (hex : ∃ a b : ℤ, (2 * a + b = 0 ∨ 2 * a + b = 1) ∧ 0 < b ∧ b ≤ 2000 ∧
      ValidIso psi 15000 true 3 (a, b)) : False := by
  classical
  let P : ℕ → Prop := fun B => 0 < B ∧ ∃ a : ℤ, (2 * a + (B : ℤ) = 0 ∨ 2 * a + (B : ℤ) = 1) ∧
    ValidIso psi 15000 true 3 (a, (B : ℤ))
  have hPex : ∃ B, P B := by
    obtain ⟨a, b, hab, hpos, _, hv⟩ := hex
    exact ⟨b.toNat, by omega, a, by omega, by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ b)] using hv⟩
  let b₀ : ℕ := Nat.find hPex
  have hPb : P b₀ := Nat.find_spec hPex
  have hbmin : ∀ B' < b₀, ¬P B' := fun B' hlt => Nat.find_min hPex hlt
  have hb₀_le : b₀ ≤ 2000 := by
    obtain ⟨a, b, hab, hpos, hle, hv⟩ := hex
    have := Nat.find_min' hPex (m := b.toNat)
      ⟨by omega, a, by omega, by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ b)] using hv⟩
    omega
  obtain ⟨hb₀_pos, a₀, hab₀, hg₀⟩ := hPb
  have hc₀_bn : hexNorm (a₀, (b₀ : ℤ)) ≤ 2005 := by simp only [hexNorm]; omega
  have hsq : ValidIso psi 15000 false 0 (smulLat (b₀ : ℤ) (-1, 2)) := by
    have h1 := ValidIso.glide_sq hcov hg₀ (by omega)
    have heq : linIso true 3 (a₀, (b₀ : ℤ)) + (a₀, (b₀ : ℤ)) = smulLat (b₀ : ℤ) (-1, 2) := by
      rw [linIso_true3]; ext <;> simp [smulLat] <;> ring
    rwa [heq] at h1
  have hb₀_ge2 : 2 ≤ b₀ := by
    have hge := trans_hexNorm_ge_three hcov (by omega) (by omega)
      (τ := smulLat (b₀ : ℤ) (-1, 2))
      (by intro h; have := congrArg Prod.snd h; simp [smulLat] at this; omega) hsq
    simp only [smulLat, hexNorm] at hge; omega
  -- Minimal positive parallel period m * (-1, 2)
  let Qm : ℕ → Prop := fun m => 0 < m ∧ ValidIso psi 15000 false 0 (smulLat (m : ℤ) (-1, 2))
  have hQm_ex : ∃ m, Qm m := ⟨b₀, hb₀_pos, hsq⟩
  let m : ℕ := Nat.find hQm_ex
  have hm_spec : Qm m := Nat.find_spec hQm_ex
  have hm_min : ∀ n, 0 < n → n < m → ¬ValidIso psi 15000 false 0 (smulLat (n : ℤ) (-1, 2)) :=
    fun n hp hlt hv => Nat.find_min hQm_ex hlt ⟨hp, hv⟩
  have hm_le : m ≤ b₀ := Nat.find_min' hQm_ex ⟨hb₀_pos, hsq⟩
  have hm_bn : hexNorm (smulLat (m : ℤ) (-1, 2)) ≤ 14000 := by
    simp only [smulLat, hexNorm]; omega
  have hdivb : (m : ℤ) ∣ (b₀ : ℤ) :=
    zsmul_div_of_min hcov hm_spec.1 hm_spec.2 hm_bn hm_min hsq
      (by simp only [smulLat, hexNorm]; omega)
  obtain ⟨kb, hkb⟩ := hdivb
  have hkb_pos : 0 < kb := by nlinarith
  have hm_eq_b : m = b₀ := by
    by_cases hkeven : kb % 2 = 0
    · set s : ℤ := kb / 2
      have hs : kb = 2 * s := by omega
      have hbn_end : hexNorm ((a₀, (b₀ : ℤ)) + smulLat (-s) (smulLat (m : ℤ) (-1, 2))) ≤ 14000 := by
        simp only [smulLat, hexNorm, Prod.fst_add, Prod.snd_add]
        have h2 : (b₀ : ℤ) + -s * ((m : ℤ) * 2) = 0 := by nlinarith
        have h1 : 2 * (a₀ + -s * ((m : ℤ) * -1)) = 2 * a₀ + (b₀ : ℤ) := by nlinarith
        omega
      have hpure := ValidIso.add_zsmul_glide hcov hg₀ hm_spec.2 (by omega) hm_bn (-s) hbn_end
      exfalso
      apply no_zero_glide hcov hpure hbn_end
      rw [linIso_true3]
      ext <;> simp [smulLat] <;> nlinarith
    · by_cases hk1 : kb = 1
      · nlinarith
      · have hk3 : 3 ≤ kb := by omega
        have h2m_lt : 2 * m < b₀ := by
          have : (2 : ℤ) * (m : ℤ) < (b₀ : ℤ) := by nlinarith [hm_spec.1]
          omega
        have hbn_sh : hexNorm ((a₀, (b₀ : ℤ)) + smulLat (-1) (smulLat (m : ℤ) (-1, 2))) ≤ 14000 := by
          simp only [smulLat, hexNorm, Prod.fst_add, Prod.snd_add]; omega
        have hsh := ValidIso.add_zsmul_glide hcov hg₀ hm_spec.2 (by omega) hm_bn (-1) hbn_sh
        have heq_sh : (a₀, (b₀ : ℤ)) + smulLat (-1) (smulLat (m : ℤ) (-1, 2)) =
            (a₀ + (m : ℤ), ((b₀ - 2 * m : ℕ) : ℤ)) := by
          ext <;> (simp [smulLat]; try omega)
        rw [heq_sh] at hsh
        exfalso
        apply hbmin (b₀ - 2 * m) (by omega)
        refine ⟨by omega, a₀ + (m : ℤ), ?_, hsh⟩
        omega
  -- Perpendicular gap lemma: EVERY translation τ with hexNorm τ ≤ 4500 has 2*τ.1 + τ.2 = 0 ∨ 6 ≤ |2*τ.1 + τ.2|!
  have hperp : ∀ τ : Lat, hexNorm τ ≤ 4500 → ValidIso psi 15000 false 0 τ →
      2 * τ.1 + τ.2 = 0 ∨ 6 ≤ (2 * τ.1 + τ.2).natAbs := by
    intro τ hτb hτv
    have hconj := ValidIso.conj_trans_by_glide hcov hg₀ hτv (by omega) (by omega)
    have hsum_bn : hexNorm (τ + linIso true 3 τ) ≤ 14000 := by
      have := hexNorm_add_le τ (linIso true 3 τ); rw [hexNorm_linIso] at this; omega
    have hsum_v := ValidIso.add_trans hcov hτv hconj (by rw [hexNorm_linIso]; omega) hsum_bn
    have hsum_eq : τ + linIso true 3 τ = smulLat τ.2 (-1, 2) := by
      rw [linIso_true3]; rcases τ with ⟨t1, t2⟩; ext <;> simp [smulLat] <;> ring
    rw [hsum_eq] at hsum_v hsum_bn
    have hdiv := zsmul_div_of_min hcov hm_spec.1 hm_spec.2 hm_bn hm_min hsum_v hsum_bn
    obtain ⟨r, hr⟩ := hdiv
    rw [hm_eq_b] at hr
    have hreven : r % 2 = 0 := by
      by_contra hrodd
      set s : ℤ := (1 + r) / 2
      have hs : 1 + r = 2 * s := by omega
      have htg_bn : hexNorm ((a₀, (b₀ : ℤ)) + τ) ≤ 14000 := by
        have := hexNorm_add_le (a₀, (b₀ : ℤ)) τ; omega
      have htg := ValidIso.trans_comp_glide hcov hτv hg₀ (by omega) htg_bn
      have hb_v : ValidIso psi 15000 false 0 (smulLat (b₀ : ℤ) (-1, 2)) := by
        simpa [hm_eq_b] using hm_spec.2
      have hb_bn : hexNorm (smulLat (b₀ : ℤ) (-1, 2)) ≤ 14000 := by
        simpa [hm_eq_b] using hm_bn
      set z := (a₀, (b₀ : ℤ)) + τ + smulLat (-s) (smulLat (b₀ : ℤ) (-1, 2))
      have hz2 : z.2 = 0 := by simp only [z, smulLat, Prod.snd_add]; nlinarith
      have hz1 : 2 * z.1 = (2 * a₀ + (b₀ : ℤ)) + (2 * τ.1 + τ.2) := by
        simp only [z, smulLat, Prod.fst_add]; nlinarith
      have hz_bn : hexNorm z ≤ 14000 := by
        rw [hexNorm_of_snd_eq_zero hz2]
        have hτ1 : τ.1.natAbs ≤ 4500 := (fst_abs_le_hexNorm τ).trans hτb
        have hτ2 : τ.2.natAbs ≤ 4500 := (snd_abs_le_hexNorm τ).trans hτb
        omega
      have hpure := ValidIso.add_zsmul_glide hcov htg hb_v htg_bn hb_bn (-s) hz_bn
      apply no_zero_glide hcov hpure hz_bn
      rw [linIso_true3]
      change (-z.1 - z.2 + z.1, z.2 + z.2) = (0, 0)
      ext <;> (dsimp; omega)
    set s : ℤ := r / 2
    have hs : r = 2 * s := by omega
    have hb_v : ValidIso psi 15000 false 0 (smulLat (b₀ : ℤ) (-1, 2)) := by
      simpa [hm_eq_b] using hm_spec.2
    have hb_bn : hexNorm (smulLat (b₀ : ℤ) (-1, 2)) ≤ 14000 := by
      simpa [hm_eq_b] using hm_bn
    set z := τ + smulLat (-s) (smulLat (b₀ : ℤ) (-1, 2))
    have hz2 : z.2 = 0 := by simp only [z, smulLat, Prod.snd_add]; nlinarith
    have hz1 : 2 * z.1 = 2 * τ.1 + τ.2 := by simp only [z, smulLat, Prod.fst_add]; nlinarith
    have hz_bn : hexNorm z ≤ 14000 := by
      rw [hexNorm_of_snd_eq_zero hz2]
      have hτ1 : τ.1.natAbs ≤ 4500 := (fst_abs_le_hexNorm τ).trans hτb
      have hτ2 : τ.2.natAbs ≤ 4500 := (snd_abs_le_hexNorm τ).trans hτb
      omega
    have hz_v := ValidIso.add_zsmul_trans hcov hτv hb_v (by omega) hb_bn (-s) hz_bn
    by_cases h0 : 2 * τ.1 + τ.2 = 0
    · left; exact h0
    · right
      have hzne : z ≠ 0 := fun h => h0 (by rw [← hz1, h]; rfl)
      have hge3 := trans_hexNorm_ge_three hcov (by omega) (by omega) hzne hz_v
      rw [hexNorm_of_snd_eq_zero hz2] at hge3
      omega
  -- Collision classifier for Type 2 walk vertices (hexNorm ≤ 2005)!
  have hcol_class : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 2005 → hexNorm u₂ ≤ 2005 →
      psi u₁ = psi u₂ →
      (ValidIso psi 15000 false 0 (u₂ - u₁) ∧ hexNorm (u₂ - u₁) ≤ 4010) ∨
      (∃ a' b' : ℤ, affIso true 3 (a', b') u₁ = u₂ ∧ ValidIso psi 15000 true 3 (a', b') ∧
        hexNorm (a', b') ≤ 4010) := by
    intro u₁ u₂ hu₁ hu₂ hcol
    obtain ⟨o, k, c, hmap, hcbn, hv⟩ :=
      collision_gives_iso hcov (M := 15000) (D := 2005) (by omega) (by omega) hu₁ hu₂ hcol
    cases o
    · have hk0 : k = 0 := by
        by_contra hne
        exact no_rotation hcov (by omega) hne (by omega) hv
      subst hk0
      have hc_eq : c = u₂ - u₁ := by
        have := hmap; dsimp [affIso, linIso, rot] at this; exact eq_sub_of_add_eq' this
      left; rw [← hc_eq]; exact ⟨hv, hcbn⟩
    · have hk3 : k = 3 := glide_same_dir hcov hg₀ hv (by omega) (by omega)
      subst hk3
      rcases c with ⟨a', b'⟩
      right
      exact ⟨a', b', hmap, hv, hcbn⟩
  -- Clean helper to turn a k=3 glide reflection (a', b') into translation (a', b') - (a₀, b₀)
  have hglide_diff : ∀ (a' b' : ℤ), ValidIso psi 15000 true 3 (a', b') →
      hexNorm (a', b') ≤ 4010 → hexNorm ((a', b') - (a₀, (b₀ : ℤ))) ≤ 6500 →
      ValidIso psi 15000 false 0 ((a', b') - (a₀, (b₀ : ℤ))) := by
    intro a' b' hv hcbn hdbn
    have hginv : ValidIso psi 15000 true 3 (-(linIso true 3 (a₀, (b₀ : ℤ)))) := by
      obtain ⟨o', k', c', _, hL, _, hv'⟩ :=
        ValidIso.symm hcov (M := 15000) (C := 14000) (by omega) (by omega) hg₀ (by omega)
      have heq : ∀ u, affIso o' k' c' u = affIso true 3 (-(linIso true 3 (a₀, (b₀ : ℤ)))) u := by
        intro u
        have h2 := hL (affIso true 3 (-(linIso true 3 (a₀, (b₀ : ℤ)))) u)
        have h3 : affIso true 3 (a₀, (b₀ : ℤ))
            (affIso true 3 (-(linIso true 3 (a₀, (b₀ : ℤ)))) u) = u := by
          rcases u with ⟨p, q⟩
          dsimp [affIso]; rw [linIso_true3, linIso_true3, linIso_true3]
          ext <;> simp <;> ring
        rw [h3] at h2; exact h2
      intro u hu; rw [← heq u]; exact hv' u hu
    have hcomp_eq : linIso true 3 (-(linIso true 3 (a₀, (b₀ : ℤ)))) + (a', b') =
        (a', b') - (a₀, (b₀ : ℤ)) := by
      rw [linIso_true3, linIso_true3]; ext <;> simp <;> ring
    have hdiff_v := ValidIso.comp hcov (M := 15000) (C := 14000) (by omega) (by omega)
      hv hginv (by rw [hexNorm_neg, hexNorm_linIso]; omega) (by rw [hcomp_eq]; omega)
    simpa [hcomp_eq] using hdiff_v
  -- Split Type 2a vs Type 2b using extracted helpers!
  rcases hab₀ with hab0 | hab1
  · exact no_glide_type2a hcov hb₀_le hb₀_ge2 hab0 hg₀ hbmin
      (by simpa [hm_eq_b] using hm_min) hperp hcol_class hglide_diff
  · exact no_glide_type2b hcov hb₀_le (by omega) hab1 hg₀ hbmin
      (by simpa [hm_eq_b] using hm_min) hperp hcol_class hglide_diff

/-- Master glide reflection elimination theorem (covers ALL 6 reflection axes and ALL Klein bottles). -/
theorem no_glide_reflection {psi : Lat → V} (hcov : HexCov G T psi 49000)
    {k : Fin 6} {c : Lat} (hc : hexNorm c ≤ 2000)
    (hv : ValidIso psi 15000 true k c) : False := by
  have hrot_case : ∀ (r : Fin 6), (k + r + r = 0 ∨ k + r + r = 3) → False := by
    intro r hr
    let psi1 : Lat → V := fun u => psi (rot r u)
    have hcov1 : HexCov G T psi1 49000 := hcov.comp_rot r
    set c1 := rot (-r) c
    set k1 := k + r + r
    have hconj : ∀ u, rot r (affIso true k1 c1 u) = affIso true k c (rot r u) := by
      intro u
      dsimp [affIso, linIso, c1, k1]
      rw [rot_add, rot_rot, add_neg_cancel, rot_refl0_eq, rot_rot, rot_rot]
      have h0 : rot 0 c = c := rfl
      rw [h0]; congr 2; congr 1; abel
    have hv1 : ValidIso psi1 15000 true k1 c1 := fun u hu => by
      dsimp [psi1]; rw [hconj u]; exact hv (rot r u) (by rw [hexNorm_rot]; exact hu)
    have hc1 : hexNorm c1 ≤ 2000 := by rw [hexNorm_rot]; exact hc
    rcases hr with hk0 | hk3
    · rw [hk0] at hv1
      -- Possibly rotate by 3 so 2*a + b > 0!
      have hne0 : 2 * c1.1 + c1.2 ≠ 0 := by
        intro h0
        apply no_zero_glide (hcov1.mono (by decide)) hv1 (by omega)
        rcases c1 with ⟨a, b⟩; ext <;> simp [linIso, refl0, rot] <;> omega
      have hpos_case : ∀ (psi' : Lat → V) (c' : Lat), HexCov G T psi' 49000 →
          hexNorm c' ≤ 2000 → ValidIso psi' 15000 true 0 c' → 0 < 2 * c'.1 + c'.2 → False := by
        intro psi' c' hcov' hc' hv' hpos
        rcases c' with ⟨a, b⟩
        have hcb : a.natAbs ≤ 2000 ∧ b.natAbs ≤ 2000 ∧ (a + b).natAbs ≤ 2000 :=
          ⟨(fst_abs_le_hexNorm (a, b)).trans hc', (snd_abs_le_hexNorm (a, b)).trans hc',
           (sum_abs_le_hexNorm (a, b)).trans hc'⟩
        set s : ℤ := b / 2
        set u₀ : Lat := (0, s)
        have hu₀ : hexNorm u₀ ≤ 4000 := by simp only [u₀, hexNorm]; omega
        let psi2 : Lat → V := fun u => psi' (u + u₀)
        have hcov2 : HexCov G T psi2 45000 := hcov'.comp_shift hu₀ (by decide)
        set a2 : ℤ := a + s
        set b2 : ℤ := b % 2
        have hshift_eq : ∀ u : Lat, affIso true 0 (a2, b2) u + u₀ = affIso true 0 (a, b) (u + u₀) := by
          intro ⟨p, q⟩; ext <;> (simp [affIso, linIso, refl0, rot, u₀, a2, b2, s]; omega)
        have hc2_bn : hexNorm (a2, b2) ≤ 4000 := by simp only [hexNorm, a2, b2, s]; omega
        have hpt : ∀ z : Lat, hexNorm z ≤ 1 → psi2 (affIso true 0 (a2, b2) z) = psi2 z := by
          intro z hz
          dsimp [psi2]; rw [hshift_eq z]
          exact hv' (z + u₀) (by have := hexNorm_add_le z u₀; omega)
        have hv2 : ValidIso psi2 15000 true 0 (a2, b2) :=
          iso_agree_ball hcov2 (M := 15000) (C := 4000) (by omega) hc2_bn
            (by rw [hexNorm_zero_val]; omega)
            (hpt 0 (by rw [hexNorm_zero_val]; omega))
            (hpt (0 + dir 0) (by rw [zero_add, hexNorm_dir]))
            (hpt (0 + dir 1) (by rw [zero_add, hexNorm_dir]))
        exact no_glide_type1 hcov2 ⟨a2, b2, by omega, by omega, by omega, hv2⟩
      by_cases hp : 0 < 2 * c1.1 + c1.2
      · exact hpos_case psi1 c1 hcov1 hc1 hv1 hp
      · -- Rotate by 3: flips c1 to -c1!
        let psi1' : Lat → V := fun u => psi1 (rot 3 u)
        have hcov1' : HexCov G T psi1' 49000 := hcov1.comp_rot 3
        have hrot3 : ∀ u : Lat, rot 3 u = -u := fun ⟨p, q⟩ => by ext <;> simp [rot, rot1]
        have hv1' : ValidIso psi1' 15000 true 0 (-c1) := by
          intro u hu
          dsimp [psi1']
          have hceq : rot 3 (affIso true 0 (-c1) u) = affIso true 0 c1 (rot 3 u) := by
            rw [hrot3, hrot3]; dsimp [affIso, linIso, rot]; rw [refl0_neg_lat]; abel
          rw [hceq]
          exact hv1 (rot 3 u) (by rw [hexNorm_rot]; exact hu)
        exact hpos_case psi1' (-c1) hcov1' (by rw [hexNorm_neg]; exact hc1) hv1' (by simp; omega)
    · rw [hk3] at hv1
      have hne0 : c1.2 ≠ 0 := by
        intro h0
        apply no_zero_glide (hcov1.mono (by decide)) hv1 (by omega)
        rw [linIso_true3]; rcases c1 with ⟨a, b⟩; ext <;> simp at h0 ⊢ <;> omega
      have hpos_case : ∀ (psi' : Lat → V) (c' : Lat), HexCov G T psi' 49000 →
          hexNorm c' ≤ 2000 → ValidIso psi' 15000 true 3 c' → 0 < c'.2 → False := by
        intro psi' c' hcov' hc' hv' hpos
        rcases c' with ⟨a, b⟩
        have hcb : a.natAbs ≤ 2000 ∧ b.natAbs ≤ 2000 ∧ (a + b).natAbs ≤ 2000 :=
          ⟨(fst_abs_le_hexNorm (a, b)).trans hc', (snd_abs_le_hexNorm (a, b)).trans hc',
           (sum_abs_le_hexNorm (a, b)).trans hc'⟩
        set s : ℤ := (2 * a + b) / 2
        set u₀ : Lat := (0, s)
        have hu₀ : hexNorm u₀ ≤ 4000 := by simp only [u₀, hexNorm]; omega
        let psi2 : Lat → V := fun u => psi' (u + u₀)
        have hcov2 : HexCov G T psi2 45000 := hcov'.comp_shift hu₀ (by decide)
        set a2 : ℤ := a - s
        have hshift_eq : ∀ u : Lat, affIso true 3 (a2, b) u + u₀ = affIso true 3 (a, b) (u + u₀) := by
          intro ⟨p, q⟩; dsimp [affIso]; rw [linIso_true3, linIso_true3]
          ext <;> (simp [u₀, a2, s]; omega)
        have hc2_bn : hexNorm (a2, b) ≤ 4000 := by simp only [hexNorm, a2, s]; omega
        have hpt : ∀ z : Lat, hexNorm z ≤ 1 → psi2 (affIso true 3 (a2, b) z) = psi2 z := by
          intro z hz
          dsimp [psi2]; rw [hshift_eq z]
          exact hv' (z + u₀) (by have := hexNorm_add_le z u₀; omega)
        have hv2 : ValidIso psi2 15000 true 3 (a2, b) :=
          iso_agree_ball hcov2 (M := 15000) (C := 4000) (by omega) hc2_bn
            (by rw [hexNorm_zero_val]; omega)
            (hpt 0 (by rw [hexNorm_zero_val]; omega))
            (hpt (0 + dir 0) (by rw [zero_add, hexNorm_dir]))
            (hpt (0 + dir 1) (by rw [zero_add, hexNorm_dir]))
        exact no_glide_type2 hcov2 ⟨a2, b, by omega, hpos, by omega, hv2⟩
      by_cases hp : 0 < c1.2
      · exact hpos_case psi1 c1 hcov1 hc1 hv1 hp
      · let psi1' : Lat → V := fun u => psi1 (rot 3 u)
        have hcov1' : HexCov G T psi1' 49000 := hcov1.comp_rot 3
        have hrot3 : ∀ u : Lat, rot 3 u = -u := fun ⟨p, q⟩ => by ext <;> simp [rot, rot1]
        have hv1' : ValidIso psi1' 15000 true 3 (-c1) := by
          intro u hu
          dsimp [psi1']
          have hceq : rot 3 (affIso true 3 (-c1) u) = affIso true 3 c1 (rot 3 u) := by
            rw [hrot3, hrot3]; dsimp [affIso]; rw [linIso_true3, linIso_true3]
            rcases u with ⟨p, q⟩; rcases c1 with ⟨a, b⟩; ext <;> simp <;> ring
          rw [hceq]
          exact hv1 (rot 3 u) (by rw [hexNorm_rot]; exact hu)
        exact hpos_case psi1' (-c1) hcov1' (by rw [hexNorm_neg]; exact hc1) hv1' (by simp; omega)
  fin_cases k
  · exact hrot_case 0 (by decide)
  · exact hrot_case 1 (by decide)
  · exact hrot_case 2 (by decide)
  · exact hrot_case 0 (by decide)
  · exact hrot_case 1 (by decide)
  · exact hrot_case 2 (by decide)

/-! ### Part 6: Eliminating Rank-2 Translation Sublattices (Tori) via Bresenham + `cross_walk` -/

def Alt6 (a b c d : Fin 6) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  (((c - a).val < (b - a).val) ≠ ((d - a).val < (b - a).val))

lemma cross_walk_alt {u : V} {n : Fin 6 → V}
    (hinj : Function.Injective n)
    (hface : ∀ k : Fin 6, T.face u (n k) (n (k + 1)))
    {i0 i2 j0 j2 : Fin 6} (halt : Alt6 i0 i2 j0 j2)
    {S Tset : Set V} (huS : u ∉ S) (huT : u ∉ Tset) (hST : Disjoint S Tset)
    (wS : G.Walk (n i0) (n i2)) (hwS : ∀ v ∈ wS.support, v ∈ S)
    (wT : G.Walk (n j0) (n j2)) (hwT : ∀ v ∈ wT.support, v ∈ Tset) : False := by
  let n' : Fin 6 → V := fun k => n (k + i0)
  have hinj' : Function.Injective n' := fun a b h => add_right_cancel (hinj h)
  have hface' : ∀ k : Fin 6, T.face u (n' k) (n' (k + 1)) := fun k => by
    dsimp [n']
    have heq : k + 1 + i0 = k + i0 + 1 := by abel
    rw [heq]; exact hface (k + i0)
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxor⟩ := halt
  have hb0 : (i2 - i0) ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc0 : (j0 - i0) ≠ 0 := sub_ne_zero.mpr hac.symm
  have hd0 : (j2 - i0) ≠ 0 := sub_ne_zero.mpr had.symm
  have hbc' : (i2 - i0) ≠ (j0 - i0) := fun h => hbc (sub_left_inj.mp h)
  have hbd' : (i2 - i0) ≠ (j2 - i0) := fun h => hbd (sub_left_inj.mp h)
  have hcd' : (j0 - i0) ≠ (j2 - i0) := fun h => hcd (sub_left_inj.mp h)
  have hne_val : ∀ x y : Fin 6, x ≠ y → x.val ≠ y.val := fun x y h hv => h (Fin.ext hv)
  have hv_b0 := hne_val _ _ hb0
  have hv_c0 := hne_val _ _ hc0
  have hv_d0 := hne_val _ _ hd0
  have hv_bc := hne_val _ _ hbc'
  have hv_bd := hne_val _ _ hbd'
  have hv_cd := hne_val _ _ hcd'
  by_cases hcb : (j0 - i0).val < (i2 - i0).val
  · have hdb : ¬((j2 - i0).val < (i2 - i0).val) := fun h => hxor (propext (iff_of_true hcb h))
    have h0c : (0 : Fin 6) < j0 - i0 := by
      change (0 : Fin 6).val < (j0 - i0).val; change 0 < (j0 - i0).val; omega
    have hcb' : j0 - i0 < i2 - i0 := hcb
    have hbd'' : i2 - i0 < j2 - i0 := by change (i2 - i0).val < (j2 - i0).val; omega
    let wS' : G.Walk (n' 0) (n' (i2 - i0)) :=
      wS.copy (by simp [n']) (by simp [n'])
    let wT' : G.Walk (n' (j0 - i0)) (n' (j2 - i0)) :=
      wT.copy (by simp [n']) (by simp [n'])
    exact T.cross_walk hinj' hface' h0c hcb' hbd'' huS huT hST
      wS' (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hwS v hv)
      wT' (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hwT v hv)
  · have hdb : (j2 - i0).val < (i2 - i0).val := by
      by_contra h; exact hxor (propext (iff_of_false hcb h))
    have h0d : (0 : Fin 6) < j2 - i0 := by
      change (0 : Fin 6).val < (j2 - i0).val; change 0 < (j2 - i0).val; omega
    have hdb' : j2 - i0 < i2 - i0 := hdb
    have hbc'' : i2 - i0 < j0 - i0 := by change (i2 - i0).val < (j0 - i0).val; omega
    let wS' : G.Walk (n' 0) (n' (i2 - i0)) :=
      wS.copy (by simp [n']) (by simp [n'])
    let wT' : G.Walk (n' (j2 - i0)) (n' (j0 - i0)) :=
      wT.reverse.copy (by simp [n']) (by simp [n'])
    exact T.cross_walk hinj' hface' h0d hdb' hbc'' huS huT hST
      wS' (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hwS v hv)
      wT' (fun v hv => by
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        exact hwT v hv)

def bresStep (A B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * ((p.1 : ℤ) * (B : ℤ) - (p.2 : ℤ) * (A : ℤ)) + (B : ℤ) - (A : ℤ) ≤ 0
  then (p.1 + 1, p.2)
  else (p.1, p.2 + 1)

def bresPair (A B k : ℕ) : ℕ × ℕ := (bresStep A B)^[k] (0, 0)

lemma bresPair_succ (A B k : ℕ) : bresPair A B (k + 1) = bresStep A B (bresPair A B k) :=
  Function.iterate_succ_apply' (bresStep A B) k (0, 0)

lemma bresPair_inv {A B : ℕ} (hA : 1 ≤ A) :
    ∀ k ≤ A + B,
      (bresPair A B k).1 + (bresPair A B k).2 = k ∧
      (bresPair A B k).1 ≤ A ∧ (bresPair A B k).2 ≤ B ∧
      2 * (((bresPair A B k).1 : ℤ) * (B : ℤ) - ((bresPair A B k).2 : ℤ) * (A : ℤ)) ≤ (A : ℤ) + (B : ℤ) ∧
      -((A : ℤ) + (B : ℤ)) ≤ 2 * (((bresPair A B k).1 : ℤ) * (B : ℤ) - ((bresPair A B k).2 : ℤ) * (A : ℤ)) := by
  intro k
  induction k with
  | zero => intro _; simp [bresPair]; omega
  | succ k ih =>
    intro hk
    obtain ⟨hsum, hx, hy, hup, hlo⟩ := ih (by omega)
    rw [bresPair_succ]
    set p := bresPair A B k
    dsimp only [bresStep]
    split_ifs with hcond
    · refine ⟨by omega, ?_, hy, ?_, ?_⟩
      · by_contra hgt
        have hxe : p.1 = A := by omega
        have hylt : p.2 + 1 ≤ B := by omega
        have hge : (p.1 : ℤ) * (B : ℤ) - (p.2 : ℤ) * (A : ℤ) ≥ (A : ℤ) := by
          have : (p.2 : ℤ) ≤ (B : ℤ) - 1 := by omega
          nlinarith [hxe]
        nlinarith
      · simp only [Nat.cast_add, Nat.cast_one]; nlinarith
      · simp only [Nat.cast_add, Nat.cast_one]; nlinarith
    · push Not at hcond
      refine ⟨by omega, hx, ?_, ?_, ?_⟩
      · by_contra hgt
        have hye : p.2 = B := by omega
        have hxlt : p.1 + 1 ≤ A := by omega
        have hle : (p.1 : ℤ) * (B : ℤ) - (p.2 : ℤ) * (A : ℤ) ≤ -(B : ℤ) := by
          have : (p.1 : ℤ) ≤ (A : ℤ) - 1 := by omega
          nlinarith [hye]
        nlinarith
      · simp only [Nat.cast_add, Nat.cast_one]; nlinarith
      · simp only [Nat.cast_add, Nat.cast_one]; nlinarith

lemma bresPair_end {A B : ℕ} (hA : 1 ≤ A) : bresPair A B (A + B) = (A, B) := by
  obtain ⟨hsum, hx, hy, _, _⟩ := bresPair_inv hA (A + B) le_rfl
  ext <;> omega

lemma bresPair_one {A B : ℕ} : bresPair A B 1 = if B ≤ A then (1, 0) else (0, 1) := by
  simp only [bresPair, Function.iterate_one, bresStep, Nat.cast_zero, zero_mul, sub_zero, mul_zero,
    zero_add]
  by_cases h : B ≤ A
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma bresPair_penult {A B : ℕ} (hA : 1 ≤ A) :
    bresPair A B (A + B - 1) = if B < A then (A - 1, B) else (A, B - 1) := by
  by_cases hB0 : B = 0
  · subst hB0
    obtain ⟨hsum, hx, hy, _, _⟩ := bresPair_inv hA (B := 0) (A - 1) (by omega)
    rw [add_zero, if_pos (by omega)]
    ext
    · dsimp; omega
    · dsimp; omega
  · have hB1 : 1 ≤ B := by omega
    obtain ⟨hsum1, hx1, hy1, _, _⟩ := bresPair_inv hA (B := B) (A + B - 1) (by omega)
    obtain ⟨hsum2, hx2, hy2, hup2, hlo2⟩ := bresPair_inv hA (B := B) (A + B - 2) (by omega)
    have hstep : bresPair A B (A + B - 1) = bresStep A B (bresPair A B (A + B - 2)) := by
      have : A + B - 1 = (A + B - 2) + 1 := by omega
      rw [this, bresPair_succ]
    by_cases hlt : B < A
    · rw [if_pos hlt]
      by_contra hne
      have hp1 : bresPair A B (A + B - 1) = (A, B - 1) := by
        rcases h : bresPair A B (A + B - 1) with ⟨x, y⟩
        rw [h] at hsum1 hx1 hy1 hne
        have : x = A - 1 ∧ y = B ∨ x = A ∧ y = B - 1 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · rfl
      rcases h2 : bresPair A B (A + B - 2) with ⟨x2, y2⟩
      rw [h2] at hsum2 hx2 hy2 hup2 hlo2 hstep
      have hcases : (x2 = A - 1 ∧ y2 = B - 1) ∨ (x2 = A ∧ y2 = B - 2) ∨ (x2 = A - 2 ∧ y2 = B) := by
        omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hpos : ¬(2 * (((A - 1 : ℕ) : ℤ) * (B : ℤ) - ((B - 1 : ℕ) : ℤ) * (A : ℤ)) +
            (B : ℤ) - (A : ℤ) ≤ 0) := by
          have : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
          have : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
          nlinarith
        dsimp only [bresStep] at hstep
        rw [if_neg hpos, hp1] at hstep
        have := congrArg Prod.fst hstep; dsimp at this; omega
      · have h2B : 2 ≤ B := by omega
        have : ((B - 2 : ℕ) : ℤ) = (B : ℤ) - 2 := by omega
        nlinarith
      · dsimp only [bresStep] at hstep
        split_ifs at hstep <;> (rw [hp1] at hstep; have := congrArg Prod.fst hstep; dsimp at this; omega)
    · rw [if_neg hlt]
      by_contra hne
      have hp1 : bresPair A B (A + B - 1) = (A - 1, B) := by
        rcases h : bresPair A B (A + B - 1) with ⟨x, y⟩
        rw [h] at hsum1 hx1 hy1 hne
        have : x = A - 1 ∧ y = B ∨ x = A ∧ y = B - 1 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl hne
      rcases h2 : bresPair A B (A + B - 2) with ⟨x2, y2⟩
      rw [h2] at hsum2 hx2 hy2 hup2 hlo2 hstep
      have hcases : (x2 = A - 1 ∧ y2 = B - 1) ∨ (x2 = A ∧ y2 = B - 2) ∨ (x2 = A - 2 ∧ y2 = B) := by
        omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hle : 2 * (((A - 1 : ℕ) : ℤ) * (B : ℤ) - ((B - 1 : ℕ) : ℤ) * (A : ℤ)) +
            (B : ℤ) - (A : ℤ) ≤ 0 := by
          have : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
          have : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
          nlinarith
        dsimp only [bresStep] at hstep
        rw [if_pos hle, hp1] at hstep
        have := congrArg Prod.fst hstep; dsimp at this; omega
      · dsimp only [bresStep] at hstep
        split_ifs at hstep <;> (rw [hp1] at hstep; have := congrArg Prod.snd hstep; dsimp at this; omega)
      · have h2A : 2 ≤ A := by omega
        have : ((A - 2 : ℕ) : ℤ) = (A : ℤ) - 2 := by omega
        nlinarith

def bresLat (s : Fin 6) (A B k : ℕ) : Lat :=
  let p := bresPair A B k
  smulLat (p.1 : ℤ) (dir s) + smulLat (p.2 : ℤ) (dir (s + 1))

def bresList (s : Fin 6) (A B : ℕ) : List Lat :=
  (List.range (A + B - 1)).map (fun i => bresLat s A B (i + 1))

lemma bresLat_step (s : Fin 6) (A B k : ℕ) :
    ∃ j : Fin 6, bresLat s A B (k + 1) = bresLat s A B k + dir j := by
  dsimp only [bresLat]
  rw [bresPair_succ]
  set p := bresPair A B k
  dsimp only [bresStep]
  split_ifs
  · refine ⟨s, ?_⟩
    ext <;> simp [smulLat, Nat.cast_add, add_mul] <;> ring
  · refine ⟨s + 1, ?_⟩
    ext <;> simp [smulLat, Nat.cast_add, add_mul] <;> ring

lemma bresList_chain (s : Fin 6) {A B : ℕ} (h2 : 2 ≤ A + B) :
    (bresList s A B).IsChain (fun u v => ∃ k : Fin 6, v = u + dir k) := by
  have heq : A + B - 1 = (A + B - 2) + 1 := by omega
  unfold bresList
  rw [heq]
  exact list_range_map_chain (fun i => bresLat s A B (i + 1)) (A + B - 2)
    (fun i _ => bresLat_step s A B (i + 1))

lemma bresList_head (s : Fin 6) {A B : ℕ} (h2 : 2 ≤ A + B) :
    (bresList s A B).head? = some (dir (if B ≤ A then s else s + 1)) := by
  have heq : A + B - 1 = (A + B - 2) + 1 := by omega
  unfold bresList
  rw [heq, List.range_succ_eq_map]
  simp only [List.map_cons, List.head?_cons, Option.some.injEq]
  dsimp only [bresLat]
  rw [bresPair_one]
  split_ifs <;> (ext <;> simp [smulLat])

lemma bresList_last (s : Fin 6) {A B : ℕ} (hA : 1 ≤ A) (h2 : 2 ≤ A + B) :
    (bresList s A B).getLast? =
      some ((smulLat (A : ℤ) (dir s) + smulLat (B : ℤ) (dir (s + 1))) +
        dir (if B < A then s + 3 else s + 4)) := by
  unfold bresList
  rw [List.getLast?_map, List.getLast?_range]
  have hne : A + B - 1 ≠ 0 := by omega
  rw [if_neg hne]
  simp only [Option.map_some, Option.some.injEq]
  have hidx : A + B - 1 - 1 + 1 = A + B - 1 := by omega
  rw [hidx]
  dsimp only [bresLat]
  rw [bresPair_penult hA]
  by_cases hlt : B < A
  · rw [if_pos hlt, if_pos hlt]
    have hA1 : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
    have hneg : dir (s + 3) = -dir s := dir_add_three s
    rw [hA1, hneg]
    ext <;> simp [smulLat, sub_mul] <;> ring
  · rw [if_neg hlt, if_neg hlt]
    have hB1 : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
    have hneg : dir (s + 4) = -dir (s + 1) := by
      have : s + 4 = (s + 1) + 3 := by abel
      rw [this, dir_add_three]
    rw [hB1, hneg]
    ext <;> simp [smulLat, sub_mul] <;> ring

lemma bresList_mem (s : Fin 6) (A B : ℕ) (u : Lat) :
    u ∈ bresList s A B ↔ ∃ k, 1 ≤ k ∧ k < A + B ∧ u = bresLat s A B k := by
  rw [bresList, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact ⟨k - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

lemma cone_geom (s : Fin 6) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hexNorm (smulLat x (dir s) + smulLat y (dir (s + 1))) = (x + y).toNat ∧
    Q (smulLat x (dir s) + smulLat y (dir (s + 1))) = x ^ 2 + x * y + y ^ 2 := by
  fin_cases s
  all_goals
    constructor
    · simp [dir, smulLat, hexNorm]; omega
    · simp [dir, smulLat, Q]; try ring

lemma cone_ldet_ip2 (s : Fin 6) (x y A B : ℤ) :
    ldet (smulLat x (dir s) + smulLat y (dir (s + 1)))
         (smulLat A (dir s) + smulLat B (dir (s + 1))) = x * B - y * A ∧
    ip2 (smulLat x (dir s) + smulLat y (dir (s + 1)))
        (smulLat A (dir s) + smulLat B (dir (s + 1))) = 2 * x * A + x * B + y * A + 2 * y * B := by
  fin_cases s
  all_goals
    constructor <;> (simp [dir, smulLat, ldet, ip2]; try ring)

lemma bresLat_props (s : Fin 6) {A B k : ℕ} (hA : 1 ≤ A) (hk : k ≤ A + B) :
    let v := smulLat (A : ℤ) (dir s) + smulLat (B : ℤ) (dir (s + 1))
    let u := bresLat s A B k
    let u' := if ip2 u v ≤ Q v then u else u - v
    hexNorm u = k ∧
    hexNorm v = A + B ∧
    |ip2 u' v| ≤ Q v ∧
    3 * (ldet u' v) ^ 2 ≤ Q v ∧
    4 * Q u' ≤ Q v + 1 ∧
    (1 ≤ k → k < A + B → Q u < Q v) := by
  obtain ⟨hsum, hx, hy, hup, hlo⟩ := bresPair_inv hA k hk
  set p := bresPair A B k
  set v := smulLat (A : ℤ) (dir s) + smulLat (B : ℤ) (dir (s + 1))
  set u := bresLat s A B k
  set u' := if ip2 u v ≤ Q v then u else u - v
  obtain ⟨hnu, hQu⟩ := cone_geom s (p.1 : ℤ) (p.2 : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  obtain ⟨hnv, hQv⟩ := cone_geom s (A : ℤ) (B : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  obtain ⟨hdet_u, hip_u⟩ := cone_ldet_ip2 s (p.1 : ℤ) (p.2 : ℤ) (A : ℤ) (B : ℤ)
  have hnu' : hexNorm u = k := by change hexNorm (smulLat _ _ + smulLat _ _) = k; rw [hnu]; omega
  have hnv' : hexNorm v = A + B := by rw [hnv]; omega
  have hip_range : 0 ≤ ip2 u v ∧ ip2 u v ≤ 2 * Q v := by
    have hp1 : (p.1 : ℤ) ≤ (A : ℤ) := Int.ofNat_le.mpr hx
    have hp2 : (p.2 : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hy
    change 0 ≤ ip2 (smulLat _ _ + smulLat _ _) v ∧ ip2 (smulLat _ _ + smulLat _ _) v ≤ 2 * Q v
    rw [hip_u, hQv]
    constructor <;>
      nlinarith only [hp1, hp2, Int.natCast_nonneg p.1, Int.natCast_nonneg p.2,
        Int.natCast_nonneg A, Int.natCast_nonneg B]
  have hip_u' : |ip2 u' v| ≤ Q v := by
    dsimp only [u']
    split_ifs with hle
    · rw [abs_le]; constructor <;> linarith [Q_nonneg v]
    · have hsub : ip2 (u - v) v = ip2 u v - 2 * Q v := by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; simp [ip2, Q]; ring
      rw [hsub, abs_le]; constructor <;> linarith
  have hdet_u' : ldet u' v = ldet u v := by
    dsimp only [u']
    split_ifs
    · rfl
    · rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; simp [ldet]; ring
  have h3det : 3 * (ldet u' v) ^ 2 ≤ Q v := by
    rw [hdet_u']
    change 3 * (ldet (smulLat (p.1 : ℤ) (dir s) + smulLat (p.2 : ℤ) (dir (s + 1))) v) ^ 2 ≤ Q v
    rw [hdet_u]
    have h4det : 4 * ((p.1 : ℤ) * (B : ℤ) - (p.2 : ℤ) * (A : ℤ)) ^ 2 ≤ ((A : ℤ) + (B : ℤ)) ^ 2 := by
      nlinarith only [hup, hlo]
    have h3ab : 3 * ((A : ℤ) + (B : ℤ)) ^ 2 ≤ 4 * Q v := by
      rw [hQv]; nlinarith only [sq_nonneg ((A : ℤ) - (B : ℤ))]
    linarith
  have h4Q : 4 * Q u' ≤ Q v + 1 := by
    have hid := ip2_sq_add_three_det_sq u' v
    have hA_z : (1 : ℤ) ≤ (A : ℤ) := by omega
    have hB_z : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
    have hQv_pos : 0 < Q v := by rw [hQv]; nlinarith only [hA_z, hB_z]
    have hip_sq : (ip2 u' v) ^ 2 ≤ (Q v) ^ 2 := by
      have h := abs_le.mp hip_u'
      nlinarith only [h.1, h.2]
    have h1 : 4 * Q u' * Q v ≤ (Q v) ^ 2 + Q v := by linarith
    have h2 : (Q v) ^ 2 + Q v = (Q v + 1) * Q v := by ring
    exact le_of_mul_le_mul_right (h1.trans_eq h2) hQv_pos
  refine ⟨hnu', hnv', hip_u', h3det, h4Q, ?_⟩
  intro hk1 hk2
  change Q (smulLat (p.1 : ℤ) (dir s) + smulLat (p.2 : ℤ) (dir (s + 1))) < Q v
  rw [hQu, hQv]
  have hp1 : (p.1 : ℤ) ≤ (A : ℤ) := Int.ofNat_le.mpr hx
  have hp2 : (p.2 : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr hy
  have hA_z : (1 : ℤ) ≤ (A : ℤ) := by omega
  have hstrict : (p.1 : ℤ) < (A : ℤ) ∨ (p.2 : ℤ) < (B : ℤ) := by omega
  rcases hstrict with hlt | hlt <;>
    nlinarith only [hp1, hp2, hlt, hA_z, Int.natCast_nonneg p.1, Int.natCast_nonneg p.2,
      Int.natCast_nonneg B]

lemma torus_sector_v2 {a b c d : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hD : 0 < ldet (a, b) (c, d))
    (hQle : Q (a, b) ≤ Q (c, d))
    (hip_lo : -Q (a, b) < ip2 (a, b) (c, d))
    (hip_hi : ip2 (a, b) (c, d) ≤ Q (a, b)) :
    (c ≤ 0 ∧ 1 ≤ c + d) ∨ (1 ≤ d ∧ c + d ≤ 0) := by
  have hid := ip2_sq_add_three_det_sq (a, b) (c, d)
  have hQ1_pos : 0 < Q (a, b) := by dsimp [Q]; nlinarith
  have hD_ge : (ldet (a, b) (c, d)) ^ 2 ≥ Q (a, b) * Q (c, d) := by
    have : (ip2 (a, b) (c, d)) ^ 2 ≤ (Q (a, b)) ^ 2 := by nlinarith
    nlinarith
  have hQdet : Q (a, b) * Q (c, d) - (ldet (a, b) (c, d)) ^ 2 =
      a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + a ^ 2 * c * d + a * b * c ^ 2 +
      a * b * d ^ 2 + b ^ 2 * c * d + 3 * a * b * c * d := by
    dsimp [Q, ldet]; ring
  have hpos_quad : ∀ x y u v : ℤ, 1 ≤ x → 0 ≤ y → 1 ≤ u → 0 ≤ v →
      0 < x ^ 2 * u ^ 2 + y ^ 2 * v ^ 2 + x ^ 2 * u * v + x * y * u ^ 2 +
          x * y * v ^ 2 + y ^ 2 * u * v + 3 * x * y * u * v := by
    intro x y u v hx hy hu hv
    have h1 : 0 < x ^ 2 * u ^ 2 := by positivity
    have h2 : 0 ≤ y ^ 2 * v ^ 2 := by positivity
    have h3 : 0 ≤ x ^ 2 * u * v := by positivity
    have h4 : 0 ≤ x * y * u ^ 2 := by positivity
    have h5 : 0 ≤ x * y * v ^ 2 := by positivity
    have h6 : 0 ≤ y ^ 2 * u * v := by positivity
    have h7 : 0 ≤ 3 * x * y * u * v := by positivity
    linarith
  by_cases hc : c ≤ 0
  · by_cases hcd : 1 ≤ c + d
    · left; exact ⟨hc, hcd⟩
    · by_cases hd : 1 ≤ d
      · right; exact ⟨hd, by omega⟩
      · have hc_neg : c ≤ -1 := by dsimp [ldet] at hD; nlinarith
        have hpos : 0 < Q (a, b) * Q (c, d) - (ldet (a, b) (c, d)) ^ 2 := by
          rw [hQdet]
          have hrew : a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + a ^ 2 * c * d + a * b * c ^ 2 +
              a * b * d ^ 2 + b ^ 2 * c * d + 3 * a * b * c * d =
              a ^ 2 * (-c) ^ 2 + b ^ 2 * (-d) ^ 2 + a ^ 2 * (-c) * (-d) + a * b * (-c) ^ 2 +
              a * b * (-d) ^ 2 + b ^ 2 * (-c) * (-d) + 3 * a * b * (-c) * (-d) := by ring
          rw [hrew]
          exact hpos_quad a b (-c) (-d) ha hb (by omega) (by omega)
        linarith
  · by_cases hd : 0 ≤ d
    · have hpos : 0 < Q (a, b) * Q (c, d) - (ldet (a, b) (c, d)) ^ 2 := by
        rw [hQdet]
        exact hpos_quad a b c d ha hb (by omega) hd
      linarith
    · dsimp [ldet] at hD; nlinarith

lemma torus_clash_poly_nn {p q r s : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ 3 * q ^ 2 * s ^ 2 + 9 * q ^ 2 * r * s + 6 * q ^ 2 * r ^ 2 +
        9 * p * q * s ^ 2 + 21 * p * q * r * s + 9 * p * q * r ^ 2 +
        6 * p ^ 2 * s ^ 2 + 9 * p ^ 2 * r * s := by
  positivity

lemma torus_clash1 {a b A₂ B₂ : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hA₂ : 1 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (hQle : Q (a, b) ≤ Q (-B₂, A₂ + B₂))
    (hip_hi : ip2 (a, b) (-B₂, A₂ + B₂) ≤ Q (a, b)) :
    ¬(a < b ∧ B₂ ≤ A₂) ∧ ¬(a = b ∧ B₂ < A₂) := by
  have hQ1 : Q (a, b) = a ^ 2 + a * b + b ^ 2 := rfl
  have hQ2 : Q (-B₂, A₂ + B₂) = A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2 := by dsimp [Q]; ring
  have hip : ip2 (a, b) (-B₂, A₂ + B₂) = (a + 2 * b) * A₂ + (b - a) * B₂ := by dsimp [ip2]; ring
  have hid : ∀ x y : ℤ, b = a + x → A₂ = B₂ + y →
      ((a + 2 * b) * A₂ + (b - a) * B₂) ^ 2 -
        (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) =
      3 * x ^ 2 * y ^ 2 + 9 * x ^ 2 * B₂ * y + 6 * x ^ 2 * B₂ ^ 2 +
        9 * a * x * y ^ 2 + 21 * a * x * B₂ * y + 9 * a * x * B₂ ^ 2 +
        6 * a ^ 2 * y ^ 2 + 9 * a ^ 2 * B₂ * y := by
    intro x y rfl rfl; ring
  constructor
  · rintro ⟨hab, hBA⟩
    set x := b - a; set y := A₂ - B₂
    have h0 : 0 ≤ (a + 2 * b) * A₂ + (b - a) * B₂ := by nlinarith
    have hle_sq : ((a + 2 * b) * A₂ + (b - a) * B₂) ^ 2 ≤
        (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
      have h1 : ((a + 2 * b) * A₂ + (b - a) * B₂) ^ 2 ≤ (a ^ 2 + a * b + b ^ 2) ^ 2 := by nlinarith
      have h2 : (a ^ 2 + a * b + b ^ 2) ^ 2 ≤ (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
        nlinarith
      linarith
    have h1 := hid x y (by omega) (by omega)
    have hnn := torus_clash_poly_nn (by omega : 0 ≤ a) (by omega : 0 ≤ x) hB₂ (by omega : 0 ≤ y)
    have hpos : 0 < 3 * x ^ 2 * y ^ 2 + 9 * x ^ 2 * B₂ * y + 6 * x ^ 2 * B₂ ^ 2 +
        9 * a * x * y ^ 2 + 21 * a * x * B₂ * y + 9 * a * x * B₂ ^ 2 +
        6 * a ^ 2 * y ^ 2 + 9 * a ^ 2 * B₂ * y := by
      have : 1 ≤ B₂ ∨ 1 ≤ y := by omega
      rcases this with hB1 | hy1
      · have h6 : 0 < 6 * x ^ 2 * B₂ ^ 2 := by positivity
        have hrest : 0 ≤ 3 * x ^ 2 * y ^ 2 + 9 * x ^ 2 * B₂ * y +
            9 * a * x * y ^ 2 + 21 * a * x * B₂ * y + 9 * a * x * B₂ ^ 2 +
            6 * a ^ 2 * y ^ 2 + 9 * a ^ 2 * B₂ * y := by positivity
        linarith
      · have h3 : 0 < 3 * x ^ 2 * y ^ 2 := by positivity
        have hrest : 0 ≤ 9 * x ^ 2 * B₂ * y + 6 * x ^ 2 * B₂ ^ 2 +
            9 * a * x * y ^ 2 + 21 * a * x * B₂ * y + 9 * a * x * B₂ ^ 2 +
            6 * a ^ 2 * y ^ 2 + 9 * a ^ 2 * B₂ * y := by positivity
        linarith
    linarith
  · rintro ⟨rfl, hBA⟩
    set y := A₂ - B₂
    have h0 : 0 ≤ (a + 2 * a) * A₂ + (a - a) * B₂ := by nlinarith
    have hle_sq : ((a + 2 * a) * A₂ + (a - a) * B₂) ^ 2 ≤
        (a ^ 2 + a * a + a ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
      have h1 : ((a + 2 * a) * A₂ + (a - a) * B₂) ^ 2 ≤ (a ^ 2 + a * a + a ^ 2) ^ 2 := by nlinarith
      have h2 : (a ^ 2 + a * a + a ^ 2) ^ 2 ≤ (a ^ 2 + a * a + a ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
        nlinarith
      linarith
    have h1 := hid 0 y (by ring) (by omega)
    have h6 : 0 < 6 * a ^ 2 * y ^ 2 := by positivity
    have h9 : 0 ≤ 9 * a ^ 2 * B₂ * y := by positivity
    linarith

lemma torus_clash2 {a b A₂ B₂ : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hA₂ : 1 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (hQle : Q (a, b) ≤ Q (-A₂ - B₂, A₂))
    (hip_lo : -Q (a, b) < ip2 (a, b) (-A₂ - B₂, A₂)) :
    ¬(b ≤ a ∧ A₂ ≤ B₂) := by
  rintro ⟨hba, hAB⟩
  have hQ1 : Q (a, b) = a ^ 2 + a * b + b ^ 2 := rfl
  have hQ2 : Q (-A₂ - B₂, A₂) = A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2 := by dsimp [Q]; ring
  have hip : -ip2 (a, b) (-A₂ - B₂, A₂) = (b + 2 * a) * B₂ + (a - b) * A₂ := by dsimp [ip2]; ring
  set x := a - b; set y := B₂ - A₂
  have hid : ((b + 2 * a) * B₂ + (a - b) * A₂) ^ 2 -
      (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) =
      3 * x ^ 2 * y ^ 2 + 9 * x ^ 2 * A₂ * y + 6 * x ^ 2 * A₂ ^ 2 +
        9 * b * x * y ^ 2 + 21 * b * x * A₂ * y + 9 * b * x * A₂ ^ 2 +
        6 * b ^ 2 * y ^ 2 + 9 * b ^ 2 * A₂ * y := by
    have ha' : a = b + x := by omega
    have hB' : B₂ = A₂ + y := by omega
    rw [ha', hB']; ring
  have hnn : 0 ≤ ((b + 2 * a) * B₂ + (a - b) * A₂) ^ 2 -
      (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
    rw [hid]
    exact torus_clash_poly_nn hb (by omega : 0 ≤ x) (by omega : 0 ≤ A₂) (by omega : 0 ≤ y)
  have hstrict : ((b + 2 * a) * B₂ + (a - b) * A₂) ^ 2 <
      (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
    have hneg_pos : 0 ≤ (b + 2 * a) * B₂ + (a - b) * A₂ := by nlinarith
    have hQ1_pos : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith
    have hlt : (b + 2 * a) * B₂ + (a - b) * A₂ < a ^ 2 + a * b + b ^ 2 := by linarith
    have h1 : ((b + 2 * a) * B₂ + (a - b) * A₂) ^ 2 < (a ^ 2 + a * b + b ^ 2) ^ 2 := by
      rw [sq, sq]; exact mul_self_lt_mul_self hneg_pos hlt
    have h2 : (a ^ 2 + a * b + b ^ 2) ^ 2 ≤ (a ^ 2 + a * b + b ^ 2) * (A₂ ^ 2 + A₂ * B₂ + B₂ ^ 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hQ1_pos
    linarith
  linarith

lemma torus_u'_ne_w' {a b A₂ B₂ : ℕ} {s₂ : Fin 6}
    (ha : 1 ≤ a) (hA₂ : 1 ≤ A₂) (hs₂ : s₂ = 1 ∨ s₂ = 2)
    (hcl1 : s₂ = 1 → ¬(a < b ∧ B₂ ≤ A₂) ∧ ¬(a = b ∧ B₂ < A₂))
    (hcl2 : s₂ = 2 → ¬(b ≤ a ∧ A₂ ≤ B₂))
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁ ∧ k₁ < a + b) (hk₂ : 1 ≤ k₂ ∧ k₂ < A₂ + B₂) :
    let v₁ := smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)
    let v₂ := smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))
    let u := bresLat 0 a b k₁
    let w := bresLat s₂ A₂ B₂ k₂
    let u' := if ip2 u v₁ ≤ Q v₁ then u else u - v₁
    let w' := if ip2 w v₂ ≤ Q v₂ then w else w - v₂
    u' ≠ w' := by
  intro v₁ v₂ u w u' w' heq
  obtain ⟨hs1, hx1, hy1, hup1, hlo1⟩ := bresPair_inv ha (B := b) k₁ (by omega)
  obtain ⟨hs2, hx2, hy2, hup2, hlo2⟩ := bresPair_inv hA₂ (B := B₂) k₂ (by omega)
  set p₁ := bresPair a b k₁
  set p₂ := bresPair A₂ B₂ k₂
  have hu_eq : u = ((p₁.1 : ℤ), (p₁.2 : ℤ)) := by
    dsimp only [u, bresLat, p₁]; ext <;> simp [dir, smulLat]
  have hv1_eq : v₁ = ((a : ℤ), (b : ℤ)) := by ext <;> simp [v₁, dir, smulLat]
  have hu_sign : (0 ≤ u'.1 ∧ 0 ≤ u'.2 ∧ (u'.1 ≠ 0 ∨ u'.2 ≠ 0) ∧
      (u'.1 = 0 → a < b) ∧ (u'.2 = 0 → b ≤ a)) ∨
      (u'.1 ≤ 0 ∧ u'.2 ≤ 0 ∧ (u'.1 ≠ 0 ∨ u'.2 ≠ 0) ∧
      (u'.1 = 0 → a ≤ b) ∧ (u'.2 = 0 → b < a)) := by
    dsimp only [u']
    split_ifs
    · left
      rw [hu_eq]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro h0
        have hp10 : p₁.1 = 0 := by omega
        have hp2_pos : 1 ≤ p₁.2 := by omega
        -- At k₁ ≥ 1 with p₁.1 = 0: first step MUST have been (0, 1), or from hlo1:
        -- -((a+b)) ≤ 2*(0*b - p₁.2*a) = -2*p₁.2*a ⇒ 2*p₁.2*a ≤ a + b ⇒ 2*a ≤ a + b!
        -- Wait: if a = b and p₁.1 = 0, p₁.2 = 1: bresPair a a 1 = (1, 0), so p₁.1 ≥ 1!
        by_cases h1 : k₁ = 1
        · subst h1; have hb1 := bresPair_one (A := a) (B := b)
          change p₁ = _ at hb1; rw [hb1] at hp10
          by_cases hba : b ≤ a
          · rw [if_pos hba] at hp10; simp at hp10
          · omega
        · have hp2_ge2 : (2 : ℤ) ≤ (p₁.2 : ℤ) := by omega
          have ha_z : (1 : ℤ) ≤ (a : ℤ) := by omega
          have hmul : 2 * ((p₁.2 : ℤ) * (a : ℤ)) ≤ (a : ℤ) + (b : ℤ) := by
            rw [hp10] at hlo1; simp at hlo1; linarith
          have : (a : ℤ) < (b : ℤ) := by nlinarith only [hp2_ge2, ha_z, hmul]
          omega
      · intro h0
        have hp20 : p₁.2 = 0 := by omega
        by_cases h1 : k₁ = 1
        · subst h1; have hb1 := bresPair_one (A := a) (B := b)
          change p₁ = _ at hb1; rw [hb1] at hp20
          by_cases hba : b ≤ a
          · exact hba
          · rw [if_neg hba] at hp20; simp at hp20
        · have hp1_ge2 : (2 : ℤ) ≤ (p₁.1 : ℤ) := by omega
          have hb_z : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
          have hmul : 2 * ((p₁.1 : ℤ) * (b : ℤ)) ≤ (a : ℤ) + (b : ℤ) := by
            rw [hp20] at hup1; simp at hup1; linarith
          have : (b : ℤ) ≤ (a : ℤ) := by nlinarith only [hp1_ge2, hb_z, hmul]
          omega
    · right
      rw [hu_eq, hv1_eq]
      simp only [Prod.fst_sub, Prod.snd_sub]
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro h0
        have hp1a : p₁.1 = a := by omega
        by_cases hlast : k₁ = a + b - 1
        · subst hlast; have hpen := bresPair_penult ha (B := b)
          change p₁ = _ at hpen; rw [hpen] at hp1a
          by_cases hlt : b < a
          · rw [if_pos hlt] at hp1a; dsimp at hp1a; omega
          · omega
        · have hbig : 2 * ((a : ℤ) * (b : ℤ) - (p₁.2 : ℤ) * (a : ℤ)) ≤ (a : ℤ) + (b : ℤ) := by
            rw [hp1a] at hup1; exact hup1
          have hgap : (2 : ℤ) ≤ (b : ℤ) - (p₁.2 : ℤ) := by omega
          have ha_z : (1 : ℤ) ≤ (a : ℤ) := by omega
          have : (a : ℤ) ≤ (b : ℤ) := by nlinarith only [hbig, hgap, ha_z]
          omega
      · intro h0
        have hp2b : p₁.2 = b := by omega
        by_cases hlast : k₁ = a + b - 1
        · subst hlast; have hpen := bresPair_penult ha (B := b)
          change p₁ = _ at hpen; rw [hpen] at hp2b
          by_cases hlt : b < a
          · exact hlt
          · rw [if_neg hlt] at hp2b; dsimp at hp2b; omega
        · have hbig : -((a : ℤ) + (b : ℤ)) ≤ 2 * ((p₁.1 : ℤ) * (b : ℤ) - (b : ℤ) * (a : ℤ)) := by
            rw [hp2b] at hlo1; exact hlo1
          have hgap : (2 : ℤ) ≤ (a : ℤ) - (p₁.1 : ℤ) := by omega
          have hb_z : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
          have ha_z : (1 : ℤ) ≤ (a : ℤ) := by omega
          have : (b : ℤ) < (a : ℤ) := by nlinarith only [hbig, hgap, hb_z, ha_z]
          omega
  -- Same sign analysis for w' depending on s₂ = 1 vs s₂ = 2!
  rcases hs₂ with rfl | rfl
  · -- s₂ = 1: w = (-p₂.2, p₂.1 + p₂.2), v₂ = (-B₂, A₂ + B₂)
    have hw_eq : w = (-(p₂.2 : ℤ), (p₂.1 : ℤ) + (p₂.2 : ℤ)) := by
      dsimp only [w, bresLat, p₂]; ext <;> simp [dir, smulLat]
    have hv2_eq : v₂ = (-(B₂ : ℤ), (A₂ : ℤ) + (B₂ : ℤ)) := by ext <;> simp [v₂, dir, smulLat]
    obtain ⟨hc1a, hc1b⟩ := hcl1 rfl
    dsimp only [w'] at heq
    split_ifs at heq
    · rw [hw_eq] at heq
      rcases hu_sign with ⟨hu1, hu2, hune, hux0, huy0⟩ | ⟨hu1, hu2, hune, hux0, huy0⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
        have hu10 : u'.1 = 0 := by omega
        have hp20 : p₂.2 = 0 := by omega
        have hab : a < b := hux0 hu10
        have hBA : B₂ ≤ A₂ := by
          by_cases hk1 : k₂ = 1
          · subst hk1; have hb1 := bresPair_one (A := A₂) (B := B₂)
            change p₂ = _ at hb1; rw [hb1] at hp20
            by_cases hle : B₂ ≤ A₂
            · exact hle
            · rw [if_neg hle] at hp20; simp at hp20
          · have hp1_ge2 : (2 : ℤ) ≤ (p₂.1 : ℤ) := by omega
            have hB2_z : (0 : ℤ) ≤ (B₂ : ℤ) := Int.natCast_nonneg B₂
            have hup2' : 2 * (((p₂.1 : ℤ) * (B₂ : ℤ)) - 0) ≤ (A₂ : ℤ) + (B₂ : ℤ) := by
              simpa [hp20] using hup2
            have : (B₂ : ℤ) ≤ (A₂ : ℤ) := by nlinarith only [hp1_ge2, hB2_z, hup2']
            omega
        exact hc1a ⟨hab, hBA⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
        omega
    · rw [hw_eq, hv2_eq] at heq
      rcases hu_sign with ⟨hu1, hu2, hune, hux0, huy0⟩ | ⟨hu1, hu2, hune, hux0, huy0⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2; omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        have hu10 : u'.1 = 0 := by omega
        have hp2B : p₂.2 = B₂ := by omega
        have hab : a ≤ b := hux0 hu10
        have hBA : B₂ < A₂ := by
          by_cases hlast : k₂ = A₂ + B₂ - 1
          · subst hlast; have hpen := bresPair_penult hA₂ (B := B₂)
            change p₂ = _ at hpen; rw [hpen] at hp2B
            by_cases hlt : B₂ < A₂
            · exact hlt
            · rw [if_neg hlt] at hp2B; dsimp at hp2B; omega
          · rw [hp2B] at hlo2
            have hgap : (2 : ℤ) ≤ (A₂ : ℤ) - (p₂.1 : ℤ) := by omega
            have hA2_z : (1 : ℤ) ≤ (A₂ : ℤ) := by omega
            have hB2_z : (0 : ℤ) ≤ (B₂ : ℤ) := Int.natCast_nonneg B₂
            have : (B₂ : ℤ) < (A₂ : ℤ) := by nlinarith only [hlo2, hgap, hA2_z, hB2_z]
            omega
        by_cases heq_ab : a = b
        · exact hc1b ⟨heq_ab, hBA⟩
        · exact hc1a ⟨by omega, by omega⟩
  · -- s₂ = 2: w = (-(p₂.1 + p₂.2), p₂.1), v₂ = (-(A₂ + B₂), A₂)
    have hw_eq : w = (-((p₂.1 : ℤ) + (p₂.2 : ℤ)), (p₂.1 : ℤ)) := by
      dsimp only [w, bresLat, p₂]; ext <;> (simp [dir, smulLat]; try ring)
    have hv2_eq : v₂ = (-((A₂ : ℤ) + (B₂ : ℤ)), (A₂ : ℤ)) := by
      ext <;> (simp [v₂, dir, smulLat]; try ring)
    have hc2 := hcl2 rfl
    dsimp only [w'] at heq
    split_ifs at heq
    · rw [hw_eq] at heq
      rcases hu_sign with ⟨hu1, hu2, hune, hux0, huy0⟩ | ⟨hu1, hu2, hune, hux0, huy0⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
        omega
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
        have hu20 : u'.2 = 0 := by omega
        have hp10 : p₂.1 = 0 := by omega
        have hba : b < a := huy0 hu20
        have hAB : A₂ ≤ B₂ := by
          by_cases hk1 : k₂ = 1
          · subst hk1; have hb1 := bresPair_one (A := A₂) (B := B₂)
            change p₂ = _ at hb1; rw [hb1] at hp10
            by_cases hle : B₂ ≤ A₂
            · rw [if_pos hle] at hp10; simp at hp10
            · omega
          · have hp2_ge2 : (2 : ℤ) ≤ (p₂.2 : ℤ) := by omega
            have hA2_z : (1 : ℤ) ≤ (A₂ : ℤ) := by omega
            have hlo2' : -((A₂ : ℤ) + (B₂ : ℤ)) ≤ 2 * (0 - ((p₂.2 : ℤ) * (A₂ : ℤ))) := by
              simpa [hp10] using hlo2
            have : (A₂ : ℤ) ≤ (B₂ : ℤ) := by nlinarith only [hp2_ge2, hA2_z, hlo2']
            omega
        exact hc2 ⟨by omega, hAB⟩
    · rw [hw_eq, hv2_eq] at heq
      rcases hu_sign with ⟨hu1, hu2, hune, hux0, huy0⟩ | ⟨hu1, hu2, hune, hux0, huy0⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
        have hu20 : u'.2 = 0 := by omega
        have hp1A : p₂.1 = A₂ := by omega
        have hba : b ≤ a := huy0 hu20
        have hAB : A₂ ≤ B₂ := by
          by_cases hlast : k₂ = A₂ + B₂ - 1
          · subst hlast; have hpen := bresPair_penult hA₂ (B := B₂)
            change p₂ = _ at hpen; rw [hpen] at hp1A
            by_cases hlt : B₂ < A₂
            · rw [if_pos hlt] at hp1A; dsimp at hp1A; omega
            · omega
          · rw [hp1A] at hup2
            have hgap : (2 : ℤ) ≤ (B₂ : ℤ) - (p₂.2 : ℤ) := by omega
            have hA2_z : (1 : ℤ) ≤ (A₂ : ℤ) := by omega
            have : (A₂ : ℤ) ≤ (B₂ : ℤ) := by nlinarith only [hup2, hgap, hA2_z]
            omega
        exact hc2 ⟨hba, hAB⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp at h1 h2
        omega

lemma torus_alt {a b A₂ B₂ : ℕ} {s₂ : Fin 6}
    (hs₂ : s₂ = 1 ∨ s₂ = 2)
    (hcl1 : s₂ = 1 → ¬(a < b ∧ B₂ ≤ A₂) ∧ ¬(a = b ∧ B₂ < A₂))
    (hcl2 : s₂ = 2 → ¬(b ≤ a ∧ A₂ ≤ B₂)) :
    Alt6 (if b ≤ a then (0 : Fin 6) else 1) (if b < a then 3 else 4)
         (if B₂ ≤ A₂ then s₂ else s₂ + 1) (if B₂ < A₂ then s₂ + 3 else s₂ + 4) := by
  unfold Alt6
  rcases hs₂ with rfl | rfl
  · obtain ⟨hc1a, hc1b⟩ := hcl1 rfl
    rcases lt_trichotomy b a with hba | rfl | hba <;>
      rcases lt_trichotomy B₂ A₂ with hBA | rfl | hBA
    · simp only [le_of_lt hba, hba, le_of_lt hBA, hBA, ↓reduceIte]; decide
    · simp only [le_of_lt hba, hba, le_refl, lt_irrefl, ↓reduceIte]; decide
    · simp only [le_of_lt hba, hba, not_le.mpr hBA, not_lt.mpr (le_of_lt hBA), ↓reduceIte]; decide
    · exact absurd ⟨rfl, hBA⟩ hc1b
    · simp only [le_refl, lt_irrefl, ↓reduceIte]; decide
    · simp only [le_refl, lt_irrefl, not_le.mpr hBA, not_lt.mpr (le_of_lt hBA), ↓reduceIte]; decide
    · exact absurd ⟨hba, le_of_lt hBA⟩ hc1a
    · exact absurd ⟨hba, le_refl _⟩ hc1a
    · simp only [not_le.mpr hba, not_lt.mpr (le_of_lt hba), not_le.mpr hBA,
        not_lt.mpr (le_of_lt hBA), ↓reduceIte]; decide
  · have hc2 := hcl2 rfl
    rcases lt_trichotomy b a with hba | rfl | hba <;>
      rcases lt_trichotomy B₂ A₂ with hBA | rfl | hBA
    · simp only [le_of_lt hba, hba, le_of_lt hBA, hBA, ↓reduceIte]; decide
    · exact absurd ⟨le_of_lt hba, le_refl _⟩ hc2
    · exact absurd ⟨le_of_lt hba, le_of_lt hBA⟩ hc2
    · simp only [le_refl, lt_irrefl, le_of_lt hBA, hBA, ↓reduceIte]; decide
    · exact absurd ⟨le_refl _, le_refl _⟩ hc2
    · exact absurd ⟨le_refl _, le_of_lt hBA⟩ hc2
    · simp only [not_le.mpr hba, not_lt.mpr (le_of_lt hba), le_of_lt hBA, hBA, ↓reduceIte]; decide
    · simp only [not_le.mpr hba, not_lt.mpr (le_of_lt hba), le_refl, lt_irrefl, ↓reduceIte]; decide
    · simp only [not_le.mpr hba, not_lt.mpr (le_of_lt hba), not_le.mpr hBA,
        not_lt.mpr (le_of_lt hBA), ↓reduceIte]; decide

lemma Q_smulLat (z : ℤ) (v : Lat) : Q (smulLat z v) = z ^ 2 * Q v := by
  rcases v with ⟨a, b⟩; dsimp [Q, smulLat]; ring

lemma ldet_smul_left (z : ℤ) (u v : Lat) : ldet (smulLat z u) v = z * ldet u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; dsimp [ldet, smulLat]; ring

lemma ldet_sub_left (u₁ u₂ v : Lat) : ldet (u₁ - u₂) v = ldet u₁ v - ldet u₂ v := by
  rcases u₁ with ⟨a, b⟩; rcases u₂ with ⟨c, d⟩; rcases v with ⟨e, f⟩; dsimp [ldet]; ring

lemma ip2_smul_left (z : ℤ) (u v : Lat) : ip2 (smulLat z u) v = z * ip2 u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; dsimp [ip2, smulLat]; ring

lemma ip2_smul_right (z : ℤ) (u v : Lat) : ip2 u (smulLat z v) = z * ip2 u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; dsimp [ip2, smulLat]; ring

lemma ip2_add_left (u₁ u₂ v : Lat) : ip2 (u₁ + u₂) v = ip2 u₁ v + ip2 u₂ v := by
  rcases u₁ with ⟨a, b⟩; rcases u₂ with ⟨c, d⟩; rcases v with ⟨e, f⟩; dsimp [ip2]; ring

lemma ip2_add_right (u v₁ v₂ : Lat) : ip2 u (v₁ + v₂) = ip2 u v₁ + ip2 u v₂ := by
  rcases u with ⟨a, b⟩; rcases v₁ with ⟨c, d⟩; rcases v₂ with ⟨e, f⟩; dsimp [ip2]; ring

lemma Q_proj_err (u v : Lat) :
    Q (smulLat (2 * Q v) u - smulLat (ip2 u v) v) = 3 * Q v * (ldet u v) ^ 2 := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  dsimp [Q, ip2, ldet, smulLat]; ring

lemma cramer_lat (v₁ v₂ w : Lat) :
    smulLat (ldet v₁ v₂) w = smulLat (ldet w v₂) v₁ + smulLat (ldet v₁ w) v₂ := by
  rcases v₁ with ⟨a, b⟩; rcases v₂ with ⟨c, d⟩; rcases w with ⟨x, y⟩
  ext <;> (simp [ldet, smulLat]; ring)

/-- Universal pure-integer proof of `Q(u' - w') < Q(v₁)` when `ldet v₁ (u' - w') = 0` (`Q v₁ ≥ 7`). -/
lemma torus_collinear_Q_lt {v₁ v₂ u' w' : Lat}
    (hQ1 : 7 ≤ Q v₁) (hQle : Q v₁ ≤ Q v₂)
    (hD : 0 < ldet v₁ v₂) (hip12 : |ip2 v₁ v₂| ≤ Q v₁)
    (hip_u : |ip2 u' v₁| ≤ Q v₁) (hdet_u : 3 * (ldet u' v₁) ^ 2 ≤ Q v₁)
    (hdet_w : 3 * (ldet w' v₂) ^ 2 ≤ Q v₂)
    (hcol : ldet v₁ (u' - w') = 0) :
    Q (u' - w') < Q v₁ := by
  set Q₁ := Q v₁; set Q₂ := Q v₂; set D := ldet v₁ v₂
  have hD_sq : Q₁ * Q₂ ≤ D ^ 2 := by
    have hid := ip2_sq_add_three_det_sq v₁ v₂
    have hip_sq : (ip2 v₁ v₂) ^ 2 ≤ Q₁ ^ 2 := by
      have := abs_le.mp hip12; nlinarith
    nlinarith
  have hdet_lt : |ldet (u' - w') v₂| < D := by
    by_contra hge
    push Not at hge
    set e₁ := smulLat (2 * Q₁) u' - smulLat (ip2 u' v₁) v₁
    have hQe₁ : Q e₁ ≤ Q₁ ^ 2 := by
      dsimp only [e₁]; rw [Q_proj_err]; nlinarith
    have hlin : 2 * Q₁ * ldet (u' - w') v₂ =
        ip2 u' v₁ * D + (ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂) := by
      have h1 : ldet e₁ v₂ = 2 * Q₁ * ldet u' v₂ - ip2 u' v₁ * D := by
        dsimp only [e₁]; rw [ldet_sub_left, ldet_smul_left, ldet_smul_left]
      rw [ldet_sub_left]; linarith
    have hA : |ip2 u' v₁ * D| ≤ Q₁ * D := by
      rw [abs_mul, abs_of_pos hD]; exact mul_le_mul_of_nonneg_right hip_u (le_of_lt hD)
    have hL : 2 * Q₁ * D ≤ |2 * Q₁ * ldet (u' - w') v₂| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < 2 * Q₁)]
      nlinarith
    have hR : Q₁ * D ≤ |ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂| := by
      have htri := abs_add_le (ip2 u' v₁ * D) (ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂)
      rw [← hlin] at htri
      linarith
    have hB : 3 * (ldet e₁ v₂) ^ 2 ≤ 4 * Q₁ ^ 2 * Q₂ := by
      have hid := ip2_sq_add_three_det_sq e₁ v₂
      have : 0 ≤ (ip2 e₁ v₂) ^ 2 := sq_nonneg _
      nlinarith
    have hC : 3 * (2 * Q₁ * ldet w' v₂) ^ 2 ≤ 4 * Q₁ ^ 2 * Q₂ := by nlinarith
    have hsq_R : (Q₁ * D) ^ 2 ≤ (ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂) ^ 2 := by
      have hpos : 0 ≤ Q₁ * D := by positivity
      have h2 := le_abs.mp hR
      rcases h2 with h2 | h2
      · rw [sq, sq]; exact mul_self_le_mul_self hpos h2
      · rw [← neg_sq (ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂), sq, sq]
        exact mul_self_le_mul_self hpos h2
    have hsq_BC : 3 * (ldet e₁ v₂ - 2 * Q₁ * ldet w' v₂) ^ 2 ≤ 16 * Q₁ ^ 2 * Q₂ := by
      nlinarith [sq_nonneg (ldet e₁ v₂ + 2 * Q₁ * ldet w' v₂)]
    have h3D : 3 * Q₁ ^ 2 * D ^ 2 ≤ 16 * Q₁ ^ 2 * Q₂ := by nlinarith
    have hcancel : 3 * D ^ 2 ≤ 16 * Q₂ := by
      have hQ1sq : 0 < Q₁ ^ 2 := sq_pos_of_pos (by omega)
      nlinarith
    have h7Q2 : 7 * Q₂ ≤ Q₁ * Q₂ := by nlinarith
    linarith
  have hcram := cramer_lat v₁ v₂ (u' - w')
  rw [hcol, smulLat_zero, add_zero] at hcram
  have hQeq := congrArg Q hcram
  rw [Q_smulLat, Q_smulLat] at hQeq
  have hlt_sq : (ldet (u' - w') v₂) ^ 2 < D ^ 2 := by
    have := abs_lt.mp hdet_lt; nlinarith
  nlinarith

/-- Universal pure-integer proof of `Q(u' - w') < Q(v₂)` for ALL `Q v₂ ≥ 24`. -/
lemma torus_Q_lt_large {v₁ v₂ u' w' : Lat}
    (hQ1_pos : 1 ≤ Q v₁) (hQle : Q v₁ ≤ Q v₂) (hQ2_24 : 24 ≤ Q v₂)
    (hip12 : |ip2 v₁ v₂| ≤ Q v₁)
    (hip_u : |ip2 u' v₁| ≤ Q v₁) (hdet_u : 3 * (ldet u' v₁) ^ 2 ≤ Q v₁) (h4Qu : 4 * Q u' ≤ Q v₁ + 1)
    (hip_w : |ip2 w' v₂| ≤ Q v₂) (hdet_w : 3 * (ldet w' v₂) ^ 2 ≤ Q v₂) (h4Qw : 4 * Q w' ≤ Q v₂ + 1) :
    Q (u' - w') < Q v₂ := by
  by_contra hge
  push Not at hge
  set Q₁ := Q v₁; set Q₂ := Q v₂
  set t₁ := ip2 u' v₁ * Q₂
  set t₂ := ip2 w' v₂ * Q₁
  set E₁ := smulLat Q₂ (smulLat (2 * Q₁) u' - smulLat (ip2 u' v₁) v₁)
  set E₂ := smulLat Q₁ (smulLat (2 * Q₂) w' - smulLat (ip2 w' v₂) v₂)
  have hQE₁ : Q E₁ ≤ Q₁ ^ 2 * Q₂ ^ 2 := by
    dsimp only [E₁]; rw [Q_smulLat, Q_proj_err]
    have h1 : 3 * Q₁ * (ldet u' v₁) ^ 2 ≤ Q₁ ^ 2 := by
      have : Q₁ * (3 * (ldet u' v₁) ^ 2) ≤ Q₁ * Q₁ := mul_le_mul_of_nonneg_left hdet_u (by omega)
      linarith
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg Q₂) |>.trans (by ring_nf; exact le_rfl)
  have hQE₂ : Q E₂ ≤ Q₁ ^ 2 * Q₂ ^ 2 := by
    dsimp only [E₂]; rw [Q_smulLat, Q_proj_err]
    have h1 : 3 * Q₂ * (ldet w' v₂) ^ 2 ≤ Q₂ ^ 2 := by
      have : Q₂ * (3 * (ldet w' v₂) ^ 2) ≤ Q₂ * Q₂ := mul_le_mul_of_nonneg_left hdet_w (by omega)
      linarith
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg Q₁) |>.trans (by ring_nf; exact le_rfl)
  have hu_decomp : smulLat (2 * Q₁ * Q₂) u' = smulLat t₁ v₁ + E₁ := by
    dsimp only [t₁, E₁]; ext <;> (simp [smulLat]; ring)
  have hw_decomp : smulLat (2 * Q₁ * Q₂) w' = smulLat t₂ v₂ + E₂ := by
    dsimp only [t₂, E₂]; ext <;> (simp [smulLat]; ring)
  have hip_exp : 4 * Q₁ ^ 2 * Q₂ ^ 2 * (-ip2 u' w') =
      -(t₁ * t₂ * ip2 v₁ v₂) - ip2 (smulLat t₁ v₁) E₂ - ip2 E₁ (smulLat t₂ v₂) - ip2 E₁ E₂ := by
    have h1 : ip2 (smulLat (2 * Q₁ * Q₂) u') (smulLat (2 * Q₁ * Q₂) w') =
        4 * Q₁ ^ 2 * Q₂ ^ 2 * ip2 u' w' := by
      rw [ip2_smul_left, ip2_smul_right]; ring
    rw [hu_decomp, hw_decomp, ip2_add_left, ip2_add_right, ip2_add_right,
      ip2_smul_left, ip2_smul_right] at h1
    linarith
  have hQsub : Q (u' - w') = Q u' - ip2 u' w' + Q w' := Q_sub u' w'
  have hLHS_ge : Q₁ ^ 2 * Q₂ ^ 2 * (2 * Q₂ - 2) ≤ 4 * Q₁ ^ 2 * Q₂ ^ 2 * (-ip2 u' w') := by
    have h1 : 2 * Q₂ - 2 ≤ 4 * (-ip2 u' w') := by linarith
    have hnn : 0 ≤ Q₁ ^ 2 * Q₂ ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hnn
    linarith
  have hT1 : |t₁ * t₂ * ip2 v₁ v₂| ≤ Q₁ ^ 2 * Q₂ ^ 3 := by
    have ht1 : |t₁| ≤ Q₁ * Q₂ := by
      dsimp only [t₁]; rw [abs_mul, abs_of_pos (by omega : 0 < Q₂)]
      exact mul_le_mul_of_nonneg_right hip_u (by omega)
    have ht2 : |t₂| ≤ Q₁ * Q₂ := by
      dsimp only [t₂]; rw [abs_mul, abs_of_pos (by omega : 0 < Q₁)]
      have h := mul_le_mul_of_nonneg_right hip_w (by omega : 0 ≤ Q₁)
      linarith
    rw [abs_mul, abs_mul]
    have h12 : |t₁| * |t₂| ≤ (Q₁ * Q₂) * (Q₁ * Q₂) :=
      mul_le_mul ht1 ht2 (abs_nonneg _) (by positivity)
    have h3 : |t₁| * |t₂| * |ip2 v₁ v₂| ≤ (Q₁ * Q₂) * (Q₁ * Q₂) * Q₁ :=
      mul_le_mul h12 hip12 (abs_nonneg _) (by positivity)
    have hQ12 : Q₁ ^ 2 * Q₂ ^ 2 * Q₁ ≤ Q₁ ^ 2 * Q₂ ^ 2 * Q₂ :=
      mul_le_mul_of_nonneg_left hQle (by positivity)
    linarith
  have hT4_sq : (ip2 E₁ E₂) ^ 2 ≤ (2 * Q₁ ^ 2 * Q₂ ^ 2) ^ 2 := by
    have hid := ip2_sq_add_three_det_sq E₁ E₂
    have : 0 ≤ 3 * (ldet E₁ E₂) ^ 2 := by positivity
    have hmul : Q E₁ * Q E₂ ≤ (Q₁ ^ 2 * Q₂ ^ 2) * (Q₁ ^ 2 * Q₂ ^ 2) :=
      mul_le_mul hQE₁ hQE₂ (Q_nonneg E₂) (by positivity)
    linarith
  have hT4 : |ip2 E₁ E₂| ≤ 2 * Q₁ ^ 2 * Q₂ ^ 2 := by
    have hpos : 0 ≤ 2 * Q₁ ^ 2 * Q₂ ^ 2 := by positivity
    have h1 := sq_le_sq.mp hT4_sq
    rwa [abs_of_nonneg hpos] at h1
  have hT2_sq : (ip2 (smulLat t₁ v₁) E₂) ^ 2 ≤ 4 * Q₁ ^ 4 * Q₂ ^ 5 := by
    have hid := ip2_sq_add_three_det_sq (smulLat t₁ v₁) E₂
    rw [Q_smulLat t₁ v₁] at hid
    have ht1_sq : t₁ ^ 2 ≤ Q₁ ^ 2 * Q₂ ^ 2 := by
      have := abs_le.mp hip_u; dsimp only [t₁]
      have h1 : (ip2 u' v₁) ^ 2 ≤ Q₁ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Q₂)
      linarith
    have hQt1 : t₁ ^ 2 * Q₁ ≤ Q₁ ^ 2 * Q₂ ^ 3 := by
      have h1 : t₁ ^ 2 * Q₁ ≤ (Q₁ ^ 2 * Q₂ ^ 2) * Q₁ := mul_le_mul_of_nonneg_right ht1_sq (by omega)
      have h2 : (Q₁ ^ 2 * Q₂ ^ 2) * Q₁ ≤ (Q₁ ^ 2 * Q₂ ^ 2) * Q₂ :=
        mul_le_mul_of_nonneg_left hQle (by positivity)
      linarith
    have hmul : (t₁ ^ 2 * Q₁) * Q E₂ ≤ (Q₁ ^ 2 * Q₂ ^ 3) * (Q₁ ^ 2 * Q₂ ^ 2) :=
      mul_le_mul hQt1 hQE₂ (Q_nonneg E₂) (by positivity)
    have : 0 ≤ 3 * (ldet (smulLat t₁ v₁) E₂) ^ 2 := by positivity
    linarith
  have hT3_sq : (ip2 E₁ (smulLat t₂ v₂)) ^ 2 ≤ 4 * Q₁ ^ 4 * Q₂ ^ 5 := by
    have hid := ip2_sq_add_three_det_sq E₁ (smulLat t₂ v₂)
    rw [Q_smulLat t₂ v₂] at hid
    have ht2_sq : t₂ ^ 2 ≤ Q₁ ^ 2 * Q₂ ^ 2 := by
      have := abs_le.mp hip_w; dsimp only [t₂]
      have h1 : (ip2 w' v₂) ^ 2 ≤ Q₂ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Q₁)
      linarith
    have hQt2 : t₂ ^ 2 * Q₂ ≤ Q₁ ^ 2 * Q₂ ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right ht2_sq (by omega : 0 ≤ Q₂)
      linarith
    have hmul : Q E₁ * (t₂ ^ 2 * Q₂) ≤ (Q₁ ^ 2 * Q₂ ^ 2) * (Q₁ ^ 2 * Q₂ ^ 3) :=
      mul_le_mul hQE₁ hQt2 (by positivity) (by positivity)
    have : 0 ≤ 3 * (ldet E₁ (smulLat t₂ v₂)) ^ 2 := by positivity
    linarith
  have hmid : Q₁ ^ 2 * Q₂ ^ 2 * (Q₂ - 4) ≤ -(ip2 (smulLat t₁ v₁) E₂ + ip2 E₁ (smulLat t₂ v₂)) := by
    have h1 := (abs_le.mp hT1).1
    have h4 := (abs_le.mp hT4).1
    linarith
  have hmid_sq : (Q₁ ^ 2 * Q₂ ^ 2 * (Q₂ - 4)) ^ 2 ≤ 16 * Q₁ ^ 4 * Q₂ ^ 5 := by
    have hpos : 0 ≤ Q₁ ^ 2 * Q₂ ^ 2 * (Q₂ - 4) := by
      exact mul_nonneg (by positivity) (by omega)
    have hsq1 : (Q₁ ^ 2 * Q₂ ^ 2 * (Q₂ - 4)) ^ 2 ≤
        (-(ip2 (smulLat t₁ v₁) E₂ + ip2 E₁ (smulLat t₂ v₂))) ^ 2 := by
      set lhsA := Q₁ ^ 2 * Q₂ ^ 2 * (Q₂ - 4)
      set rhsB := -(ip2 (smulLat t₁ v₁) E₂ + ip2 E₁ (smulLat t₂ v₂))
      rw [sq, sq]; exact mul_self_le_mul_self hpos hmid
    have hsq2 : (-(ip2 (smulLat t₁ v₁) E₂ + ip2 E₁ (smulLat t₂ v₂))) ^ 2 ≤
        2 * (ip2 (smulLat t₁ v₁) E₂) ^ 2 + 2 * (ip2 E₁ (smulLat t₂ v₂)) ^ 2 := by
      have : 0 ≤ (ip2 (smulLat t₁ v₁) E₂ - ip2 E₁ (smulLat t₂ v₂)) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hpos_fac : 0 < Q₁ ^ 4 * Q₂ ^ 4 := by positivity
  have hmul_quad : (Q₁ ^ 4 * Q₂ ^ 4) * ((Q₂ - 4) ^ 2) ≤ (Q₁ ^ 4 * Q₂ ^ 4) * (16 * Q₂) := by
    linarith
  have hquad : (Q₂ - 4) ^ 2 ≤ 16 * Q₂ := le_of_mul_le_mul_left hmul_quad hpos_fac
  nlinarith

/-- Fast decidable checker for the finite set of small Gauss-reduced Torus bases (`Q v₂ ≤ 23`). -/
def torusPairOk (a b A₂ B₂ : ℕ) (s₂ : Fin 6) : Bool :=
  let v₁ : Lat := smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)
  let v₂ : Lat := smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))
  let Q₁ := Q v₁
  let Q₂ := Q v₂
  if decide (a + b ≥ 3 ∧ A₂ + B₂ ≥ 3 ∧ Q₁ ≤ Q₂ ∧ Q₂ ≤ 23 ∧ 0 < ldet v₁ v₂ ∧
      -Q₁ < ip2 v₁ v₂ ∧ ip2 v₁ v₂ ≤ Q₁) then
    (List.range (a + b - 1)).all fun i₁ =>
      let u := bresLat 0 a b (i₁ + 1)
      let u' := if ip2 u v₁ ≤ Q₁ then u else u - v₁
      (List.range (A₂ + B₂ - 1)).all fun i₂ =>
        let w := bresLat s₂ A₂ B₂ (i₂ + 1)
        let w' := if ip2 w v₂ ≤ Q₂ then w else w - v₂
        decide (Q (u' - w') < Q₂)
  else true

def torusSmallAllOk : Bool :=
  (List.range 5).all fun a' =>
    let a := a' + 1
    (List.range 6).all fun b =>
      (List.range 5).all fun A' =>
        let A₂ := A' + 1
        (List.range 6).all fun B₂ =>
          torusPairOk a b A₂ B₂ 1 && torusPairOk a b A₂ B₂ 2

lemma torusSmallAllOk_true : torusSmallAllOk = true := by decide

lemma torus_Q_lt_small {a b A₂ B₂ : ℕ} {s₂ : Fin 6}
    (ha : 1 ≤ a) (hA₂ : 1 ≤ A₂) (hs₂ : s₂ = 1 ∨ s₂ = 2)
    (h31 : 3 ≤ a + b) (h32 : 3 ≤ A₂ + B₂)
    (hQle : Q (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)) ≤
            Q (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))))
    (hQ23 : Q (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))) ≤ 23)
    (hD : 0 < ldet (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1))
                   (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))))
    (hip_lo : -Q (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)) <
               ip2 (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1))
                   (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))))
    (hip_hi : ip2 (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1))
                  (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))) ≤
              Q (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)))
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁ ∧ k₁ < a + b) (hk₂ : 1 ≤ k₂ ∧ k₂ < A₂ + B₂) :
    let v₁ := smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)
    let v₂ := smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))
    let u := bresLat 0 a b k₁
    let w := bresLat s₂ A₂ B₂ k₂
    let u' := if ip2 u v₁ ≤ Q v₁ then u else u - v₁
    let w' := if ip2 w v₂ ≤ Q v₂ then w else w - v₂
    Q (u' - w') < Q v₂ := by
  set v₁ := smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1)
  set v₂ := smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1))
  have hQ1_eq : Q v₁ = (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 :=
    (cone_geom 0 (a : ℤ) (b : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)).2
  have hQ2_eq : Q v₂ = (A₂ : ℤ) ^ 2 + (A₂ : ℤ) * (B₂ : ℤ) + (B₂ : ℤ) ^ 2 :=
    (cone_geom s₂ (A₂ : ℤ) (B₂ : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)).2
  have hbn : a ≤ 5 ∧ b ≤ 5 ∧ A₂ ≤ 5 ∧ B₂ ≤ 5 := by
    have h1 : (a : ℤ) ^ 2 ≤ 23 := by nlinarith
    have h2 : (b : ℤ) ^ 2 ≤ 23 := by nlinarith
    have h3 : (A₂ : ℤ) ^ 2 ≤ 23 := by nlinarith
    have h4 : (B₂ : ℤ) ^ 2 ≤ 23 := by nlinarith
    have : a < 5 ∧ b < 5 ∧ A₂ < 5 ∧ B₂ < 5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (by_contra h; push Not at h; nlinarith)
    omega
  have hall := torusSmallAllOk_true
  simp only [torusSmallAllOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hall
  have hpair := hall (a - 1) (by omega) b (by omega) (A₂ - 1) (by omega) B₂ (by omega)
  have ha_eq : a - 1 + 1 = a := by omega
  have hA_eq : A₂ - 1 + 1 = A₂ := by omega
  rw [ha_eq, hA_eq] at hpair
  have hok : torusPairOk a b A₂ B₂ s₂ = true := by
    rcases hs₂ with rfl | rfl
    · exact hpair.1
    · exact hpair.2
  simp only [torusPairOk] at hok
  have hcond : a + b ≥ 3 ∧ A₂ + B₂ ≥ 3 ∧ Q v₁ ≤ Q v₂ ∧ Q v₂ ≤ 23 ∧ 0 < ldet v₁ v₂ ∧
      -Q v₁ < ip2 v₁ v₂ ∧ ip2 v₁ v₂ ≤ Q v₁ :=
    ⟨h31, h32, hQle, hQ23, hD, hip_lo, hip_hi⟩
  rw [if_pos (decide_eq_true hcond)] at hok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have hres := hok (k₁ - 1) (by omega) (k₂ - 1) (by omega)
  have hk1_eq : k₁ - 1 + 1 = k₁ := by omega
  have hk2_eq : k₂ - 1 + 1 = k₂ := by omega
  rw [hk1_eq, hk2_eq] at hres
  exact hres

lemma rot_to_sector0 {v : Lat} (hne : v ≠ 0) :
    ∃ r : Fin 6, 1 ≤ (rot r v).1 ∧ 0 ≤ (rot r v).2 := by
  rcases v with ⟨p, q⟩
  by_cases h0 : 1 ≤ p ∧ 0 ≤ q
  · exact ⟨0, by simpa [rot] using h0⟩
  · by_cases h1 : 1 ≤ p + q ∧ p ≤ 0
    · exact ⟨5, by simp [rot, rot1]; omega⟩
    · by_cases h2 : 1 ≤ q ∧ p + q ≤ 0
      · exact ⟨4, by simp [rot, rot1]; omega⟩
      · by_cases h3 : p ≤ -1 ∧ q ≤ 0
        · exact ⟨3, by simp [rot, rot1]; omega⟩
        · by_cases h4 : p + q ≤ -1 ∧ 0 ≤ p
          · exact ⟨2, by simp [rot, rot1]; omega⟩
          · exact ⟨1, by simp [rot, rot1]; by_contra h; apply hne; ext <;> (simp; omega)⟩

lemma Q_rot1 (u : Lat) : Q (rot1 u) = Q u := by
  rcases u with ⟨p, q⟩; dsimp [Q, rot1]; ring

lemma Q_rot (r : Fin 6) (u : Lat) : Q (rot r u) = Q u := by
  unfold rot; generalize r.val = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Q_rot1, ih]

lemma ldet_rot1 (u v : Lat) : ldet (rot1 u) (rot1 v) = ldet u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩; dsimp [ldet, rot1]; ring

lemma ldet_rot (r : Fin 6) (u v : Lat) : ldet (rot r u) (rot r v) = ldet u v := by
  unfold rot; generalize r.val = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ldet_rot1, ih]

lemma hexNorm_le_of_Q_le_802sq {u : Lat} (hQ : Q u ≤ 802 ^ 2) : hexNorm u ≤ 1000 := by
  have h1 := Q_ge_of_hexNorm u
  have : (hexNorm u : ℤ) ^ 2 ≤ 1000 ^ 2 := by nlinarith
  have : (hexNorm u : ℤ) ≤ 1000 := by nlinarith
  omega

lemma no_rank2_disjoint {psi' : Lat → V} (hcov45' : HexCov G T psi' 45000)
    {w₁ w₂ : Lat} {a b A₂ B₂ : ℕ} {s₂ : Fin 6}
    (ha1 : 1 ≤ a) (hA₂ : 1 ≤ A₂) (hs₂ : s₂ = 1 ∨ s₂ = 2)
    (hab_ge3 : 3 ≤ a + b) (hAB_ge3 : 3 ≤ A₂ + B₂)
    (hw₁_eq : w₁ = smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir (0 + 1)))
    (hw₂_eq : w₂ = smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1)))
    (hw₁_bn : hexNorm w₁ ≤ 1000) (hw₂_bn : hexNorm w₂ ≤ 1000)
    (hw₁_val : ValidIso psi' 15000 false 0 w₁) (hw₂_val : ValidIso psi' 15000 false 0 w₂)
    (hQ1_ge7 : 7 ≤ Q w₁) (hQv₂_le : Q w₂ ≤ 802 ^ 2)
    (hw₂_det : 0 < ldet w₁ w₂) (hQ12_le : Q w₁ ≤ Q w₂)
    (hip_strict : -Q w₁ < ip2 w₁ w₂ ∧ ip2 w₁ w₂ ≤ Q w₁)
    (hcl1 : s₂ = 1 → ¬(a < b ∧ B₂ ≤ A₂) ∧ ¬(a = b ∧ B₂ < A₂))
    (hcl2 : s₂ = 2 → ¬(b ≤ a ∧ A₂ ≤ B₂))
    (hl₁_bn : ∀ u ∈ bresList 0 a b, hexNorm u ≤ 1000)
    (hl₂_bn : ∀ u ∈ bresList s₂ A₂ B₂, hexNorm u ≤ 1000)
    (hcol_trans : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 1000 → hexNorm u₂ ≤ 1000 →
      psi' u₁ = psi' u₂ → ValidIso psi' 15000 false 0 (u₂ - u₁))
    (hmin1 : ∀ v : Lat, v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v → Q w₁ ≤ Q v)
    (hmin2 : ∀ v : Lat, ldet w₁ v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v →
      Q w₂ ≤ Q v) :
    Disjoint ({v | ∃ u ∈ bresList 0 a b, psi' u = v} : Set V)
             ({v | ∃ u ∈ bresList s₂ A₂ B₂, psi' u = v} : Set V) := by
  rw [Set.disjoint_left]
  rintro v ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
  rw [bresList_mem] at hu hw
  obtain ⟨k₁, hk₁a, hk₁b, rfl⟩ := hu
  obtain ⟨k₂, hk₂a, hk₂b, rfl⟩ := hw
  set u := bresLat 0 a b k₁
  set w := bresLat s₂ A₂ B₂ k₂
  have hτ := hcol_trans w u
    (hl₂_bn _ (by rw [bresList_mem]; exact ⟨k₂, hk₂a, hk₂b, rfl⟩))
    (hl₁_bn _ (by rw [bresList_mem]; exact ⟨k₁, hk₁a, hk₁b, rfl⟩)) heq
  have hp1 := bresLat_props 0 ha1 (B := b) (by omega : k₁ ≤ a + b)
  have hp2 := bresLat_props s₂ hA₂ (B := B₂) (by omega : k₂ ≤ A₂ + B₂)
  set u' := if ip2 u w₁ ≤ Q w₁ then u else u - w₁
  set w' := if ip2 w w₂ ≤ Q w₂ then w else w - w₂
  have hw₁_eq1 : w₁ = smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir 1) := by
    simpa only [zero_add] using hw₁_eq
  have hu'ne : u' ≠ w' := by
    have h := torus_u'_ne_w' ha1 hA₂ hs₂ hcl1 hcl2 ⟨hk₁a, hk₁b⟩ ⟨hk₂a, hk₂b⟩
    simpa [← hw₁_eq1, ← hw₂_eq] using h
  have hdiff_ne : u' - w' ≠ 0 := sub_ne_zero.mpr hu'ne
  have hQ_lt2 : Q (u' - w') < Q w₂ := by
    by_cases h24 : 24 ≤ Q w₂
    · exact torus_Q_lt_large (by omega) hQ12_le h24
        (abs_le.mpr ⟨by linarith, hip_strict.2⟩)
        (by simpa [← hw₁_eq1] using hp1.2.2.1)
        (by simpa [← hw₁_eq1] using hp1.2.2.2.1)
        (by simpa [← hw₁_eq1] using hp1.2.2.2.2.1)
        (by simpa [← hw₂_eq] using hp2.2.2.1)
        (by simpa [← hw₂_eq] using hp2.2.2.2.1)
        (by simpa [← hw₂_eq] using hp2.2.2.2.2.1)
    · have hsm := torus_Q_lt_small ha1 hA₂ hs₂ hab_ge3 hAB_ge3
        (by rw [← hw₁_eq1, ← hw₂_eq]; exact hQ12_le)
        (by rw [← hw₂_eq]; omega)
        (by rw [← hw₁_eq1, ← hw₂_eq]; exact hw₂_det)
        (by rw [← hw₁_eq1, ← hw₂_eq]; exact hip_strict.1)
        (by rw [← hw₁_eq1, ← hw₂_eq]; exact hip_strict.2)
        ⟨hk₁a, hk₁b⟩ ⟨hk₂a, hk₂b⟩
      simpa [← hw₁_eq1, ← hw₂_eq] using hsm
  have hdiff_bn : hexNorm (u' - w') ≤ 1000 :=
    hexNorm_le_of_Q_le_802sq (by linarith)
  have hdiff_val : ValidIso psi' 15000 false 0 (u' - w') := by
    have huw_bn : hexNorm (u - w) ≤ 2000 := by
      have h1 := hl₁_bn u (by rw [bresList_mem]; exact ⟨k₁, hk₁a, hk₁b, rfl⟩)
      have h2 := hl₂_bn w (by rw [bresList_mem]; exact ⟨k₂, hk₂a, hk₂b, rfl⟩)
      have := hexNorm_add_le u (-w); rw [hexNorm_neg] at this
      simpa [sub_eq_add_neg] using this.trans (by omega)
    have hstep1 : ValidIso psi' 15000 false 0 (u' - w) := by
      dsimp only [u']; split_ifs
      · exact hτ
      · have heq' : u - w₁ - w = (u - w) + (-w₁) := by abel
        rw [heq']
        exact ValidIso.add_trans hcov45' hτ
          (ValidIso.neg_trans hcov45' hw₁_val (by omega))
          (by rw [hexNorm_neg]; omega)
          (by have := hexNorm_add_le (u - w) (-w₁); rw [hexNorm_neg] at this; omega)
    have hstep1_bn : hexNorm (u' - w) ≤ 3000 := by
      dsimp only [u']; split_ifs
      · omega
      · have heq' : u - w₁ - w = (u - w) + (-w₁) := by abel
        rw [heq']; have := hexNorm_add_le (u - w) (-w₁); rw [hexNorm_neg] at this; omega
    dsimp only [w']; split_ifs
    · exact hstep1
    · have heq' : u' - (w - w₂) = (u' - w) + w₂ := by abel
      rw [heq']
      exact ValidIso.add_trans hcov45' hstep1 hw₂_val (by omega)
        (by have := hexNorm_add_le (u' - w) w₂; omega)
  by_cases hcol : ldet w₁ (u' - w') = 0
  · have hQ_lt1 := torus_collinear_Q_lt hQ1_ge7 hQ12_le hw₂_det
      (abs_le.mpr ⟨by linarith, hip_strict.2⟩)
      (by simpa [← hw₁_eq1] using hp1.2.2.1)
      (by simpa [← hw₁_eq1] using hp1.2.2.2.1)
      (by simpa [← hw₂_eq] using hp2.2.2.2.1)
      hcol
    have hQge1 := hmin1 (u' - w') hdiff_ne hdiff_bn hdiff_val
    linarith
  · have hQge2 := hmin2 (u' - w') hcol hdiff_bn hdiff_val
    linarith

lemma no_rank2_reduced {psi' : Lat → V} (hcov' : HexCov G T psi' 49000)
    {w₁ w₂ : Lat}
    (hr1 : 1 ≤ w₁.1) (hr2 : 0 ≤ w₁.2)
    (hw₁_bn : hexNorm w₁ ≤ 1000) (hw₂_bn : hexNorm w₂ ≤ 1000)
    (hw₁_val : ValidIso psi' 15000 false 0 w₁) (hw₂_val : ValidIso psi' 15000 false 0 w₂)
    (hQv₂_le : Q w₂ ≤ 802 ^ 2)
    (hw₂_det : 0 < ldet w₁ w₂)
    (hQ12_le : Q w₁ ≤ Q w₂)
    (hip_strict : -Q w₁ < ip2 w₁ w₂ ∧ ip2 w₁ w₂ ≤ Q w₁)
    (hmin1 : ∀ v : Lat, v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v → Q w₁ ≤ Q v)
    (hmin2 : ∀ v : Lat, ldet w₁ v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v →
      Q w₂ ≤ Q v) : False := by
  have hcov45' : HexCov G T psi' 45000 := hcov'.mono (by decide)
  have hw₁_ne : w₁ ≠ 0 := fun h => by rw [h] at hr1; simp at hr1
  have hw₂_ne : w₂ ≠ 0 := fun h => by rw [h] at hw₂_det; simp [ldet] at hw₂_det
  have hw₁_ge3 : 3 ≤ hexNorm w₁ := trans_hexNorm_ge_three hcov45' (by omega) (by omega) hw₁_ne hw₁_val
  have hw₂_ge3 : 3 ≤ hexNorm w₂ := trans_hexNorm_ge_three hcov45' (by omega) (by omega) hw₂_ne hw₂_val
  have hQ1_ge7 : 7 ≤ Q w₁ := by
    have h1 := Q_ge_of_hexNorm w₁
    have h3 : (3 : ℤ) ≤ hexNorm w₁ := by exact_mod_cast hw₁_ge3
    nlinarith
  set a : ℕ := w₁.1.toNat
  set b : ℕ := w₁.2.toNat
  have ha1 : 1 ≤ a := by omega
  have hw₁_eq : w₁ = smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir (0 + 1)) := by
    ext <;> (simp [dir, smulLat, a, b]; omega)
  have hsec2 := torus_sector_v2 (a := w₁.1) (b := w₁.2) (c := w₂.1) (d := w₂.2)
    hr1 hr2 hw₂_det hQ12_le hip_strict.1 hip_strict.2
  have hcone2 : ∃ (s₂ : Fin 6) (A₂ B₂ : ℕ), (s₂ = 1 ∨ s₂ = 2) ∧ 1 ≤ A₂ ∧
      w₂ = smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1)) := by
    rcases hsec2 with ⟨hc, hcd⟩ | ⟨hd, hcd⟩
    · refine ⟨1, (w₂.1 + w₂.2).toNat, (-w₂.1).toNat, Or.inl rfl, by omega, ?_⟩
      ext <;> (simp [dir, smulLat]; omega)
    · refine ⟨2, w₂.2.toNat, (-(w₂.1 + w₂.2)).toNat, Or.inr rfl, by omega, ?_⟩
      ext <;> (simp [dir, smulLat]; omega)
  obtain ⟨s₂, A₂, B₂, hs₂, hA₂, hw₂_eq⟩ := hcone2
  have hab_ge3 : 3 ≤ a + b := by
    have h1 := (cone_geom 0 (a : ℤ) (b : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)).1
    rw [← hw₁_eq] at h1; omega
  have hAB_ge3 : 3 ≤ A₂ + B₂ := by
    have h1 := (cone_geom s₂ (A₂ : ℤ) (B₂ : ℤ) (Int.natCast_nonneg _) (Int.natCast_nonneg _)).1
    rw [← hw₂_eq] at h1; omega
  have hcl1 : s₂ = 1 → ¬(a < b ∧ B₂ ≤ A₂) ∧ ¬(a = b ∧ B₂ < A₂) := by
    intro hs
    subst hs
    have h1 : w₁ = ((a : ℤ), (b : ℤ)) := by rw [hw₁_eq]; ext <;> simp [dir, smulLat]
    have h2 : w₂ = (-(B₂ : ℤ), (A₂ : ℤ) + (B₂ : ℤ)) := by
      rw [hw₂_eq]; ext <;> simp [dir, smulLat]
    have h := torus_clash1 (a := (a : ℤ)) (b := (b : ℤ)) (A₂ := (A₂ : ℤ)) (B₂ := (B₂ : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by rw [← h1, ← h2]; exact hQ12_le)
      (by rw [← h1, ← h2]; exact hip_strict.2)
    exact ⟨fun ⟨h', h''⟩ => h.1 ⟨by omega, by omega⟩, fun ⟨h', h''⟩ => h.2 ⟨by omega, by omega⟩⟩
  have hcl2 : s₂ = 2 → ¬(b ≤ a ∧ A₂ ≤ B₂) := by
    intro hs
    subst hs
    have h1 : w₁ = ((a : ℤ), (b : ℤ)) := by rw [hw₁_eq]; ext <;> simp [dir, smulLat]
    have h2 : w₂ = (-(A₂ : ℤ) - (B₂ : ℤ), (A₂ : ℤ)) := by
      rw [hw₂_eq]; ext <;> (simp [dir, smulLat]; try ring)
    have h := torus_clash2 (a := (a : ℤ)) (b := (b : ℤ)) (A₂ := (A₂ : ℤ)) (B₂ := (B₂ : ℤ))
      (by omega) (by omega) (by omega) (by omega) (by rw [← h1, ← h2]; exact hQ12_le)
      (by rw [← h1, ← h2]; exact hip_strict.1)
    exact fun ⟨h', h''⟩ => h ⟨by omega, by omega⟩
  let l₁ := bresList 0 a b
  let l₂ := bresList s₂ A₂ B₂
  set i0 : Fin 6 := if b ≤ a then 0 else 1
  set i2 : Fin 6 := if b < a then 3 else 4
  set j0 : Fin 6 := if B₂ ≤ A₂ then s₂ else s₂ + 1
  set j2 : Fin 6 := if B₂ < A₂ then s₂ + 3 else s₂ + 4
  have hl₁_bn : ∀ u ∈ l₁, hexNorm u ≤ 1000 := by
    intro u hu; rw [bresList_mem] at hu; obtain ⟨k, hk1, hk2, rfl⟩ := hu
    have hp := bresLat_props 0 ha1 (B := b) (by omega : k ≤ a + b)
    have hnv : hexNorm w₁ = a + b := by rw [hw₁_eq]; exact hp.2.1
    have : hexNorm (bresLat 0 a b k) = k := hp.1
    omega
  have hl₂_bn : ∀ u ∈ l₂, hexNorm u ≤ 1000 := by
    intro u hu; rw [bresList_mem] at hu; obtain ⟨k, hk1, hk2, rfl⟩ := hu
    have hp := bresLat_props s₂ hA₂ (B := B₂) (by omega : k ≤ A₂ + B₂)
    have hnv : hexNorm w₂ = A₂ + B₂ := by rw [hw₂_eq]; exact hp.2.1
    have : hexNorm (bresLat s₂ A₂ B₂ k) = k := hp.1
    omega
  obtain ⟨wS_raw, hwS_raw⟩ := hcov'.walk_of_list l₁ _ _
    (bresList_head 0 (by omega)) (bresList_last 0 ha1 (by omega))
    (fun u hu => (hl₁_bn u hu).trans (by decide)) (bresList_chain 0 (by omega))
  obtain ⟨wT_raw, hwT_raw⟩ := hcov'.walk_of_list l₂ _ _
    (bresList_head s₂ (by omega)) (bresList_last s₂ hA₂ (by omega))
    (fun u hu => (hl₂_bn u hu).trans (by decide)) (bresList_chain s₂ (by omega))
  have hend1 : psi' (smulLat (a : ℤ) (dir 0) + smulLat (b : ℤ) (dir (0 + 1)) + dir i2) =
      psi' (dir i2) := by
    rw [← hw₁_eq]
    have := hw₁_val (dir i2) (by rw [hexNorm_dir]; omega)
    simpa [affIso, linIso, rot, add_comm] using this
  have hend2 : psi' (smulLat (A₂ : ℤ) (dir s₂) + smulLat (B₂ : ℤ) (dir (s₂ + 1)) + dir j2) =
      psi' (dir j2) := by
    rw [← hw₂_eq]
    have := hw₂_val (dir j2) (by rw [hexNorm_dir]; omega)
    simpa [affIso, linIso, rot, add_comm] using this
  let wS : G.Walk (psi' (0 + dir i0)) (psi' (0 + dir i2)) :=
    wS_raw.copy (by simp [i0]) (by simpa [i2] using hend1)
  let wT : G.Walk (psi' (0 + dir j0)) (psi' (0 + dir j2)) :=
    wT_raw.copy (by simp [j0]) (by simpa [j2] using hend2)
  let S : Set V := {v | ∃ u ∈ l₁, psi' u = v}
  let Tset : Set V := {v | ∃ u ∈ l₂, psi' u = v}
  have hcol_trans : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 1000 → hexNorm u₂ ≤ 1000 →
      psi' u₁ = psi' u₂ → ValidIso psi' 15000 false 0 (u₂ - u₁) := by
    intro u₁ u₂ hu₁ hu₂ hcol
    obtain ⟨o, k, c, hmap, hcbn, hv⟩ :=
      collision_gives_iso hcov' (M := 15000) (D := 1000) (by omega) (by omega) hu₁ hu₂ hcol
    cases o
    · have hk0 : k = 0 := by
        by_contra hne; exact no_rotation hcov' (by omega) hne (by omega) hv
      subst hk0
      have hc_eq : c = u₂ - u₁ := by
        have := hmap; dsimp [affIso, linIso, rot] at this; exact eq_sub_of_add_eq' this
      rwa [← hc_eq]
    · exfalso; exact no_glide_reflection hcov' hcbn hv
  have h0S : psi' 0 ∉ S := by
    rintro ⟨u, hu, heq⟩
    rw [bresList_mem] at hu; obtain ⟨k, hk1, hk2, rfl⟩ := hu
    have hp := bresLat_props 0 ha1 (B := b) (by omega : k ≤ a + b)
    have hτ := hcol_trans 0 (bresLat 0 a b k) (by rw [hexNorm_zero_val]; omega)
      (hl₁_bn _ (by rw [bresList_mem]; exact ⟨k, hk1, hk2, rfl⟩)) heq.symm
    rw [sub_zero] at hτ
    have hne : bresLat 0 a b k ≠ 0 := fun h => by
      have := hp.1; rw [h, hexNorm_zero_val] at this; omega
    have hQlt : Q (bresLat 0 a b k) < Q w₁ := by rw [hw₁_eq]; exact hp.2.2.2.2.2 hk1 hk2
    have hQge := hmin1 _ hne (hl₁_bn _ (by rw [bresList_mem]; exact ⟨k, hk1, hk2, rfl⟩)) hτ
    linarith
  have h0T : psi' 0 ∉ Tset := by
    rintro ⟨w, hw, heq⟩
    rw [bresList_mem] at hw; obtain ⟨k, hk1, hk2, rfl⟩ := hw
    have hp := bresLat_props s₂ hA₂ (B := B₂) (by omega : k ≤ A₂ + B₂)
    have hτ := hcol_trans 0 (bresLat s₂ A₂ B₂ k) (by rw [hexNorm_zero_val]; omega)
      (hl₂_bn _ (by rw [bresList_mem]; exact ⟨k, hk1, hk2, rfl⟩)) heq.symm
    rw [sub_zero] at hτ
    have hQlt : Q (bresLat s₂ A₂ B₂ k) < Q w₂ := by rw [hw₂_eq]; exact hp.2.2.2.2.2 hk1 hk2
    have hdet_w : ldet w₁ (bresLat s₂ A₂ B₂ k) ≠ 0 := by
      obtain ⟨hs2, hx2, hy2, hup2, hlo2⟩ := bresPair_inv hA₂ (B := B₂) k (by omega)
      set p₂ := bresPair A₂ B₂ k
      have hw₁_c : w₁ = ((a : ℤ), (b : ℤ)) := by ext <;> (simp [a, b]; omega)
      rcases hs₂ with rfl | rfl
      · have hw_c : bresLat 1 A₂ B₂ k = (-(p₂.2 : ℤ), (p₂.1 : ℤ) + (p₂.2 : ℤ)) := by
          dsimp [bresLat, p₂]; ext <;> simp [dir, smulLat]
        rw [hw_c, hw₁_c]; simp only [ldet]; nlinarith
      · have hw_c : bresLat 2 A₂ B₂ k = (-((p₂.1 : ℤ) + (p₂.2 : ℤ)), (p₂.1 : ℤ)) := by
          dsimp [bresLat, p₂]; ext <;> (simp [dir, smulLat]; try ring)
        rw [hw_c, hw₁_c]; simp only [ldet]
        intro h0
        have hp10 : p₂.1 = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        have hAB : A₂ ≤ B₂ := by
          by_cases hk1' : k = 1
          · subst hk1'; have hb1 := bresPair_one (A := A₂) (B := B₂)
            change p₂ = _ at hb1; rw [hb1] at hp10
            by_cases hle : B₂ ≤ A₂
            · rw [if_pos hle] at hp10; simp at hp10
            · omega
          · have hp2_ge2 : 2 ≤ p₂.2 := by omega
            have hlo2' : -((A₂ : ℤ) + (B₂ : ℤ)) ≤ 2 * (0 - ((p₂.2 : ℤ) * (A₂ : ℤ))) := by
              simpa [hp10] using hlo2
            nlinarith
        exact hcl2 rfl ⟨by omega, hAB⟩
    have hQge := hmin2 _ hdet_w (hl₂_bn _ (by rw [bresList_mem]; exact ⟨k, hk1, hk2, rfl⟩)) hτ
    linarith
  have hST : Disjoint S Tset :=
    no_rank2_disjoint hcov45' ha1 hA₂ hs₂ hab_ge3 hAB_ge3 hw₁_eq hw₂_eq hw₁_bn hw₂_bn
      hw₁_val hw₂_val hQ1_ge7 hQv₂_le hw₂_det hQ12_le hip_strict hcl1 hcl2 hl₁_bn hl₂_bn
      hcol_trans hmin1 hmin2
  exact cross_walk_alt (hcov'.inj 0 (by rw [hexNorm_zero_val]; omega))
    (hcov'.face 0 (by rw [hexNorm_zero_val]; omega))
    (torus_alt hs₂ hcl1 hcl2)
    h0S h0T hST wS (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hwS_raw v hv)
    wT (fun v hv => by rw [SimpleGraph.Walk.support_copy] at hv; exact hwT_raw v hv)

/-- Master Torus elimination theorem: NO two linearly independent translation periods exist! -/
theorem no_rank2_translations {psi : Lat → V} (hcov : HexCov G T psi 49000)
    {τ₁ τ₂ : Lat} (hτ₁b : hexNorm τ₁ ≤ 802) (hτ₂b : hexNorm τ₂ ≤ 802)
    (hdet : ldet τ₁ τ₂ ≠ 0)
    (hτ₁v : ValidIso psi 15000 false 0 τ₁) (hτ₂v : ValidIso psi 15000 false 0 τ₂) : False := by
  classical
  have hcov45 : HexCov G T psi 45000 := hcov.mono (by decide)
  have hQτ₁ : Q τ₁ ≤ 802 ^ 2 := by
    have h1 := Q_le_hexNorm_sq τ₁
    have h2 : (hexNorm τ₁ : ℤ) ≤ 802 := by exact_mod_cast hτ₁b
    nlinarith
  have hQτ₂ : Q τ₂ ≤ 802 ^ 2 := by
    have h1 := Q_le_hexNorm_sq τ₂
    have h2 : (hexNorm τ₂ : ℤ) ≤ 802 := by exact_mod_cast hτ₂b
    nlinarith
  have hτ₁_ne : τ₁ ≠ 0 := fun h => hdet (by rw [h]; simp [ldet])
  have hτ₂_ne : τ₂ ≠ 0 := fun h => hdet (by rw [h]; simp [ldet])
  -- Minimize Q(v₁) among nonzero valid translations with hexNorm ≤ 1000!
  let P₁ : ℕ → Prop := fun q => ∃ v : Lat, v ≠ 0 ∧ hexNorm v ≤ 1000 ∧
    ValidIso psi 15000 false 0 v ∧ Q v = (q : ℤ)
  have hP₁_ex : ∃ q, P₁ q :=
    ⟨(Q τ₁).toNat, τ₁, hτ₁_ne, by omega, hτ₁v, by have := Q_nonneg τ₁; omega⟩
  let q₁ : ℕ := Nat.find hP₁_ex
  obtain ⟨v₁, hv₁_ne, hv₁_bn, hv₁_val, hQv₁⟩ := Nat.find_spec hP₁_ex
  have hq₁_min : ∀ v : Lat, v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi 15000 false 0 v → Q v₁ ≤ Q v := by
    intro v hne hbn hval
    have hle := Nat.find_min' hP₁_ex (m := (Q v).toNat)
      ⟨v, hne, hbn, hval, by have := Q_nonneg v; omega⟩
    have := Q_nonneg v; omega
  have hQv₁_le : Q v₁ ≤ 802 ^ 2 := (hq₁_min τ₁ hτ₁_ne (by omega) hτ₁v).trans hQτ₁
  -- There exists a valid translation with hexNorm ≤ 1000 not collinear with v₁!
  have hind_ex : ∃ τ : Lat, ldet v₁ τ ≠ 0 ∧ hexNorm τ ≤ 1000 ∧ ValidIso psi 15000 false 0 τ ∧
      Q τ ≤ 802 ^ 2 := by
    by_cases h1 : ldet v₁ τ₁ ≠ 0
    · exact ⟨τ₁, h1, by omega, hτ₁v, hQτ₁⟩
    · push Not at h1
      refine ⟨τ₂, ?_, by omega, hτ₂v, hQτ₂⟩
      intro h2
      -- v₁ ≠ 0, ldet v₁ τ₁ = 0, ldet v₁ τ₂ = 0 ⇒ ldet τ₁ τ₂ = 0!
      apply hdet
      rcases v₁ with ⟨x, y⟩; rcases τ₁ with ⟨a1, b1⟩; rcases τ₂ with ⟨a2, b2⟩
      simp only [ldet] at h1 h2 ⊢
      have hxy : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h; push Not at h; apply hv₁_ne; ext <;> simp [h.1, h.2]
      rcases hxy with hx | hy
      · have : x * (a1 * b2 - b1 * a2) = 0 := by linear_combination a1 * h2 - a2 * h1
        exact (mul_eq_zero.mp this).resolve_left hx
      · have : y * (a1 * b2 - b1 * a2) = 0 := by linear_combination b1 * h2 - b2 * h1
        exact (mul_eq_zero.mp this).resolve_left hy
  let P₂ : ℕ → Prop := fun q => ∃ v : Lat, ldet v₁ v ≠ 0 ∧ hexNorm v ≤ 1000 ∧
    ValidIso psi 15000 false 0 v ∧ Q v = (q : ℤ)
  have hP₂_ex : ∃ q, P₂ q := by
    obtain ⟨τ, hd, hbn, hval, _⟩ := hind_ex
    exact ⟨(Q τ).toNat, τ, hd, hbn, hval, by have := Q_nonneg τ; omega⟩
  let q₂ : ℕ := Nat.find hP₂_ex
  obtain ⟨v₂₀, hv₂₀_det, hv₂₀_bn, hv₂₀_val, hQv₂₀⟩ := Nat.find_spec hP₂_ex
  have hq₂_min : ∀ v : Lat, ldet v₁ v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi 15000 false 0 v →
      Q v₂₀ ≤ Q v := by
    intro v hd hbn hval
    have hle := Nat.find_min' hP₂_ex (m := (Q v).toNat)
      ⟨v, hd, hbn, hval, by have := Q_nonneg v; omega⟩
    have := Q_nonneg v; omega
  have hQv₂₀_le : Q v₂₀ ≤ 802 ^ 2 := by
    obtain ⟨τ, hd, hbn, hval, hQ⟩ := hind_ex
    exact (hq₂_min τ hd hbn hval).trans hQ
  -- Rotate coordinates so v₁ lies in Sector 0!
  obtain ⟨r, hr1, hr2⟩ := rot_to_sector0 hv₁_ne
  let psi' : Lat → V := fun u => psi (rot (-r) u)
  have hcov' : HexCov G T psi' 49000 := hcov.comp_rot (-r)
  have hcov45' : HexCov G T psi' 45000 := hcov'.mono (by decide)
  have hrot_id : ∀ u : Lat, rot 0 u = u := fun _ => rfl
  have htrans_rot : ∀ τ : Lat, ValidIso psi 15000 false 0 τ ↔ ValidIso psi' 15000 false 0 (rot r τ) := by
    intro τ
    constructor
    · intro h u hu
      dsimp only [psi', affIso, linIso]
      change psi (rot (-r) (u + rot r τ)) = psi (rot (-r) u)
      rw [rot_add, rot_rot, neg_add_cancel, hrot_id]
      exact h (rot (-r) u) (by rw [hexNorm_rot]; exact hu)
    · intro h u hu
      have h1 := h (rot r u) (by rw [hexNorm_rot]; exact hu)
      dsimp only [psi', affIso, linIso] at h1
      change psi (rot (-r) (rot r u + rot r τ)) = psi (rot (-r) (rot r u)) at h1
      rw [← rot_add, rot_rot, neg_add_cancel, hrot_id, rot_rot, neg_add_cancel, hrot_id] at h1
      exact h1
  set w₁ := rot r v₁
  set w₂₀ := rot r v₂₀
  have hw₁_val : ValidIso psi' 15000 false 0 w₁ := (htrans_rot v₁).mp hv₁_val
  have hw₂₀_val : ValidIso psi' 15000 false 0 w₂₀ := (htrans_rot v₂₀).mp hv₂₀_val
  have hmin1 : ∀ v : Lat, v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v → Q w₁ ≤ Q v := by
    intro v hne hbn hval
    have hv' : ValidIso psi 15000 false 0 (rot (-r) v) := by
      rw [htrans_rot, rot_rot, add_neg_cancel, hrot_id]; exact hval
    have hne' : rot (-r) v ≠ 0 := fun h => hne (by
      have := congrArg (rot r) h; rw [rot_rot, add_neg_cancel, hrot_id, rot_zero_val] at this; exact this)
    have hq := hq₁_min (rot (-r) v) hne' (by rw [hexNorm_rot]; exact hbn) hv'
    rw [Q_rot] at hq
    change Q (rot r v₁) ≤ Q v
    rw [Q_rot]; exact hq
  have hmin2 : ∀ v : Lat, ldet w₁ v ≠ 0 → hexNorm v ≤ 1000 → ValidIso psi' 15000 false 0 v →
      Q w₂₀ ≤ Q v := by
    intro v hd hbn hval
    have hv' : ValidIso psi 15000 false 0 (rot (-r) v) := by
      rw [htrans_rot, rot_rot, add_neg_cancel, hrot_id]; exact hval
    have hd' : ldet v₁ (rot (-r) v) ≠ 0 := by
      intro h; apply hd
      have := ldet_rot r v₁ (rot (-r) v)
      rw [rot_rot, add_neg_cancel, hrot_id] at this
      change ldet w₁ v = ldet v₁ (rot (-r) v) at this
      rw [this, h]
    have hq := hq₂_min (rot (-r) v) hd' (by rw [hexNorm_rot]; exact hbn) hv'
    rw [Q_rot] at hq
    change Q (rot r v₂₀) ≤ Q v
    rw [Q_rot]; exact hq
  -- Flip sign of w₂₀ so ldet w₁ w₂₁ > 0!
  set w₂₁ := if 0 < ldet w₁ w₂₀ then w₂₀ else -w₂₀
  have hw₂₁_det : 0 < ldet w₁ w₂₁ := by
    have hne : ldet w₁ w₂₀ ≠ 0 := by rw [ldet_rot]; exact hv₂₀_det
    dsimp only [w₂₁]; split_ifs with h
    · exact h
    · rcases w₁ with ⟨x1, y1⟩; rcases w₂₀ with ⟨x2, y2⟩
      change 0 < x1 * (-y2) - y1 * (-x2)
      simp only [ldet] at h hne
      have hneg : x1 * (-y2) - y1 * (-x2) = -(x1 * y2 - y1 * x2) := by ring
      omega
  have hw₂₁_val : ValidIso psi' 15000 false 0 w₂₁ := by
    dsimp only [w₂₁]; split_ifs
    · exact hw₂₀_val
    · exact ValidIso.neg_trans hcov45' hw₂₀_val (by rw [hexNorm_rot]; omega)
  have hQw₂₁ : Q w₂₁ = Q w₂₀ := by
    dsimp only [w₂₁]; split_ifs
    · rfl
    · rcases w₂₀ with ⟨x, y⟩; dsimp [Q]; ring
  have hw₂₁_bn : hexNorm w₂₁ ≤ 1000 := by
    dsimp only [w₂₁]; split_ifs
    · rw [hexNorm_rot]; exact hv₂₀_bn
    · rw [hexNorm_neg, hexNorm_rot]; exact hv₂₀_bn
  -- Gauss-reduce ip2 w₁ w₂₁: if ip2 w₁ w₂₁ = -Q w₁, replace by w₂₁ + w₁!
  have hip_comm : ip2 w₂₁ w₁ = ip2 w₁ w₂₁ := by
    rcases w₁ with ⟨a, b⟩; rcases w₂₁ with ⟨c, d⟩; dsimp [ip2]; ring
  have hip_abs : |ip2 w₁ w₂₁| ≤ Q w₁ := by
    rw [abs_le]
    constructor
    · by_contra hlt; push Not at hlt
      have hQsum : Q (w₂₁ + w₁) < Q w₂₁ := by rw [Q_add, hip_comm]; linarith
      have hbn_s : hexNorm (w₂₁ + w₁) ≤ 1000 :=
        hexNorm_le_of_Q_le_802sq (by rw [hQw₂₁, Q_rot] at hQsum; linarith)
      have hval_s := ValidIso.add_trans hcov45' hw₂₁_val hw₁_val (by rw [hexNorm_rot]; omega) (by omega)
      have hdet_s : ldet w₁ (w₂₁ + w₁) ≠ 0 := by
        have : ldet w₁ (w₂₁ + w₁) = ldet w₁ w₂₁ := by
          rcases w₁ with ⟨a, b⟩; rcases w₂₁ with ⟨c, d⟩; simp [ldet]; ring
        rw [this]; omega
      have := hmin2 (w₂₁ + w₁) hdet_s hbn_s hval_s
      linarith
    · by_contra hgt; push Not at hgt
      have hQsub : Q (w₂₁ - w₁) < Q w₂₁ := by rw [Q_sub, hip_comm]; linarith
      have hbn_s : hexNorm (w₂₁ - w₁) ≤ 1000 :=
        hexNorm_le_of_Q_le_802sq (by rw [hQw₂₁, Q_rot] at hQsub; linarith)
      have hneg1 := ValidIso.neg_trans hcov45' hw₁_val (by rw [hexNorm_rot]; omega)
      have hval_s := ValidIso.add_trans hcov45' hw₂₁_val hneg1 (by rw [hexNorm_neg, hexNorm_rot]; omega)
        (by simpa [sub_eq_add_neg] using (by omega : hexNorm (w₂₁ - w₁) ≤ 14000))
      have hdet_s : ldet w₁ (w₂₁ - w₁) ≠ 0 := by
        have : ldet w₁ (w₂₁ - w₁) = ldet w₁ w₂₁ := by
          rcases w₁ with ⟨a, b⟩; rcases w₂₁ with ⟨c, d⟩; simp [ldet]; ring
        rw [this]; omega
      have := hmin2 (w₂₁ - w₁) hdet_s hbn_s (by simpa [sub_eq_add_neg] using hval_s)
      linarith
  set w₂ := if ip2 w₁ w₂₁ = -Q w₁ then w₂₁ + w₁ else w₂₁
  have hw₂_det : 0 < ldet w₁ w₂ := by
    dsimp only [w₂]; split_ifs
    · have : ldet w₁ (w₂₁ + w₁) = ldet w₁ w₂₁ := by
        rcases w₁ with ⟨a, b⟩; rcases w₂₁ with ⟨c, d⟩; simp [ldet]; ring
      rw [this]; exact hw₂₁_det
    · exact hw₂₁_det
  have hQw₂ : Q w₂ = Q w₂₀ := by
    dsimp only [w₂]; split_ifs with h
    · rw [Q_add, hip_comm, h]; linarith
    · exact hQw₂₁
  have hw₂_bn : hexNorm w₂ ≤ 1000 := hexNorm_le_of_Q_le_802sq (by rw [hQw₂, Q_rot]; exact hQv₂₀_le)
  have hw₂_val : ValidIso psi' 15000 false 0 w₂ := by
    dsimp only [w₂]; split_ifs
    · exact ValidIso.add_trans hcov45' hw₂₁_val hw₁_val (by rw [hexNorm_rot]; omega)
        (by have := hexNorm_add_le w₂₁ w₁; rw [hexNorm_rot] at this; omega)
    · exact hw₂₁_val
  have hip_strict : -Q w₁ < ip2 w₁ w₂ ∧ ip2 w₁ w₂ ≤ Q w₁ := by
    have hQ1_pos : 0 < Q w₁ := Q_pos_of_ne_zero (fun h => hv₁_ne (by
      have := congrArg (rot (-r)) h; rw [rot_rot, neg_add_cancel, hrot_id, rot_zero] at this; exact this))
    dsimp only [w₂]; split_ifs with h
    · have hadd : ip2 w₁ (w₂₁ + w₁) = ip2 w₁ w₂₁ + 2 * Q w₁ := by
        rcases w₁ with ⟨a, b⟩; rcases w₂₁ with ⟨c, d⟩; dsimp [ip2, Q]; ring
      rw [hadd, h]; constructor <;> linarith
    · have := abs_le.mp hip_abs; constructor <;> omega
  have hQ12_le : Q w₁ ≤ Q w₂ := by
    have hw₂_ne : w₂ ≠ 0 := fun h => by rw [h] at hw₂_det; simp [ldet] at hw₂_det
    exact hmin1 w₂ hw₂_ne hw₂_bn hw₂_val
  exact no_rank2_reduced hcov' hr1 hr2 (by rw [hexNorm_rot]; exact hv₁_bn) hw₂_bn
    hw₁_val hw₂_val (by rw [hQw₂, Q_rot]; exact hQv₂₀_le) hw₂_det hQ12_le hip_strict hmin1
    (fun v hd hbn hval => by rw [hQw₂]; exact hmin2 v hd hbn hval)

/-! ### Part 7: Cylinder Coordinates Construction for H3 -/

lemma rot_fst_eq_hexNorm (u : Lat) : ∃ r : Fin 6, (rot r u).1 = (hexNorm u : ℤ) := by
  rcases u with ⟨a, b⟩
  have hm : (hexNorm (a, b) : ℤ) = (a.natAbs : ℤ) ∨ (hexNorm (a, b) : ℤ) = (b.natAbs : ℤ) ∨
      (hexNorm (a, b) : ℤ) = ((a + b).natAbs : ℤ) := by
    simp only [hexNorm]; omega
  rcases hm with h | h | h
  · rw [h, Int.natCast_natAbs]
    by_cases ha : 0 ≤ a
    · exact ⟨0, by rw [abs_of_nonneg ha]; rfl⟩
    · exact ⟨3, by rw [abs_of_neg (by omega)]; simp [rot, rot1]⟩
  · rw [h, Int.natCast_natAbs]
    by_cases hb : 0 ≤ b
    · exact ⟨4, by rw [abs_of_nonneg hb]; simp [rot, rot1]⟩
    · exact ⟨1, by rw [abs_of_neg (by omega)]; simp [rot, rot1]⟩
  · rw [h, Int.natCast_natAbs]
    by_cases hab : 0 ≤ a + b
    · exact ⟨5, by rw [abs_of_nonneg hab]; simp [rot, rot1]; ring⟩
    · exact ⟨2, by rw [abs_of_neg (by omega)]; simp [rot, rot1]⟩

lemma int_ediv_emod_unique {p q r m : ℤ} (hm : 0 < m) (h : p = m * q + r)
    (hr0 : 0 ≤ r) (hr1 : r < m) : p / m = q ∧ p % m = r := by
  have hdiv := Int.ediv_mul_add_emod p m
  have hmod0 : 0 ≤ p % m := Int.emod_nonneg p hm.ne'
  have hmod1 : p % m < m := Int.emod_lt_of_pos p hm
  have hmul : m * (p / m - q) = r - p % m := by linarith
  have hq : p / m = q := by
    by_contra hne
    have h1 : 1 ≤ p / m - q ∨ p / m - q ≤ -1 := by omega
    rcases h1 with h1 | h1 <;> nlinarith
  exact ⟨hq, by nlinarith⟩

noncomputable def hexPatch (psi : Lat → V) (r : ℕ) : Finset V :=
  (hexBall r).image psi

omit [Fintype V] in
lemma mem_hexPatch {psi : Lat → V} {r : ℕ} {v : V} :
    v ∈ hexPatch psi r ↔ ∃ u : Lat, hexNorm u ≤ r ∧ psi u = v := by
  simp only [hexPatch, Finset.mem_image, mem_hexBall]

lemma hexPatch_props {psi : Lat → V} (hcov : HexCov G T psi 49000) {x : V} (hx : psi 0 = x) :
    x ∈ hexPatch psi 0 ∧ (hexPatch psi 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ hexPatch psi i, ∀ u, u = v ∨ G.Adj u v → u ∈ hexPatch psi (i + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_hexPatch.mpr ⟨0, by rw [hexNorm_zero_val], hx⟩
  · exact Finset.card_image_le.trans ((card_hexBall_le 400).trans (by decide))
  · intro i hi v hv u huv
    obtain ⟨u₀, hu₀, rfl⟩ := mem_hexPatch.mp hv
    rcases huv with rfl | hadj
    · exact mem_hexPatch.mpr ⟨u₀, by omega, rfl⟩
    · obtain ⟨k, rfl⟩ := (hcov.adj u₀ (by omega) u).mp hadj.symm
      exact mem_hexPatch.mpr
        ⟨u₀ + dir k, (hexNorm_add_le u₀ (dir k)).trans (by rw [hexNorm_dir]; omega), rfl⟩

lemma collision_is_trans {psi : Lat → V} (hcov : HexCov G T psi 49000)
    {u₁ u₂ : Lat} (hu₁ : hexNorm u₁ ≤ 401) (hu₂ : hexNorm u₂ ≤ 401) (hcol : psi u₁ = psi u₂) :
    ValidIso psi 15000 false 0 (u₂ - u₁) := by
  obtain ⟨o, k, c, hmap, hcbn, hv⟩ :=
    collision_gives_iso hcov (M := 15000) (D := 401) (by omega) (by omega) hu₁ hu₂ hcol
  cases o
  · have hk0 : k = 0 := by
      by_contra hne
      exact no_rotation hcov (by omega) hne (by omega) hv
    subst hk0
    have hc_eq : c = u₂ - u₁ := by
      have := hmap
      dsimp [affIso, linIso, rot] at this
      exact eq_sub_of_add_eq' this
    rwa [← hc_eq]
  · exfalso
    exact no_glide_reflection hcov (by omega) hv

lemma h3_case_inj {psi : Lat → V} (hcov : HexCov G T psi 49000) {x : V} (hx : psi 0 = x)
    (hinj : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 401 → hexNorm u₂ ≤ 401 → psi u₁ = psi u₂ → u₁ = u₂) :
    ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ w : ℕ, 3 ≤ w ∧ ∃ (z : ℤ) (row : V → ℕ) (ht : V → ℤ),
        (∀ v, row v < w) ∧
        ∀ v ∈ P 399,
          (∀ d : ℤ, d = 1 ∨ d = -1 → ∃ u, G.Adj u v ∧ row u = row v ∧ ht u = ht v + d) ∧
          ∀ a < w, let b := if a + 1 = w then 0 else a + 1
                   let t := if a + 1 = w then z else 0
                   (row v = a → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = b ∧ ht u = ht v + t - d) ∧
                   (row v = b → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = a ∧ ht u = ht v - t + d) := by
  obtain ⟨hx0, hcard, hstep⟩ := hexPatch_props hcov hx
  let row : V → ℕ := fun v =>
    if h : ∃ u : Lat, hexNorm u ≤ 401 ∧ psi u = v then (h.choose.1 + 500).toNat else 0
  let ht : V → ℤ := fun v =>
    if h : ∃ u : Lat, hexNorm u ≤ 401 ∧ psi u = v then h.choose.2 else 0
  have hrow_eq : ∀ u : Lat, hexNorm u ≤ 401 → row (psi u) = (u.1 + 500).toNat := by
    intro u hu
    have hex : ∃ u' : Lat, hexNorm u' ≤ 401 ∧ psi u' = psi u := ⟨u, hu, rfl⟩
    dsimp only [row]
    rw [dif_pos hex]
    have heq : hex.choose = u := hinj _ _ hex.choose_spec.1 hu hex.choose_spec.2
    rw [heq]
  have hht_eq : ∀ u : Lat, hexNorm u ≤ 401 → ht (psi u) = u.2 := by
    intro u hu
    have hex : ∃ u' : Lat, hexNorm u' ≤ 401 ∧ psi u' = psi u := ⟨u, hu, rfl⟩
    dsimp only [ht]
    rw [dif_pos hex]
    have heq : hex.choose = u := hinj _ _ hex.choose_spec.1 hu hex.choose_spec.2
    rw [heq]
  refine ⟨hexPatch psi, hx0, hcard, hstep, 1000, by omega, 0, row, ht, ?_, ?_⟩
  · intro v
    dsimp only [row]
    split_ifs with h
    · have h1 := fst_abs_le_hexNorm h.choose
      have h2 := h.choose_spec.1
      omega
    · omega
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_hexPatch.mp hv
    have hu1 : u.1.natAbs ≤ 399 := (fst_abs_le_hexNorm u).trans hu
    have hnb : ∀ k : Fin 6, G.Adj (psi (u + dir k)) (psi u) ∧ hexNorm (u + dir k) ≤ 401 :=
      fun k => ⟨(hcov.adj_dir (by omega) k).symm,
                (hexNorm_add_le u (dir k)).trans (by rw [hexNorm_dir]; omega)⟩
    constructor
    · rintro d (rfl | rfl)
      · refine ⟨psi (u + dir 1), (hnb 1).1, ?_, ?_⟩
        · rw [hrow_eq _ (hnb 1).2, hrow_eq _ (by omega)]; simp [dir]
        · rw [hht_eq _ (hnb 1).2, hht_eq _ (by omega)]; simp [dir]
      · refine ⟨psi (u + dir 4), (hnb 4).1, ?_, ?_⟩
        · rw [hrow_eq _ (hnb 4).2, hrow_eq _ (by omega)]; simp [dir]
        · rw [hht_eq _ (hnb 4).2, hht_eq _ (by omega)]; simp [dir]
    · intro a ha
      dsimp only
      constructor
      · intro hrv d hd
        rw [hrow_eq _ (by omega)] at hrv
        have ha_ne : a + 1 ≠ 1000 := by omega
        rw [if_neg ha_ne, if_neg ha_ne]
        rcases hd with rfl | rfl
        · refine ⟨psi (u + dir 0), (hnb 0).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 0).2]; simp [dir]; omega
          · rw [hht_eq _ (hnb 0).2, hht_eq _ (by omega)]; simp [dir]
        · refine ⟨psi (u + dir 5), (hnb 5).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 5).2]; simp [dir]; omega
          · rw [hht_eq _ (hnb 5).2, hht_eq _ (by omega)]; simp [dir]; ring
      · intro hrv d hd
        rw [hrow_eq _ (by omega)] at hrv
        have ha_ne : a + 1 ≠ 1000 := by
          intro heq; rw [if_pos heq] at hrv; omega
        rw [if_neg ha_ne] at hrv
        rw [if_neg ha_ne]
        rcases hd with rfl | rfl
        · refine ⟨psi (u + dir 3), (hnb 3).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 3).2]; simp [dir]; omega
          · rw [hht_eq _ (hnb 3).2, hht_eq _ (by omega)]; simp [dir]
        · refine ⟨psi (u + dir 2), (hnb 2).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 2).2]; simp [dir]; omega
          · rw [hht_eq _ (hnb 2).2, hht_eq _ (by omega)]; simp [dir]

lemma h3_case_cyl {psi0 : Lat → V} (hcov : HexCov G T psi0 49000) {x : V} (hx : psi0 0 = x)
    {u₁ u₂ : Lat} (hu₁ : hexNorm u₁ ≤ 401) (hu₂ : hexNorm u₂ ≤ 401)
    (hcol : psi0 u₁ = psi0 u₂) (hne : u₁ ≠ u₂) :
    ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ w : ℕ, 3 ≤ w ∧ ∃ (z : ℤ) (row : V → ℕ) (ht : V → ℤ),
        (∀ v, row v < w) ∧
        ∀ v ∈ P 399,
          (∀ d : ℤ, d = 1 ∨ d = -1 → ∃ u, G.Adj u v ∧ row u = row v ∧ ht u = ht v + d) ∧
          ∀ a < w, let b := if a + 1 = w then 0 else a + 1
                   let t := if a + 1 = w then z else 0
                   (row v = a → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = b ∧ ht u = ht v + t - d) ∧
                   (row v = b → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = a ∧ ht u = ht v - t + d) := by
  have hτ_init_val : ValidIso psi0 15000 false 0 (u₂ - u₁) :=
    collision_is_trans hcov hu₁ hu₂ hcol
  have hτ_init_ne : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hτ_init_bn : hexNorm (u₂ - u₁) ≤ 802 :=
    (hexNorm_sub_le u₂ u₁).trans (by omega)
  let Pmin : ℕ → Prop := fun n =>
    ∃ τ : Lat, τ ≠ 0 ∧ hexNorm τ = n ∧ ValidIso psi0 15000 false 0 τ
  have hPmin_ex : ∃ n, Pmin n := ⟨hexNorm (u₂ - u₁), u₂ - u₁, hτ_init_ne, rfl, hτ_init_val⟩
  set w : ℕ := Nat.find hPmin_ex
  obtain ⟨τ₀, hτ₀_ne, hτ₀_norm, hτ₀_val⟩ := Nat.find_spec hPmin_ex
  change hexNorm τ₀ = w at hτ₀_norm
  have hw_le : w ≤ 802 := by
    have hle := Nat.find_min' hPmin_ex ⟨u₂ - u₁, hτ_init_ne, rfl, hτ_init_val⟩
    omega
  have hw_min : ∀ τ : Lat, τ ≠ 0 → ValidIso psi0 15000 false 0 τ → w ≤ hexNorm τ :=
    fun τ hne' hval' => Nat.find_min' hPmin_ex ⟨τ, hne', rfl, hval'⟩
  have hw_ge3 : 3 ≤ w := by
    rw [← hτ₀_norm]
    exact trans_hexNorm_ge_three hcov (by omega) (by omega) hτ₀_ne hτ₀_val
  obtain ⟨r, hr_fst⟩ := rot_fst_eq_hexNorm τ₀
  let psi : Lat → V := fun u => psi0 (rot (-r) u)
  have hcov' : HexCov G T psi 49000 := hcov.comp_rot (-r)
  have hcov45' : HexCov G T psi 45000 := hcov'.mono (by decide)
  have hpsi0 : psi 0 = x := by dsimp only [psi]; rw [rot_zero_val]; exact hx
  have hrot_id : ∀ u : Lat, rot 0 u = u := fun _ => rfl
  have htrans_rot : ∀ τ : Lat,
      ValidIso psi0 15000 false 0 τ ↔ ValidIso psi 15000 false 0 (rot r τ) := by
    intro τ
    constructor
    · intro h u hu
      dsimp only [psi, affIso, linIso]
      change psi0 (rot (-r) (u + rot r τ)) = psi0 (rot (-r) u)
      rw [rot_add, rot_rot, neg_add_cancel, hrot_id]
      exact h (rot (-r) u) (by rw [hexNorm_rot]; exact hu)
    · intro h u hu
      have h1 := h (rot r u) (by rw [hexNorm_rot]; exact hu)
      dsimp only [psi, affIso, linIso] at h1
      change psi0 (rot (-r) (rot r u + rot r τ)) = psi0 (rot (-r) (rot r u)) at h1
      rw [← rot_add, rot_rot, neg_add_cancel, hrot_id, rot_rot, neg_add_cancel, hrot_id] at h1
      exact h1
  set τ' := rot r τ₀
  have hτ'_val : ValidIso psi 15000 false 0 τ' := (htrans_rot τ₀).mp hτ₀_val
  have hτ'_norm : hexNorm τ' = w := by rw [hexNorm_rot, hτ₀_norm]
  have hτ'_fst : τ'.1 = (w : ℤ) := by rw [← hτ₀_norm]; exact hr_fst
  set z : ℤ := -τ'.2
  have hτ'_eq : τ' = ((w : ℤ), -z) := Prod.ext hτ'_fst (by simp [z])
  have hz_bounds : 0 ≤ z ∧ z ≤ (w : ℤ) := by
    have h1 := snd_abs_le_hexNorm τ'
    have h2 := sum_abs_le_hexNorm τ'
    rw [hτ'_norm] at h1 h2
    rw [hτ'_eq] at h1 h2
    dsimp at h1 h2
    omega
  have hprim : ∀ a₁ a₂ : Lat, hexNorm a₁ ≤ 401 → hexNorm a₂ ≤ 401 → psi a₁ = psi a₂ →
      ∃ q : ℤ, a₂ - a₁ = smulLat q τ' := by
    intro a₁ a₂ ha₁ ha₂ hpeq
    set τ := a₂ - a₁
    have hτ_bn : hexNorm τ ≤ 802 := (hexNorm_sub_le a₂ a₁).trans (by omega)
    have hτ_val : ValidIso psi 15000 false 0 τ := collision_is_trans hcov' ha₁ ha₂ hpeq
    have hdet0 : ldet τ' τ = 0 := by
      by_contra hne_det
      exact no_rank2_translations hcov' (by omega) hτ_bn hne_det hτ'_val hτ_val
    have hw_pos : (0 : ℤ) < (w : ℤ) := by omega
    set q : ℤ := τ.1 / (w : ℤ)
    set rem : ℤ := τ.1 % (w : ℤ)
    have hdiv : q * (w : ℤ) + rem = τ.1 := Int.ediv_mul_add_emod τ.1 (w : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg τ.1 hw_pos.ne'
    have hrem1 : rem < (w : ℤ) := Int.emod_lt_of_pos τ.1 hw_pos
    set δ : Lat := τ + smulLat (-q) τ'
    have hδ1 : δ.1 = rem := by
      dsimp only [δ]; rw [Prod.fst_add, smulLat, hτ'_fst]; linarith
    have hdet_eq : (w : ℤ) * τ.2 = -z * τ.1 := by
      have h := hdet0
      rw [hτ'_eq] at h
      dsimp only [ldet] at h
      linarith
    have hδ2_mul : (w : ℤ) * δ.2 = -z * rem := by
      dsimp only [δ]; rw [Prod.snd_add, smulLat, hτ'_eq]; dsimp; nlinarith
    have hδ2_bounds : -rem ≤ δ.2 ∧ δ.2 ≤ 0 := by
      constructor <;> nlinarith only [hδ2_mul, hz_bounds.1, hz_bounds.2, hrem0, hw_pos]
    have hδ_norm : hexNorm δ < w := by
      have h1 : δ.1.natAbs = rem.toNat := by rw [hδ1]; omega
      have h2 : δ.2.natAbs ≤ rem.toNat := by omega
      have h3 : (δ.1 + δ.2).natAbs ≤ rem.toNat := by omega
      have hm : hexNorm δ = max δ.1.natAbs (max δ.2.natAbs (δ.1 + δ.2).natAbs) := rfl
      omega
    have hδ_val : ValidIso psi 15000 false 0 δ :=
      ValidIso.add_zsmul_trans hcov45' hτ_val hτ'_val (by omega) (by omega) (-q)
        (show hexNorm (τ + smulLat (-q) τ') ≤ 14000 by change hexNorm δ ≤ 14000; omega)
    have hδ_phi : ValidIso psi0 15000 false 0 (rot (-r) δ) := by
      rw [htrans_rot, rot_rot, add_neg_cancel, hrot_id]; exact hδ_val
    have hδ0 : δ = 0 := by
      by_contra hne0
      have hne' : rot (-r) δ ≠ 0 := fun h => hne0 (by
        have := congrArg (rot r) h
        rw [rot_rot, add_neg_cancel, hrot_id, rot_zero_val] at this; exact this)
      have hle := hw_min (rot (-r) δ) hne' hδ_phi
      rw [hexNorm_rot] at hle
      omega
    refine ⟨q, ?_⟩
    have : τ + smulLat (-q) τ' = 0 := hδ0
    have hneg : smulLat (-q) τ' = -smulLat q τ' := by ext <;> simp [smulLat]
    rw [hneg] at this
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  let rowLat : Lat → ℕ := fun u => (u.1 % (w : ℤ)).toNat
  let htLat : Lat → ℤ := fun u => u.2 + (u.1 / (w : ℤ)) * z
  have hinv : ∀ a₁ a₂ : Lat, hexNorm a₁ ≤ 401 → hexNorm a₂ ≤ 401 → psi a₁ = psi a₂ →
      rowLat a₁ = rowLat a₂ ∧ htLat a₁ = htLat a₂ := by
    intro a₁ a₂ ha₁ ha₂ hpeq
    obtain ⟨q, hq⟩ := hprim a₁ a₂ ha₁ ha₂ hpeq
    have h1 : a₂.1 = a₁.1 + q * (w : ℤ) := by
      have := congrArg Prod.fst hq
      rw [Prod.fst_sub, smulLat, hτ'_fst] at this; linarith
    have h2 : a₂.2 = a₁.2 - q * z := by
      have := congrArg Prod.snd hq
      rw [Prod.snd_sub, smulLat, hτ'_eq] at this; dsimp at this; linarith
    have hw_pos : (0 : ℤ) < (w : ℤ) := by omega
    have hdiv_a₁ := Int.ediv_mul_add_emod a₁.1 (w : ℤ)
    have hrem0 : 0 ≤ a₁.1 % (w : ℤ) := Int.emod_nonneg a₁.1 hw_pos.ne'
    have hrem1 : a₁.1 % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos a₁.1 hw_pos
    have ⟨hdiv2, hmod2⟩ := int_ediv_emod_unique hw_pos
      (show a₂.1 = (w : ℤ) * (a₁.1 / (w : ℤ) + q) + a₁.1 % (w : ℤ) by linarith) hrem0 hrem1
    constructor
    · dsimp only [rowLat]; rw [hmod2]
    · dsimp only [htLat]; rw [hdiv2, h2]; ring
  obtain ⟨hx0, hcard, hstep⟩ := hexPatch_props hcov' hpsi0
  let row : V → ℕ := fun v =>
    if h : ∃ u : Lat, hexNorm u ≤ 401 ∧ psi u = v then rowLat h.choose else 0
  let ht : V → ℤ := fun v =>
    if h : ∃ u : Lat, hexNorm u ≤ 401 ∧ psi u = v then htLat h.choose else 0
  have hrow_eq : ∀ u : Lat, hexNorm u ≤ 401 → row (psi u) = rowLat u := by
    intro u hu
    have hex : ∃ u' : Lat, hexNorm u' ≤ 401 ∧ psi u' = psi u := ⟨u, hu, rfl⟩
    dsimp only [row]; rw [dif_pos hex]
    exact (hinv _ _ hex.choose_spec.1 hu hex.choose_spec.2).1
  have hht_eq : ∀ u : Lat, hexNorm u ≤ 401 → ht (psi u) = htLat u := by
    intro u hu
    have hex : ∃ u' : Lat, hexNorm u' ≤ 401 ∧ psi u' = psi u := ⟨u, hu, rfl⟩
    dsimp only [ht]; rw [dif_pos hex]
    exact (hinv _ _ hex.choose_spec.1 hu hex.choose_spec.2).2
  refine ⟨hexPatch psi, hx0, hcard, hstep, w, hw_ge3, z, row, ht, ?_, ?_⟩
  · intro v
    dsimp only [row]
    split_ifs with h
    · dsimp only [rowLat]
      have hw_pos : (0 : ℤ) < (w : ℤ) := by omega
      have hrem0 : 0 ≤ h.choose.1 % (w : ℤ) := Int.emod_nonneg _ hw_pos.ne'
      have hrem1 : h.choose.1 % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos _ hw_pos
      omega
    · omega
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_hexPatch.mp hv
    have hw_pos : (0 : ℤ) < (w : ℤ) := by omega
    have hdiv_u := Int.ediv_mul_add_emod u.1 (w : ℤ)
    have hrem0 : 0 ≤ u.1 % (w : ℤ) := Int.emod_nonneg u.1 hw_pos.ne'
    have hrem1 : u.1 % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos u.1 hw_pos
    have hnb : ∀ k : Fin 6, G.Adj (psi (u + dir k)) (psi u) ∧ hexNorm (u + dir k) ≤ 401 :=
      fun k => ⟨(hcov'.adj_dir (by omega) k).symm,
                (hexNorm_add_le u (dir k)).trans (by rw [hexNorm_dir]; omega)⟩
    constructor
    · rintro d (rfl | rfl)
      · refine ⟨psi (u + dir 1), (hnb 1).1, ?_, ?_⟩
        · rw [hrow_eq _ (hnb 1).2, hrow_eq _ (by omega)]; simp [rowLat, dir]
        · rw [hht_eq _ (hnb 1).2, hht_eq _ (by omega)]; simp [htLat, dir]; ring
      · refine ⟨psi (u + dir 4), (hnb 4).1, ?_, ?_⟩
        · rw [hrow_eq _ (hnb 4).2, hrow_eq _ (by omega)]; simp [rowLat, dir]
        · rw [hht_eq _ (hnb 4).2, hht_eq _ (by omega)]; simp [htLat, dir]; ring
    · intro a ha
      dsimp only
      constructor
      · intro hrv d hd
        rw [hrow_eq _ (by omega)] at hrv
        have hu_mod : u.1 % (w : ℤ) = (a : ℤ) := by dsimp only [rowLat] at hrv; omega
        have hstep_plus : (u.1 + 1) / (w : ℤ) = u.1 / (w : ℤ) + (if a + 1 = w then 1 else 0) ∧
            ((u.1 + 1) % (w : ℤ)).toNat = (if a + 1 = w then 0 else a + 1) := by
          by_cases hwrap : a + 1 = w
          · rw [if_pos hwrap, if_pos hwrap]
            have ⟨hd', hm'⟩ := int_ediv_emod_unique hw_pos
              (show u.1 + 1 = (w : ℤ) * (u.1 / (w : ℤ) + 1) + 0 by linarith) le_rfl hw_pos
            exact ⟨hd', by rw [hm']; rfl⟩
          · rw [if_neg hwrap, if_neg hwrap]
            have ⟨hd', hm'⟩ := int_ediv_emod_unique hw_pos
              (show u.1 + 1 = (w : ℤ) * (u.1 / (w : ℤ)) + ((a : ℤ) + 1) by linarith)
              (by omega) (by omega)
            exact ⟨by omega, by rw [hm']; omega⟩
        rcases hd with rfl | rfl
        · refine ⟨psi (u + dir 0), (hnb 0).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 0).2]; dsimp only [rowLat]; simp only [dir, Prod.fst_add]
            exact hstep_plus.2
          · rw [hht_eq _ (hnb 0).2, hht_eq _ (by omega)]
            dsimp only [htLat]; simp only [dir, Prod.fst_add, Prod.snd_add]
            rw [hstep_plus.1]; split_ifs <;> ring
        · refine ⟨psi (u + dir 5), (hnb 5).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 5).2]; dsimp only [rowLat]; simp only [dir, Prod.fst_add]
            exact hstep_plus.2
          · rw [hht_eq _ (hnb 5).2, hht_eq _ (by omega)]
            dsimp only [htLat]; simp only [dir, Prod.fst_add, Prod.snd_add]
            rw [hstep_plus.1]; split_ifs <;> ring
      · intro hrv d hd
        rw [hrow_eq _ (by omega)] at hrv
        have hstep_minus : (u.1 - 1) / (w : ℤ) = u.1 / (w : ℤ) - (if a + 1 = w then 1 else 0) ∧
            ((u.1 - 1) % (w : ℤ)).toNat = a := by
          by_cases hwrap : a + 1 = w
          · rw [if_pos hwrap] at hrv ⊢
            have hu_mod : u.1 % (w : ℤ) = 0 := by dsimp only [rowLat] at hrv; omega
            have ⟨hd', hm'⟩ := int_ediv_emod_unique hw_pos
              (show u.1 - 1 = (w : ℤ) * (u.1 / (w : ℤ) - 1) + (a : ℤ) by linarith)
              (by omega) (by omega)
            exact ⟨hd', by rw [hm']; omega⟩
          · rw [if_neg hwrap] at hrv ⊢
            have hu_mod : u.1 % (w : ℤ) = (a : ℤ) + 1 := by dsimp only [rowLat] at hrv; omega
            have ⟨hd', hm'⟩ := int_ediv_emod_unique hw_pos
              (show u.1 - 1 = (w : ℤ) * (u.1 / (w : ℤ)) + (a : ℤ) by linarith)
              (by omega) (by omega)
            exact ⟨by omega, by rw [hm']; omega⟩
        rcases hd with rfl | rfl
        · refine ⟨psi (u + dir 3), (hnb 3).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 3).2]; dsimp only [rowLat]; simp only [dir, Prod.fst_add]
            have : u.1 + -1 = u.1 - 1 := by ring
            rw [this]; exact hstep_minus.2
          · rw [hht_eq _ (hnb 3).2, hht_eq _ (by omega)]
            dsimp only [htLat]; simp only [dir, Prod.fst_add, Prod.snd_add]
            have : u.1 + -1 = u.1 - 1 := by ring
            rw [this, hstep_minus.1]; split_ifs <;> ring
        · refine ⟨psi (u + dir 2), (hnb 2).1, ?_, ?_⟩
          · rw [hrow_eq _ (hnb 2).2]; dsimp only [rowLat]; simp only [dir, Prod.fst_add]
            have : u.1 + -1 = u.1 - 1 := by ring
            rw [this]; exact hstep_minus.2
          · rw [hht_eq _ (hnb 2).2, hht_eq _ (by omega)]
            dsimp only [htLat]; simp only [dir, Prod.fst_add, Prod.snd_add]
            have : u.1 + -1 = u.1 - 1 := by ring
            rw [this, hstep_minus.1]; split_ifs <;> ring

theorem h3_of_triSystem (T : TriSystem G) (x : V)
    (hdeg : ∀ y, ∀ p : G.Walk x y, p.length ≤ R_rad → (G.neighborSet y).ncard = 6) :
    ∃ P : ℕ → Finset V, x ∈ P 0 ∧ (P 400).card ≤ 10000000 ∧
      (∀ i < 400, ∀ v ∈ P i, ∀ u, u = v ∨ G.Adj u v → u ∈ P (i + 1)) ∧
      ∃ w : ℕ, 3 ≤ w ∧ ∃ (z : ℤ) (row : V → ℕ) (ht : V → ℤ),
        (∀ v, row v < w) ∧
        ∀ v ∈ P 399,
          (∀ d : ℤ, d = 1 ∨ d = -1 → ∃ u, G.Adj u v ∧ row u = row v ∧ ht u = ht v + d) ∧
          ∀ a < w, let b := if a + 1 = w then 0 else a + 1
                   let t := if a + 1 = w then z else 0
                   (row v = a → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = b ∧ ht u = ht v + t - d) ∧
                   (row v = b → ∀ d : ℤ, d = 0 ∨ d = 1 →
                     ∃ u, G.Adj u v ∧ row u = a ∧ ht u = ht v - t + d) := by
  have hxdeg : (G.neighborSet x).ncard = 6 := hdeg x SimpleGraph.Walk.nil (Nat.zero_le _)
  have hne_nb : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a₀, ha₀⟩ := hne_nb
  obtain ⟨b₀, _, _, hfab, _, _⟩ := T.two_faces ha₀
  let F₀ : Frame V := (x, a₀, b₀)
  have h0 : GoodFrame T x 0 F₀ := ⟨hfab, ⟨SimpleGraph.Walk.nil, le_rfl⟩⟩
  have hcov : HexCov G T (phi T F₀) 49000 := phi_hexCov T hdeg h0
  have hphi0 : phi T F₀ 0 = x := rfl
  by_cases hinj : ∀ u₁ u₂ : Lat, hexNorm u₁ ≤ 401 → hexNorm u₂ ≤ 401 →
      phi T F₀ u₁ = phi T F₀ u₂ → u₁ = u₂
  · exact h3_case_inj hcov hphi0 hinj
  · push Not at hinj
    obtain ⟨u₁, u₂, hu₁, hu₂, hcol, hne⟩ := hinj
    exact h3_case_cyl hcov hphi0 hu₁ hu₂ hcol hne

end CovTheory

end H3Geom


theorem OMA.solution : OMA.R_opg_domination_in_plane_triangulations_R1_H1_R2.H3 := by
  classical
  refine ⟨H3Geom.R_rad, ?_⟩
  intro V _ G ht _ x hdeg
  have hx6 : (G.neighborSet x).ncard = 6 := hdeg x SimpleGraph.Walk.nil (Nat.zero_le _)
  have hcard : 3 < Fintype.card V := by
    have h1 : (G.neighborSet x).toFinset.card = 6 := by
      rwa [← Set.ncard_eq_toFinset_card']
    have h2 : (G.neighborSet x).toFinset.card ≤ Fintype.card V := by
      simpa [Finset.card_univ] using (G.neighborSet x).toFinset.card_le_univ
    omega
  obtain ⟨T⟩ := PlaneDrawing.mkTriSystem G ht hcard
  exact H3Geom.h3_of_triSystem T x hdeg
