import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @William7743

/-!
# Smooth projective padding and transfer of diagonal rows

Given a continuous ambient map with local homogeneous polynomial
representatives on a smooth source, enlarge the source to the requested
dimension by taking a Segre product with projective space. A constant
section is a right inverse to the first projection on the original source.

For each nonzero Segre column, substitute its coordinates in the given
tuple and multiply the tuple by one nonzero coordinate of that column.
This keeps the new presentation valid even for original degree zero.
The common projective formula has a smooth ambient extension.
The small-support bound follows by projective elimination. Closedness
and both circle characters pull back along the complex tangent maps,
using extra coordinates when the dimension of the target test is larger.
The two period comparisons hold on the actual smooth cycles, while the
chain equality on the section holds for continuous simplices.

This proves the full compatibility assertion. It does not assert detection
of the ordinary cohomology of singular varieties by smooth sources.

The geometric and analytic lemmas and the Segre calculations are adapted
from @William7743, wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H3,
Git blob 4b91d4bba502a7042cdee6ce62751d17c5d6cf1a.
The original problem is by @Hennyrick, with reductions by @zxcipo753,
@Falcury and @William7743, and earlier contributions by @vavo and
others credited inline. Apache-2.0.
-/

/- H3CompactLink -/
section
/-!
## Compact connected links inside a strict sublevel

A link records an actual compact preconnected set with its endpoints.
In particular, for a continuous function every link in a strict sublevel
is contained in some smaller closed sublevel.
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
  {S D : Set T} {x y z : T} {f : T → ℝ} {t : ℝ}

def Link (S : Set T) (x y : T) :=
  ∃ K : Set T, IsCompact K ∧ IsPreconnected K ∧ K ⊆ S ∧ x ∈ K ∧ y ∈ K

lemma Link.refl (hx : x ∈ S) : Link S x x :=
  ⟨{x},isCompact_singleton,isPreconnected_singleton,singleton_subset_iff.mpr hx,rfl,rfl⟩

lemma Link.symm : Link S x y → Link S y x := by
  rintro ⟨K,h,c,s,a,b⟩
  exact ⟨K,h,c,s,b,a⟩

lemma Link.trans : Link S x y → Link S y z → Link S x z := by
  rintro ⟨K,h,c,s,a,b⟩ ⟨L,g,d,t,e,f⟩
  exact ⟨K ∪ L,h.union g,IsPreconnected.union y b e c d,union_subset s t,Or.inl a,Or.inr f⟩

lemma Link.mono (l : Link S x y) (sub : S ⊆ D) : Link D x y := by
  obtain ⟨K,h,c,s,a,b⟩ := l
  exact ⟨K,h,c,s.trans sub,a,b⟩

lemma Link.map {V : Set U} (l : Link S x y) {u : T → U}
    (cu : ContinuousOn u S) (sub : MapsTo u S V) : Link V (u x) (u y) := by
  obtain ⟨K,h,c,s,a,b⟩ := l
  exact ⟨u '' K,h.image_of_continuousOn (cu.mono s),c.image _ (cu.mono s),
    (image_mono s).trans sub.image_subset,mem_image_of_mem _ a,mem_image_of_mem _ b⟩

lemma Link.cannot_split {V W : Set T} (l : Link S x y) (ov : IsOpen V) (ow : IsOpen W)
    (dis : Disjoint V W) (vx : x ∈ V) (wy : y ∈ W) (cov : S ⊆ V ∪ W) : False := by
  obtain ⟨K,_,c,s,a,b⟩ := l
  obtain ⟨u,_,hu,hw⟩ := c V W ov ow (s.trans cov) ⟨x,a,vx⟩ ⟨y,b,wy⟩
  exact disjoint_left.mp dis hu hw

def Low (S : Set T) (f : T → ℝ) (t : ℝ) := {x ∈ S | f x < t}
def Level (S : Set T) (f : T → ℝ) (t : ℝ) := {x ∈ S | f x ≤ t}

lemma Link.lower (l : Link (Low S f t) x y) (cf : ContinuousOn f S) :
    ∃ s < t, Link (Level S f s) x y := by
  obtain ⟨K,h,c,sub,a,b⟩ := l
  obtain ⟨u,hu,top⟩ := h.exists_isMaxOn ⟨x,a⟩ (cf.mono (fun _ h => (sub h).1))
  exact ⟨f u,(sub hu).2,K,h,c,fun _ h => ⟨(sub h).1,top h⟩,a,b⟩

def LocallyLinked (S : Set T) (x : T) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, Link S y z

lemma LocallyLinked.disjoint (loc : LocallyLinked S z) (x : T) :
    ¬ (z ∈ closure {u ∈ S | Link S x u} ∧ z ∈ closure {u ∈ S | ¬Link S x u}) := by
  obtain ⟨U,hU,l⟩ := loc
  rintro ⟨h,g⟩
  obtain ⟨a,ha,sa,ba⟩ := mem_closure_iff_nhds.mp h U hU
  obtain ⟨b,hb,sb,bb⟩ := mem_closure_iff_nhds.mp g U hU
  exact bb (ba.trans (l a ⟨ha,sa⟩ b ⟨hb,sb⟩))

lemma link_of_connected (con : IsPreconnected S)
    (loc : ∀ z ∈ S, LocallyLinked S z) (hx : x ∈ S) (hy : y ∈ S) : Link S x y := by
  by_contra bad
  have cover : S ⊆ closure {u ∈ S | Link S x u} ∪ closure {u ∈ S | ¬Link S x u} := by
    intro u hu
    by_cases h : Link S x u
    · exact Or.inl (subset_closure ⟨hu,h⟩)
    exact Or.inr (subset_closure ⟨hu,h⟩)
  obtain ⟨u,hu,meet⟩ := isPreconnected_closed_iff.mp con _ _ isClosed_closure isClosed_closure cover
    ⟨x,hx,subset_closure ⟨hx,Link.refl hx⟩⟩ ⟨y,hy,subset_closure ⟨hy,bad⟩⟩
  exact (loc u hu).disjoint x meet

lemma separation (compact : IsCompact S) [T2Space T]
    (loc : ∀ z ∈ S, LocallyLinked D z) (sub : D ⊆ S) (dense : S ⊆ closure D)
    (hx : x ∈ D) (hy : y ∈ D) (bad : ¬Link D x y) :
    ∃ K L : Set T, IsClosed K ∧ IsClosed L ∧ Disjoint K L ∧ x ∈ K ∧ y ∈ L ∧ S ⊆ K ∪ L := by
  let A := {u ∈ D | Link D x u}
  let B := {u ∈ D | ¬Link D x u}
  have a : closure A ⊆ S := closure_minimal (fun _ h => sub h.1) compact.isClosed
  have cover : D = A ∪ B := by ext; simp only [A,B,mem_union,mem_ofPred_eq]; tauto
  refine ⟨closure A,closure B,isClosed_closure,isClosed_closure,?_,subset_closure ⟨hx,Link.refl hx⟩,
    subset_closure ⟨hy,bad⟩,?_⟩
  · exact disjoint_left.mpr (fun z hz h => (loc z (a hz)).disjoint x ⟨hz,h⟩)
  · rwa [← closure_union,← cover]

end Route04.Barrier
end
end

/- H3NoBarrier -/
section
/-!
## No positive separating level

Compactness turns a separation at one level into a separation slightly
above it.  At a positive minimax level the local links imply that two
different lower link classes have disjoint closures. The resulting
separation would persist above their minimax value, a contradiction.
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {T : Type} [TopologicalSpace T]
  {S : Set T} {x y : T} {f : T → ℝ} {t : ℝ}

def CompactLevels (S : Set T) (f : T → ℝ) := ∀ t, IsCompact (Level S f t)

def LocalLower (S : Set T) (f : T → ℝ) :=
  ∀ t : ℝ, 0 < t → ∀ x ∈ Level S f t, x ∈ closure (Low S f t) ∧ LocallyLinked (Low S f t) x

lemma enlarge_level (cf : ContinuousOn f S) (cp : CompactLevels S f) {U : Set T}
    (op : IsOpen U) (sub : Level S f t ⊆ U) : ∃ a > t, Level S f a ⊆ U := by
  let K := Level S f (t+1) ∩ Uᶜ
  have comp : IsCompact K := (cp (t+1)).inter_right op.isClosed_compl
  by_cases ne : K.Nonempty
  · obtain ⟨u,hu,mini⟩ := comp.exists_isMinOn ne (cf.mono (fun _ h => h.1.1))
    have gt : t < f u := lt_of_not_ge (fun h => hu.2 (sub ⟨hu.1.1,h⟩))
    obtain ⟨a,ha,hb⟩ := exists_between gt
    refine ⟨a,ha,?_⟩
    rintro y ⟨hy,le⟩
    by_contra miss
    have hyk : y ∈ K := ⟨⟨hy,le.trans (hb.le.trans hu.1.2)⟩,miss⟩
    exact hb.not_ge ((mini hyk).trans le)
  refine ⟨t+1,lt_add_one _,?_⟩
  intro u hu
  exact by_contra (fun miss => ne ⟨u,hu,miss⟩)

variable [NormalSpace T]

lemma strict_lower_bound (cf : ContinuousOn f S) (cp : CompactLevels S f)
    {K L : Set T} (ck : IsClosed K) (cl : IsClosed L) (dis : Disjoint K L)
    (kx : x ∈ K) (ly : y ∈ L) (cover : Level S f t ⊆ K ∪ L) :
    ∃ a > t, ∀ b, Link (Level S f b) x y → a ≤ b := by
  obtain ⟨U,V,ou,ov,ku,lv,d⟩ := normal_separation ck cl dis
  obtain ⟨a,gt,sub⟩ := enlarge_level cf cp (ou.union ov) (cover.trans (union_subset_union ku lv))
  refine ⟨a,gt,?_⟩
  intro b link
  apply le_of_not_gt
  intro lt
  exact link.cannot_split ou ov d (ku kx) (lv ly)
    (fun _ h => sub ⟨h.1,h.2.trans lt.le⟩)

omit [NormalSpace T] in
lemma some_level (cf : ContinuousOn f S) (con : IsPreconnected S) (loc : LocalLower S f)
    (hx : x ∈ S) (hy : y ∈ S) : ∃ a, Link (Level S f a) x y := by
  have l : ∀ z ∈ S, LocallyLinked S z := by
    intro z hz
    let t := max 0 (f z) + 1
    have pos : 0 < t := (le_max_left _ _).trans_lt (lt_add_one _)
    have lt : f z < t := (le_max_right _ _).trans_lt (lt_add_one _)
    obtain ⟨U,hU,local'⟩ := (loc t pos z ⟨hz,lt.le⟩).2
    have pre : {w | f w < t} ∈ 𝓝[S] z := cf z hz (gt_mem_nhds lt)
    obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp pre
    refine ⟨U ∩ V,inter_mem hU hV,?_⟩
    rintro a ⟨⟨ua,va⟩,sa⟩ b ⟨⟨ub,vb⟩,sb⟩
    exact (local' a ⟨ua,sa,sub ⟨va,sa⟩⟩ b ⟨ub,sb,sub ⟨vb,sb⟩⟩).mono (fun _ h => h.1)
  obtain ⟨K,compact,connect,sub,kx,ky⟩ := link_of_connected con l hx hy
  obtain ⟨u,_,top⟩ := compact.exists_isMaxOn ⟨x,kx⟩ (cf.mono sub)
  exact ⟨f u,K,compact,connect,fun _ h => ⟨sub h,top h⟩,kx,ky⟩

variable [T2Space T]

theorem zero_preconnected (cf : ContinuousOn f S) (cp : CompactLevels S f)
    (con : IsPreconnected S) (loc : LocalLower S f) :
    IsPreconnected (Level S f 0) := by
  rw [isPreconnected_closed_iff]
  intro K L ck cl cover hx hy
  obtain ⟨x,sx,kx⟩ := hx
  obtain ⟨y,sy,ly⟩ := hy
  by_contra fail
  have dis : Disjoint (Level S f 0 ∩ K) (Level S f 0 ∩ L) :=
    disjoint_left.mpr (fun z a b => fail ⟨z,a.1,a.2,b.2⟩)
  have closed := (cp 0).isClosed
  have union : Level S f 0 ⊆ (Level S f 0 ∩ K) ∪ (Level S f 0 ∩ L) :=
    fun z hz => (cover hz).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  obtain ⟨a,gt,bound⟩ := strict_lower_bound cf cp (closed.inter ck) (closed.inter cl)
    dis (x:=x) (y:=y) ⟨sx,kx⟩ ⟨sy,ly⟩ union
  let costs := {b : ℝ | Link (Level S f b) x y}
  have nonempty : costs.Nonempty := some_level cf con loc sx.1 sy.1
  have below : a ∈ lowerBounds costs := fun _ h => bound _ h
  let r := sInf costs
  have positive : 0 < r := gt.trans_le (le_csInf nonempty below)
  have no : ¬Link (Low S f r) x y := by
    intro h
    obtain ⟨b,br,link⟩ := h.lower cf
    exact br.not_ge (csInf_le (show BddBelow costs from ⟨a,below⟩) link)
  obtain ⟨U,V,cu,cv,sep,ux,vy,cov⟩ := separation (cp r) (D:=Low S f r)
    (fun z hz => (loc r positive z hz).2) (fun _ hz => ⟨hz.1,hz.2.le⟩)
    (fun z hz => (loc r positive z hz).1)
    ⟨sx.1,sx.2.trans_lt positive⟩ ⟨sy.1,sy.2.trans_lt positive⟩ no
  obtain ⟨s,rs,hs⟩ := strict_lower_bound cf cp cu cv sep ux vy cov
  exact rs.not_ge (le_csInf nonempty (fun _ h => hs _ h))

end Route04.Barrier
end
end

/- H3Directions -/
section
/-!
## Descending along one of a compact set of directions
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter Metric
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} {K : Set E} {t : ℝ}

def D1 (g : E → ℝ) (x v : E) := fderiv ℝ g x v
def D2 (g : E → ℝ) (x v : E) := fderiv ℝ (fderiv ℝ g) x v v

lemma uniform_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {x : A} {S : Set B} {P : A × B → Prop} (compact : IsCompact S)
    (hp : ∀ b ∈ S, ∀ᶠ p in 𝓝 (x,b), P p) :
    ∀ᶠ y in 𝓝 x, ∀ b ∈ S, P (y,b) := by
  have sub : {x} ×ˢ S ⊆ interior {q | P q} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl := mem_singleton_iff.mp ha
    exact mem_interior_iff_mem_nhds.mpr (hp b hb)
  obtain ⟨U,V,ou,_,hx,sv,h⟩ := generalized_tube_lemma isCompact_singleton compact
    isOpen_interior sub
  filter_upwards [ou.mem_nhds (hx (mem_singleton x))] with y hy b hb
  exact interior_subset (h (show (y,b) ∈ U ×ˢ V from ⟨hy,sv hb⟩))

lemma uniform_strip {P : E × E → Prop} (compact : IsCompact K)
    (good : ∀ v ∈ K, ∀ᶠ q in 𝓝 (x,v), P q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ v ∈ K, ∀ s ∈ Icc (0:ℝ) δ, P (y+s • v,v) := by
  have h : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ v ∈ K, P (p.1 + p.2 • v,v) := by
    apply uniform_near (P:=fun p : (E × ℝ) × E => P (p.1.1 + p.1.2 • p.2,p.2)) compact
    intro v hv
    have c : Continuous (fun p : (E × ℝ) × E => (p.1.1 + p.1.2 • p.2,p.2)) := by fun_prop
    apply (c.continuousAt).eventually
    simpa using good v hv
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,pos,b⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε/2,half_pos pos,?_⟩
  filter_upwards [hu] with y hy v hkv s hs
  have sv : s ∈ V := by
    apply b
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self pos)
  exact sub (show (y,s) ∈ U ×ˢ V from ⟨hy,sv⟩) v hkv

lemma falling {f h : ℝ → ℝ} (pos : 0 < t)
    (der : ∀ s ∈ Icc 0 t, HasDerivAt f (h s) s)
    (neg : ∀ s ∈ Ioo 0 t, h s < 0) : f t < f 0 := by
  have cf : ContinuousOn f (Icc 0 t) := fun s hs => (der s hs).continuousAt.continuousWithinAt
  obtain ⟨b,hb,eq⟩ := exists_hasDerivAt_eq_slope f h pos cf (fun s hs => der s (Ioo_subset_Icc_self hs))
  have q := neg b hb
  rw [eq,sub_zero,div_lt_iff₀ pos,zero_mul,sub_neg] at q
  exact q

lemma along_line (x v : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v s := by
  simpa using (((hasDerivAt_id' s).smul_const v).const_add x)

lemma line_first {s : ℝ} (dg : DifferentiableAt ℝ g (x+s • v)) :
    HasDerivAt (fun r : ℝ => g (x+r • v)) (D1 g (x+s • v) v) s :=
  dg.hasFDerivAt.comp_hasDerivAt s (along_line x v s)

lemma line_second {s : ℝ} (dg : ContDiffAt ℝ 2 g (x+s • v)) :
    HasDerivAt (fun r : ℝ => D1 g (x+r • v) v) (D2 g (x+s • v) v) s := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ g) (x+s • v) := dg.fderiv_right_succ
  have d := (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (along_line x v s)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s d

lemma drop_first (pos : 0 < t)
    (h : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g (x+s • v) ∧ D1 g (x+s • v) v < 0) :
    g (x+t • v) < g x := by
  simpa only [zero_smul,add_zero] using falling (f:=fun r => g (x+r • v))
    (h:=fun r => D1 g (x+r • v) v) pos (fun _ hs => line_first (h _ hs).1)
    (fun _ hs => (h _ (Ioo_subset_Icc_self hs)).2)

lemma drop_second (pos : 0 < t) (nonpos : D1 g x v ≤ 0)
    (h : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 g (x+s • v) ∧ D2 g (x+s • v) v < 0) :
    g (x+t • v) < g x := by
  have dec (s) (hs : s ∈ Ioo 0 t) : D1 g (x+s • v) v < 0 := by
    have sub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2.le
    have q := falling (f:=fun r => D1 g (x+r • v) v) (h:=fun r => D2 g (x+r • v) v)
      hs.1 (fun _ hr => line_second (h _ (sub hr)).1)
      (fun _ hr => (h _ (sub (Ioo_subset_Icc_self hr))).2)
    simpa only [zero_smul,add_zero] using q.trans_le (by simpa using nonpos)
  simpa only [zero_smul,add_zero] using falling (f:=fun r => g (x+r • v))
    (h:=fun r => D1 g (x+r • v) v) pos
    (fun _ hs => line_first ((h _ hs).1.differentiableAt (by decide))) dec

end Route04.Barrier
end
end

/- H3Escape -/
section
/-!
## Local links from uniform descent

The endpoint of each short ray from the center belongs to the interior.
Compactness of the direction set lets us translate every endpoint along
a small ball. This connects the chosen ray from a nearby point to the
central family, even when the choice of ray is discontinuous.
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter Metric
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x y : E} {K S U : Set E} {δ : ℝ}

lemma link_convex (c : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) : Link S x y := by
  refine ⟨segment ℝ x y,?_,(convex_segment x y).isPreconnected,c.segment_subset hx hy,
    left_mem_segment _ _ _,right_mem_segment _ _ _⟩
  rw [← Path.range_segment]
  exact isCompact_range (Path.segment x y).continuous

lemma link_open (h : S ∈ 𝓝 x) : LocallyLinked S x := by
  obtain ⟨ε,pos,b⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨ball x ε,ball_mem_nhds x pos,fun _ hy _ hz =>
    (link_convex (convex_ball x ε) hy.1 hz.1).mono b⟩

lemma escape (compact : IsCompact K) (con : IsConnected K) (pos : 0 < δ)
    (ray : ∀ v ∈ K, ∀ s ∈ Ioc (0:ℝ) δ, S ∈ 𝓝 (x + s • v))
    (move : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ v ∈ K, ∀ s ∈ Icc (0:ℝ) δ, y + s • v ∈ S) :
    x ∈ closure S ∧ LocallyLinked S x := by
  obtain ⟨w,hw⟩ := con.nonempty
  constructor
  · apply mem_closure_iff_nhds.mpr
    intro V hV
    have c : Continuous (fun s : ℝ => x + s • w) := by fun_prop
    have near : ∀ᶠ s : ℝ in 𝓝 (0:ℝ), x+s • w ∈ V :=
      (c.continuousAt).eventually (by simpa using hV)
    obtain ⟨s,hs,h⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT pos))).exists
    exact ⟨_,hs,mem_of_mem_nhds (ray w hw s h)⟩
  have ends : ∀ᶠ y in 𝓝 x, ∀ v ∈ K, y+δ • v ∈ S := by
    apply uniform_near (P:=fun q : E × E => q.1 + δ • q.2 ∈ S) compact
    intro v hv
    have c : Continuous (fun q : E × E => q.1 + δ • q.2) := by fun_prop
    exact (c.continuousAt).eventually (ray v hv δ ⟨pos,le_rfl⟩)
  obtain ⟨ε,hε,ballok⟩ := Metric.eventually_nhds_iff.mp (move.and ends)
  have to_w (y) (hy : y ∈ ball x ε ∩ S) : Link S y (x + δ • w) := by
    obtain ⟨v,hv,allv⟩ := (ballok hy.1).1 hy.2
    have first : Link (Icc 0 δ) 0 δ := link_convex (convex_Icc _ _)
      (left_mem_Icc.mpr pos.le) (right_mem_Icc.mpr pos.le)
    have a : Link S y (y+δ • v) := by
      simpa using first.map (V:=S) (u:=fun s : ℝ => y+s • v)
        (by fun_prop) (fun {s} hs => allv s hs)
    have second := link_convex (convex_ball x ε) hy.1 (mem_ball_self hε)
    have b : Link S (y+δ • v) (x+δ • v) :=
      second.map (u:=fun z : E => z+δ • v) (by fun_prop) (fun {_} hz => (ballok hz).2 v hv)
    have third : Link K v w := ⟨K,compact,con.isPreconnected,Subset.rfl,hv,hw⟩
    exact a.trans (b.trans (third.map (u:=fun z : E => x+δ • z) (by fun_prop)
      (fun {z} hz => mem_of_mem_nhds (ray z hz δ ⟨pos,le_rfl⟩))))
  exact ⟨ball x ε,ball_mem_nhds x hε,fun y hy z hz => (to_w y hy).trans (to_w z hz).symm⟩

lemma local_descent (op : IsOpen U) (hx : x ∈ U) (le : g x ≤ 0)
    (compact : IsCompact K) (con : IsConnected K)
    {P : E × E → Prop} {R : E → E → Prop}
    (good : ∀ v ∈ K, ∀ᶠ q in 𝓝 (x,v), P q ∧ ContinuousAt g q.1)
    (center : ∀ v ∈ K, R x v)
    (choose : ∀ y, ∃ v ∈ K, R y v)
    (drop : ∀ y v t, R y v → 0 < t → (∀ s ∈ Icc (0:ℝ) t, P (y+s • v,v)) → g (y+t • v) < g y) :
    x ∈ closure (Low U g 0) ∧ LocallyLinked (Low U g 0) x := by
  have gp (v) (hv : v ∈ K) :
      ∀ᶠ q in 𝓝 (x,v), (P q ∧ ContinuousAt g q.1) ∧ q.1 ∈ U :=
    (good v hv).and (continuous_fst.continuousAt.eventually (op.mem_nhds hx))
  obtain ⟨δ,pos,all⟩ := uniform_strip (P:=fun q => (P q ∧ ContinuousAt g q.1) ∧ q.1 ∈ U)
    compact gp
  apply escape compact con pos
  · intro v hv s hs
    have H := all.self_of_nhds v hv
    have at_s := H s ⟨hs.1.le,hs.2⟩
    have lt := (drop x v s (center _ hv) hs.1
      (fun t ht => (H t (Icc_subset_Icc_right hs.2 ht)).1.1)).trans_le le
    exact inter_mem (op.mem_nhds at_s.2) (at_s.1.2.eventually (gt_mem_nhds lt))
  filter_upwards [all] with y hy hlow
  obtain ⟨v,hv,hyv⟩ := choose y
  refine ⟨v,hv,fun s hs => ⟨(hy v hv s hs).2,?_⟩⟩
  rcases hs.1.eq_or_lt with rfl | pos'
  · simpa using hlow.2
  exact (drop y v s hyv pos' (fun t ht =>
    (hy v hv t (Icc_subset_Icc_right hs.2 ht)).1.1)).trans hlow.2

end Route04.Barrier
end
end

/- H3Critical -/
section
/-!
## A compact connected family of negative second directions suffices
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} {K U : Set E}

lemma cont_first (h : ContDiffAt ℝ 2 g x) :
    ContinuousAt (fun q : E × E => D1 g q.1 q.2) (x,v) :=
  ((h.continuousAt_fderiv (by decide)).comp continuous_fst.continuousAt).clm_apply
    continuous_snd.continuousAt

lemma cont_second (h : ContDiffAt ℝ 2 g x) :
    ContinuousAt (fun q : E × E => D2 g q.1 q.2) (x,v) := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ g) x := h.fderiv_right_succ
  exact (((h'.continuousAt_fderiv one_ne_zero).comp continuous_fst.continuousAt).clm_apply
    continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt

lemma first_descent (op : IsOpen U) (hx : x ∈ U) (le : g x ≤ 0)
    (h : ContDiffAt ℝ 2 g x) (neg : D1 g x v < 0) :
    x ∈ closure (Low U g 0) ∧ LocallyLinked (Low U g 0) x := by
  apply local_descent op hx le (K:={v}) isCompact_singleton isConnected_singleton
    (P:=fun q => DifferentiableAt ℝ g q.1 ∧ D1 g q.1 q.2 < 0) (R:=fun _ _ => True)
  · rintro w rfl'
    obtain rfl := mem_singleton_iff.mp rfl'
    filter_upwards [continuous_fst.continuousAt.eventually (h.eventually (by decide)),
      (cont_first h (v:=w)).eventually (gt_mem_nhds neg)] with q hq lt
    exact ⟨⟨hq.differentiableAt (by decide),lt⟩,hq.continuousAt⟩
  · exact fun _ _ => trivial
  · exact fun _ => ⟨v,rfl,trivial⟩
  exact fun _ _ _ _ pos hh => drop_first pos hh

lemma neg_flip (g : E → ℝ) (x v : E) : D1 g x (-v) = -D1 g x v := by simp [D1]

lemma second_descent (op : IsOpen U) (hx : x ∈ U) (le : g x ≤ 0)
    (h : ContDiffAt ℝ 2 g x) (compact : IsCompact K) (con : IsConnected K)
    (hv : v ∈ K) (hn : -v ∈ K) (neg : ∀ w ∈ K, D2 g x w < 0) :
    x ∈ closure (Low U g 0) ∧ LocallyLinked (Low U g 0) x := by
  by_cases regular : ∃ w, D1 g x w < 0
  · obtain ⟨w,hw⟩ := regular
    exact first_descent op hx le h hw
  apply local_descent op hx le compact con
    (P:=fun q => ContDiffAt ℝ 2 g q.1 ∧ D2 g q.1 q.2 < 0) (R:=fun y w => D1 g y w ≤ 0)
  · intro w hw
    filter_upwards [continuous_fst.continuousAt.eventually (h.eventually (by decide)),
      (cont_second h (v:=w)).eventually (gt_mem_nhds (neg w hw))] with q hq lt
    exact ⟨⟨hq,lt⟩,hq.continuousAt⟩
  · intro w _
    exact le_of_not_gt fun pos => regular ⟨-w,by rw [neg_flip]; exact neg_neg_of_pos pos⟩
  · intro y
    rcases le_total (D1 g y v) 0 with np | pos
    · exact ⟨v,hv,np⟩
    exact ⟨-v,hn,by rw [neg_flip]; exact neg_nonpos.mpr pos⟩
  exact fun _ _ _ np pos hh => drop_second pos np hh

end Route04.Barrier
end
end

/- H3NegativePlane -/
section
/-!
## Negative complex trace in two directions gives a real negative plane

A real functional and its composition with multiplication by i have
a common nonzero zero on a complex space of dimension at least two.
Applying this to the real polar form yields two orthogonal negative
vectors for the real second derivative, without a symmetry assumption.
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter Module
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℝ} {x : E} {L : Submodule ℂ E} {U : Set E}

def Levi (g : E → ℝ) (x v : E) := D2 g x v + D2 g x (Complex.I • v)

lemma common_zero (dim : 2 ≤ finrank ℂ L) (a : E →L[ℝ] ℝ) :
    ∃ v ∈ L, v ≠ 0 ∧ a v = 0 ∧ a (Complex.I • v) = 0 := by
  let l : L →ₗ[ℝ] ℝ := a.toLinearMap.comp (L.subtype.restrictScalars ℝ)
  let J : L →ₗ[ℝ] L := ((LinearMap.lsmul ℂ L) Complex.I).restrictScalars ℝ
  let p : L →ₗ[ℝ] ℝ × ℝ := l.prod (l.comp J)
  have fail : ¬Injective p := by
    intro inj
    have d := LinearMap.finrank_le_finrank_of_injective inj
    rw [← finrank_mul_finrank ℝ ℂ L,Complex.finrank_real_complex,finrank_prod,finrank_self] at d
    omega
  obtain ⟨v,w,eq,ne⟩ := not_injective_iff.mp fail
  have h : p (v-w) = 0 := by rw [map_sub,eq,sub_self]
  exact ⟨↑(v-w),Subtype.coe_prop _,fun he => ne (sub_eq_zero.mp (Subtype.ext he)),
    congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma negative_perp (dim : 2 ≤ finrank ℂ L)
    (lt : ∀ v ∈ L, v ≠ 0 → Levi g x v < 0) (a : E →L[ℝ] ℝ) :
    ∃ v, D2 g x v < 0 ∧ a v = 0 := by
  obtain ⟨v,hv,ne,p,q⟩ := common_zero dim a
  have h := lt v hv ne
  unfold Levi at h
  rcases lt_or_ge (D2 g x v) 0 with neg | nn
  · exact ⟨v,neg,p⟩
  exact ⟨_,by linarith, q⟩

lemma negative_pair (dim : 2 ≤ finrank ℂ L)
    (lt : ∀ v ∈ L, v ≠ 0 → Levi g x v < 0) :
    ∃ e w, ∀ a b : ℝ, a^2+b^2 = 1 → D2 g x (a • e + b • w) < 0 := by
  let B := fderiv ℝ (fderiv ℝ g) x
  obtain ⟨e,he,_⟩ := negative_perp dim lt 0
  obtain ⟨w,hw,ort⟩ := negative_perp dim lt (B e + B.flip e)
  change B e w + B w e = 0 at ort
  change B e e < 0 at he
  change B w w < 0 at hw
  refine ⟨e,w,fun a b unit => ?_⟩
  have eval : D2 g x (a • e + b • w) = a^2 * B e e + b^2 * B w w := by
    change B (a • e + b • w) (a • e + b • w) = _
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul]
    linear_combination a*b*ort
  rw [eval]
  rcases lt_or_ge 0 (a^2) with ha | ha
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha he)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hw.le)
  have hb : 0 < b^2 := by linarith
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) he.le)
    (mul_neg_of_pos_of_neg hb hw)

lemma descent_of_levi (op : IsOpen U) (hx : x ∈ U) (le : g x ≤ 0)
    (h : ContDiffAt ℝ 2 g x) (dim : 2 ≤ finrank ℂ L)
    (lt : ∀ v ∈ L, v ≠ 0 → Levi g x v < 0) :
    x ∈ closure (Low U g 0) ∧ LocallyLinked (Low U g 0) x := by
  obtain ⟨e,w,pair⟩ := negative_pair dim lt
  let p : ℝ → E := fun t => Real.cos t • e + Real.sin t • w
  have c : Continuous p := by unfold p; fun_prop
  have pos := Real.pi_pos.le
  apply second_descent (v:=e) op hx le h (isCompact_Icc.image c)
    ((isConnected_Icc pos).image p c.continuousOn)
  · exact ⟨0,left_mem_Icc.mpr pos,by simp [p]⟩
  · exact ⟨Real.pi,right_mem_Icc.mpr pos,by simp [p]⟩
  rintro v ⟨t,_,rfl⟩
  exact pair _ _ (by rw [add_comm]; exact Real.sin_sq_add_cos_sq t)

end Route04.Barrier
end
end

/- H3LeviLinear -/
section
/-!
## Second directional derivatives and Levi traces commute with finite sums
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g f : E → ℝ} {x v : E} {α : Type} [Fintype α] {s : α → E → ℝ}

lemma along_near {P : E → Prop} (near : ∀ᶠ y in 𝓝 x, P y) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, P (x+t • v) := by
  have c : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  apply c.continuousAt.eventually
  simpa using near

lemma line_first_near (h : ContDiffAt ℝ 2 g x) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => g (x+r • v)) (D1 g (x+t • v) v) t := by
  filter_upwards [along_near (h.eventually (by decide)) v] with t ht
  exact line_first (ht.differentiableAt (by decide))

lemma line_second_zero (h : ContDiffAt ℝ 2 g x) (v : E) :
    HasDerivAt (fun r : ℝ => D1 g (x+r • v) v) (D2 g x v) 0 := by
  simpa only [zero_smul,add_zero] using line_second (s:=0) (v:=v) (x:=x) (g:=g) (by simpa using h)

lemma second_identify (h : ContDiffAt ℝ 2 g x) {u : ℝ → ℝ} {z : ℝ}
    (first : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun r : ℝ => g (x+r • v)) (u t) t)
    (second : HasDerivAt u z 0) : D2 g x v = z := by
  apply (line_second_zero h v).unique
  apply second.congr_of_eventuallyEq
  filter_upwards [line_first_near h v,first] with t ht ht'
  exact ht.unique ht'

lemma sum_smooth (h : ∀ i, ContDiffAt ℝ 2 (s i) x) :
    ContDiffAt ℝ 2 (fun y => ∑ i, s i y) x :=
  ContDiffAt.sum (fun i _ => h i)

lemma second_sum (h : ∀ i, ContDiffAt ℝ 2 (s i) x) (v : E) :
    D2 (fun y => ∑ i, s i y) x v = ∑ i, D2 (s i) x v := by
  apply second_identify (sum_smooth h) (u:=fun t => ∑ i, D1 (s i) (x+t • v) v)
  · have all := eventually_all.mpr (fun i => line_first_near (h i) v)
    filter_upwards [all] with t ht
    exact HasDerivAt.fun_sum (A:=fun i r => s i (x+r • v)) (fun i _ => ht i)
  exact HasDerivAt.fun_sum (A:=fun i r => D1 (s i) (x+r • v) v)
    (fun i _ => line_second_zero (h i) v)

lemma second_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (t : ℝ) (v : E) :
    D2 (fun y => f y - t * g y) x v = D2 f x v - t * D2 g x v := by
  apply second_identify (hf.sub (contDiffAt_const.mul hg))
    (u:=fun r => D1 f (x+r • v) v - t * D1 g (x+r • v) v)
  · filter_upwards [line_first_near hf v,line_first_near hg v] with _ df dg
    exact df.fun_sub (dg.const_mul t)
  exact (line_second_zero hf v).fun_sub ((line_second_zero hg v).const_mul t)

lemma levi_sum (h : ∀ i, ContDiffAt ℝ 2 (s i) x) (v : E) :
    Levi (fun y => ∑ i, s i y) x v = ∑ i, Levi (s i) x v := by
  simp only [Levi,second_sum h,Finset.sum_add_distrib]

lemma levi_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (t : ℝ) (v : E) :
    Levi (fun y => f y - t * g y) x v = Levi f x v - t * Levi g x v := by
  simp only [Levi,second_sub hf hg]; ring

end Route04.Barrier
end
end

/- H3LeviNorm -/
section
/-!
## Levi trace of the squared modulus of a holomorphic function
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter Complex
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E}

lemma smooth_abs2 (h : ContDiffAt ℂ 2 f x) :
    ContDiffAt ℝ 2 (fun y => normSq (f y)) x := by
  have a : ContDiffAt ℝ 2 (fun y => (f y).re) x :=
    reCLM.contDiff.contDiffAt.comp x (h.restrict_scalars ℝ)
  have b : ContDiffAt ℝ 2 (fun y => (f y).im) x :=
    imCLM.contDiff.contDiffAt.comp x (h.restrict_scalars ℝ)
  simpa only [normSq_apply] using (a.mul a).add (b.mul b)

def abs2first (z u : ℂ) : ℝ := 2 * (z.re * u.re + z.im * u.im)
def abs2second (z u w : ℂ) : ℝ := 2 * normSq u + abs2first z w

lemma along_complex {s : ℝ} (h : DifferentiableAt ℂ f (x+s • v)) :
    HasDerivAt (fun r : ℝ => f (x+r • v)) (fderiv ℂ f (x+s • v) v) s := by
  have d := (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (along_line x v s)
  simpa [Function.comp_def] using! d

lemma complex_second (h : ContDiffAt ℂ 2 f x) (v : E) :
    HasDerivAt (fun r : ℝ => fderiv ℂ f (x+r • v) v)
      (fderiv ℂ (fderiv ℂ f) x v v) 0 := by
  have h' : ContDiffAt ℂ 1 (fderiv ℂ f) x := h.fderiv_right_succ
  let ev := ((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ)
  have der : HasDerivAt (fun r : ℝ => fderiv ℂ f (x+r • v))
      (fderiv ℂ (fderiv ℂ f) x v) 0 := by
    have d0 : DifferentiableAt ℂ (fderiv ℂ f) (x+(0:ℝ) • v) := by
      simpa using h'.differentiableAt one_ne_zero
    simpa only [zero_smul,add_zero, Function.comp_def] using!
      (d0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (along_line x v 0)
  simpa [ev,Function.comp_def] using! ev.hasFDerivAt.comp_hasDerivAt 0 der

lemma abs2_first {z : ℝ → ℂ} {u : ℂ} {t : ℝ} (h : HasDerivAt z u t) :
    HasDerivAt (fun s => normSq (z s)) (abs2first (z t) u) t := by
  have a : HasDerivAt (fun s => (z s).re) u.re t := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have b : HasDerivAt (fun s => (z s).im) u.im t := imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [normSq_apply,abs2first]
  convert (a.fun_mul a).fun_add (b.fun_mul b) using 1
  all_goals try rfl
  all_goals ring

lemma abs2_second {z u : ℝ → ℂ} {w : ℂ} {t : ℝ}
    (h : HasDerivAt z (u t) t) (d : HasDerivAt u w t) :
    HasDerivAt (fun s => abs2first (z s) (u s)) (abs2second (z t) (u t) w) t := by
  have a : HasDerivAt (fun s => (z s).re) (u t).re t := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have b : HasDerivAt (fun s => (z s).im) (u t).im t := imCLM.hasFDerivAt.comp_hasDerivAt t h
  have c : HasDerivAt (fun s => (u s).re) w.re t := reCLM.hasFDerivAt.comp_hasDerivAt t d
  have e : HasDerivAt (fun s => (u s).im) w.im t := imCLM.hasFDerivAt.comp_hasDerivAt t d
  simp only [abs2second,normSq_apply,abs2first]
  convert ((a.fun_mul c).fun_add (b.fun_mul e)).const_mul 2 using 1
  all_goals try rfl
  all_goals ring

lemma second_abs2 (h : ContDiffAt ℂ 2 f x) (v : E) :
    D2 (fun y => normSq (f y)) x v =
      abs2second (f x) (fderiv ℂ f x v) (fderiv ℂ (fderiv ℂ f) x v v) := by
  have near : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun r : ℝ => f (x+r • v)) (fderiv ℂ f (x+t • v) v) t := by
    filter_upwards [along_near (h.eventually (by decide)) v] with t ht
    exact along_complex (ht.differentiableAt (by decide))
  apply second_identify (smooth_abs2 h)
    (u:=fun t : ℝ => abs2first (f (x+t • v)) (fderiv ℂ f (x+t • v) v))
  · exact near.mono fun t ht => abs2_first ht
  simpa only [zero_smul,add_zero] using abs2_second near.self_of_nhds (complex_second h v)

lemma levi_abs2 (h : ContDiffAt ℂ 2 f x) (v : E) :
    Levi (fun y => normSq (f y)) x v = 4 * normSq (fderiv ℂ f x v) := by
  have aux (u z w : ℂ) :
      abs2second z u w + abs2second z (I*u) (-w) = 4 * normSq u := by
    simp only [abs2second,abs2first,normSq_apply,I_mul_re,I_mul_im,neg_re,neg_im]; ring
  rw [Levi,second_abs2 h,second_abs2 h,map_smul,map_smul,map_smul,smul_apply,smul_smul,
    I_mul_I,neg_smul,one_smul,smul_eq_mul]
  exact aux _ _ _

end Route04.Barrier
end
end

/- H3Mass -/
section
/-!
## Hermitian squared lengths and products

In coordinates the product of two squared lengths is the squared
length of the tensor. Its Levi trace only sees the first derivative
of that holomorphic tensor.
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter Complex
open scoped Classical Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α β : Type} [Fintype α] [Fintype β] {x v : E}
    {f : E → α → ℂ} {g : E → β → ℂ}

def mass (z : α → ℂ) := ∑ i, normSq (z i)

def productVec (z : α → ℂ) (w : β → ℂ) (p : α × β) := z p.1 * w p.2

lemma mass_nonneg (z : α → ℂ) : 0 ≤ mass z :=
  Finset.sum_nonneg (fun _ _ => normSq_nonneg _)

lemma mass_pos {z : α → ℂ} (hz : z ≠ 0) : 0 < mass z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨i,Finset.mem_univ _,normSq_pos.mpr hi⟩

@[simp] lemma mass_zero : mass (0 : α → ℂ) = 0 := by simp [mass]

@[simp] lemma mass_eq_zero (z : α → ℂ) : mass z = 0 ↔ z = 0 := by
  constructor
  · exact fun h => by_contra fun ne => (mass_pos ne).ne' h
  · rintro rfl; exact mass_zero

lemma mass_scale (a : ℂ) (z : α → ℂ) : mass (a • z) = normSq a * mass z := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,normSq_mul,Finset.mul_sum]

lemma mass_cont : Continuous (mass (α:=α)) :=
  continuous_finsetSum _ fun _ _ => continuous_normSq.comp (continuous_apply _)

lemma mass_product (z : α → ℂ) (w : β → ℂ) :
    mass (productVec z w) = mass z * mass w := by
  simp only [mass,productVec,Fintype.sum_prod_type,normSq_mul,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

lemma mass_c2 (h : ContDiffAt ℂ 2 f x) :
    ContDiffAt ℝ 2 (fun y => mass (f y)) x :=
  sum_smooth (s:=fun i y => normSq (f y i)) (fun i => smooth_abs2 (contDiffAt_pi.mp h i))

lemma coord_d (h : ContDiffAt ℂ 2 f x) (i : α) (v : E) :
    fderiv ℂ (fun y => f y i) x v = fderiv ℂ f x v i := by
  let l : (α → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have d := l.hasFDerivAt.comp x (h.differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun d.fderiv v

lemma levi_mass (h : ContDiffAt ℂ 2 f x) (v : E) :
    Levi (fun y => mass (f y)) x v = 4 * mass (fderiv ℂ f x v) := by
  unfold mass
  rw [levi_sum (s:=fun i y => normSq (f y i))
    (fun i => smooth_abs2 (contDiffAt_pi.mp h i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [levi_abs2 (contDiffAt_pi.mp h i),coord_d h]

lemma product_c2 (h : ContDiffAt ℂ 2 f x) (k : ContDiffAt ℂ 2 g x) :
    ContDiffAt ℂ 2 (fun y => productVec (f y) (g y)) x :=
  contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp h i.1).mul (contDiffAt_pi.mp k i.2)

lemma product_d (h : ContDiffAt ℂ 2 f x) (k : ContDiffAt ℂ 2 g x) (v : E) (i : α) (j : β) :
    fderiv ℂ (fun y => productVec (f y) (g y)) x v (i,j) =
      f x i * fderiv ℂ g x v j + g x j * fderiv ℂ f x v i := by
  rw [← coord_d (product_c2 h k),← coord_d h i,← coord_d k j]
  have a := (contDiffAt_pi.mp h i).differentiableAt (by decide)
  have b := (contDiffAt_pi.mp k j).differentiableAt (by decide)
  exact DFunLike.congr_fun (a.hasFDerivAt.fun_mul b.hasFDerivAt).fderiv v

lemma levi_mass_product (h : ContDiffAt ℂ 2 f x) (k : ContDiffAt ℂ 2 g x) (v : E) :
    Levi (fun y => mass (f y) * mass (g y)) x v =
      4 * mass (fderiv ℂ (fun y => productVec (f y) (g y)) x v) := by
  simpa only [mass_product] using levi_mass (product_c2 h k) v

lemma levi_sq_zero (h : ContDiffAt ℂ 2 f x) (z : fderiv ℂ f x v = 0) :
    Levi (fun y => mass (f y) * mass (f y)) x v = 0 := by
  have e : fderiv ℂ (fun y => productVec (f y) (f y)) x v = 0 := by
    funext ⟨i,j⟩
    simp [product_d h h,z]
  rw [levi_mass_product h h,e,mass_zero,mul_zero]

lemma product_radial (h : ContDiffAt ℂ 2 f x) (k : ContDiffAt ℂ 2 g x) (nz : g x ≠ 0)
    (z : fderiv ℂ (fun y => productVec (f y) (g y)) x v = 0) :
    ∃ a : ℂ, a • f x + fderiv ℂ f x v = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  change g x j ≠ 0 at hj
  refine ⟨fderiv ℂ g x v j / g x j,?_⟩
  funext i
  have e := congrFun z (i,j)
  rw [product_d h k,Pi.zero_apply] at e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  field_simp
  linear_combination e

end Route04.Barrier
end
end

/- H3Stokes -/
section
-- Source: @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-- Only part 1 of this file is used. No proof of the small-support vanishing is needed here.
-- Step wp-hodge-conjecture.R3.H2.R1.H2
-- Credit: @William7743

/-!
# Off-diagonal periods of continuous cycles on projective supports

Statement by @Hennyrick. R3 by @zxcipo753. R3.H2.R1 by @Falcury.
The support and test are exactly those of the registered statement.

1. Stokes on the prescribed simplex and smoothing of fillings produce a
   linear extension of periods killing continuous boundaries in X.
2. Projecting a small support in normalized charts gives finite auxiliary
   polynomial fibres over good values. A compact exceptional set admits
   countably many smooth local collapses of real rank below 2k.
3. At a regular pair, isolate the fibre by a cutoff. Small displacements
   preserve a closed period. A common integral representation on a fixed
   neighborhood and Fubini give a unique local coefficient. These
   coefficients are locally constant on the simple auxiliary sheets.
4. Compare after collapsing a neighborhood of the exceptional set.
   Controlled derivatives on suitable graphs and a finite measure on all
   fibres bound the total error, with a telescoping family of weights.
5. Smooth a continuous chain in any open neighborhood, preserving its
   class in that neighborhood. This supplies the pairing on closed germs,
   including its common integral representation and homotopy laws.
6. Retract a neighborhood of the smooth ambient variety, use tangential
   closedness and the plot calculation, and return to the given linear spans.

No smooth retraction onto the singular support is assumed. This proves
the support-to-vanishing direction only. The rank condition in sibling
H3 is outside this proof.

Projector identities adapted from @AnilAlapati and @matthewalbert-tech.
Charts, retraction, word subdivision and prism arguments are adapted
from @tharunekam. Source via LTS Wiki:
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/

namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

-- W863CompactRetraction
/- Globalizing local smooth retractions of a compact subset of a vector space. -/
namespace W863CompactRetraction

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a local retraction to a smooth ambient map. It fixes all of X and
sends a neighborhood of the chosen center into X. -/
theorem cutoff_patch [FiniteDimensional ℝ E] {X V : Set E} {p : E} (hV : IsOpen V)
    (hp : p ∈ V) (r : E → E) (hr : ContDiffOn ℝ ∞ r V) (into : MapsTo r V X)
    (fixes : ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ y ∈ X, F y = y) ∧
      ∀ᶠ y in 𝓝 p, F y ∈ X := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  let χ : ContDiffBump p := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let F : E → E := fun y => y + χ y • (r y - y)
  have off (y : E) (hy : y ∉ closedBall p a) : F y = y := by
    have hz : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))
    simp only [F, hz, zero_smul, add_zero]
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V
    · exact contDiffAt_id.add (χ.contDiff.contDiffAt.smul
        ((hr.contDiffAt (hV.mem_nhds hy)).sub contDiffAt_id))
    · have hclosed : y ∉ closedBall p a := fun h => hy (hball h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with z hz
      exact off z hz
  · intro y hy
    by_cases hv : y ∈ V
    · simp only [F, fixes y hv hy, sub_self, smul_zero, add_zero]
    · exact off y (fun h => hv (hball h))
  · filter_upwards [χ.eventuallyEq_one, hV.mem_nhds hp] with y hχ hy
    change χ y = 1 at hχ
    have hv : F y = r y := by
      simp only [F, hχ, one_smul]
      abel
    rw [hv]
    exact into hy

/-- For finitely many smooth maps fixing X, compose them in any order.
Near x, a patch that reaches X still reaches it after all earlier and later maps. -/
theorem finite_patches {I : Type*} (X : Set E) (F : I → E → E)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (fixes : ∀ i, ∀ y ∈ X, F i y = y) (s : Finset I) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ i ∈ s, ∀ x ∈ X, (∀ᶠ y in 𝓝 x, F i y ∈ X) → ∀ᶠ y in 𝓝 x, R y ∈ X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R, hr, hfix, hits⟩ := ih
    refine ⟨F i ∘ R, (smooth i).comp hr, ?_, ?_⟩
    · intro y hy
      exact (congrArg (F i) (hfix y hy)).trans (fixes i y hy)
    · intro j hj x hx reach
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at reach
        have hnear : ∀ᶠ y in 𝓝 (R x), F i y ∈ X := by rwa [hfix x hx]
        exact hr.continuous.continuousAt hnear
      · filter_upwards [hits j hj x hx reach] with y hy
        change F i (R y) ∈ X
        rwa [fixes i (R y) hy]

/-- Compactness globalizes pointwise local ambient retractions. The resulting
map is smooth on the entire ambient space and retracts an open neighborhood. -/
theorem of_local [FiniteDimensional ℝ E] {X : Set E} (compact : IsCompact X)
    (loc : ∀ p : X, ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ r : E → E,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  classical
  have patches (p : X) : ∃ F : E → E, ContDiff ℝ ∞ F ∧
      (∀ y ∈ X, F y = y) ∧ ∀ᶠ y in 𝓝 p.val, F y ∈ X := by
    obtain ⟨V,ho,hp,r,hr,hm,hf⟩ := loc p
    exact cutoff_patch ho hp r hr hm hf
  choose F smooth fixes reaches using patches
  let O (i : X) := interior (F i ⁻¹' X)
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (reaches ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover O (fun _ => isOpen_interior) cover
  obtain ⟨R,hr,hfix,hits⟩ := finite_patches X F smooth fixes s
  refine ⟨R,hr,hfix,interior (R ⁻¹' X),isOpen_interior,?_,fun _ hy => (interior_subset (s := R ⁻¹' X)) hy⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  exact mem_interior_iff_mem_nhds.mpr (hits i his x hx (mem_interior_iff_mem_nhds.mp hi))

end W863CompactRetraction

-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left

end Lift

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (PairCompact.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

end W863SmoothChartLift

namespace W863ProjectiveCompact
open OMA.S_wp_hodge_conjecture
theorem smoothProj_compact {n d : ℕ} {X : Set (HSpace n)}
    (h : SmoothProj n d X) : IsCompact X :=
  PairCompact.projective_compact h.1
end W863ProjectiveCompact

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj

end W863HolomorphicCharts

-- W863ProjectiveAtlas
/- The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩

noncomputable def param (c : Data d X) (p : HChartSpace d) : X := by
  classical
  exact if h : p ∈ c.U then ⟨c.geom p, (c.geom_mem h).1⟩ else c.base

theorem param_val (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    (c.param p).val = c.geom p := by
  classical
  simp [param, hp]

theorem continuous_param (c : Data d X) : ContinuousOn c.param c.U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cf : Continuous (fun p : c.U => c.geom p.val) :=
    (W863HolomorphicCharts.projected c.lift).continuousOn.domRestrict
  have ce : c.U.domRestrict c.param = fun p : c.U => (⟨c.geom p.val, (c.geom_mem p.property).1⟩ : X) := by
    funext p
    exact Subtype.ext (c.param_val p.property)
  rw [ce]
  exact cf.subtype_mk _

noncomputable def chart (c : Data d X) : OpenPartialHomeomorph X (HChartSpace d) where
  toFun := fun x => c.coord x.val
  invFun := c.param
  source := Subtype.val ⁻¹' c.V
  target := c.U
  map_source' := fun {x} hx => (c.section_on ⟨x.property,hx⟩).1
  map_target' := fun {p} hp => by
    change (c.param p).val ∈ c.V
    rw [c.param_val hp]
    exact (c.geom_mem hp).2
  left_inv' := fun {x} hx => by
    obtain ⟨hp,he⟩ := c.section_on ⟨x.property,hx⟩
    exact Subtype.ext ((c.param_val hp).trans he)
  right_inv' := fun {p} hp => by
    rw [c.param_val hp]
    exact c.left p hp
  open_source := c.openV.preimage continuous_subtype_val
  open_target := c.lift.1
  continuousOn_toFun := c.continuousCoord.comp continuous_subtype_val.continuousOn
    (by intro x hx; exact ⟨x.property,hx⟩)
  continuousOn_invFun := c.continuous_param

end Data

theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩

end W863ProjectiveAtlas

-- W863SimplexInterior
/- The affine coordinates used in simplexPeriod determine the original barycentric
point. Two extensions agreeing with the simplex consequently have the same germ
and the same derivative at each interior point of the affine simplex.

AscentSB, findings/hodge/Audit.lean at commit 1e79be8f4a9373432247a69fae3748a59f9046b6,
lines 176–219, previously proved barycentric existence and independence of the
integral from a smooth extension. Here the inverse in both directions and
the pointwise interior germ are exposed for use with the face maps. -/

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

-- W863LocalExtension
/- Glue local ambient smooth extensions of a vector-valued simplex to the
single globally smooth map required by the registration. Extendibility on
each neighborhood is required at boundary points as well as interior points. -/

namespace W863LocalExtension

open Set Filter
open scoped Topology Manifold ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

end W863LocalExtension

-- W863ChartInverse
/- An inverse of an embedded smooth chart has a smooth ambient extension near
each point of its image. In particular, changing to chart coordinates preserves
the registration's global-extension notion of a smooth simplex, even on corners. -/

namespace W863ChartInverse

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local inverse to an immersion, defined and smooth on an actual ambient
neighborhood. The C¹ inverse is C¹ throughout a neighborhood; there its
differential gives a left inverse pointwise, upgrading it to C∞ at every
point. Thus the smooth neighborhood does not shrink with the derivative order. -/
theorem ambient_left_inverse {U : Set P} {f : P → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧
      ∀ᶠ a in 𝓝 p, H (f a) = a := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  let q : P → P := fun a => L (f a)
  have hq : ContDiffOn ℝ ∞ q U := L.contDiff.comp_contDiffOn hf
  have hf₁ := ((contDiffOn_infty.mp hf) 1).contDiffAt (ho.mem_nhds hp)
  have hq₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hp)
  have hid : L.comp (fderiv ℝ f p) = (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    rw [← hid]
    exact L.hasFDerivAt.comp p (hf₁.differentiableAt one_ne_zero).hasFDerivAt
  let e := hq₁.toOpenPartialHomeomorph q dq one_ne_zero
  have ps : p ∈ e.source := hq₁.mem_toOpenPartialHomeomorph_source dq one_ne_zero
  have pt : q p ∈ e.target := hq₁.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have inv₁ : ContDiffAt ℝ 1 (e.symm : P → P) (q p) := hq₁.to_localInverse dq one_ne_zero
  have intoU : ∀ᶠ y in 𝓝 (q p), e.symm y ∈ U := by
    apply e.continuousAt_symm pt
    have hbase : e.symm (q p) = p := e.left_inv ps
    rw [hbase]
    exact ho.mem_nhds hp
  have smooth : ∀ᶠ y in 𝓝 (q p), ContDiffAt ℝ ∞ (e.symm : P → P) y := by
    filter_upwards [e.open_target.mem_nhds pt, intoU, inv₁.eventually (by norm_num)] with y hy hU h₁
    have back : q (e.symm y) = y := e.right_inv hy
    have hqa := hq.contDiffAt (ho.mem_nhds hU)
    have hqa₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hU)
    have invD : HasFDerivAt (e.symm : P → P) (fderiv ℝ (e.symm : P → P) y) (q (e.symm y)) := by
      rw [back]
      exact (h₁.differentiableAt one_ne_zero).hasFDerivAt
    have leftGerm : (e.symm : P → P) ∘ q =ᶠ[𝓝 (e.symm y)] id := e.eventually_left_inverse' hy
    have compD := invD.comp (e.symm y) (hqa₁.differentiableAt one_ne_zero).hasFDerivAt
    have eqD := (compD.congr_of_eventuallyEq leftGerm.symm).fderiv
    rw [fderiv_id] at eqD
    have invL : Function.LeftInverse (fderiv ℝ (e.symm : P → P) y) (fderiv ℝ q (e.symm y)) :=
      fun a => congrArg (fun T : P →L[ℝ] P => T a) eqD.symm
    exact W863SmoothChartLift.contDiffAt_lift_all hqa contDiffAt_id
      (h₁.of_le (by norm_num)) (e.eventually_right_inverse hy) _ invL
  let H : E → P := (e.symm : P → P) ∘ L
  have pulled : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ (e.symm : P → P) (L x) :=
    L.continuous.continuousAt smooth
  have good : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ H x :=
    pulled.mono fun x hx => hx.comp x L.contDiff.contDiffAt
  exact ⟨H, {x | ContDiffAt ℝ ∞ H x}, good, fun x hx => (show ContDiffAt ℝ ∞ H x from hx).contDiffWithinAt,
    e.eventually_left_inverse ps⟩

/-- The ambient extension agrees with the given continuous chart inverse on a
relative neighborhood in the chart image. -/
theorem relative_inverse {U : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) (hh : ContinuousOn h (f '' U))
    (left : ∀ a ∈ U, h (f a) = a) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧ H =ᶠ[𝓝[f '' U] (f p)] h := by
  obtain ⟨H, O, hO, hd, hloc⟩ := ambient_left_inverse ho hf hp inj
  refine ⟨H, O, hO, hd, ?_⟩
  have hm : f p ∈ f '' U := ⟨p, hp, rfl⟩
  have atH : ∀ᶠ a in 𝓝 (h (f p)), H (f a) = a := by rwa [left p hp]
  filter_upwards [(hh (f p) hm).tendsto atH, self_mem_nhdsWithin] with y hy hY
  obtain ⟨a, ha, rfl⟩ := hY
  change H (f (h (f a))) = h (f a) at hy
  simpa only [left a ha] using hy

end W863ChartInverse

-- W863ProjectiveRetraction
/- A smooth ambient map retracting a whole neighborhood of each registered
smooth projective set. The retraction is produced from the registered charts. -/
namespace W863ProjectiveRetraction

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Local chart coordinates extend off X near the chart center. After shrinking,
postcomposing them with the chart gives a local ambient retraction. -/
theorem chart_retraction (c : W863ProjectiveAtlas.Data d X) :
    ∃ V : Set (HSpace n), IsOpen V ∧ c.base.val ∈ V ∧ ∃ r : HSpace n → HSpace n,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y := by
  let x := c.base.val
  have hx : x ∈ X ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨hp,hbase⟩ := c.section_on hx
  have image : c.geom '' c.U = X ∩ c.V := c.image
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have cc : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [image]
    exact c.continuousCoord
  obtain ⟨H,O,hO,hd,eqn⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm hp (c.injective _ hp) cc c.left
  rw [hbase] at hO eqn
  have hximg : x ∈ c.geom '' c.U := by
    rw [image]
    exact hx
  have agrees : ∀ᶠ y in 𝓝 x, y ∈ c.geom '' c.U → H y = c.coord y :=
    eventually_nhdsWithin_iff.mp eqn
  have hcenter : H x = c.coord x := agrees.self_of_nhds hximg
  have intoU : ∀ᶠ y in 𝓝 x, H y ∈ c.U := by
    apply (hd.contDiffAt hO).continuousAt
    rw [hcenter]
    exact c.lift.1.mem_nhds hp
  let S := {y : HSpace n | y ∈ O ∧ H y ∈ c.U ∧ y ∈ c.V ∧
    (y ∈ c.geom '' c.U → H y = c.coord y)}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hO, intoU, c.openV.mem_nhds hx.2, agrees] with y hy hU hV he
    exact ⟨hy,hU,hV,he⟩
  obtain ⟨V,sub,ho,hpV⟩ := mem_nhds_iff.mp hs
  refine ⟨V,ho,hpV,c.geom ∘ H,sm.comp (hd.mono (fun y hy => (sub hy).1))
    (fun y hy => (sub hy).2.1),fun y hy => (c.geom_mem (sub hy).2.1).1,?_⟩
  intro y hy hX
  have hXV : y ∈ X ∩ c.V := ⟨hX,(sub hy).2.2.1⟩
  have hIm : y ∈ c.geom '' c.U := by
    rw [image]
    exact hXV
  change c.geom (H y) = y
  rw [(sub hy).2.2.2 hIm]
  exact (c.section_on hXV).2

/-- The requested ambient retraction with one smooth map on all coordinates.
This works with the registered real finite-dimensional projector space. -/
theorem exists_retraction (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  apply W863CompactRetraction.of_local (W863ProjectiveCompact.smoothProj_compact hX)
  intro p
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX p
  simpa only [hc] using chart_retraction c

end W863ProjectiveRetraction

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q

end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]

end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)

end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

end W863PrismTransport

-- W863SimplexFaces
/- Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators

end W863SimplexFaces

-- W863Bernstein
/- Ordered-word Bernstein approximation on the registered barycentric simplex.
Using words rather than multiplicities removes multinomial coefficients from the
proof that faces commute at the very same approximation degree. -/

namespace W863Bernstein

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine barycentric coordinate functions on the entire parameter space. -/
noncomputable def coord {j : ℕ} (i : Fin (j+1)) (u : Param j) : ℝ :=
  Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ a, u a) u i

theorem coord_affine {j : ℕ} (i : Fin (j+1)) (x : BarySimplex j) :
    coord i (affine x) = x.val i :=
  congrFun (congrArg (fun y : BarySimplex j => y.val) (bary_affine x)) i

theorem smooth_coord {j : ℕ} (i : Fin (j+1)) (r : ℕ) : ContDiff ℝ r (coord i) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · change ContDiff ℝ r (fun u : Param j => 1 - ∑ a, u a)
    exact contDiff_const.sub (ContDiff.sum fun a _ => by fun_prop)
  · change ContDiff ℝ r (fun u : Param j => u a)
    fun_prop

end W863Bernstein

-- W863PrismCoordinates
/- Affine coordinates and support estimates for every simplex of a prism.
Both vertex maps are arbitrary. In particular these formulas apply to the
standard degree-raising simplices in the product with the simplicial interval. -/

namespace W863PrismCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open Set Metric
open scoped ContDiff

/-- Extend the pushforward of barycentric weights to all affine parameters. -/
noncomputable def fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (u : Param q) :
    Fin (p+1) → ℝ :=
  FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i u)

theorem fullPush_affine {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (t : BarySimplex q) :
    fullPush v (affine t) = (_root_.stdSimplex.map v t).val := by
  change FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i (affine t)) =
    FunOnFinite.linearMap ℝ ℝ v t.val
  exact congrArg (FunOnFinite.linearMap ℝ ℝ v) (funext fun i => W863Bernstein.coord_affine i t)

theorem smooth_fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (r : ℕ) :
    ContDiff ℝ r (fullPush v) := by
  let L : (Fin (q+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ v, FunOnFinite.continuous_linearMap ℝ ℝ v⟩
  exact L.contDiff.comp (contDiff_pi.mpr fun i => W863Bernstein.smooth_coord i r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

theorem smooth_simplex {p q : ℕ} (R : E → E) (hR : ContDiff ℝ ∞ R) (s b : Simplex p E)
    (hs : IsSmoothSimplex s) (hb : IsSmoothSimplex b)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    IsSmoothSimplex (simplex R hR.continuous s b v time) := by
  obtain ⟨g, hg, eg⟩ := hs
  obtain ⟨h, hh, eh⟩ := hb
  let pv := fun u : Param q => fun i : Fin p => fullPush v u i.succ
  let τ := fun u : Param q => fullPush (p := 1) time u 1
  have sv (r : ℕ) : ContDiff ℝ r pv := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush v r)
  have st (r : ℕ) : ContDiff ℝ r τ :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush time r)
  have ev (t : BarySimplex q) : pv (affine t) = affine (_root_.stdSimplex.map v t) :=
    funext fun i => congrFun (fullPush_affine v t) i.succ
  have et (t : BarySimplex q) : τ (affine t) = (_root_.stdSimplex.map time t).val 1 :=
    congrFun (fullPush_affine time t) 1
  refine ⟨fun u => R (blend (τ u) (g (pv u)) (h (pv u))), ?_, ?_⟩
  · intro r
    exact ((contDiff_infty.mp hR) r).comp (((hg r).comp (sv r)).add
      ((st r).smul (((hh r).comp (sv r)).sub ((hg r).comp (sv r)))))
  · intro t
    change R (blend (τ (affine t)) (g (pv (affine t))) (h (pv (affine t)))) =
      R (blend ((_root_.stdSimplex.map time t).val 1)
        (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t)))
    rw [ev, et, eg, eh]

/-- A single radius protects every interpolating prism at every dimension. -/
theorem uniform_tube {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ x ∈ X, R x = x) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
        ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X := by
  obtain ⟨R, hs, fix, U, ho, hx, into⟩ := W863ProjectiveRetraction.exists_retraction hX
  obtain ⟨δ, hp, ht⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_thickening_subset_open ho hx
  exact ⟨R, hs, fix, δ, hp, fun x hx y hy t tmem => into (ht (Metric.mem_thickening_iff.mpr
    ⟨x, hx, (dist_blend tmem x y).trans_lt hy⟩))⟩

theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural

open W863Bernstein

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual bundled affine vertex map of the barycentric domains. -/
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩

end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))

end W863NaturalCylinder

-- W863RipsRealization
/- A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero

end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]

end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩

end W863VertexRounding

-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker

end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree

end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]

end W863PrismSupport

-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩

end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

end W863RegisteredSubdivision

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

variable {d k : ℕ} {X : Set (HSpace N)}

/-- Each derivative at a relative interior point of a smooth parametrisation
whose image stays in X lands in the derivative of a registered chart. -/
theorem tangent_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hX : SmoothProj N d X) {g : A → HSpace N} {x : A}
    (hg : ContDiffAt ℝ ∞ g x) (im : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z ∧ ∃ p ∈ U, projPt (z p) = g x ∧
        ∃ L : A →L[ℝ] HChartSpace d,
          fderiv ℝ g x = (fderiv ℝ (fun t => projPt (z t)) p).comp L := by
  obtain ⟨U,V,z,h,hl,ho,hx,eq,cont,left,inj⟩ := hX.2.2 _ im.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := im.and (hg.continuousAt (ho.mem_nhds hx))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,he⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl, ← he,left u hu]
    rw [ev]
    exact ⟨hu,he⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have hv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have sm := W863HolomorphicCharts.lifted hl hp hg hv he (inj _ hp)
  have sf := (W863HolomorphicCharts.projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)
  refine ⟨U,z,hl,v x,hp,he.eq_of_nhds,fderiv ℝ v x,?_⟩
  rw [← he.fderiv_eq, fderiv_comp x (sf.differentiableAt (by simp))
    (sm.differentiableAt (by simp))]

theorem closed_period {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {s : Simplex (k+1) (HSpace N)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) : simplexPeriod (extDeriv η) s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  rw [period_formula _ _ _ h he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := k+1)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    have eq : g (affine (bary t ht)) = s (bary t ht) := he _
    rw [affine_bary] at eq
    rw [eq]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht U z hl p hp (fun i => L (basisVec i))

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

theorem period_boundary {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (hη : ContDiff ℝ 1 η)
    (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {c : Chain (k+1) (HSpace N)} (hi : ChainIn X c) (hs : IsSmoothChain c) :
    periods η (boundary (k) c) = 0 := by
  rw [stokes_chain hη hs,periods_eq,period]
  apply Finset.sum_eq_zero
  intro s h
  have hne := Finsupp.mem_support_iff.mp h
  dsimp only
  rw [closed_period hX ht (hs _ hne) (hi _ hne),mul_zero]

end
end SimplexStokes

namespace SmoothReduction
open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding W863SmallRepresentatives
open W863SimplexInterior W863Bernstein
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

def smoothChains (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | IsSmoothSimplex s}

theorem mem_smooth (a : Chain j E) : a ∈ smoothChains E j ↔ IsSmoothChain a := by
  classical
  rw [smoothChains,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h s hs => h s (Finsupp.mem_support_iff.mp hs)⟩

theorem smooth_affine (a : Fin (j+1) → E) : IsSmoothSimplex (affineSimplex a) := by
  refine ⟨fun u => ∑ i, coord i u • a i,
    fun r => ContDiff.sum fun i _ => (smooth_coord i r).smul contDiff_const,?_⟩
  intro t
  change (∑ i, coord i (affine t) • a i) = ∑ i, t.val i • a i
  simp only [coord_affine]

theorem smooth_rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (a : Chain j E) :
    IsSmoothChain (rounded c Q R j a) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨g,hg,he⟩ := smooth_affine (c ∘ labels Q s)
  exact ⟨R ∘ g, fun r => (contDiff_infty.mp hr r).comp (hg r),
    fun x => congrArg R (he x)⟩

theorem smooth_prism {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (prism (homotopy (transform c Q) R R.continuous) j a) := by
  apply (mem_smooth _).mp
  apply prism_mem
  intro s he i
  rw [piece_eq]
  apply Finsupp.single_mem_supported
  exact smooth_simplex R hr s ((transform c Q).obj s)
    (hs _ (Finsupp.mem_support_iff.mp he))
    (smooth_affine (c ∘ labels Q s)) _ _

section Subdivision
open W863AffineWords W863WordRealization W863RegisteredSubdivision W863SupportClasses

theorem smooth_word {m : ℕ} {s : Simplex j E} (hs : IsSmoothSimplex s)
    (v : Fin (m+1) → BarySimplex j) :
    IsSmoothSimplex (W863AffineWords.evaluate s v) := by
  obtain ⟨g,hg,he⟩ := hs
  let u : Param m → Param j := fun t i => ∑ a, coord a t * (v a).val i.succ
  have h (r : ℕ) : ContDiff ℝ r u := contDiff_pi.mpr fun i =>
    ContDiff.sum fun a _ => (smooth_coord a r).mul contDiff_const
  refine ⟨g ∘ u,fun r => (hg r).comp (h r),?_⟩
  intro t
  have eq : u (affine t) = affine (mix v t) := by
    funext i
    change (∑ a, coord a (affine t) * (v a).val i.succ) = (mix v t).val i.succ
    rw [mix_val_apply]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun z => z * (v a).val i.succ) (coord_affine a t)
  change g (u (affine t)) = s (mix v t)
  rw [eq]
  exact he _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L8636-L8653 (via LTS Wiki)
-- Adapted from the support argument in lift_ranges.
theorem smooth_lift {m : ℕ} (T : (Fin (m+1) → BarySimplex j) →₀ ℚ)
    {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (lift j m T a) := by
  classical
  apply (mem_smooth _).mp
  change (∑ s ∈ a.support, a s • W863AffineWords.realize s m T) ∈ smoothChains E m
  apply Submodule.sum_mem
  intro s h
  apply Submodule.smul_mem
  apply (mem_smooth _).mpr
  intro t ht
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := W863AffineWords.evaluate s) (s := T)
      (Finsupp.mem_support_iff.mpr ht))
  exact smooth_word (hs _ (Finsupp.mem_support_iff.mp h)) v

theorem smooth_iterate (m : ℕ) {c : Chain j E} (hs : IsSmoothChain c) :
    IsSmoothChain (((subdivision j)^[m]) c) := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold subdivision
    exact smooth_lift _ ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L9009-L9025 (via LTS Wiki)
-- Adapted to require both support and smoothness.
/-- The homotopy witnessing subdivision of a smooth cycle can be chosen
smooth and inside the original subset. -/
theorem smooth_filling (m : ℕ) {c : Chain j E} (hx : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ IsSmoothChain b ∧
      boundary j b = c - ((subdivision j)^[m]) c := by
  induction m with
  | zero =>
    exact ⟨0,(mem_supportedChains X _).mp (Submodule.zero_mem _),
      (mem_smooth _).mp (Submodule.zero_mem _),by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,hsb,eq⟩ := ih
    let u := ((subdivision j)^[m]) c
    have hi : ChainIn X u := iterate_inside m c hx
    have hu : IsSmoothChain (correction j u) := by
      unfold correction
      exact smooth_lift _ (smooth_iterate m hs)
    refine ⟨b + correction j u, (mem_supportedChains X _).mp
      (Submodule.add_mem _ ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside u hi))),
      (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr hsb) ((mem_smooth _).mpr hu)),
      ?_⟩
    rw [map_add,eq,boundary_correction_cycle _ (iterate_cycle m c hz),
      Function.iterate_succ_apply']
    change c - u + (u - subdivision j u) = c - subdivision j u
    abel

end Subdivision

open W863SupportClasses W863RegisteredSubdivision W863SmallChains
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L7791-L7830 (via LTS Wiki)
-- Adapted proof of rounded_filling retaining the actual chain homotopy.
theorem prism_data {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    let q := rounded c Q R j a
    let P := prism (homotopy (transform c Q) R R.continuous) j a
    ChainIn X q ∧ ChainIn X P ∧ (IsCycle a → boundary j P = a - q) := by
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  exact ⟨inside,in_prism,fun hz => (boundary_on_cycle H a hz).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩

theorem net {A : Type} [MetricSpace A] {Y : Set A} (hc : IsCompact Y)
    (hn : Y.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Set A), S.Finite ∧ ∃ Q : A → S, ∀ x ∈ Y, dist (Q x).val x < δ / 2 := by
  classical
  obtain ⟨S,_,fin,cov⟩ := hc.finite_cover_balls (half_pos hδ)
  have near (x : A) (hx : x ∈ Y) : ∃ y : S, dist y.val x < δ / 2 := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (cov hx)
    exact ⟨⟨y,hy⟩,by rw [dist_comm]; exact h⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨S,fin,fun t => if h : t ∈ Y then (near t h).choose else (near x hx).choose,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact (near t ht).choose_spec

theorem rounded_boundary {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain (j+1) E) :
    boundary j (rounded c Q R (j+1) a) = rounded c Q R j (boundary j a) := by
  classical
  suffices (boundary j).comp (rounded c Q R (j+1)) = (rounded c Q R j).comp (boundary j) from
    LinearMap.congr_fun this a
  apply Finsupp.lhom_ext
  intro s r
  simp only [LinearMap.comp_apply,rounded_single,boundary,Finsupp.linearCombination_single,
    map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have eq : simplexFace (R.comp ((transform c Q).obj s)) i =
      R.comp ((transform c Q).obj (simplexFace s i)) := by
    rw [show simplexFace s i = s.comp (W863BernsteinNatural.vertexMap i.succAbove)
      from rfl,← (transform c Q).map_obj]
    rfl
  rw [eq]

def controlled (δ : ℝ) (a : Chain j E) : Prop :=
  ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2

theorem compare {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (m : ℕ) (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : controlled δ (((subdivision j)^[m]) a)) :
    let q := rounded c Q R j (((subdivision j)^[m]) a)
    ChainIn X q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
        boundary j b = a - q := by
  classical
  let u := ((subdivision j)^[m]) a
  let q := rounded c Q R j u
  let P := prism (homotopy (transform c Q) R R.continuous) j u
  obtain ⟨hi,hP,hb⟩ := prism_data c Q R fixed near tube u (iterate_inside m a hx) small
  have e : boundary j P = u - q := hb (iterate_cycle m a hz)
  have sub : ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
      boundary j b = a - u := by
    by_cases h : IsSmoothChain a
    · obtain ⟨b,ib,sb,eb⟩ := smooth_filling m hx h hz
      exact ⟨b,ib,fun _ => sb,eb⟩
    · obtain ⟨b,ib,eb⟩ := iterate_filling m a hx hz
      exact ⟨b,ib,fun H => (h H).elim,eb⟩
  obtain ⟨b,ib,sb,eb⟩ := sub
  refine ⟨hi,smooth_rounded _ _ _ hr _,cycle_of_boundary_sub (iterate_cycle m a hz) _ e,
    b+P,(mem_supportedChains X _).mp (Submodule.add_mem _ ((mem_supportedChains X _).mpr ib)
      ((mem_supportedChains X _).mpr hP)),fun ha => ?_,?_⟩
  · exact (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb ha))
      ((mem_smooth _).mpr (smooth_prism c Q R hr (smooth_iterate m ha))))
  · rw [map_add,eb,e]
    change a - u + (u - q) = a - q
    abel

variable {n d : ℕ} {X' : Set (HSpace n)}

theorem finite_reps (hX : SmoothProj n d X') (j : ℕ) :
    ∃ T : Finset (Simplex j (HSpace n)), ∀ a : Chain j (HSpace n), ChainIn X' a →
    IsCycle a → ∃ q : Chain j (HSpace n), q.support ⊆ T ∧ ChainIn X' q ∧
      IsSmoothChain q ∧ IsCycle q ∧ ∃ b : Chain (j+1) (HSpace n),
        ChainIn X' b ∧ (IsSmoothChain a → IsSmoothChain b) ∧ boundary j b = a - q := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,hs,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let := hs.fintype
  let c : S → HSpace n := Subtype.val
  refine ⟨templates j c R,?_⟩
  intro a hx hz
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  let u := ((subdivision j)^[m]) a
  refine ⟨rounded c Q R j u,?_,compare c Q R hr fixed near tube m a hx hz (hm m le_rfl)⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := rounded_preimage c Q R u t ht
  exact mem_templates c Q R s

omit [NormedSpace ℝ E] in
theorem boundary_iterate (m : ℕ) (a : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[m]) a) =
      ((subdivision j)^[m]) (boundary j a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']

/-- No initial regularity of the given filling is assumed. -/
theorem replace_filling (hX : SmoothProj n d X') {a : Chain j (HSpace n)}
    (hx : ChainIn X' a) (hs : IsSmoothChain a) (hz : IsCycle a)
    {p : Chain (j+1) (HSpace n)} (hp : ChainIn X' p) (ep : boundary j p = a) :
    ∃ b : Chain (j+1) (HSpace n), ChainIn X' b ∧ IsSmoothChain b ∧ boundary j b = a := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,_,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let c : S → HSpace n := Subtype.val
  obtain ⟨ma,ha⟩ := eventually_diameter a (half_pos hδ)
  obtain ⟨mp,hm⟩ := eventually_diameter p (half_pos hδ)
  let m := max ma mp
  let v := ((subdivision (j+1))^[m]) p
  obtain ⟨_,_,_,b,ib,sb,eb⟩ := compare c Q R hr fixed near tube m a hx hz
    (ha m (le_max_left _ _))
  have i := (prism_data c Q R fixed near tube v (iterate_inside m p hp)
    (hm m (le_max_right _ _))).1
  refine ⟨b + rounded c Q R (j+1) v,
    (mem_supportedChains X' _).mp (Submodule.add_mem _ ((mem_supportedChains X' _).mpr ib)
      ((mem_supportedChains X' _).mpr i)),
    (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb hs))
      ((mem_smooth _).mpr (smooth_rounded c Q R hr v))),?_⟩
  rw [map_add,eb,rounded_boundary,boundary_iterate,ep,sub_add_cancel]

end
end SmoothReduction

namespace PeriodDescent

open OMA.S_wp_hodge_conjecture Set
open W863SupportClasses SimplexStokes SmoothReduction

/-- Extend through a quotient when the given functional vanishes on the
overlap. Neither finiteness nor closedness of either subspace is needed. -/
theorem descend {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S B : Submodule ℚ V) (P : V →ₗ[ℚ] ℂ)
    (compat : ∀ x ∈ S, x ∈ B → P x = 0) :
    ∃ L : V →ₗ[ℚ] ℂ, (∀ x ∈ B, L x = 0) ∧ ∀ x ∈ S, L x = P x := by
  let T := B.mkQ.comp S.subtype
  obtain ⟨r,hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let f := (P.comp S.subtype).comp r
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g.comp B.mkQ, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero B).mpr hx,map_zero]
  intro x hx
  let y : S := ⟨x,hx⟩
  let t := T.rangeRestrict y
  have et : T (r t) = T y := congrArg Subtype.val (LinearMap.congr_fun hr t)
  have hsub : (r t : V) - x ∈ B := (Submodule.Quotient.eq B).mp et
  have he : P (r t : V) = P x := by
    have h := compat _ (S.sub_mem (r t).property hx) hsub
    rwa [map_sub,sub_eq_zero] at h
  exact (LinearMap.congr_fun hg t).trans he

def ExtensionStatement : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ η : AmbientForm (HSpace n) j, ContDiff ℝ 1 η →
    (∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0) →
    ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → L (boundary j b) = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period η c

theorem extension : ExtensionStatement := by
  intro n d j X hX η hη ht
  let S := supportedChains j X ⊓ smoothChains (HSpace n) j
  let B := (supportedChains (j+1) X).map (boundary j)
  have compat : ∀ c ∈ S, c ∈ B → periods η c = 0 := by
    intro c hc hb
    obtain ⟨a,ha,eq⟩ := Submodule.mem_map.mp hb
    have hz : IsCycle c := eq ▸ W863SingularHomology.isCycle_boundary j a
    obtain ⟨q,iq,sq,eb⟩ := replace_filling hX ((mem_supportedChains X c).mp hc.1)
      ((mem_smooth c).mp hc.2) hz ((mem_supportedChains X a).mp ha) eq
    rw [← eb]
    exact period_boundary hX hη ht iq sq
  obtain ⟨L,zero,agree⟩ := descend S B (periods η) compat
  refine ⟨L, ?_, ?_⟩
  · intro b ib
    exact zero _ (Submodule.mem_map.mpr ⟨b, (mem_supportedChains X b).mpr ib, rfl⟩)
  intro c ic sc _
  exact (agree _ ⟨(mem_supportedChains X c).mpr ic, (mem_smooth c).mpr sc⟩).trans
    (periods_eq η c)

end PeriodDescent

end VerifiedStokes
end

/- H3Dimension -/
section
/-!
## Dimension of the differentiability locus

Stratifying by an integer local bound and reciprocal radius removes the
need for continuity of the derivative. This is used on the incidence
chart parameterizing tuples of bad linear forms.
-/
noncomputable section
namespace Route04
open scoped NNReal ENNReal Topology
open Set Metric Filter
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem dimH_by_pointwise_bound {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ c * ‖y - x‖) :
    dimH (f '' U) ≤ Module.finrank ℝ E := by
  let r (j : ℕ) := 1 / ((j:ℝ) + 1)
  let S (p : ℕ × ℕ) := {x : E | ∀ y : E, dist y x < r p.2 →
    dist (f y) (f x) ≤ (p.1:ℝ) * dist y x}
  have cover : f '' U ⊆ ⋃ p : ℕ × ℕ, f '' S p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := df x hx
    obtain ⟨n,hn⟩ := exists_nat_gt c
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hc
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨(n,j),x,?_,rfl⟩
    intro y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (h (show y ∈ ball x δ from hy.trans hj)).trans
      (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro p
  have le : dimH (S p) ≤ Module.finrank ℝ E :=
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E)
  apply le_trans _ le
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  have pos : 0 < r p.2 / 2 := by dsimp [r]; positivity
  refine ⟨(p.1:ℝ≥0),ball x (r p.2/2) ∩ S p,
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x pos)) self_mem_nhdsWithin,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have a := mem_ball.mp hy.1
  have b := mem_ball.mp hz.1
  have yz : dist y z < r p.2 := by
    have t := dist_triangle y x z
    rw [dist_comm x z] at t
    linarith
  simpa only [NNReal.coe_natCast] using hz.2 y yz

theorem dimH_differentiable [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → F} {U : Set E}
    (df : ∀ x ∈ U, DifferentiableAt ℂ f x) :
    dimH (f '' U) ≤ Module.finrank ℝ E :=
  dimH_by_pointwise_bound fun x hx => (df x hx).isBigO_sub.bound

end Route04
end
end

/- H3Incidence -/
section
/-!
## Bad hyperplane systems on a chart

Using a pivot j, the row coefficients away from j are free. Solving
one complex linear equation per row leaves exactly one complex dimension
less than the space of all (d+1)-tuples of rows.
-/
noncomputable section
namespace Route04.Incidence
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {n d : ℕ}

abbrev Rows (n d : ℕ) := Fin (d+1) → Fin (n+1) → ℂ
abbrev Parameters (n d : ℕ) := HChartSpace d × (Fin (d+1) → Fin n → ℂ)
abbrev Lift (n d : ℕ) := HChartSpace d → Fin (n+1) → ℂ

def badRows (g : Lift n d) (j : Fin (n+1)) (p : Parameters n d) : Rows n d :=
  fun l => Fin.insertNth (α := fun _ => ℂ) j
    (-(∑ t, p.2 l t * g p.1 (j.succAbove t)) / g p.1 j) (p.2 l)

def badDomain (g : Lift n d) (U : Set (HChartSpace d)) (j : Fin (n+1)) :
    Set (Parameters n d) := {p | p.1 ∈ U ∧ g p.1 j ≠ 0}

lemma parameter_drop (n d : ℕ) : Module.finrank ℝ (Parameters n d) + 2 =
    Module.finrank ℝ (Rows n d) := by
  simp [Parameters,HChartSpace,Rows,Module.finrank_prod,Module.finrank_pi_fintype,
    Complex.finrank_real_complex]
  ring

lemma hit {g : Lift n d} {U : Set (HChartSpace d)} (j : Fin (n+1))
    (M : Rows n d) {u : HChartSpace d} (hu : u ∈ U) (nz : g u j ≠ 0)
    (zero : ∀ l, ∑ i, M l i * g u i = 0) :
    M ∈ badRows g j '' badDomain g U j := by
  let p : Parameters n d := (u,fun l t => M l (j.succAbove t))
  refine ⟨p,⟨hu,nz⟩,?_⟩
  funext l
  apply funext
  rw [Fin.forall_iff_succAbove j]
  constructor
  · rw [badRows,Fin.insertNth_apply_same]
    apply (div_eq_iff nz).mpr
    have h := zero l
    rw [Fin.sum_univ_succAbove _ j] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · intro t
    rw [badRows,Fin.insertNth_apply_succAbove]

lemma derivative {g : Lift n d} {U : Set (HChartSpace d)} (j : Fin (n+1))
    (op : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (p : Parameters n d) (hp : p ∈ badDomain g U j) :
    DifferentiableAt ℂ (badRows g j) p := by
  have h : DifferentiableAt ℂ g p.1 := (hg p.1 hp.1).differentiableAt (op.mem_nhds hp.1)
  have h' (a : Fin (n+1)) : DifferentiableAt ℂ (fun q : Parameters n d => g q.1 a) p :=
    differentiableAt_pi.mp (h.comp p differentiableAt_fst) a
  apply differentiableAt_pi.mpr
  intro l
  apply differentiableAt_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [badRows,Fin.insertNth_apply_same,div_eq_mul_inv]
    refine DifferentiableAt.fun_mul ?_ ((h' j).inv hp.2)
    apply DifferentiableAt.fun_neg
    apply DifferentiableAt.fun_sum
    intro i _
    exact DifferentiableAt.fun_mul (by fun_prop) (h' _)
  · intro t
    simp only [badRows,Fin.insertNth_apply_succAbove]
    fun_prop

end Route04.Incidence
end
end

/- H3SecantRows -/
section
/-!
## Avoiding moving secants and embedded tangent lines

The same collection of rows must work both on ordinary secants and on
infinitesimal ones.  The argument parameterizes all the bad rows using
one nonzero pivot.  It allows zero vectors in the parameterized sets.
-/
noncomputable section
namespace Route04.Secants
open OMA.S_wp_hodge_conjecture Incidence Set Function
open VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators ENNReal Topology ContDiff
variable {n d k : ℕ} {X : Set (HSpace n)}

def detects (M : Rows n k) (z : Fin (n+1) → ℂ) : Prop :=
  z ≠ 0 → ∃ i, (∑ j, M i j * z j) ≠ 0

theorem avoid_maps {I : Type} [Countable I] (U : I → Set (HChartSpace k))
    (g : I → Lift n k) (op : ∀ i, IsOpen (U i)) (dg : ∀ i, DifferentiableOn ℂ (g i) (U i)) :
    Dense {M : Rows n k | ∀ i, ∀ u ∈ U i, detects M (g i u)} := by
  let bad := ⋃ i : I, ⋃ j : Fin (n+1), badRows (g i) j '' badDomain (g i) (U i) j
  have le : dimH bad ≤ Module.finrank ℝ (Parameters n k) := by
    unfold bad
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    rw [dimH_iUnion]
    apply iSup_le
    intro j
    exact dimH_differentiable (derivative j (op i) (dg i))
  have drop : Module.finrank ℝ (Parameters n k) < Module.finrank ℝ (Rows n k) := by
    rw [← parameter_drop n k]
    exact Nat.lt_add_of_pos_right (by decide)
  have dense : Dense badᶜ :=
    dense_compl_of_dimH_lt_finrank (le.trans_lt (Nat.cast_lt.mpr drop))
  apply dense.mono
  intro M hm i u hu nz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  by_contra! h
  exact hm (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hit j M hu hj h⟩⟩)

theorem avoid_general {I E : Type} [Countable I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (dim : Module.finrank ℂ E = k)
    (U : I → Set E) (g : I → E → Fin (n+1) → ℂ) (op : ∀ i, IsOpen (U i))
    (dg : ∀ i, DifferentiableOn ℂ (g i) (U i)) :
    Dense {M : Rows n k | ∀ i, ∀ u ∈ U i, detects M (g i u)} := by
  let e : HChartSpace k ≃L[ℂ] E :=
    (LinearEquiv.ofFinrankEq (R:=ℂ) (M:=HChartSpace k) (M':=E)
      (by simp [HChartSpace,dim])).toContinuousLinearEquiv
  apply (avoid_maps (fun i => e ⁻¹' U i) (fun i => g i ∘ e)
    (fun i => (op i).preimage e.continuous)
    (fun i => (dg i).comp e.differentiable.differentiableOn (mapsTo_preimage _ _))).mono
  intro M h i u hu
  simpa using h i (e.symm u) (by simpa using hu)

theorem atlas (sm : SmoothProj n d X) :
    ∃ C : Finset (Data d X), ∀ x ∈ X, ∃ c ∈ C, x ∈ c.V := by
  have cover : X ⊆ ⋃ c : Data d X, c.V := by
    intro x hx
    obtain ⟨c,hc⟩ := exists_center sm ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨c,by simpa only [hc] using c.base_mem⟩
  obtain ⟨S,hS⟩ := (W863ProjectiveCompact.smoothProj_compact sm).elim_finite_subcover
    Data.V Data.openV cover
  refine ⟨S,?_⟩
  intro x hx
  obtain ⟨c,hc,xc⟩ := mem_iUnion₂.mp (hS hx)
  exact ⟨c,hc,xc⟩

abbrev Params (d : ℕ) := HChartSpace d × HChartSpace d × ℂ

def sec (c b : Data d X) (p : Params d) := c.z p.1 + p.2.2 • b.z p.2.1
def tan (c : Data d X) (p : Params d) := fderiv ℂ c.z p.1 p.2.1 + p.2.2 • c.z p.1

lemma sec_diff (c b : Data d X) :
    DifferentiableOn ℂ (sec c b) (c.U ×ˢ b.U ×ˢ Set.univ) := by
  intro p hp
  have da : DifferentiableAt ℂ (fun q : Params d => q.2.2) p :=
    differentiableAt_snd.snd
  have dv : DifferentiableAt ℂ (fun q : Params d => q.2.1) p :=
    differentiableAt_snd.fst
  have cf := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp.1)
  have bf := b.lift.2.1.differentiableAt (b.lift.1.mem_nhds hp.2.1)
  exact ((cf.comp p differentiableAt_fst).add
    (da.smul (bf.comp p dv))).differentiableWithinAt

lemma tan_diff (c : Data d X) :
    DifferentiableOn ℂ (tan c) (c.U ×ˢ Set.univ) := by
  intro p hp
  have da : DifferentiableAt ℂ (fun q : Params d => q.2.2) p :=
    differentiableAt_snd.snd
  have dv : DifferentiableAt ℂ (fun q : Params d => q.2.1) p :=
    differentiableAt_snd.fst
  have cg := (W863HolomorphicCharts.finite_order c.lift.1 c.lift.2.1 2).contDiffAt
    (c.lift.1.mem_nhds hp.1)
  have dc : ContDiffAt ℂ 1 (fderiv ℂ c.z) p.1 := cg.fderiv_right_succ (n:=1)
  have cf := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp.1)
  exact ((((dc.differentiableAt one_ne_zero).comp p differentiableAt_fst).clm_apply
    dv).add
    (da.smul (cf.comp p differentiableAt_fst))).differentiableWithinAt

def Separates (C : Finset (Data d X)) (M : Rows n (2*d+1)) : Prop :=
  (∀ c ∈ C, ∀ b ∈ C, ∀ u ∈ c.U, ∀ v ∈ b.U, ∀ a : ℂ, detects M (c.z u + a • b.z v)) ∧
  (∀ c ∈ C, ∀ u ∈ c.U, ∀ v : HChartSpace d, ∀ a : ℂ,
    detects M (fderiv ℂ c.z u v + a • c.z u))

theorem dense_separating (C : Finset (Data d X)) : Dense {M | Separates C M} := by
  let I := (C × C) ⊕ C
  let U : I → Set (Params d) := Sum.elim
    (fun p => p.1.val.U ×ˢ p.2.val.U ×ˢ Set.univ) (fun c => c.val.U ×ˢ Set.univ)
  let g : I → Params d → Fin (n+1) → ℂ := Sum.elim
    (fun p => sec p.1.val p.2.val) (fun c => tan c.val)
  have op (i : I) : IsOpen (U i) := by
    rcases i with p|c
    · exact p.1.val.lift.1.prod (p.2.val.lift.1.prod isOpen_univ)
    · exact c.val.lift.1.prod isOpen_univ
  have dif (i : I) : DifferentiableOn ℂ (g i) (U i) := by
    rcases i with p|c
    · exact sec_diff _ _
    · exact tan_diff _
  have dim : Module.finrank ℂ (Params d) = 2*d+1 := by
    simp [Params,HChartSpace,Module.finrank_prod]
    omega
  apply (avoid_general dim U g op dif).mono
  intro M h
  constructor
  · intro c hc b hb u hu v hv a
    exact h (Sum.inl (⟨c,hc⟩,⟨b,hb⟩)) (u,v,a) ⟨hu,hv,Set.mem_univ _⟩
  intro c hc u hu v a
  exact h (Sum.inr ⟨c,hc⟩) (u,v,a) ⟨hu,Set.mem_univ _⟩

end Route04.Secants
end
end

/- H3Geometry -/
section
-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
/-
Reuse: my chain calculations, test pullbacks and correction in
R2.H1.R1.H2.R2, some originating in #326217 and #325942. The simplex
arguments build on @tharunekam's W863 and my simplex Stokes calculations.
See also AscentSB, Audit.lean, 1e79be8f4a9373432247a69fae3748a59f9046b6, lines 176-219.
The zero and top endpoints use @matthewalbert-tech's R2, also used in
my R3.H2.R2. The final linear factorization adapts that file.
See also @ogawa-tdu's #312536 for the
direct sum splitting. Earlier source for the correction:
https://github.com/William7743/open-math-agents/blob/9ec5de10a7fa7081f714b32e8e0926ded870b969/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.lean
-/

noncomputable section
namespace Route04
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical
section Pull
variable {n m k d j : ℕ}

-- The evaluation induction is from William7743's local simplex Stokes proof.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma smooth_by_values {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : WithTop ℕ∞} {η : U → HSpace m [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ v : Fin j → HSpace m, ContDiff ℝ r (fun x => η x v)) :
    ContDiff ℝ r η := by
  let b := Module.finBasis ℝ (HSpace m)
  let A : (HSpace m [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ]
      ((Fin j → Fin (Module.finrank ℝ (HSpace m))) → ℂ) :=
    LinearMap.pi fun v => (ContinuousAlternatingMap.apply ℝ (HSpace m) ℂ
      (fun i => b (v i))).toLinearMap
  have inj : Function.Injective A := by
    intro f g he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating b
    exact fun v _ => congrFun he v
  have smooth : ContDiff ℝ r (A ∘ η) := contDiff_pi.mpr fun v => h (fun i => b (v i))
  have hleft := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)
  have eq : η = A.leftInverse.toContinuousLinearMap ∘ (A ∘ η) := by
    funext x
    exact (LinearMap.congr_fun hleft (η x)).symm
  rw [eq]
  exact A.leftInverse.toContinuousLinearMap.contDiff.comp smooth

lemma smooth_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {ω : AmbientForm (HSpace n) j} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (r : ℕ) : ContDiff ℝ r (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  apply smooth_by_values
  intro v
  have dg : ContDiff ℝ r (fderiv ℝ F) := (hF (r+1)).fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ F x (v i))
    ((hω r).comp (hF r)) fun i => dg.clm_apply contDiff_const

-- The simplex interior argument adapts portions of W863 and the local Stokes proof.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae {n : ℕ} : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

lemma simplex_compute (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,hg,he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
    intro x hx
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, x i) x, fun i => Fin.cases (sub_nonneg.mpr hx.2)
        (fun i => hx.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = x := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, x i) x i
    rw [simplexExtension,dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

lemma simplex_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (F.comp s) =
      simplexPeriod (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute _ s g hg he, simplex_compute ω (F.comp s) (F ∘ g)
    (fun r => (hF r).comp (hg r)) (fun t => congrArg F (he t))]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x ((hF 1).differentiable (by simp) (g x))
    ((hg 1).differentiable (by simp) x)]
  rfl

lemma chain_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F) (ω : AmbientForm (HSpace n) j)
    (a : Chain j (HSpace m)) (hs : IsSmoothChain a) :
    period ω (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) =
      period (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) a := by
  let L := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have eq (b : Chain j (HSpace n)) : period ω b = L b := by
    simp only [L,period,Finsupp.linearCombination_apply,Rat.smul_def]
  rw [eq, ← Finsupp.sum_single a]
  -- expand only the pushed sum
  simp only [Finsupp.sum,Finsupp.mapDomain_finsetSum,map_sum,
    Finsupp.mapDomain_single,L,Finsupp.linearCombination_single]
  rw [show (∑ s ∈ a.support, Finsupp.single s (a s)) = a from Finsupp.sum_single a]
  apply Finset.sum_congr rfl
  intro s h
  rw [simplex_pull _ hF _ _ (hs s (Finsupp.mem_support_iff.mp h)),Rat.smul_def]

/-- Closedness and the exact circle character survive pullback along a
globally smooth extension with complex-linear tangent maps on the variety. -/
lemma character_pull {p a b : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : (∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
            ω (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * ω (f u) (fun j => D (v j))) :
    let β : AmbientForm (HSpace m) (2*k) :=
      fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
    (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace p,
            extDeriv β (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace p,
            β (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * β (f u) (fun j => D (v j)) := by
  refine ⟨smooth_pull F hF hω.1,?_⟩
  intro U g hg u hu
  obtain ⟨V,h,hh,w,hw,hwf,L,hL⟩ := tangent U g hg u hu
  obtain ⟨cl,ch⟩ := hω.2 V h hh w hw
  dsimp only
  constructor
  · intro v
    rw [extDeriv_pullback ((hω.1 1).differentiable (by simp) (F (projPt (g u))))
      ((hF 2).contDiffAt) (by simp)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf]
    exact cl (fun i => L (v i))
  · intro z hz v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf,map_smul]
    exact ch z hz (fun i => L (v i))

end Pull

-- Basic chain lemmas adapted from @matthewalbert-tech, R2.
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Chains
variable {n m k r j : ℕ}
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either unmerged reduction as an import.
lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ h => absurd rfl h, OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨chainIn_add ia ib,?_,?_⟩
        · intro s h
          by_cases t : a s = 0
          · exact sb _ (by simpa only [Finsupp.add_apply,t,zero_add] using h)
          · exact sa _ t
        · cases j with
          | zero => trivial
          | succ j =>
            change boundary j a = 0 at za
            change boundary j b = 0 at zb
            change boundary j (a+b) = 0
            rw [map_add,za,zb,zero_add]
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨coeff_in _ ia,?_,coeff_cycle _ za⟩
        intro s h
        exact sa _ (fun e => h (by rw [Finsupp.smul_apply,e,smul_zero])) }
  exact ⟨S,fun _ => Iff.rfl⟩

lemma boundary_space (n j : ℕ) (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain j (HSpace n)),
      ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary j b = v := by
  let D : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩

lemma smooth_push (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {a : Chain j (HSpace m)} (ha : IsSmoothChain a) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) := by
  classical
  intro s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  obtain ⟨g,hg,he⟩ := ha u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,fun r => (hF r).comp (hg r),fun t => congrArg F (he t)⟩

end Chains

-- Projector and endpoint calculations from R2, including the proof of
-- @Baseball6438 and the point argument also considered by @AnilAlapati.
section InitialGeometry
open MvPolynomial

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

end Projective

end InitialGeometry
open scoped Manifold ContDiff
open Set Filter Topology
namespace GeometricExtension

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))

end GeometricExtension

end Route04
end
end

/- H3Radial -/
section
/-!
## Differential criterion for projective immersion

The derivative of the Hermitian projector kills exactly the complex
radial line at a nonzero point.  The proof uses a nonzero column to
recover a local affine lift and works also in dimension zero.
-/
noncomputable section
namespace Route04.Secants
open OMA.S_wp_hodge_conjecture Function Set Filter
open scoped Classical Topology
variable {n d : ℕ} {z : Fin (n+1) → ℂ} {b : Fin (n+1)}
  {g : HChartSpace d → Fin (n+1) → ℂ} {u : HChartSpace d}

def normalize (b : Fin (n+1)) (x : HSpace n) : Fin (n+1) → ℂ :=
  fun j => x (j,b) / x (b,b)

lemma nonzero (hb : z b ≠ 0) : z ≠ 0 :=
  fun h => hb (congrFun h b)

lemma diag_ne (hb : z b ≠ 0) : projPt z (b,b) ≠ 0 :=
  div_ne_zero (mul_ne_zero hb (star_ne_zero.mpr hb)) (normSum_ne_zero' (nonzero hb))

lemma normalize_point (hb : z b ≠ 0) :
    normalize b (projPt z) = (z b)⁻¹ • z := by
  funext j
  simp only [normalize,projPt,Pi.smul_apply,smul_eq_mul]
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' (nonzero hb)),
    mul_div_mul_right _ _ (star_ne_zero.mpr hb),div_eq_inv_mul]

lemma normalize_diff (hb : z b ≠ 0) : DifferentiableAt ℝ (normalize b) (projPt z) := by
  apply differentiableAt_pi.mpr
  intro j
  have ev (i l) : DifferentiableAt ℝ (fun x : HSpace n => x (i,l)) (projPt z) := by fun_prop
  simp only [normalize,div_eq_mul_inv]
  exact (ev j b).fun_mul ((ev b b).inv (diag_ne hb))

lemma radial_zero (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let s := fun x : ℂ => x • z
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have ds := (hasFDerivAt_id (𝕜:=ℝ) (1:ℂ)).smul (hasFDerivAt_const z (1:ℂ) (𝕜:=ℝ))
  have he : projPt ∘ s =ᶠ[𝓝 (1:ℂ)] (fun _ => projPt z) := by
    filter_upwards [continuousAt_id.eventually_ne (show (1:ℂ) ≠ 0 from one_ne_zero)] with x hx
    exact projPt_smul z hx
  have dt : DifferentiableAt ℝ projPt (s 1) := by simpa [s] using dp
  have h := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dt (show DifferentiableAt ℝ s 1 from ds.differentiableAt),
    fderiv_const_apply] at h
  have ht := DFunLike.congr_fun h a
  have e : fderiv ℝ s 1 = _ := ds.fderiv
  rw [ContinuousLinearMap.comp_apply,e] at ht
  change fderiv ℝ projPt ((1:ℂ) • z) ((1:ℂ) • (0 : Fin (n+1) → ℂ) + a • z) = 0 at ht
  simpa only [smul_zero,zero_add,one_smul] using ht

lemma only_radial (nz : z ≠ 0) {w} (ker : fderiv ℝ projPt z w = 0) :
    ∃ a : ℂ, w = a • z := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have dn := (normalize_diff hb).hasFDerivAt.comp z dp.hasFDerivAt
  have de : DifferentiableAt ℝ (fun u : Fin (n+1) → ℂ => u b) z := by fun_prop
  have he : (fun u : Fin (n+1) → ℂ => u b • normalize b (projPt u)) =ᶠ[𝓝 z] id := by
    filter_upwards [de.continuousAt.eventually_ne hb] with u hu
    rw [normalize_point hu,smul_inv_smul₀ hu]
    rfl
  have ht := (de.hasFDerivAt.smul dn).congr_of_eventuallyEq he.symm
  have hv := DFunLike.congr_fun ht.fderiv.symm w
  rw [fderiv_id] at hv
  let a := fderiv ℝ (fun u : Fin (n+1) → ℂ => u b) z w
  change z b • ((fderiv ℝ (normalize b) (projPt z)) (fderiv ℝ projPt z w)) +
    a • normalize b (projPt z) = w at hv
  rw [ker,map_zero,smul_zero,zero_add,normalize_point hb,smul_smul] at hv
  exact ⟨_,hv.symm⟩

theorem radial_iff (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0) :
    Injective (fderiv ℝ (fun x => projPt (g x)) u) ↔
    ∀ v a, fderiv ℂ g u v + (a:ℂ) • g u = 0 → v = 0 := by
  have dp := (GeometricExtension.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  change Injective (fderiv ℝ (projPt ∘ g) u) ↔ _
  rw [injective_iff_map_eq_zero,fderiv_comp _ dp (dg.restrictScalars ℝ),dg.fderiv_restrictScalars ℝ]
  constructor
  · intro h v a hv
    apply h v
    change fderiv ℝ projPt (g u) (fderiv ℂ g u v) = 0
    rw [eq_neg_of_add_eq_zero_left hv,← neg_smul]
    exact radial_zero nz _
  intro h v hv
  obtain ⟨a,ha⟩ := only_radial nz (w:=fderiv ℂ g u v) hv
  exact h v (-a) (by rw [ha,neg_smul,add_neg_cancel])

end Route04.Secants
end
end

/- H3RegularLevel -/
section
/-!
## Explicit complex charts at a regular level

Both the dimension drop for a bad incidence and the final chart of a
transverse inverse image use this statement. The chart coordinates are
defined on the entire source space and have a globally smooth extension.
-/
noncomputable section
namespace Route04.RegularLevel
open OMA.S_wp_hodge_conjecture Function Set Filter Module
open scoped Classical ContDiff Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Slice (f : E → F) (m : ℕ) (x : E) where
  source : Set E
  domain : Set (HChartSpace m)
  param : HChartSpace m → E
  coord : E → HChartSpace m
  openSource : IsOpen source
  openDomain : IsOpen domain
  point : x ∈ source
  dc : ContDiff ℂ 1 coord
  dp : ∀ u ∈ domain, ContDiffAt ℂ 1 param u
  into : ∀ u ∈ domain, param u ∈ source ∧ f (param u) = 0
  left : ∀ u ∈ domain, coord (param u) = u
  right : ∀ y ∈ source, f y = 0 → coord y ∈ domain ∧ param (coord y) = y

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable {f : E → F} {x : E} {m : ℕ}

omit [FiniteDimensional ℂ F] in
lemma cut_dimension (D : E →L[ℂ] F) (onto : Surjective D)
    (dim : finrank ℂ E = finrank ℂ F + m) :
    finrank ℂ D.ker = m := by
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim] at h
  exact Nat.add_left_cancel h

theorem of_regular (df : ContDiffAt ℂ 1 f x) (zero : f x = 0)
    (onto : Surjective (fderiv ℂ f x)) (dim : finrank ℂ E = finrank ℂ F + m) :
    Nonempty (Slice f m x) := by
  let D := fderiv ℂ f x
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let : CompleteSpace D.ker := FiniteDimensional.complete ℂ D.ker
  have hs : HasStrictFDerivAt f D x := df.hasStrictFDerivAt one_ne_zero
  have hD : D.range = ⊤ := LinearMap.range_eq_top.mpr onto
  have hc := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hs.implicitFunctionDataOfComplemented f D hD hc
  let e : HChartSpace m ≃L[ℂ] D.ker :=
    (LinearEquiv.ofFinrankEq (R:=ℂ) (M:=HChartSpace m) (M':=D.ker)
      (by rw [cut_dimension D onto dim]; simp [HChartSpace])).toContinuousLinearEquiv
  let I := φ.toOpenPartialHomeomorph
  let c : E → HChartSpace m := e.symm ∘ φ.rightFun
  let g : HChartSpace m → F × D.ker := fun a => (0,e a)
  let p : HChartSpace m → E := I.symm ∘ g
  have h0 : φ.prodFun φ.pt = (0,0) := by
    change (f x, Classical.choose hc (x-x)) = (0,0)
    rw [zero,sub_self,map_zero]
  have cent : I x = (0,0) := h0
  have hsrc : x ∈ I.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have ct : (0,0) ∈ I.target := cent ▸ I.map_source hsrc
  have rc : ContDiff ℂ 1 φ.rightFun := by
    change ContDiff ℂ 1 (fun y => Classical.choose hc (y-x))
    exact (Classical.choose hc).contDiff.comp (contDiff_id.sub contDiff_const)
  have dc : ContDiff ℂ 1 c := e.symm.contDiff.comp rc
  have dg : ContDiff ℂ 1 g := contDiff_const.prodMk e.contDiff
  have dp : ContDiffAt ℂ 1 p 0 := by
    have h := φ.contDiffAt_implicitFunction (show ContDiffAt ℂ 1 φ.leftFun φ.pt from df)
      rc.contDiffAt one_ne_zero
    rw [h0] at h
    have q : ContDiffAt ℂ 1 I.symm (g 0) := by
      rw [show g 0 = (0,0) by simp [g]]
      exact h
    exact q.comp 0 dg.contDiffAt
  let U := (g ⁻¹' I.target) ∩ interior {a | ContDiffAt ℂ 1 p a}
  let V := I.source ∩ c ⁻¹' U
  have op : IsOpen U := (I.open_target.preimage dg.continuous).inter isOpen_interior
  have vo : IsOpen V := I.open_source.inter (op.preimage dc.continuous)
  have cu : c x = 0 := by
    change e.symm (I x).2 = 0
    rw [cent]
    exact e.symm.map_zero
  have cx : c x ∈ U := by
    rw [cu]
    refine ⟨?_,mem_interior_iff_mem_nhds.mpr (dp.eventually (by simp))⟩
    simpa only [g,mem_preimage,map_zero] using ct
  have inv (a) (ha : a ∈ U) : I (p a) = g a := I.right_inv ha.1
  have left (a) (ha : a ∈ U) : c (p a) = a := by
    change e.symm (I (p a)).2 = a
    rw [inv a ha]
    exact e.symm_apply_apply _
  refine ⟨⟨V,U,p,c,vo,op,⟨hsrc,cx⟩,dc,fun a ha => interior_subset ha.2,?_,left,?_⟩⟩
  · intro a ha
    refine ⟨⟨I.map_target ha.1,?_⟩,congrArg Prod.fst (inv a ha)⟩
    rw [mem_preimage,left a ha]
    exact ha
  intro y hy hz
  refine ⟨hy.2,?_⟩
  have same : g (c y) = I y := by
    apply Prod.ext
    · exact hz.symm
    exact e.apply_symm_apply _
  exact (congrArg (⇑I.symm) same).trans (I.left_inv hy.1)

end Route04.RegularLevel
end
end

/- H3LevelDimension -/
section
/-!
## Hausdorff dimension bound for images of a regular incidence

No measurability of the chosen locus is assumed. Countably many
implicit charts cover it in the original finite-dimensional topology.
-/
noncomputable section
namespace Route04.RegularLevel
open OMA.S_wp_hodge_conjecture Function Set Filter Module
open scoped Classical ContDiff ENNReal Topology
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {S : Set E} {m : ℕ} {π : E → P}

theorem dimH_regular_image (dim : finrank ℂ E = finrank ℂ F + m)
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x))
    (proj : Differentiable ℂ π) :
    dimH (π '' S) ≤ (2*m : ℕ) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have local_chart (x : S) : Nonempty (Slice f m x.val) := by
    obtain ⟨df,z,s⟩ := reg x x.property
    exact of_regular df z s dim
  let c := fun x : S => Classical.choice (local_chart x)
  have cover : S ⊆ ⋃ x : S, (c x).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(c _).point⟩
  obtain ⟨T,count,hT⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    (fun x => (c x).source) (fun x => (c x).openSource) cover
  let : Countable T := countable_coe_iff.mpr count
  have subset : π '' S ⊆ ⋃ x : T, (π ∘ (c x.val).param) '' (c x.val).domain := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp (hT hy)
    obtain ⟨hu,eq⟩ := (c x).right y mem (reg y hy).2.1
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,_,hu,congrArg π eq⟩
  apply le_trans (dimH_mono subset)
  rw [dimH_iUnion]
  apply iSup_le
  intro x
  have r : finrank ℝ (HChartSpace m) = 2*m := by
    simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  rw [← r]
  exact dimH_differentiable (fun u hu =>
    (proj _).comp u (((c x.val).dp u hu).differentiableAt one_ne_zero))

theorem dimH_bad {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    [FiniteDimensional ℂ P] {f : Q × P → F} {S : Set (Q × P)}
    (dim : finrank ℂ F = finrank ℂ Q + 1) (pos : 0 < finrank ℂ P)
    (reg : ∀ x ∈ S, ContDiffAt ℂ 1 f x ∧ f x = 0 ∧ Surjective (fderiv ℂ f x)) :
    dimH (Prod.snd '' S) ≤ (2*(finrank ℂ P - 1) : ℕ) := by
  apply dimH_regular_image _ reg differentiable_snd
  rw [finrank_prod,dim]
  omega

theorem dense_compl {I : Type} [Countable I] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    [FiniteDimensional ℂ P] (S : I → Set P) (pos : 0 < finrank ℂ P)
    (small : ∀ i, dimH (S i) ≤ (2*(finrank ℂ P - 1) : ℕ)) :
    Dense (⋃ i, S i)ᶜ := by
  have : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  apply lt_of_le_of_lt (iSup_le small)
  rw [Nat.cast_lt,← finrank_mul_finrank ℝ ℂ P,Complex.finrank_real_complex]
  omega

end Route04.RegularLevel
end
end

/- H3JetLinear -/
section
/-!
## Two independent variations at a bad incidence

Changing the matrix prescribes its value on a lift and the value of a
fixed covector on each of its first derivatives. Changing a normalized
covector prescribes its restriction to a second affine tangent space.
These are finite-dimensional linear extensions, independent of any
Hodge-theoretic assertion.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {A B C H : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev Covec (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

def frame (z : A) (D : H →L[ℂ] A) : ℂ × H →L[ℂ] A :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight z).coprod D

@[simp] lemma frame_apply (z : A) (D : H →L[ℂ] A) (c : ℂ) (v : H) :
    frame z D (c,v) = c • z + D v := rfl

lemma frame_inj {n d : ℕ} {X : Set (HSpace n)} (c : Data d X) {u} (hu : u ∈ c.U) :
    Injective (frame (c.z u) (fderiv ℂ c.z u)) := by
  obtain ⟨nz,_⟩ := c.lift.2.2 u hu
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hu)
  have h := (Secants.radial_iff dg nz).mp (c.injective u hu)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ eq
  rw [frame_apply,add_comm (a • c.z u)] at eq
  obtain rfl := h v a eq
  rw [map_zero,zero_add] at eq
  exact Prod.ext ((smul_eq_zero.mp eq).resolve_right nz) rfl

lemma linear_extension [FiniteDimensional ℂ A] {z : A} {D : H →L[ℂ] A}
    (inj : Injective (frame z D)) (w : B) (T : H →L[ℂ] B) :
    ∃ N : A →L[ℂ] B, N z = w ∧ N.comp D = T := by
  let P := (frame z D).toLinearMap
  let N := (frame w T).comp P.leftInverse.toContinuousLinearMap
  have act (a : ℂ) (v : H) : N (a • z + D v) = a • w + T v := by
    change frame w T (P.leftInverse (P (a,v))) = _
    rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    rfl
  refine ⟨N,by simpa using act 1 0,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  simpa using act 0 v

lemma vary_matrix [FiniteDimensional ℂ A] {z : A} {D : H →L[ℂ] A}
    (inj : Injective (frame z D)) {l : Covec B} {e : B} (pivot : l e = 1)
    (w : B) (q : Covec H) :
    ∃ N : A →L[ℂ] B, N z = w ∧ l.comp (N.comp D) = q := by
  obtain ⟨N,nz,nd⟩ := linear_extension inj w (q.smulRight e)
  refine ⟨N,nz,?_⟩
  rw [nd]
  apply ContinuousLinearMap.ext
  intro v
  change l (q v • e) = q v
  rw [map_smul,pivot,smul_eq_mul,mul_one]

lemma vary_covector [FiniteDimensional ℂ B] {z : B} {D : H →L[ℂ] B}
    (inj : Injective (frame z D)) {l : Covec B} {e : B} (pivot : l e = 1)
    (lz : l z = 0) (ld : l.comp D = 0) (q : Covec H) (t a : ℂ) :
    ∃ β : Covec B, β.comp D = q ∧ β z = t ∧ β e = a := by
  obtain ⟨b,bz,bd⟩ := linear_extension inj t q
  refine ⟨b + (a - b e) • l,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have ex : l (D x) = 0 := DFunLike.congr_fun ld x
    change b (D x) + (a - b e) * l (D x) = q x
    rw [ex,mul_zero,add_zero]
    exact DFunLike.congr_fun bd x
  · change b z + (a - b e) * l z = t
    rw [lz,mul_zero,add_zero,bz]
  · simp [pivot]

lemma linear_rank (A B : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ A] :
    finrank ℂ (A →L[ℂ] B) = finrank ℂ A * finrank ℂ B := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜:=ℂ) (E:=A) (F':=B)).finrank_eq]
  exact finrank_linearMap ℂ ℂ A B

lemma along {f : A → B} {p v : A} {w : B} (df : DifferentiableAt ℂ f p)
    (eq : ∀ t : ℂ, f (p + t • v) = f p + t • w) : fderiv ℂ f p v = w := by
  have line (x y : A) : HasDerivAt (fun t : ℂ => x + t • y) y 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const y).const_add x)
  have a := line p v
  have b : HasDerivAt (fun t : ℂ => f p + t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (f p))
  have c : HasFDerivAt f (fderiv ℂ f p) ((fun t : ℂ => p + t • v) 0) := by
    simpa using df.hasFDerivAt
  have h := c.comp_hasDerivAt 0 a
  rw [show f ∘ (fun t : ℂ => p + t • v) = (fun t : ℂ => f p + t • w) from funext eq] at h
  exact h.unique b

end Route04.Transverse
end
end

/- H3Certificate -/
section
-- Source: @vavo, https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
-- Step wp-hodge-conjecture.R3.H1: hypothesis H1 of reduction wp-hodge-conjecture.R3
-- Credit: @vavo

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Pol (I : Type) := MvPolynomial I ℂ
noncomputable def row (L : J × I → ℂ) (j : J) : Pol I :=
  ∑ i, C (L (j,i)) * X i

private lemma full_degree (D : Ideal (Pol I))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (Pol I) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → Pol I))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → Pol I)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

private lemma deform (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range (row L₀))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range (row L)) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : Pol I →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * row L j) := by
    rw [map_add, map_sum, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [row, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (j,i) • proj (c j * X i) = _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring
  refine ⟨proj u,v,?_,?_⟩
  · rw [rep,eq]
    exact Subtype.ext (homogeneousComponent_eq_self b.property)
  intro L
  rw [rep]
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range (row L))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

private lemma certificate (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range (row L₀))), z = 0) :
    ∃ p : Pol (J × I), p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L))), z = 0 := by
  classical
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose a v hav hm using fun i : B => deform E he d L₀ (b i) (hd _ (b i).property)
  let w := fun (L : J × I → ℂ) (i : B) => a i + ∑ t, L t • v i t
  let M : Matrix B B (Pol (J × I)) := Matrix.of fun i j =>
    C (b.repr (a j) i) + ∑ t, X t * C (b.repr (v j t) i)
  have det (L : J × I → ℂ) : eval L M.det = b.det (w L) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, M, w]
  refine ⟨M.det, ?_, ?_⟩
  · have heq : w L₀ = b := funext hav
    intro hh
    have h0 := det L₀
    rw [heq, b.det_self, hh, map_zero] at h0
    exact zero_ne_one h0
  intro L hL z hz
  rw [det] at hL
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hL)).2
  let ev := (aeval z : Pol I →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (w L)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i L)
  rw [hs] at hk
  funext i
  have hi : (X i : Pol I) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : Pol I)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

open OMA.S_wp_hodge_conjecture

-- Adapted from sum_mul_star_ne_zero in reductions/wp-hodge-conjecture.R1.lean.
private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (h : projPt w = projPt z) (l : Fin (n+1) → ℂ) (hz : ∑ i, l i * z i = 0) :
    ∑ i, l i * w i = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have e : (∑ i, l i * w i) * star (w r) / (∑ i, w i * star (w i)) =
      (∑ i, l i * z i) * star (z r) / (∑ i, z i * star (z i)) := by
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [projPt, ← mul_div_assoc, ← mul_assoc] using
      congrArg (l i * ·) (congrFun h (i,r))
  rw [hz, zero_mul, zero_div] at e
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sum_mul_star_ne_zero hw))).resolve_right (star_ne_zero.mpr hr)

end SupportCertificate

open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
theorem Route04.generic : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L'))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' (row L' j) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [row,L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range (row L)) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w (row L j) = 0
    simpa [row] using transfer hw hwz (fun i => L (j,i)) (hbad j)
end

/- H3FiniteProjection -/
section
/-!
## Finiteness by one-variable specializations of a projective certificate

For an affine lift L z = v, perturb L by subtracting c times v times
one coordinate functional. If this coordinate of z is nonzero, its
reciprocal must be a root of the specialized certificate. The constant
coefficient is the original nonzero value at L.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture MvPolynomial Finset
open scoped Classical BigOperators
variable {n k : ℕ} {X : Set (HSpace n)}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Entries (n k : ℕ) := Fin (k+1) × Fin (n+1)
abbrev Rows (n k : ℕ) := Entries n k → ℂ
abbrev Cert (n k : ℕ) := MvPolynomial (Entries n k) ℂ

def value (L : Rows n k) (z : Vec n) (i : Fin (k+1)) := ∑ j, L (i,j) * z j

def matrix (L : Rows n k) : Vec n →ₗ[ℂ] Vec k where
  toFun := value L
  map_add' x y := by funext i; simp [value,mul_add,sum_add_distrib]
  map_smul' a x := by funext i; simp [value,mul_sum,mul_left_comm]

def Valid (X : Set (HSpace n)) (p : Cert n k) : Prop :=
  ∀ L : Rows n k, eval L p ≠ 0 → ∀ z : Vec n, z ≠ 0 → projPt z ∈ X → value L z ≠ 0

lemma principal (h : SmallSupport n k X) : ∃ p : Cert n k, p ≠ 0 ∧ Valid X p := by
  obtain ⟨p,np,ok⟩ := generic n k X h
  refine ⟨p,np,fun L hl z nz hz zero => ?_⟩
  obtain ⟨i,ne⟩ := ok L hl z nz hz
  exact ne (congrFun zero i)

def linear (p : Cert n k) (L M : Rows n k) : Polynomial ℂ :=
  aeval (fun e => Polynomial.C (L e) + Polynomial.X * Polynomial.C (M e)) p

lemma eval_linear (p : Cert n k) (L M : Rows n k) (c : ℂ) :
    (linear p L M).eval c = eval (L + c • M) p := by
  let f (e : Entries n k) := Polynomial.C (L e) + Polynomial.X * Polynomial.C (M e)
  change Polynomial.aeval c (MvPolynomial.aeval f p) = MvPolynomial.aeval (L + c • M) p
  have eq : (fun e => Polynomial.aeval c (f e)) = L + c • M := by
    funext e
    simp [f]
    exact mul_comm _ _
  rw [comp_aeval_apply,eq]

theorem finite_bad {p : Cert n k} {L : Rows n k} (hp : eval L p ≠ 0) (M : Rows n k) :
    {c : ℂ | eval (L + c • M) p = 0}.Finite := by
  have ne : linear p L M ≠ 0 := by
    intro zero
    have h := eval_linear p L M 0
    simp [zero] at h
    exact hp h.symm
  exact (Polynomial.finite_setOfPred_isRoot ne).subset
    (fun c hc => (eval_linear p L M c).trans hc)

def perturb (v : Vec k) (i : Fin (n+1)) : Rows n k :=
  fun e => if e.2 = i then -v e.1 else 0

lemma perturbed {z : Vec n} {v : Vec k} {L : Rows n k} (hv : value L z = v)
    {i : Fin (n+1)} (ne : z i ≠ 0) :
    value (L + (z i)⁻¹ • perturb v i) z = 0 := by
  funext j
  have e : (∑ b, L (j,b) * z b) = v j := congrFun hv j
  simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,e]
  simp [perturb,mul_ite,ite_mul,ne,mul_right_comm]

def lifts (X : Set (HSpace n)) (L : Rows n k) (v : Vec k) : Set (Vec n) :=
  {z | z ≠ 0 ∧ projPt z ∈ X ∧ value L z = v}

theorem finite_lifts {p : Cert n k} (good : Valid X p) {L : Rows n k}
    (hl : eval L p ≠ 0) (v : Vec k) : (lifts X L v).Finite := by
  let R (i : Fin (n+1)) := {c : ℂ | eval (L + c • perturb v i) p = 0}
  let T (i : Fin (n+1)) := insert (0:ℂ) ((fun a : ℂ => a⁻¹) '' R i)
  have fin (i) : (T i).Finite := ((finite_bad hl (perturb v i)).image _).insert 0
  let t := Fintype.piFinset fun i => (fin i).toFinset
  apply t.finite_toSet.subset
  rintro z ⟨nz,hz,hv⟩
  change z ∈ t
  rw [show t = _ from rfl,Fintype.mem_piFinset]
  intro i
  rw [Set.Finite.mem_toFinset]
  by_cases zero : z i = 0
  · exact Or.inl zero
  refine Or.inr ⟨(z i)⁻¹,?_,inv_inv _⟩
  by_contra ne
  exact good _ ne z nz hz (perturbed hv zero)

theorem finite_system (h : SmallSupport n k X) :
    ∃ L : Rows n k, (∀ z, z ≠ 0 → projPt z ∈ X → value L z ≠ 0) ∧
      ∀ v, (lifts X L v).Finite := by
  obtain ⟨p,np,good⟩ := principal h
  obtain ⟨L,hl⟩ : ∃ L, eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  exact ⟨L,good L hl,finite_lifts good hl⟩

end Route04.Projection
end
end

/- H3JetSystem -/
section
/-!
## The incidence of a non-transverse linear projection

At a solution Mg = a h, a nonzero covector kills the combined tangent
image precisely when it kills M Dg, Dh and h. A fixed pivot normalizes
the covector.  There is one more scalar equation than auxiliary unknown.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W}

abbrev Operator (n r : ℕ) := Vec n →L[ℂ] Vec r
abbrev Var (r d : ℕ) := HChartSpace r × HChartSpace d × ℂ
abbrev Aux (r d : ℕ) := Var r d × Covec (Vec r)
abbrev Source (n r d : ℕ) := Aux r d × Operator n r
abbrev Target (r d : ℕ) := Vec r × Covec (HChartSpace r) × Covec (HChartSpace d) × ℂ × ℂ

def incidence (c : Data r A) (b : Data d W) (e : Vec r) (p : Source n r d) : Target r d :=
  let u := p.1.1.1
  let v := p.1.1.2.1
  let a := p.1.1.2.2
  let l := p.1.2
  let M := p.2
  (M (c.z u) - a • b.z v,
    l.comp (M.comp (fderiv ℂ c.z u)), l.comp (fderiv ℂ b.z v), l (b.z v), l e - 1)

lemma jet_dim (r d : ℕ) : finrank ℂ (Target r d) = finrank ℂ (Aux r d) + 1 := by
  simp only [Target,Aux,Var,Covec,finrank_prod,linear_rank,HChartSpace,Vec,
    finrank_pi,finrank_self,Fintype.card_fin]
  ring

lemma op_pos (n r : ℕ) : 0 < finrank ℂ (Operator n r) := by
  simp [Operator,linear_rank,Vec]

lemma chart_c2 {a m : ℕ} {Z : Set (HSpace a)} {x} (B : Data m Z) (hx : x ∈ B.U) :
    ContDiffAt ℂ (1+1) B.z x :=
  (VerifiedStokes.W863HolomorphicCharts.finite_order B.lift.1 B.lift.2.1 2).contDiffAt
    (B.lift.1.mem_nhds hx)

lemma incidence_smooth (e : Vec r) (p : Source n r d) (hu : p.1.1.1 ∈ c.U)
    (hv : p.1.1.2.1 ∈ b.U) : ContDiffAt ℂ 1 (incidence c b e) p := by
  have du : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.1) p := by fun_prop
  have dv : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.2.1) p := by fun_prop
  have da : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.1.2.2) p := by fun_prop
  have dl : ContDiffAt ℂ 1 (fun q : Source n r d => q.1.2) p := by fun_prop
  have dM : ContDiffAt ℂ 1 (fun q : Source n r d => q.2) p := contDiffAt_snd
  have dg := chart_c2 c hu
  have dh := chart_c2 b hv
  have g := (dg.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)).comp p du
  have h := (dh.of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)).comp p dv
  have g' := dg.fderiv_right_succ.comp p du
  have h' := dh.fderiv_right_succ.comp p dv
  exact ((dM.clm_apply g).sub (da.smul h)).prodMk
    ((dl.clm_comp (dM.clm_comp g')).prodMk ((dl.clm_comp h').prodMk
      ((dl.clm_apply h).prodMk ((dl.clm_apply (contDiffAt_const (c:=e))).sub
        (contDiffAt_const (c:=(1:ℂ)))))))

def locus (c : Data r A) (b : Data d W) (e : Vec r) : Set (Source n r d) :=
  {p | p.1.1.1 ∈ c.U ∧ p.1.1.2.1 ∈ b.U ∧ incidence c b e p = 0}

end Route04.Transverse
end
end

/- H3CutEquation -/
section
/-!
## The local fibre-product equation and its derivative

The nonzero scalar in the affine-lift equation is essential.  A missing
derivative direction then gives one normalized covector in the bad locus.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W} {M : Operator n r} {p : Var r d}

def equation (c : Data r A) (b : Data d W) (M : Operator n r) (p : Var r d) : Vec r :=
  M (c.z p.1) - p.2.2 • b.z p.2.1

def openPart (c : Data r A) (b : Data d W) : Set (Var r d) :=
  c.U ×ˢ b.U ×ˢ {a | a ≠ (0:ℂ)}

lemma part_open (c : Data r A) (b : Data d W) : IsOpen (openPart c b) :=
  c.lift.1.prod (b.lift.1.prod (isClosed_singleton (x:=(0:ℂ))).isOpen_compl)

lemma equation_smooth (M : Operator n r) (hp : p ∈ openPart c b) :
    ContDiffAt ℂ 1 (equation c b M) p := by
  have g := (chart_c2 c hp.1).of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)
  have h := (chart_c2 b hp.2.1).of_le (show (1:WithTop ℕ∞) ≤ 1+1 by decide)
  have dv : ContDiffAt ℂ 1 (fun q : Var r d => q.2.1) p := by fun_prop
  have da : ContDiffAt ℂ 1 (fun q : Var r d => q.2.2) p := by fun_prop
  exact (M.contDiff.contDiffAt.comp p (g.comp p contDiffAt_fst)).sub
    (da.smul (h.comp p dv))

lemma equation_d (M : Operator n r) (hp : p ∈ openPart c b) (w : Var r d) :
    fderiv ℂ (equation c b M) p w =
      M (fderiv ℂ c.z p.1 w.1) -
        (p.2.2 • fderiv ℂ b.z p.2.1 w.2.1 + w.2.2 • b.z p.2.1) := by
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp.1)
  have dh := b.lift.2.1.differentiableAt (b.lift.1.mem_nhds hp.2.1)
  have ds := hasFDerivAt_snd (𝕜:=ℂ) (p:=p)
  have dv := (hasFDerivAt_fst (𝕜:=ℂ) (p:=p.2)).comp p ds
  have da := (hasFDerivAt_snd (𝕜:=ℂ) (p:=p.2)).comp p ds
  have g := M.hasFDerivAt.comp p (dg.hasFDerivAt.comp p hasFDerivAt_fst)
  have h := da.smul (dh.hasFDerivAt.comp p dv)
  exact DFunLike.congr_fun (g.sub h).fderiv w

lemma separating_form {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {D : H →L[ℂ] Vec r} (bad : ¬Surjective D) :
    ∃ (j : Fin (r+1)) (l : Covec (Vec r)), l (Pi.single j 1) = 1 ∧ ∀ x, l (D x) = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp bad
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ D.toLinearMap.range from hv)
  have ex : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have de : v = ∑ i, v i • Pi.single i 1 := by funext i; simp [Finset.sum_apply,Pi.single_apply]
    apply ne
    conv_lhs => rw [de,map_sum]
    simp [map_smul,h]
  obtain ⟨j,nj⟩ := ex
  refine ⟨j,(f (Pi.single j 1))⁻¹ • f.toContinuousLinearMap,?_,?_⟩
  · exact inv_mul_cancel₀ nj
  intro x
  have hz := LinearMap.mem_ker.mp (ker (show D x ∈ D.toLinearMap.range from ⟨x,rfl⟩))
  change (f (Pi.single j 1))⁻¹ * f (D x) = 0
  rw [hz,mul_zero]

lemma cokernel (hp : p ∈ openPart c b) (zero : equation c b M p = 0)
    (bad : ¬Surjective (fderiv ℂ (equation c b M) p)) :
    ∃ j, M ∈ Prod.snd '' locus c b (Pi.single j 1) := by
  obtain ⟨j,l,piv,h⟩ := separating_form bad
  have g : l.comp (M.comp (fderiv ℂ c.z p.1)) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have a := h (u,0,0)
    rw [equation_d M hp] at a
    simpa using a
  have v : l.comp (fderiv ℂ b.z p.2.1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have a := h (0,x,0)
    rw [equation_d M hp] at a
    have b' : p.2.2 * l (fderiv ℂ b.z p.2.1 x) = 0 := by simpa using a
    exact (mul_eq_zero.mp b').resolve_left hp.2.2
  have q : l (b.z p.2.1) = 0 := by
    have a := h (0,0,1)
    rw [equation_d M hp] at a
    simpa using a
  refine ⟨j,((p,l),M),⟨hp.1,hp.2.1,?_⟩,rfl⟩
  exact Prod.ext zero (Prod.ext g (Prod.ext v (Prod.ext q (sub_eq_zero.mpr piv))))

end Route04.Transverse
end
end

/- H3JetSurj -/
section
/-!
## Derivative and dimension of the bad incidence

Only the matrix and covector directions are needed for surjectivity.
No second derivatives or variation in the source and target charts have
to be solved for.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical ENNReal
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
  {c : Data r A} {b : Data d W} {p : Source n r d} {e : Vec r}

def moveM (c : Data r A) (p : Source n r d) (N : Operator n r) : Target r d :=
  (N (c.z p.1.1.1),p.1.2.comp (N.comp (fderiv ℂ c.z p.1.1.1)),0,0,0)

def moveL (c : Data r A) (b : Data d W) (e : Vec r) (p : Source n r d)
    (β : Covec (Vec r)) : Target r d :=
  (0,β.comp (p.2.comp (fderiv ℂ c.z p.1.1.1)),β.comp (fderiv ℂ b.z p.1.1.2.1),
    β (b.z p.1.1.2.1), β e)

lemma matrix_d (df : DifferentiableAt ℂ (incidence c b e) p) (N : Operator n r) :
    fderiv ℂ (incidence c b e) p (0,N) = moveM c p N := by
  apply along df
  intro t
  have same : p + t • ((0,N) : Source n r d) = (p.1,p.2 + t • N) := by
    ext <;> simp
  rw [same]
  apply Prod.ext
  · change (p.2 + t • N) (c.z p.1.1.1) - p.1.1.2.2 • b.z p.1.1.2.1 =
      p.2 (c.z p.1.1.1) - p.1.1.2.2 • b.z p.1.1.2.1 + t • N (c.z p.1.1.1)
    simp [sub_eq_add_neg,add_right_comm]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    let z := fderiv ℂ c.z p.1.1.1 v
    change p.1.2 (p.2 z + t • N z) = p.1.2 (p.2 z) + t • p.1.2 (N z)
    rw [map_add,map_smul]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro x
    change p.1.2 (fderiv ℂ b.z p.1.1.2.1 x) = p.1.2 (fderiv ℂ b.z p.1.1.2.1 x) + t * 0
    rw [mul_zero,add_zero]
  apply Prod.ext
  · change p.1.2 (b.z p.1.1.2.1) = p.1.2 (b.z p.1.1.2.1) + t * 0
    rw [mul_zero,add_zero]
  change p.1.2 e - 1 = p.1.2 e - 1 + t * 0
  rw [mul_zero,add_zero]

lemma covector_d (df : DifferentiableAt ℂ (incidence c b e) p) (β : Covec (Vec r)) :
    fderiv ℂ (incidence c b e) p ((0,β),0) = moveL c b e p β := by
  apply along df
  intro t
  have same : p + t • (((0,β),0) : Source n r d) = ((p.1.1,p.1.2 + t • β),p.2) := by
    ext <;> simp
  rw [same]
  apply Prod.ext
  · change (incidence c b e p).1 = (incidence c b e p).1 + t • (0 : Vec r)
    rw [smul_zero,add_zero]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  change p.1.2 e + t • β e - 1 = p.1.2 e - 1 + t • β e
  abel

theorem jet_onto (hp : p ∈ locus c b e) : Surjective (fderiv ℂ (incidence c b e) p) := by
  obtain ⟨hu,hv,zero⟩ := hp
  have df := (incidence_smooth e p hu hv).differentiableAt one_ne_zero
  have ld : p.1.2.comp (fderiv ℂ b.z p.1.1.2.1) = 0 := congrArg (fun x => x.2.2.1) zero
  have lz : p.1.2 (b.z p.1.1.2.1) = 0 := congrArg (fun x => x.2.2.2.1) zero
  have piv : p.1.2 e = 1 := sub_eq_zero.mp (congrArg (fun x => x.2.2.2.2) zero)
  rintro ⟨w,s,q,t,a⟩
  obtain ⟨β,bd,bz,be⟩ := vary_covector (frame_inj b hv) piv lz ld q t a
  obtain ⟨N,ng,nd⟩ := vary_matrix (frame_inj c hu) piv w
    (s - β.comp (p.2.comp (fderiv ℂ c.z p.1.1.1)))
  refine ⟨(0,N) + ((0,β),0),?_⟩
  rw [map_add,matrix_d df,covector_d df]
  simp only [moveM,moveL,bd,bz,be,ng,nd,Prod.mk_add_mk,add_zero,zero_add,sub_add_cancel]

theorem bad_small (c : Data r A) (b : Data d W) (e : Vec r) :
    dimH (Prod.snd '' locus c b e) ≤ (2*(finrank ℂ (Operator n r) - 1) : ℕ) := by
  apply RegularLevel.dimH_bad (f:=incidence c b e) (jet_dim r d) (op_pos n r)
  intro p hp
  exact ⟨incidence_smooth e p hp.1 hp.2.1,hp.2.2,jet_onto hp⟩

end Route04.Transverse
end
end

/- H3Carrier -/
section
/-! The submodule B in @Falcury's rank question and its two inclusions. -/
noncomputable section
namespace Route04
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {n k : ℕ}

def carrier (X : Set (HSpace n)) (k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}

lemma supported_carrier {X Y : Set (HSpace n)} {v : Chain (2*k) (HSpace n)}
    (sub : Y ⊆ X) (sm : SmallSupport n k Y) (inside : ChainIn Y v) (cycle : IsCycle v) :
    v ∈ carrier X k :=
  Submodule.subset_span (Or.inl ⟨Y,sub,sm,inside,cycle⟩)

lemma filled_carrier {X : Set (HSpace n)} {b : Chain (2*k+1) (HSpace n)}
    (inside : ChainIn X b) : boundary (2*k) b ∈ carrier X k := by
  have eq : (∑ s ∈ b.support, Finsupp.single s (b s)) = b := Finsupp.sum_single b
  rw [← eq,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [← Finsupp.smul_single_one,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Or.inr ⟨s,inside s (Finsupp.mem_support_iff.mp hs),rfl⟩))

def OneSupport (X : Set (HSpace n)) (k : ℕ) (c : Chain (2*k) (HSpace n)) : Prop :=
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a

lemma OneSupport.mem {X : Set (HSpace n)} {c : Chain (2*k) (HSpace n)}
    (h : OneSupport X k c) : c ∈ carrier X k := by
  obtain ⟨Y,sy,sm,a,ia,za,b,ib,eb⟩ := h
  have bc := filled_carrier (k:=k) ib
  rw [eb] at bc
  have hc := (carrier X k).add_mem bc (supported_carrier sy sm ia za)
  rwa [sub_add_cancel] at hc

end Route04
end
end

/- H3Top -/
section
/-!
## Dimension of a smooth projective set in the registered projective model

A countable family of holomorphic parametrizations suffices, including
parametrizations of lower rank. Bad systems of d+1 hyperplanes are
covered by differentiable images of real codimension at least two.
No assumption on duality, Betti numbers or integration is used.
-/
noncomputable section
namespace Route04
open OMA.S_wp_hodge_conjecture Incidence Set
open scoped Classical BigOperators ENNReal Topology
variable {n d : ℕ} {X : Set (HSpace n)}

def GoodRows (X : Set (HSpace n)) (d : ℕ) : Set (Rows n d) :=
  {M | ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X →
    ∃ l, (∑ i, M l i * z i) ≠ 0}

theorem dense_by_charts {I : Type} [Countable I] (U : I → Set (HChartSpace d))
    (g : I → Lift n d) (hol : ∀ i, HolLiftInto X (U i) (g i))
    (cover : ∀ x ∈ X, ∃ i, ∃ u ∈ U i, projPt (g i u) = x) :
    Dense (GoodRows X d) := by
  let bad := ⋃ i : I, ⋃ j : Fin (n+1), badRows (g i) j '' badDomain (g i) (U i) j
  have le : dimH bad ≤ Module.finrank ℝ (Parameters n d) := by
    unfold bad
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    rw [dimH_iUnion]
    apply iSup_le
    intro j
    exact dimH_differentiable (derivative j (hol i).1 (hol i).2.1)
  have drop : Module.finrank ℝ (Parameters n d) < Module.finrank ℝ (Rows n d) := by
    rw [← parameter_drop n d]
    exact Nat.lt_add_of_pos_right (by decide)
  have dense : Dense badᶜ :=
    dense_compl_of_dimH_lt_finrank (le.trans_lt (Nat.cast_lt.mpr drop))
  apply dense.mono
  intro M hm z _ hz
  obtain ⟨i,u,hu,eq⟩ := cover _ hz
  have nz := ((hol i).2.2 u hu).1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  by_contra! h
  apply hm
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hit j M hu hj
    (fun l => dot_eq_zero_of_projPt_eq nz eq.symm _ (h l))⟩⟩

theorem dense_goodRows (hx : SmoothProj n d X) : Dense (GoodRows X d) := by
  have charts (x : X) : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n)) (g : Lift n d),
      HolLiftInto X U g ∧ IsOpen V ∧ x.val ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V := by
    obtain ⟨U,V,g,_,hol,op,mem,eq,_⟩ := hx.2.2 x x.property
    exact ⟨U,V,g,hol,op,mem,eq⟩
  choose U V g data using charts
  have cover : X ⊆ ⋃ x : X, V x :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(data ⟨y,hy⟩).2.2.1⟩
  obtain ⟨r,cr,sub⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    V (fun x => (data x).2.1) cover
  let : Countable r := countable_coe_iff.mpr cr
  apply dense_by_charts (fun i : r => U i.val) (fun i => g i.val) (fun i => (data i.val).1)
  intro y hy
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hy)
  have h : y ∈ X ∩ V i := ⟨hy,mem⟩
  rw [← (data i).2.2.2] at h
  exact ⟨⟨i,hi⟩,h⟩

theorem smooth_small (hx : SmoothProj n d X) : SmallSupport n d X :=
  ⟨hx.1,(dense_goodRows hx).nonempty⟩

end Route04
end
end

/- H3Images -/
section
-- Excerpts from @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean
noncomputable section
namespace Route04
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical
/-!
## Projective images and smooth extensions

The determinant argument is from my R2.H3.R2, and the projective
image calculation from my work on its first hypothesis. Neither
is imported. The cone argument uses the height of the vertex,
not a dimension hypothesis on an ambient extension. The analytic
extension is only constrained on the source itself. The proof of
tangent compatibility pads the holomorphic coordinates by ignoring
the extra variable.

Credits to @AnilAlapati for projector calculations, and @tharunekam
for the cone, height, smoothness and compactness arguments in
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/

namespace ProjectiveImages

section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

end Avoidance

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {n m k : ℕ}

theorem eval_line (z : (Fin (n+1) → ℂ)) (t : ℂ) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : (MvPolynomial (Fin (n+1)) ℂ)} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : (Fin (n+1) → ℂ)} (hz : MvPolynomial.eval z f = 0) : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set ((MvPolynomial (Fin (n+1)) ℂ))) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : (Fin (n+1) → ℂ)) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

theorem linePrime_isPrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) : ((RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) ↔ (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ)) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (m : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
    (vertex : ∀ f : (MvPolynomial (Fin (n+1)) ℂ), Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

theorem restriction_homogeneous {v : (Fin (n+1) → ℂ)} {k : ℕ} {f : (MvPolynomial (Fin (n+1)) ℂ)}
    (hf : f.IsHomogeneous k) :
    (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f = Polynomial.C (MvPolynomial.eval v f) * Polynomial.X ^ k := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm]

theorem coefficient_restriction (v : (Fin (n+1) → ℂ)) (f : (MvPolynomial (Fin (n+1)) ℂ)) {k : ℕ}
    (hk : k ∈ Finset.range (f.totalDegree+1)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f).coeff k = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k f) := by
  calc
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f).coeff k =
        ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) (∑ i ∈ Finset.range (f.totalDegree+1),
          MvPolynomial.homogeneousComponent i f)).coeff k :=
      congrArg (fun p => ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) p).coeff k) (MvPolynomial.sum_homogeneousComponent f).symm
    _ = _ := by
      simp only [map_sum, Polynomial.finsetSum_coeff,
        restriction_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hk]

theorem vertex_eq_span (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

theorem vertex_eq_ker (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) = RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.eval 0) origin) := by
  rw [idealOfVars_eq_ker]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (Q : Fin (k+1) → (MvPolynomial (Fin (n+1)) ℂ))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal ((MvPolynomial (Fin (n+1)) ℂ)) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Ideal.span (s : Set ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)

section Simultaneous
variable {K R V ι : Type} [Field K] [Infinite K] [CommRing R] [IsNoetherianRing R]
variable [Algebra K R] [AddCommGroup V] [Module K V]

/-- At each prime one can choose an active presentation independently.
The chosen coefficient vector, however, must work at all primes at once. -/
theorem simultaneous_height (F : ι → V →ₗ[K] R) (m : Ideal R)
    (base : ∀ p : Ideal R, p.IsPrime → p < m → ∃ i v, F i v ∉ p) (r : ℕ) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m →
      (∀ j i, F i (v j) ∈ p) → (r : ℕ∞) ≤ p.height := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,fun _ _ _ _ => zero_le⟩
  | succ r ih =>
    obtain ⟨v,previous⟩ := ih
    let J : Ideal R := Ideal.span (Set.range fun a : Fin r × ι => F a.2 (v a.1))
    let S : Set (Ideal R) := {p | p ∈ J.minimalPrimes ∧ p < m}
    have finite : S.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ hp => hp.1
    let : Fintype S := finite.fintype
    have choice (p : S) : ∃ i w, F i w ∉ p.val :=
      base p.val (Ideal.IsMinimalPrime.isPrime p.property.1) p.property.2
    choose g t good using choice
    let bad (p : S) : Submodule K V := (p.val.restrictScalars K).comap (F (g p))
    have proper (p : S) : bad p ≠ ⊤ := by
      intro eqn
      apply good p
      change t p ∈ bad p
      rw [eqn]
      exact Submodule.mem_top
    obtain ⟨a,avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
    let w : Fin (r+1) → V := Fin.cons a v
    refine ⟨w,?_⟩
    intro q hq qm contains
    let : q.IsPrime := hq
    have Jq : J ≤ q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨j,i⟩,rfl⟩
      change F i (v j) ∈ q
      simpa only [w,Fin.cons_succ] using contains j.succ i
    obtain ⟨p,hp,pq⟩ := Ideal.exists_minimalPrimes_le Jq
    let : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have pm : p < m := lt_of_le_of_lt pq qm
    let s : S := ⟨p,hp,pm⟩
    have outside : F (g s) a ∉ p := avoids s
    have fresh : F (g s) a ∈ q := by simpa only [w,Fin.cons_zero] using contains 0 (g s)
    have strict : p < q := lt_of_le_of_ne pq fun e => outside (e.symm ▸ fresh)
    have before : (r : ℕ∞) ≤ p.height :=
      previous p (Ideal.IsMinimalPrime.isPrime hp) pm
        (fun j i => Ideal.IsMinimalPrime.le hp (Ideal.subset_span ⟨(j,i),rfl⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

theorem simultaneous (F : ι → V →ₗ[K] R) (m : Ideal R) (hm : m.IsPrime)
    (base : ∀ p : Ideal R, p.IsPrime → p < m → ∃ i v, F i v ∉ p)
    (r : ℕ) (height : m.height ≤ (r : ℕ∞)) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m → ∃ j i, F i (v j) ∉ p := by
  classical
  let : m.IsPrime := hm
  obtain ⟨v,grows⟩ := simultaneous_height F m base r
  refine ⟨v,?_⟩
  intro p hp pm
  let : p.IsPrime := hp
  by_contra! all
  have before := grows p hp pm all
  have impossible : (r : ℕ∞) + 1 ≤ (r : ℕ∞) :=
    ((add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pm)).trans height
  have rising : (r : ℕ∞) < (r : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self r
  exact (not_le_of_gt rising) impossible

end Simultaneous

open MvPolynomial
open scoped Pointwise
section Projection
variable {σ τ : Type}

/-- A polynomial is congruent to its specialization modulo the extended
coefficient kernel. -/
lemma specialize_mem (a : τ → ℂ) (p : MvPolynomial σ (MvPolynomial τ ℂ)) :
    MvPolynomial.map C (MvPolynomial.map (eval a) p) - p ∈
      (RingHom.ker (eval a)).map
         (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ (MvPolynomial τ ℂ))) := by
  induction p using MvPolynomial.induction_on with
  | C v =>
    rw [map_C,map_C,← map_sub]
    have h : C ((eval a) v) - v ∈ RingHom.ker (eval a) := by
      rw [RingHom.mem_ker,map_sub,eval_C,sub_self]
    exact Ideal.mem_map_of_mem (algebraMap _ _) h
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_X,map_mul,map_X,← sub_mul]
    exact Ideal.mul_mem_right _ _ hp

/-- Projective elimination, with parameters in the coefficient ring.
Separates one empty projective fibre from every nonempty one. -/
lemma separates [Fintype σ] (A : Set (MvPolynomial σ (MvPolynomial τ ℂ)))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (v : τ → ℂ) (empty : ∀ z, (∀ f ∈ A, eval₂Hom (eval v) z f = 0) → z = 0) :
    ∃ p : MvPolynomial τ ℂ, eval v p = 1 ∧
      ∀ w z, z ≠ 0 → (∀ f ∈ A, eval₂Hom (eval w) z f = 0) → eval w p = 0 := by
  let R := MvPolynomial τ ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let G : MvPolynomial σ R →+* MvPolynomial σ ℂ := MvPolynomial.map (eval v)
  let J := Ideal.span A
  let I := RingHom.ker (eval v)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have isolated : ∀ z, (∀ f ∈ G '' A, eval z f = 0) → z = 0 := by
    intro z hz
    apply empty
    intro f hf
    have h := hz _ (Set.mem_image_of_mem G hf)
    rw [show G = MvPolynomial.map (eval v) from rfl,eval_map] at h
    exact h
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    exact hom
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp]
      simp only [Function.comp_def,F,map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨p,hp,rfl⟩
    change F (G p) ∈ J ⊔ B
    have hb : F (G p) - p ∈ B := specialize_mem v p
    have hj : p ∈ J := Ideal.subset_span hp
    exact (sub_add_cancel (F (G p)) p) ▸
      (show F (G p)-p+p ∈ J ⊔ B from add_mem (Ideal.mem_sup_right hb) (Ideal.mem_sup_left hj))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval v) at hp
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro w z nz hz
  have van : J ≤ RingHom.ker (eval₂Hom (eval w) z) :=
    Ideal.span_le.mpr (fun f hf => hz f hf)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have h := van (kill i)
  rw [RingHom.mem_ker,map_mul,eval₂Hom_C,map_pow,eval₂Hom_X'] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero N hi)
end Projection

lemma const_eval (y : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) (p : (MvPolynomial (Fin (m+1)) ℂ)) :
    eval₂Hom (eval y) z (MvPolynomial.map C p) = eval z p := by
  rw [eval₂Hom_map_hom]
  have e : (eval y).comp (C : ℂ →+* (MvPolynomial (Fin (n+1)) ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun a => eval_C a
  rw [e]
  rfl

lemma same_line {u v : (Fin (n+1) → ℂ)} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ i j, u i * v j = u j * v i) : projPt u = projPt v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : v j ≠ 0 := hj
  have scale : ∀ i, u i = u j / v j * v i := by
    intro i
    rw [div_mul_eq_mul_div,eq_div_iff hj']
    exact h i j
  have nz : u j / v j ≠ 0 := by
    intro e
    apply hu
    funext i
    rw [scale i,e,zero_mul]
    rfl
  exact (projPt_eq_iff hu hv).mpr ⟨_,nz,scale⟩

set_option maxHeartbeats 3800000 in
/-- For each point choose one valid homogeneous presentation. Consider
all chosen presentations in parallel. The projective incidence equations
give closedness. Generic rows in the source cone ring control dimension,
even though the degrees can vary with the chosen point. -/
theorem mapped_bound {A : Set (HSpace m)} {F : HSpace m → HSpace n}
    (h : SmallSupport m k A)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ A →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ A →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) :
    SmallSupport n k (F '' A) := by
  classical
  obtain ⟨T,hom,description⟩ := h.1
  let ι := {z : Fin (m+1) → ℂ // z ≠ 0 ∧ projPt z ∈ A}
  choose degree forms hp nz valid using fun z : ι => reg z.val z.property.1 z.property.2
  let atPoint (P : ι) (z : (Fin (m+1) → ℂ)) : (Fin (n+1) → ℂ) := fun i => eval z (forms P i)
  have active (z : (Fin (m+1) → ℂ)) (hz : z ≠ 0) (ha : projPt z ∈ A) :
      ∃ P : ι, atPoint P z ≠ 0 := ⟨⟨z,hz,ha⟩,nz _⟩
  let minor (P : ι) (i j : Fin (n+1)) : (MvPolynomial (Fin (m+1)) (MvPolynomial (Fin (n+1)) ℂ)) :=
    C (X i) * MvPolynomial.map C (forms P j) - C (X j) * MvPolynomial.map C (forms P i)

  let equations :
      Set ((MvPolynomial (Fin (m+1)) (MvPolynomial (Fin (n+1)) ℂ))) :=
    (MvPolynomial.map C '' T) ∪ {f | ∃ P : ι, ∃ i j, f = minor P i j}

  let zeroAt (v : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) := ∀ f ∈ equations, eval₂Hom (eval v) z f = 0
  have homogeneous_eqns :
      ∀ f ∈ equations, ∃ e, f.IsHomogeneous e := by
    rintro _ (⟨f,hf,rfl⟩ | ⟨P,i,j,rfl⟩)
    · obtain ⟨e,h⟩ := hom f hf
      exact ⟨e,h.map C⟩
    · exact ⟨degree P,(((hp P j).map C).C_mul (X i)).sub (((hp P i).map C).C_mul (X j))⟩

  have incident (y : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) :
      zeroAt y z ↔
        (∀ f ∈ T, eval z f = 0) ∧
        ∀ (P : ι) (i j : Fin (n+1)), y i * atPoint P z j = y j * atPoint P z i := by
    have test (P : ι) i j :
        eval₂Hom (eval y) z (minor P i j) = y i * atPoint P z j - y j * atPoint P z i := by
      simp only [minor,map_sub,map_mul,eval₂Hom_C,eval_X,const_eval,atPoint]
    constructor
    · intro h
      refine ⟨fun f hf => ?_,fun P i j => ?_⟩
      · rw [← const_eval y z f]
        exact h _ (Or.inl ⟨f,hf,rfl⟩)
      · rw [← sub_eq_zero,← test]
        exact h _ (Or.inr ⟨P,i,j,rfl⟩)
    · rintro ⟨h,h'⟩ _ (⟨f,hf,rfl⟩ | ⟨P,i,j,rfl⟩)
      · rw [const_eval,h f hf]
      · rw [test,h' P i j,sub_self]

  have image_iff
      {y : (Fin (n+1) → ℂ)} (hy : y ≠ 0) :
      projPt y ∈ F '' A ↔ ∃ z, z ≠ 0 ∧ zeroAt y z := by
    constructor
    · rintro ⟨x,hx,eq⟩
      obtain ⟨z,hz,rfl,van⟩ := (description x).mp hx
      refine ⟨z,hz,(incident y z).mpr ⟨van,?_⟩⟩
      intro P i j
      by_cases he : atPoint P z = 0
      · rw [he]; simp
      have q : projPt y = projPt (atPoint P z) := eq.symm.trans (valid P z hz hx he).symm
      obtain ⟨t,_,st⟩ := (projPt_eq_iff hy he).mp q
      rw [st i,st j]
      ring
    · rintro ⟨z,hz,Z⟩
      obtain ⟨van,eq⟩ := (incident y z).mp Z
      have a : projPt z ∈ A := (description _).mpr ⟨z,hz,rfl,van⟩
      obtain ⟨P,hP⟩ := active z hz a
      exact ⟨projPt z,a,(valid P z hz a hP).symm.trans (same_line hy hP (eq P)).symm⟩

  have span_fibre {z : (Fin (m+1) → ℂ)} {y : (Fin (n+1) → ℂ)}
      (h : zeroAt y z) (a : ℂ) :
      zeroAt (a • y) z := by
    obtain ⟨van,eq⟩ := (incident y z).mp h
    apply (incident _ _).mpr
    refine ⟨van,fun P i j => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,eq P i j]

  have image_algebraic :
      ProjAlg n (F '' A) := by
    let B := {p : (MvPolynomial (Fin (n+1)) ℂ) | (∃ e, p.IsHomogeneous e) ∧
      ∀ w : (Fin (n+1) → ℂ), w ≠ 0 → projPt w ∈ F '' A → eval w p = 0}
    refine ⟨B,fun _ h => h.1,fun x => ?_⟩
    constructor
    · rintro hx
      obtain ⟨a,ha,eq⟩ := hx
      obtain ⟨z,nz,ez,_⟩ := (description a).mp ha
      have hz : projPt z ∈ A := ez.symm ▸ ha
      obtain ⟨P,hP⟩ := active z nz hz
      have v : projPt (atPoint P z) = F a := (valid P z nz hz hP).trans (congrArg F ez)
      exact ⟨_,hP,v.trans eq,fun f hf => hf.2 _ hP ⟨a,ha,v.symm⟩⟩
    · rintro ⟨v,hv,rfl,van⟩
      by_contra missing
      have empty : ∀ z, zeroAt v z → z = 0 := by
        intro z hz
        by_contra nz
        exact missing ((image_iff hv).mpr ⟨z,nz,hz⟩)
      obtain ⟨p,hp,ex⟩ := separates _ homogeneous_eqns v empty
      have zero (k : ℕ) (hk : k ∈ Finset.range (p.totalDegree+1)) :
          eval v (homogeneousComponent k p) = 0 := by
        apply van
        refine ⟨⟨k,homogeneousComponent_isHomogeneous k p⟩,?_⟩
        intro w hw hit
        obtain ⟨z,hn,hz⟩ := (image_iff hw).mp hit
        have line : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (w i))) p = 0 := by
          apply Polynomial.funext
          intro a
          rw [eval_line,Polynomial.eval_zero]
          exact ex _ _ hn (span_fibre hz a)
        rw [← coefficient_restriction w p hk,line,Polynomial.coeff_zero]
      have e : eval v p = 0 := by
        rw [← sum_homogeneousComponent p,map_sum]
        exact Finset.sum_eq_zero zero
      exact zero_ne_one (e.symm.trans hp)

  let row (P : ι) : (Fin (n+1) → ℂ) →ₗ[ℂ] (MvPolynomial (Fin (m+1)) ℂ) :=
    ∑ i : Fin (n+1), (LinearMap.proj i : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ).smulRight (forms P i)

  have row_apply (P : ι) (v : (Fin (n+1) → ℂ)) :
      row P v = ∑ i, C (v i) * forms P i := by
    simp only [row,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      smul_eq_C_mul]

  let qrow (P : ι) :
      (Fin (n+1) → ℂ) →ₗ[ℂ] ((MvPolynomial (Fin (m+1)) ℂ) ⧸ Ideal.span T) :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span T)).toLinearMap.comp (row P)

  have qrow_apply (P : ι) (v : (Fin (n+1) → ℂ)) :
      qrow P v = Ideal.Quotient.mk (Ideal.span T) (row P v) := rfl

  have qrow_single (P : ι) (i : Fin (n+1)) :
      qrow P (Pi.single i 1) = Ideal.Quotient.mk (Ideal.span T) (forms P i) := by
    simp [qrow_apply,row_apply,Pi.single_apply,apply_ite]

  have qrow_dead (P : ι) (v : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ))
      (along : Ideal.span T ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))))
      (h : ∑ i, v i * atPoint P z i = 0) :
      qrow P v ∈ (RingHom.ker (Ideal.Quotient.lift (Ideal.span T) ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) := by
    rw [qrow_apply,mk_mem_linePrime,row_apply]
    apply line_zero_of_homogeneous (IsHomogeneous.sum _ _ _ (fun i _ => (hp P i).C_mul (v i)))
    simpa only [map_sum,map_mul,eval_C,atPoint] using h

  have active_below
      (p : Ideal ((MvPolynomial (Fin (m+1)) ℂ) ⧸ Ideal.span T)) (hp : p.IsPrime)
      (lt : p < ((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk (Ideal.span T)))) :
      ∃ (P : ι) (v : (Fin (n+1) → ℂ)), qrow P v ∉ p := by
    by_contra! bad
    apply not_le_of_gt lt
    rw [vertex_eq_span,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    let q := p.comap (Ideal.Quotient.mk (Ideal.span T))
    have qprime : q.IsPrime := hp.comap _
    change X i ∈ q
    rw [← qprime.radical,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    rw [aeval_X]
    by_contra nz
    have nonzero : z ≠ 0 := fun e => nz (congrFun e i)
    have van (f : (MvPolynomial (Fin (m+1)) ℂ)) (hf : f ∈ T) : eval z f = 0 := by
      apply hz f
      change Ideal.Quotient.mk (Ideal.span T) f ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf)]
      exact p.zero_mem
    have hit := (description _).mpr ⟨z,nonzero,rfl,van⟩
    obtain ⟨P,hP⟩ := active z nonzero hit
    apply hP
    funext j
    apply hz (forms P j)
    change Ideal.Quotient.mk (Ideal.span T) (forms P j) ∈ p
    rw [← qrow_single]
    exact bad P _

  have at_origin (nonempty : A.Nonempty) :
      ∀ f ∈ Ideal.span T, eval (0 : (Fin (m+1) → ℂ)) f = 0 := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨z,_,_,hz⟩ := (description x).mp hx
    intro f hf
    have h : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := span_on_line T hom z hz hf
    simpa only [zero_smul,h,Polynomial.eval_zero] using (eval_line z 0 f).symm

  have height_bound (nonempty : A.Nonempty) :
      (((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk (Ideal.span T)))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
    obtain ⟨_,L,avoid⟩ := h
    let Q := fun j : Fin (k+1) => ∑ i, C (L j i) * X i
    apply height_le (Ideal.span T) Q (at_origin nonempty)
    · intro j
      simp [Q]
    · intro z van cut
      by_contra nz
      have hit := (description _).mpr ⟨z,nz,rfl,fun f hf => van f (Ideal.subset_span hf)⟩
      obtain ⟨j,hj⟩ := avoid z nz hit
      exact hj (by simpa [Q] using cut j)
  refine ⟨image_algebraic,?_⟩
  by_cases ne : A.Nonempty
  · let I := Ideal.span T
    have origin := at_origin ne
    obtain ⟨v,avoid⟩ := simultaneous (fun P : ι => qrow P) (((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)))
      (vertex_prime I origin) active_below (k+1) (height_bound ne)
    refine ⟨v,?_⟩
    rintro y hy ⟨x,hx,eq⟩
    obtain ⟨z,hz,rfl,van⟩ := (description x).mp hx
    have along := span_on_line T hom z van
    let p := (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))
    have lt : p < ((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)) := linePrime_lt I z hz along _ (vertex_mk_mem_iff I origin)
    obtain ⟨j,P,miss⟩ := avoid p (linePrime_isPrime I z along) lt
    refine ⟨j,fun bad => miss (qrow_dead P _ z along ?_)⟩
    by_cases e : atPoint P z = 0
    · simp [e]
    · have same : projPt y = projPt (atPoint P z) := eq.symm.trans (valid P z hz hx e).symm
      exact dot_eq_zero_of_projPt_eq e same (v j) bad
  · refine ⟨0,?_⟩
    rintro y hy ⟨x,hx,_⟩
    exact (ne ⟨x,hx⟩).elim

end ProjectiveImages

end Route04
end
end

/- H3ConeOpen -/
section
/-!
## An affine lift of a chart cannot have too large a dimension

Choose a row system avoiding the variety. Perturb the rows in the
directions dual to the chart derivative and retain one extra output.
The polynomial certificate and the characteristic polynomial exclude
only finitely many parameters. The resulting open image would put a
complex neighbourhood inside one finite fibre.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture MvPolynomial Finset Function Set Filter
open scoped Classical BigOperators Topology
variable {n k : ℕ} {X : Set (HSpace n)}
abbrev Domain (k : ℕ) := ℂ × Vec k

def coeffs (L : Vec n →ₗ[ℂ] Vec k) : Rows n k :=
  fun e => L (Pi.single e.2 1) e.1

lemma coeffs_value (L : Vec n →ₗ[ℂ] Vec k) (z : Vec n) : value (coeffs L) z = L z := by
  have ex : z = ∑ j, z j • Pi.single j 1 := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  funext i
  conv_rhs => rw [ex,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul]; exact mul_comm _ _

lemma shifted (L : Rows n k) (M : Vec n →ₗ[ℂ] Vec k) (c : ℂ) (z : Vec n) :
    value (L + c • coeffs M) z = value L z + c • M z := by
  rw [← coeffs_value M z]
  funext i
  simp [value,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

def extendRows (L : Rows n k) : Vec n →ₗ[ℂ] Domain k :=
  LinearMap.prod 0 (matrix L)

lemma generic_extension {p : Cert n k} {L : Rows n k} (hp : eval L p ≠ 0)
    (D : Domain k →ₗ[ℂ] Vec n) (inj : Injective D) :
    ∃ (U : Rows n k) (W : Vec n →ₗ[ℂ] Domain k), eval U p ≠ 0 ∧
      (∀ z, (W z).2 = value U z) ∧ Surjective (W.comp D) := by
  let R := D.leftInverse
  let M := (LinearMap.snd ℂ ℂ (Vec k)).comp R
  let E := (extendRows L).comp D
  obtain ⟨c,hc⟩ := ((finite_bad hp (coeffs M)).union
    (Module.End.finite_spectrum (-E))).exists_notMem
  obtain ⟨good,reg⟩ := not_or.mp hc
  let W := extendRows L + c • R
  refine ⟨L + c • coeffs M,W,good,fun z => (shifted L M c z).symm,?_⟩
  have eq : W.comp D = algebraMap ℂ (Module.End ℂ (Domain k)) c - (-E) := by
    apply LinearMap.ext
    intro x
    have id : R (D x) = x := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) x
    rw [sub_neg_eq_add,Algebra.algebraMap_eq_smul_one]
    change E x + c • R (D x) = c • x + E x
    rw [id,add_comm]
  rw [eq]
  exact ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp reg)).surjective

theorem small_excludes_open {g : Domain k → Vec n} {x : Domain k}
    (h : SmallSupport n k X)
    (dg : ContDiffAt ℂ 1 g x)
    (ig : Injective (fderiv ℂ g x))
    (hg : ∀ᶠ t in 𝓝 x, g t ≠ 0 ∧ projPt (g t) ∈ X) : False := by
  obtain ⟨p,np,valid⟩ := principal h
  obtain ⟨L,hl⟩ : ∃ L, eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  obtain ⟨U,W,hu,snd,onto⟩ := generic_extension hl (fderiv ℂ g x).toLinearMap ig
  let F := W.toContinuousLinearMap
  let T := F ∘ g
  have dt : HasStrictFDerivAt T (F.comp (fderiv ℂ g x)) x :=
    F.hasStrictFDerivAt.comp x (dg.hasStrictFDerivAt one_ne_zero)
  have op : Filter.map T (𝓝 x) = 𝓝 (T x) :=
    dt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr onto)
  let v := (T x).2
  let r := (fun z : Vec n => (W z).1) '' lifts X U v
  have fin : r.Finite := (finite_lifts valid hu v).image _
  have hit : ∀ᶠ y in 𝓝 (T x), y.2 = v → y.1 ∈ r := by
    rw [← op,eventually_map]
    filter_upwards [hg] with t ht eq
    exact ⟨g t,⟨ht.1,ht.2,(snd _).symm.trans eq⟩,rfl⟩
  have cont : ContinuousAt (fun a : ℂ => (a,v)) (T x).1 :=
    continuousAt_id.prodMk continuousAt_const
  have near : r ∈ 𝓝 (T x).1 := by
    have e := cont.eventually (show ∀ᶠ y in 𝓝 ((T x).1,v), y.2 = v → y.1 ∈ r from hit)
    exact e.mono fun _ ha => ha rfl
  exact infinite_of_mem_nhds _ near fin

end Route04.Projection
end
end

/- H3ConeRank -/
section
/-!
## Adding the missing radial direction

The local affine cone map (a,u) ↦ a g(u) has injective complex derivative
at (1,u). For the base coordinates this follows from the derivative of
the actual Hermitian projector, which is only real differentiable.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Filter Set
open scoped Classical Topology ContDiff
variable {n k : ℕ} {X : Set (HSpace n)} {U : Set (Vec k)} {g : Vec k → Vec n}
variable {u : Vec k}

def cone (g : Vec k → Vec n) (q : Domain k) := q.1 • g q.2

@[simp] lemma cone_one (g : Vec k → Vec n) (u : Vec k) : cone g (1,u) = g u := one_smul _ _

lemma scale_near (u : Vec k) : ∀ᶠ q : Domain k in 𝓝 (1,u), q.1 ≠ 0 :=
  continuousAt_fst.eventually_ne one_ne_zero

lemma cone_diff (dg : ContDiffAt ℂ 1 g u) : ContDiffAt ℂ 1 (cone g) (1,u) :=
  contDiffAt_fst.smul (dg.comp (1,u) contDiffAt_snd)

lemma kernel_base (dg : ContDiffAt ℂ 1 g u) (ng : g u ≠ 0)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u))
    {v : Domain k} (z : fderiv ℂ (cone g) (1,u) v = 0) : v.2 = 0 := by
  have dp := (GeometricExtension.contDiffAt_projPt ng 1).differentiableAt one_ne_zero
  have dc := (cone_diff dg).differentiableAt one_ne_zero
  have dz : fderiv ℝ (cone g) (1,u) v = 0 := by
    rw [dc.fderiv_restrictScalars ℝ]
    exact z
  have he : (projPt ∘ cone g) =ᶠ[𝓝 ((1,u) : Domain k)] (fun t => projPt (g t)) ∘ Prod.snd := by
    filter_upwards [scale_near u] with q hq
    exact projPt_smul (g q.2) hq
  have dc' : DifferentiableAt ℝ projPt (cone g (1,u)) := by rw [cone_one]; exact dp
  have dt : DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    dp.comp u ((dg.differentiableAt one_ne_zero).restrictScalars ℝ)
  have eq := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dc' (dc.restrictScalars ℝ),
    fderiv_comp _ dt differentiableAt_snd,fderiv_snd] at eq
  have ev := DFunLike.congr_fun eq v
  rw [ContinuousLinearMap.comp_apply,dz,map_zero] at ev
  exact imm (ev.symm.trans (map_zero _).symm)

lemma cone_inj (dg : ContDiffAt ℂ 1 g u) (ng : g u ≠ 0)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Injective (fderiv ℂ (cone g) (1,u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v z
  have sec := kernel_base dg ng imm z
  have h := (dg.differentiableAt one_ne_zero).hasFDerivAt
  have de := (hasFDerivAt_fst (𝕜:=ℂ) (p:=((1,u) : Domain k))).smul
    (h.comp (1,u) hasFDerivAt_snd)
  have dx := de.fderiv
  change fderiv ℂ (cone g) (1,u) = _ at dx
  rw [dx] at z
  change (1:ℂ) • (fderiv ℂ g u v.2) + v.1 • g u = 0 at z
  rw [sec,map_zero,smul_zero,zero_add] at z
  exact Prod.ext ((smul_eq_zero.mp z).resolve_right ng) sec

lemma local_bound (lift : HolLiftInto X U g) (hu : u ∈ U)
    (imm : Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    ¬SmallSupport n k X := by
  intro sm
  have dg : ContDiffAt ℂ 1 g u :=
    (VerifiedStokes.W863HolomorphicC1.contDiffOn_one lift.1 lift.2.1).contDiffAt
      (lift.1.mem_nhds hu)
  apply small_excludes_open sm (cone_diff dg) (cone_inj dg (lift.2.2 u hu).1 imm)
  have inside : ∀ᶠ q : Domain k in 𝓝 (1,u), q.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (lift.1.mem_nhds hu)
  filter_upwards [scale_near u,inside] with q hq h
  obtain ⟨nz,sub⟩ := lift.2.2 q.2 h
  exact ⟨smul_ne_zero hq nz,(projPt_smul (g q.2) hq).symm ▸ sub⟩

theorem sharp (sm : SmoothProj n (k+1) X) : ¬SmallSupport n k X := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hol,_,xv,eq,_,_,ig⟩ := sm.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun u => projPt (g u)) '' U by rw [eq]; exact ⟨hx,xv⟩)
  exact local_bound hol hu (ig u hu)

end Route04.Projection
end
end

/- H3ProjectiveFinite -/
section
/-!
## Covering projective space by the chosen rows

The affine representative can be normalized to an arbitrary nonzero
target vector. If a direction is missed, eliminating one target
coordinate leaves too few linear forms to avoid the source.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Filter Set Finset
open scoped Classical BigOperators
variable {n d : ℕ} {X : Set (HSpace n)} {L : Rows n d}

def NoBase (X : Set (HSpace n)) (L : Rows n d) :=
  ∀ z, z ≠ 0 → projPt z ∈ X → value L z ≠ 0

lemma meet (sm : SmoothProj n d X) (D : Fin d → Vec n) :
    ∃ z : Vec n, z ≠ 0 ∧ projPt z ∈ X ∧ ∀ i, ∑ j, D i j * z j = 0 := by
  cases d with
  | zero =>
    obtain ⟨x,hx⟩ := sm.2.1.nonempty
    obtain ⟨_,_,e⟩ := sm.1
    obtain ⟨z,hz,rfl,_⟩ := (e x).mp hx
    exact ⟨z,hz,hx,fun i => Fin.elim0 i⟩
  | succ k =>
    by_contra! miss
    exact sharp sm ⟨sm.1,D,miss⟩

lemma normalize {v : Vec d} {z : Vec n} (nz : z ≠ 0) (hx : projPt z ∈ X) (nv : value L z ≠ 0)
    {b : Fin (d+1)} (nb : v b ≠ 0)
    (parallel : ∀ i, v b * value L z i = v i * value L z b) :
    ∃ w, w ∈ lifts X L v ∧ projPt w = projPt z := by
  have ne : value L z b ≠ 0 := by
    intro zero
    apply nv
    funext i
    have h := parallel i
    rw [zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left nb
  let q := v b / value L z b
  have nq : q ≠ 0 := div_ne_zero nb ne
  have eq := projPt_smul z nq
  refine ⟨q • z,⟨smul_ne_zero nq nz,eq.symm ▸ hx,?_⟩,eq⟩
  change matrix L (q • z) = v
  rw [map_smul]
  funext i
  change v b / value L z b * value L z i = v i
  rw [div_mul_eq_mul_div,parallel,mul_div_cancel_right₀ _ ne]

lemma covers (sm : SmoothProj n d X) (ok : NoBase X L) {v : Vec d} (nv : v ≠ 0) :
    (lifts X L v).Nonempty := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nv
  let D : Fin d → Vec n := fun i j => v b * L (b.succAbove i,j) - v (b.succAbove i) * L (b,j)
  obtain ⟨z,nz,hx,cut⟩ := meet sm D
  have parallel (i) : v b * value L z i = v i * value L z b := by
    by_cases e : i = b
    · rw [e]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
    have h := cut l
    simp only [D,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at h
    exact sub_eq_zero.mp h
  obtain ⟨w,hw,_⟩ := normalize nz hx (ok z nz hx) hb parallel
  exact ⟨w,hw⟩

lemma projective_lift {v : Vec d} {z : Vec n} (nz : z ≠ 0) (hx : projPt z ∈ X)
    (ok : NoBase X L) (nv : v ≠ 0) (eq : projPt (value L z) = projPt v) :
    ∃ w, w ∈ lifts X L v ∧ projPt w = projPt z := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nv
  apply normalize nz hx (ok z nz hx) hb
  intro i
  let F : Vec d := fun j => (if j = i then v b else 0) - (if j = b then v i else 0)
  have formula (u : Vec d) : (∑ j, F j * u j) = v b * u i - v i * u b := by
    simp [F,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have e : ∑ j, F j * v j = 0 := by rw [formula,mul_comm,sub_self]
  have f := dot_eq_zero_of_projPt_eq (ok z nz hx) eq.symm F e
  rw [formula] at f
  exact sub_eq_zero.mp f

/-- The rectangular projector formula extends the square calculation in H3MoveMatrix. -/
def raw (L : Rows n d) (x : HSpace n) : HSpace d :=
  fun a => ∑ i, ∑ j, L (a.1,i) * star (L (a.2,j)) * x (i,j)

def tr (x : HSpace d) := ∑ i, x (i,i)
def normSq (z : Vec n) := ∑ i, z i * star (z i)
def project (L : Rows n d) (x : HSpace n) : HSpace d :=
  fun a => raw L x a / tr (raw L x)

lemma raw_point (L : Rows n d) (z : Vec n) (a : Fin (d+1) × Fin (d+1)) :
    raw L (projPt z) a = value L z a.1 * star (value L z a.2) / normSq z := by
  unfold raw projPt normSq value
  rw [star_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul']
  ring

lemma tr_raw (L : Rows n d) (z : Vec n) :
    tr (raw L (projPt z)) = normSq (value L z) / normSq z := by
  unfold tr
  simp_rw [raw_point]
  rw [← Finset.sum_div]
  rfl

lemma project_point (L : Rows n d) {z : Vec n} (nz : z ≠ 0) :
    project L (projPt z) = projPt (value L z) := by
  funext a
  unfold project
  rw [raw_point,tr_raw,div_div_div_cancel_right₀ (show normSq z ≠ 0 from normSum_ne_zero' nz)]
  rfl

def space (d : ℕ) : Set (HSpace d) := {x | ∃ z : Vec d, z ≠ 0 ∧ projPt z = x}

lemma representation (alg : ProjAlg n X) {x} (hx : x ∈ X) : x ∈ space n := by
  obtain ⟨_,_,e⟩ := alg
  obtain ⟨z,hz,eq,_⟩ := (e x).mp hx
  exact ⟨z,hz,eq⟩

lemma image_eq (sm : SmoothProj n d X) (ok : NoBase X L) :
    project L '' X = space d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,nz,rfl⟩ := representation sm.1 hy
    exact ⟨value L z,ok z nz hy,(project_point L nz).symm⟩
  rintro ⟨v,nv,rfl⟩
  obtain ⟨z,nz,hz,eq⟩ := covers sm ok nv
  exact ⟨projPt z,hz,(project_point L nz).trans (congrArg projPt eq)⟩

theorem finite_fibre (alg : ProjAlg n X) (ok : NoBase X L)
    (finite : ∀ v, (lifts X L v).Finite) (y : HSpace d) :
    {x ∈ X | project L x = y}.Finite := by
  by_cases vy : y ∈ space d
  · obtain ⟨v,nv,rfl⟩ := vy
    apply ((finite v).image projPt).subset
    rintro x ⟨hx,eq⟩
    obtain ⟨z,nz,rfl⟩ := representation alg hx
    rw [project_point _ nz] at eq
    exact projective_lift nz hx ok nv eq
  refine finite_empty.subset ?_
  rintro x ⟨hx,rfl⟩
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  exact (vy ⟨value L z,ok z nz hx,(project_point L nz).symm⟩).elim

lemma continuous (alg : ProjAlg n X) (ok : NoBase X L) : ContinuousOn (project L) X := by
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  have h : tr (raw L (projPt z)) ≠ 0 := by
    rw [tr_raw]
    exact div_ne_zero (normSum_ne_zero' (ok z nz hx)) (normSum_ne_zero' nz)
  have c (a) : Continuous (fun x => raw L x a) := by unfold raw; fun_prop
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  exact (c i).continuousAt.div (continuous_finsetSum _ (fun j _ => c (j,j))).continuousAt h

end Route04.Projection
end
end

/- H3LinearImage -/
section
/-!
## Linear images and exact dimension

A row system avoiding the source preserves an upper bound on the
dimension of projective supports. For a smooth source its least such
bound is exactly the chart dimension. A projective map that separates
points has a continuous inverse on the image.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Set MvPolynomial
open scoped Classical BigOperators
variable {n d k r : ℕ} {X : Set (HSpace n)} {L : Rows n r}

lemma enlarge {s : ℕ} (sm : SmallSupport n k X) (le : k ≤ s) : SmallSupport n s X := by
  obtain ⟨alg,R,ok⟩ := sm
  let D : Fin (s+1) → Vec n := fun i => if h : i.val < k+1 then R ⟨i.val,h⟩ else 0
  refine ⟨alg,D,?_⟩
  intro z nz hz
  obtain ⟨i,hi⟩ := ok z nz hz
  refine ⟨⟨i.val,by omega⟩,?_⟩
  simpa only [D,dif_pos i.isLt] using hi

theorem small_iff (sm : SmoothProj n d X) : SmallSupport n k X ↔ d ≤ k := by
  refine ⟨?_,enlarge (smooth_small sm)⟩
  intro h
  cases d with
  | zero => exact Nat.zero_le _
  | succ l =>
    by_contra! e
    exact sharp sm (enlarge h (by omega))

def form (L : Rows n r) (i : Fin (r+1)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ j, C (L (i,j)) * MvPolynomial.X j

lemma form_hom (L : Rows n r) (i) : (form L i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)

@[simp] lemma eval_form (L : Rows n r) (i) (z) : eval z (form L i) = value L z i := by
  simp only [form,map_sum,map_mul,eval_C,eval_X,value]

theorem small_image (sm : SmallSupport n k X) (ok : NoBase X L) :
    SmallSupport r k (project L '' X) := by
  apply ProjectiveImages.mapped_bound sm
  intro z nz hx
  refine ⟨1,form L,form_hom L,?_,?_⟩
  · simpa only [eval_form] using ok z nz hx
  intro w nw _ _
  simp only [eval_form,project_point _ nw]

lemma inverse_continuous {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    [Nonempty A] {Z : Set A} {f : A → B} (compact : IsCompact Z)
    (cf : ContinuousOn f Z) (inj : InjOn f Z) :
    ContinuousOn (invFunOn f Z) (f '' Z) := by
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨f '' (Z ∩ S),((compact.inter_right hS).image_of_continuousOn
    (cf.mono inter_subset_left)).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    rw [mem_preimage,inj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x,⟨hx,hy⟩,rfl⟩,x,hx,rfl⟩
  rintro ⟨⟨x,⟨hx,hxs⟩,rfl⟩,hy⟩
  exact ⟨by rw [mem_preimage,inj.leftInvOn_invFunOn hx]; exact hxs,hy⟩

lemma local_image {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    [Nonempty A] {Z : Set A} {f : A → B} (compact : IsCompact Z)
    (cf : ContinuousOn f Z) (inj : InjOn f Z) {V : Set A} (op : IsOpen V) :
    ∃ W : Set B, IsOpen W ∧ f '' (Z ∩ V) = (f '' Z) ∩ W := by
  obtain ⟨W,hW,eq⟩ := continuousOn_iff'.mp (inverse_continuous compact cf inj) V op
  refine ⟨W,hW,?_⟩
  rw [inter_comm (f '' Z),← eq]
  ext y
  constructor
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    exact ⟨by rw [mem_preimage,inj.leftInvOn_invFunOn hx]; exact hv,x,hx,rfl⟩
  rintro ⟨hy,x,hx,rfl⟩
  rw [mem_preimage,inj.leftInvOn_invFunOn hx] at hy
  exact ⟨x,⟨hx,hy⟩,rfl⟩

end Route04.Projection
end
end

/- H3Separation -/
section
/-!
## From avoiding vectors to point and tangent separation
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Set Secants
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators
variable {n d r : ℕ} {X : Set (HSpace n)}
    {C : Finset (Data d X)} {M : Incidence.Rows n (2*d+1)}

def flat (M : Incidence.Rows n r) : Rows n r := fun e => M e.1 e.2

lemma detection {A : Incidence.Rows n r} {z : Vec n} (h : detects A z)
    (eq : matrix (flat A) z = 0) : z = 0 := by
  by_contra nz
  obtain ⟨i,hi⟩ := h nz
  exact hi (congrFun eq i)

def Covers (C : Finset (Data d X)) : Prop := ∀ x ∈ X, ∃ c ∈ C, x ∈ c.V

lemma source_rep (cover : Covers C) {x : HSpace n} (hx : x ∈ X) :
    ∃ c ∈ C, ∃ u ∈ c.U, projPt (c.z u) = x := by
  obtain ⟨c,hc,mem⟩ := cover x hx
  obtain ⟨h1,h2⟩ := c.section_on ⟨hx,mem⟩
  exact ⟨c,hc,_,h1,h2⟩

lemma no_base (cover : Covers C) (sep : Separates C M) : NoBase X (flat M) := by
  intro z _ hz zero
  obtain ⟨c,hc,u,hu,eq⟩ := source_rep cover hz
  have det : detects M (c.z u) := by
    simpa only [zero_smul,add_zero] using sep.1 c hc c hc u hu u hu 0
  have nz := (c.lift.2.2 u hu).1
  obtain ⟨i,hi⟩ := det nz
  exact hi (dot_eq_zero_of_projPt_eq nz eq.symm _ (congrFun zero i))

lemma one_to_one (cover : Covers C) (sep : Separates C M) : InjOn (project (flat M)) X := by
  intro x hx y hy eq
  obtain ⟨c,hc,u,hu,rfl⟩ := source_rep cover hx
  obtain ⟨b,hb,v,hv,rfl⟩ := source_rep cover hy
  have nx := (c.lift.2.2 u hu).1
  have ny := (b.lift.2.2 v hv).1
  have ok := no_base cover sep
  rw [project_point _ nx,project_point _ ny] at eq
  obtain ⟨a,na,par⟩ := (ProjectiveImages.projPt_eq_iff (ok _ nx hx) (ok _ ny hy)).mp eq
  have line : matrix (flat M) (c.z u) = a • matrix (flat M) (b.z v) := funext par
  have h := detection (sep.1 c hc b hb u hu v hv (-a)) (by
    rw [map_add,map_smul,line,neg_smul,add_neg_cancel])
  rw [neg_smul,← sub_eq_add_neg,sub_eq_zero] at h
  rw [h,projPt_smul _ na]

def lift (L : Rows n r) (c : Data d X) := value L ∘ c.z

lemma lift_hol {L : Rows n r} (ok : NoBase X L) (c : Data d X) :
    HolLiftInto (project L '' X) c.U (lift L c) := by
  let P := (matrix L).toContinuousLinearMap
  refine ⟨c.lift.1,P.differentiable.comp_differentiableOn c.lift.2.1,?_⟩
  intro u hu
  obtain ⟨nz,hx⟩ := c.lift.2.2 u hu
  exact ⟨ok _ nz hx,_,hx,project_point L nz⟩

lemma lift_imm (cover : Covers C) (sep : Separates C M) {c : Data d X} (hc : c ∈ C)
    {u} (hu : u ∈ c.U) :
    Injective (fderiv ℝ (fun x => projPt (lift (flat M) c x)) u) := by
  let L := flat M
  let P := (matrix L).toContinuousLinearMap
  have ok := no_base cover sep
  have nz := (c.lift.2.2 u hu).1
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hu)
  have h := (radial_iff dg nz).mp (c.injective u hu)
  have dd : HasFDerivAt (lift L c) (P.comp (fderiv ℂ c.z u)) u :=
    P.hasFDerivAt.comp u dg.hasFDerivAt
  apply (radial_iff dd.differentiableAt (lift_hol ok c |>.2.2 u hu).1).mpr
  intro v a ha
  rw [dd.fderiv] at ha
  apply h v a
  apply detection (sep.2 c hc u hu v a)
  rw [map_add,map_smul]
  exact ha

end Route04.Projection
end
end

/- H3GenericCut -/
section
/-!
## A transverse base-point-free projection

Choose a matrix outside the images of all normalized bad incidences,
inside a nonempty principal open set supplied by the projective
certificate. This selects one map for all pairs of points.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {C : Finset (Data r A)} {B : Finset (Data d W)}
    {M : Operator n r}

def rows (M : Operator n r) := coeffs M.toLinearMap

@[simp] lemma value_rows (M : Operator n r) (z : Vec n) : value (rows M) z = M z :=
  coeffs_value _ _

lemma all_rows (L : Rows n r) : rows (matrix L).toContinuousLinearMap = L := by
  funext y
  change (∑ i, L (y.1,i) * (Pi.single y.2 (1:ℂ) : Vec n) i) = L y
  simp [Pi.single_apply]

lemma continuous_rows (n r : ℕ) : Continuous (rows (n:=n) (r:=r)) := by
  apply continuous_pi
  intro a
  change Continuous (fun M : Operator n r => M (Pi.single a.2 1) a.1)
  fun_prop

theorem choose_rows {S : Set (Operator n r)} (small : SmallSupport n r A) (dense : Dense S) :
    ∃ M ∈ S, NoBase A (rows M) := by
  obtain ⟨p,np,good⟩ := principal small
  let U := {M : Operator n r | MvPolynomial.eval (rows M) p ≠ 0}
  have op : IsOpen U :=
    isOpen_ne_fun (p.continuous_eval.comp (continuous_rows n r)) continuous_const
  obtain ⟨L,hL⟩ : ∃ L, MvPolynomial.eval L p ≠ 0 := by
    by_contra! van
    exact np (MvPolynomial.funext fun L => by rw [van L,map_zero])
  have ne : U.Nonempty := ⟨(matrix L).toContinuousLinearMap,by
    change MvPolynomial.eval (rows _) p ≠ 0
    rwa [all_rows]⟩
  obtain ⟨M,hs,hm⟩ := dense.exists_mem_open op ne
  exact ⟨M,hs,good _ hm⟩

def Regular (C : Finset (Data r A)) (B : Finset (Data d W)) (M : Operator n r) : Prop :=
  ∀ c ∈ C, ∀ b ∈ B, ∀ p ∈ openPart c b,
    equation c b M p = 0 → Surjective (fderiv ℂ (equation c b M) p)

theorem dense_regular (C : Finset (Data r A)) (B : Finset (Data d W)) :
    Dense {M | Regular C B M} := by
  let I := C × B × Fin (r+1)
  let bad (i : I) : Set (Operator n r) :=
    Prod.snd '' locus i.1.val i.2.1.val (Pi.single i.2.2 1)
  have outside := RegularLevel.dense_compl bad (op_pos n r) (fun _ => bad_small _ _ _)
  apply outside.mono
  intro M hm c hc b hb p hp eq
  by_contra e
  obtain ⟨j,hj⟩ := cokernel hp eq e
  exact hm (mem_iUnion.mpr ⟨(⟨c,hc⟩,⟨b,hb⟩,j),hj⟩)

structure Good (A : Set (HSpace n)) (W : Set (HSpace r)) (d : ℕ) (M : Operator n r) : Prop where
  base : NoBase A (rows M)
  charts : ∃ (C : Finset (Data r A)) (B : Finset (Data d W)),
    Covers C ∧ Covers B ∧ Regular C B M

theorem transverse (sa : SmoothProj n r A) (sw : SmoothProj r d W) :
    ∃ M : Operator n r, Good A W d M := by
  obtain ⟨C,hC⟩ := Secants.atlas sa
  obtain ⟨B,hB⟩ := Secants.atlas sw
  obtain ⟨M,reg,ok⟩ := choose_rows (smooth_small sa) (dense_regular C B)
  exact ⟨M,ok,C,B,hC,hB,reg⟩

end Route04.Transverse
end
end

/- H3Indices -/
section
/-!
## Algebra of the Segre coordinates used below
All contractions work on matrix entries. There is no Kunneth comparison or
choice of a representative up to homotopy involved.
-/

namespace Route04
open scoped BigOperators
noncomputable section
variable {K : Type} {n m N : ℕ}

abbrev Slot (m : ℕ) := Fin (m+1)
abbrev Row (n : ℕ) (K : Type) := Fin (n+1) → K
abbrev Mat (n : ℕ) (K : Type) := Fin (n+1) × Fin (n+1) → K
abbrev Label (n m N : ℕ) := Fin (N+1) ≃ (Slot m → Fin (n+1))

def atSlot {A : Type} (o : A) (i : Slot m) (x : A) : Slot m → A :=
  fun j => if j = i then x else o

def slice (e : Label n m N) (i : Slot m) (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
    Fin (N+1) :=
  e.symm (i.insertNth (α := fun _ => Fin (n+1)) j a)

section Product
variable [CommSemiring K]
def rowProd (e : Label n m N) (z : Slot m → Row n K) : Row N K :=
  fun a => ∏ i, z i (e a i)

def matProd (e : Label n m N) (x : Slot m → Mat n K) : Mat N K :=
  fun a => ∏ i, x i (e a.1 i, e a.2 i)

def traceSlot (e : Label n m N) (i : Slot m) (x : Mat N K) : Mat n K :=
  fun a => ∑ b : Fin m → Fin (n+1), x (slice e i b a.1, slice e i b a.2)

lemma row_slice (e : Label n m N) (i : Slot m) (z : Slot m → Row n K)
    (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
    rowProd e z (slice e i a j) =
      z i j * ∏ b, z (i.succAbove b) (a b) := by
  unfold rowProd slice
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma trace_product (e : Label n m N) (i : Slot m) (x : Slot m → Mat n K)
    (hx : ∀ b, ∑ j, x b (j,j) = 1) :
    traceSlot e i (matProd e x) = x i := by
  funext a
  unfold traceSlot matProd slice
  have h (b : Fin m → Fin (n+1)) :
      (∏ u, x u (e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.1 b)) u,
        e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.2 b)) u)) =
        x i a * ∏ t : Fin m, x (i.succAbove t) (b t, b t) := by
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  simp_rw [h]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t : Fin m => fun j : Fin (n+1) =>
    x (i.succAbove t) (j,j))]
  simp [hx]

lemma nz_row [NoZeroDivisors K] [Nontrivial K] (e : Label n m N) (z : Slot m → Row n K)
    (hz : ∀ i, z i ≠ 0) : rowProd e z ≠ 0 := by
  choose b hb using fun i => Function.ne_iff.mp (hz i)
  intro eq
  have bad := congrFun eq (e.symm b)
  simp only [rowProd, Equiv.apply_symm_apply, Pi.zero_apply] at bad
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i) bad

end Product

end
end Route04
end

/- H3Matrix -/
section
namespace Route04
open scoped BigOperators
noncomputable section
variable {K : Type} {n m N : ℕ}
section Line
variable [Field K] [StarRing K]

private lemma product_star {I : Type} [Fintype I] (f : I → K) :
    star (∏ i, f i) = ∏ i, star (f i) := map_prod (starMulAut : K ≃* K) _ _

def lineMatrix (z : Row n K) : Mat n K :=
  fun a => z a.1 * star (z a.2) / ∑ j, z j * star (z j)

lemma line_product (e : Label n m N) (z : Slot m → Row n K) :
    lineMatrix (rowProd e z) = matProd e (fun i => lineMatrix (z i)) := by
  have norm :
      (∑ a, rowProd e z a * star (rowProd e z a)) =
      ∏ i, ∑ j, z i j * star (z i j) := by
    rw [Fintype.prod_sum (fun i => fun j => z i j * star (z i j))]
    apply Fintype.sum_equiv e
    intro a
    simp only [rowProd, product_star, Finset.prod_mul_distrib]
  funext a
  unfold lineMatrix matProd
  rw [norm]
  simp only [rowProd, product_star, Finset.prod_div_distrib, Finset.prod_mul_distrib]

end Line
end
end Route04
end

/- H3Power -/
section
/-!
## Segre powers without a comparison theorem

The coordinate index is arbitrary. The finite tensor of norm-one Hermitian
projectors is the projective point of the tensor of the homogeneous vectors.
Partial trace realizes each factor projection as a continuous map on the
ambient matrix space. Its regularity on the power is proved with local rows of
degree one, so even singular supports are handled by the projective image lemma.
-/

noncomputable section
namespace Route04
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

variable {n m N d k : ℕ}

def power (e : Label n m N) (X : Set (HSpace n)) : Set (HSpace N) :=
  {y | ∃ z : Slot m → Row n ℂ, (∀ i, z i ≠ 0 ∧ projPt (z i) ∈ X) ∧
    matProd e (fun i => projPt (z i)) = y}

lemma rep_of_mem {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Row n ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩

lemma power_of_mem (e : Label n m N) {X : Set (HSpace n)} (alg : ProjAlg n X)
    {x : Slot m → HSpace n} (hx : ∀ i, x i ∈ X) :
    matProd e x ∈ power e X := by
  choose z nz eq using fun i => rep_of_mem alg (hx i)
  exact ⟨z, fun i => ⟨nz i, (eq i).symm ▸ hx i⟩, by simp_rw [eq]⟩

lemma trace_point {z : Row n ℂ} (hz : z ≠ 0) : ∑ j, projPt z (j,j) = 1 := by
  unfold projPt
  rw [← Finset.sum_div, div_self (normSum_ne_zero' hz)]

def project (e : Label n m N) (i : Slot m) : C(HSpace N, HSpace n) :=
  ⟨traceSlot e i, continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _⟩

lemma project_power (e : Label n m N) (i : Slot m) (X : Set (HSpace n)) :
    MapsTo (project e i) (power e X) X := by
  rintro _ ⟨z,hz,rfl⟩
  have eq := trace_product e i (fun j => projPt (z j)) (fun b => trace_point (hz b).1)
  change traceSlot e i (matProd e (fun j => projPt (z j))) ∈ X
  rw [eq]
  exact (hz i).2

lemma smooth_axis (e : Label n m N) (p : HSpace n) (i : Slot m) (r : ℕ) :
    ContDiff ℝ r (fun x : HSpace n => matProd e (atSlot p i x)) := by
  apply contDiff_pi.mpr
  intro a
  unfold matProd
  apply contDiff_prod
  intro j _
  by_cases h : j = i
  · simp only [atSlot,if_pos h]
    fun_prop
  · simp only [atSlot,if_neg h]
    exact contDiff_const

def axis (e : Label n m N) (p : HSpace n) (i : Slot m) : C(HSpace n,HSpace N) :=
  ⟨fun x => matProd e (atSlot p i x), (smooth_axis e p i 1).continuous⟩

lemma axis_maps (e : Label n m N) (i : Slot m) {X : Set (HSpace n)}
    (alg : ProjAlg n X) {p : HSpace n} (hp : p ∈ X) :
    MapsTo (axis e p i) X (power e X) := by
  intro x hx
  apply power_of_mem e alg (x := atSlot p i x)
  intro j
  unfold atSlot
  split <;> assumption

lemma axis_lift (e : Label n m N) (i : Slot m) (z w : Row n ℂ) :
    projPt (rowProd e (atSlot z i w)) = axis e (projPt z) i (projPt w) := by
  change lineMatrix (rowProd e (atSlot z i w)) =
    matProd e (atSlot (lineMatrix z) i (lineMatrix w))
  rw [line_product]
  congr 1
  funext j
  unfold atSlot
  split <;> rfl

lemma hol_axis (e : Label n m N) (i : Slot m) {X : Set (HSpace n)}
    (alg : ProjAlg n X) {z : Row n ℂ} (nz : z ≠ 0) (hz : projPt z ∈ X)
    {U : Set (HChartSpace d)} {g : HChartSpace d → Row n ℂ}
    (hg : HolLiftInto X U g) :
    HolLiftInto (power e X) U (fun u => rowProd e (atSlot z i (g u))) := by
  refine ⟨hg.1, ?_, ?_⟩
  · apply differentiableOn_pi.mpr
    intro a
    have eq : (fun u => rowProd e (atSlot z i (g u)) a) =
        fun u => g u (e a i) * ∏ t : Fin m, z (e a (i.succAbove t)) := by
      funext u
      unfold rowProd
      rw [Fin.prod_univ_succAbove _ i]
      simp [atSlot, Fin.succAbove_ne]
    rw [eq]
    exact (differentiableOn_pi.mp hg.2.1 _).mul (differentiableOn_const _)
  intro u hu
  refine ⟨nz_row e _ ?_, ?_⟩
  · intro j
    unfold atSlot
    split
    · exact (hg.2.2 u hu).1
    · exact nz
  · rw [axis_lift]
    exact axis_maps e i alg hz (hg.2.2 u hu).2

end Route04
end
end

/- H3Segre -/
section
/-!
## Projectivity and connectedness of the concrete Segre power

The equations use a pivot b. They express w(b) times a product of
coordinate slices as w(b)^(m+1) times the corresponding entry w(a).
For any nonzero pivot, these equations force the tensor to be pure.
The remaining equations are precisely the pullbacks of X's equations
along the coordinate slices. This works also for a zero slice.
-/
noncomputable section
namespace Route04.Segre
open OMA.S_wp_hodge_conjecture MvPolynomial Set
open scoped Classical BigOperators
variable {n N m : ℕ}

def cut (e : Label n m N) (b : Fin (N+1)) (i : Slot m) : Fin (n+1) → Fin (N+1) :=
  slice e i (i.removeNth (e b))

lemma cut_center (e : Label n m N) (b : Fin (N+1)) (i : Slot m) :
    cut e b i (e b i) = b := by
  simp [cut,slice]

def rankEquation (e : Label n m N) (a b : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X b * (∏ i : Slot m, X (cut e b i (e a i))) - X b^(m+1) * X a

lemma homogeneous_rank (e : Label n m N) (a b : Fin (N+1)) :
    (rankEquation e a b).IsHomogeneous (m+1+1) := by
  have prod : (∏ i : Slot m, X (R := ℂ) (cut e b i (e a i))).IsHomogeneous (m+1) := by
    have h := IsHomogeneous.prod Finset.univ
      (fun i : Slot m => X (R := ℂ) (cut e b i (e a i))) (fun _ => 1)
      (fun i _ => isHomogeneous_X _ _)
    simpa [Slot] using h
  apply IsHomogeneous.sub
  · rw [Nat.add_comm (m+1)]
    exact (isHomogeneous_X _ _).mul prod
  exact (isHomogeneous_X_pow _ _).mul (isHomogeneous_X _ _)

lemma entry_eq (e : Label n m N) (z : Slot m → Row n ℂ) (a b : Fin (N+1))
    (i : Slot m) :
    z i (e b i) * rowProd e z (cut e b i (e a i)) =
    rowProd e z b * z i (e a i) := by
  rw [cut,row_slice]
  unfold rowProd
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.removeNth]
  ring

lemma rank_zero (e : Label n m N) (z : Slot m → Row n ℂ) (a b : Fin (N+1)) :
    eval (rowProd e z) (rankEquation e a b) = 0 := by
  have h := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => entry_eq e z a b i)
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  simp only [rankEquation,map_sub,map_mul,map_prod,eval_X,map_pow]
  exact sub_eq_zero.mpr h

/-- Homogeneous evaluation, from @William7743's projective compactness
proof in PR #327251, H2, lines 72–81. -/
lemma eval_scale {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support he]
  ring

lemma axis_zero (e : Label n m N) (z : Slot m → Row n ℂ) (b : Fin (N+1)) (i : Slot m)
    {f : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (hz : eval (z i) f = 0) : eval (rowProd e z) (rename (cut e b i) f) = 0 := by
  let c := ∏ t : Fin m, z (i.succAbove t) ((i.removeNth (e b)) t)
  have eq : (rowProd e z) ∘ (cut e b i) = c • (z i) := by
    funext j
    rw [Function.comp_apply,cut,row_slice,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [eval_rename,eq,eval_scale hf,hz,mul_zero]

def equations (e : Label n m N) (S : Set (MvPolynomial (Fin (n+1)) ℂ)) :
    Set (MvPolynomial (Fin (N+1)) ℂ) :=
  {p | (∃ a b, p = rankEquation e a b) ∨ (∃ b i, ∃ f ∈ S, p = rename (cut e b i) f)}

theorem power_alg (e : Label n m N) {Y : Set (HSpace n)} (alg : ProjAlg n Y) :
    ProjAlg N (power e Y) := by
  obtain ⟨S,hom,descr⟩ := alg
  refine ⟨equations e S,?_,?_⟩
  · rintro p (⟨a,b,rfl⟩|⟨b,i,f,hf,rfl⟩)
    · exact ⟨_,homogeneous_rank e a b⟩
    obtain ⟨d,hd⟩ := hom _ hf
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩
    choose w nz eq zero using fun i => (descr _).mp (hz i).2
    refine ⟨rowProd e w,nz_row e _ nz,?_,?_⟩
    · have same (i) : lineMatrix (w i) = projPt (z i) := eq i
      change lineMatrix _ = _
      rw [line_product]
      simp_rw [same]
    · rintro p (⟨a,b,rfl⟩|⟨b,i,f,hf,rfl⟩)
      · exact rank_zero e w a b
      obtain ⟨d,hd⟩ := hom _ hf
      exact axis_zero e w b i hd (zero i _ hf)
  · rintro ⟨w,nw,rfl,zero⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
    have nb : w b ≠ 0 := hb
    let z : Slot m → Row n ℂ := fun i => w ∘ cut e b i
    have nz (i : Slot m) : z i ≠ 0 := by
      intro eq
      have h := congrFun eq (e b i)
      apply nb
      simpa only [z,Function.comp_apply,cut_center,Pi.zero_apply] using h
    have member (i) : projPt (z i) ∈ Y := by
      apply (descr _).mpr
      refine ⟨z i,nz i,rfl,?_⟩
      intro f hf
      have h := zero _ (Or.inr ⟨b,i,f,hf,rfl⟩)
      rw [eval_rename] at h
      exact h
    have factor : rowProd e z = (w b)^m • w := by
      funext a
      have h := zero _ (Or.inl ⟨a,b,rfl⟩)
      simp only [rankEquation,map_sub,map_mul,map_prod,eval_X,map_pow,sub_eq_zero] at h
      apply mul_left_cancel₀ nb
      change w b * (∏ i : Slot m, w (cut e b i (e a i))) = w b * ((w b)^m * w a)
      rw [h,pow_succ]
      ring
    refine ⟨z,fun i => ⟨nz i,member i⟩,?_⟩
    have eq : projPt (rowProd e z) = matProd e (fun i => projPt (z i)) := line_product e z
    rw [← eq,factor,projPt_smul w (pow_ne_zero _ nb)]

lemma continuous_product (e : Label n m N) :
    Continuous (fun x : Slot m → HSpace n => matProd e x) := by
  exact continuous_pi fun _ => continuous_finsetProd _ fun i _ =>
    (continuous_apply _).comp (continuous_apply i)

lemma power_image (e : Label n m N) {Y : Set (HSpace n)} (alg : ProjAlg n Y) :
    power e Y = matProd e '' (Set.pi univ (fun _ : Slot m => Y)) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,fun i _ => (hz i).2,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact power_of_mem e alg (fun i => hx i (mem_univ i))

lemma connected_power (e : Label n m N) {Y : Set (HSpace n)}
    (alg : ProjAlg n Y) (conn : IsConnected Y) : IsConnected (power e Y) := by
  rw [power_image e alg]
  exact (isConnected_univ_pi.mpr fun _ => conn).image _ (continuous_product e).continuousOn

end Route04.Segre
end
end

/- H3Preimage -/
section
/-!
## Pulling back the literal homogeneous equations and supports

Substituting the rows in each monomial preserves its total degree.
Composing rows pulls back a certificate with exactly the same number of
hyperplanes.  Both results hold for singular algebraic sets as well.
-/
noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Function Set MvPolynomial
open scoped Classical BigOperators
variable {n d r k : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace r)} {L : Rows n r}

def pullForm (L : Rows n r) (f : MvPolynomial (Fin (r+1)) ℂ) :
    MvPolynomial (Fin (n+1)) ℂ :=
  ∑ e ∈ f.support, C (coeff e f) * ∏ i ∈ e.support, (form L i) ^ (e i)

lemma pull_hom (L : Rows n r) {f : MvPolynomial (Fin (r+1)) ℂ} (hom : f.IsHomogeneous d) :
    (pullForm L f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e he
  apply IsHomogeneous.C_mul
  rw [hom.degree_eq_sum_deg_support he]
  exact IsHomogeneous.prod _ _ (fun i => e i) (fun i _ => by
    simpa only [one_mul] using (form_hom L i).pow (e i))

lemma eval_pull (L : Rows n r) (z : Vec n) (f) :
    eval z (pullForm L f) = eval (value L z) f := by
  rw [MvPolynomial.eval_eq (value L z)]
  simp only [pullForm,map_sum,map_mul,map_prod,map_pow,eval_C,eval_form]

lemma NoBase.mono (h : NoBase X L) {Z} (s : Z ⊆ X) : NoBase Z L :=
  fun z nz hz => h z nz (s hz)

def inside (X : Set (HSpace n)) (L : Rows n r) (Y : Set (HSpace r)) :=
  X ∩ project L ⁻¹' Y

theorem alg_inside (ax : ProjAlg n X) (ok : NoBase X L) (ay : ProjAlg r Y) :
    ProjAlg n (inside X L Y) := by
  obtain ⟨F,hF,dF⟩ := ax
  obtain ⟨G,hG,dG⟩ := ay
  refine ⟨F ∪ pullForm L '' G,?_,?_⟩
  · rintro f (hf|⟨g,hg,rfl⟩)
    · exact hF f hf
    obtain ⟨e,he⟩ := hG g hg
    exact ⟨_,pull_hom L he⟩
  intro x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨z,nz,rfl,zero⟩ := (dF _).mp hx
    have nv := ok _ nz hx
    rw [mem_preimage,project_point _ nz] at hy
    obtain ⟨v,hv,eq,zv⟩ := (dG _).mp hy
    obtain ⟨a,_,ha⟩ := (ProjectiveImages.projPt_eq_iff nv hv).mp eq.symm
    have line : value L z = a • v := funext ha
    refine ⟨z,nz,rfl,?_⟩
    rintro f (hf|⟨g,hg,rfl⟩)
    · exact zero _ hf
    obtain ⟨e,he⟩ := hG g hg
    rw [eval_pull,line,Segre.eval_scale he,zv _ hg,mul_zero]
  rintro ⟨z,nz,rfl,zero⟩
  have hx := (dF _).mpr ⟨z,nz,rfl,fun f hf => zero f (Or.inl hf)⟩
  refine ⟨hx,?_⟩
  rw [mem_preimage,project_point _ nz]
  apply (dG _).mpr
  refine ⟨_,ok _ nz hx,rfl,?_⟩
  intro g hg
  rw [← eval_pull]
  exact zero _ (Or.inr ⟨g,hg,rfl⟩)

theorem small_inside (ax : ProjAlg n X) (ok : NoBase X L) (sy : SmallSupport r k Y) :
    SmallSupport n k (inside X L Y) := by
  obtain ⟨alg,B,hB⟩ := sy
  let D : Fin (k+1) → Vec n := fun i j => ∑ l, B i l * L (l,j)
  refine ⟨alg_inside ax ok alg,D,?_⟩
  rintro z nz ⟨hx,hy⟩
  rw [mem_preimage,project_point _ nz] at hy
  obtain ⟨i,hi⟩ := hB _ (ok _ nz hx) hy
  refine ⟨i,?_⟩
  simp only [D,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simpa only [value,Finset.mul_sum] using hi

end Route04.Projection
end
end

/- H3LocalCut -/
section
/-!
## Topology of a local inverse image

The chart equations use one extra complex scalar. On the inverse image
it is determined by the two lifted points. The Hermitian product gives
a continuous formula without a choice of local denominator coordinate.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical BigOperators
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r}
    {x : HSpace n} {p : Var r d}

def ratio (z w : Vec r) := (∑ i, z i * star (w i)) / Projection.normSq w

lemma ratio_smul {w : Vec r} (nw : w ≠ 0) (a : ℂ) : ratio (a • w) w = a := by
  unfold ratio Projection.normSq
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact mul_div_cancel_right₀ _ (normSum_ne_zero' nw)

lemma ratio_cont {T : Type} [TopologicalSpace T] {U : Set T} {z w : T → Vec r}
    (cz : ContinuousOn z U) (cw : ContinuousOn w U) (nw : ∀ x ∈ U, w x ≠ 0) :
    ContinuousOn (fun x => ratio (z x) (w x)) U := by
  have ev (i) : ContinuousOn (fun x => z x i) U := (continuous_apply i).comp_continuousOn cz
  have ew (i) : ContinuousOn (fun x => w x i) U := (continuous_apply i).comp_continuousOn cw
  exact (continuousOn_finsetSum _ (fun i _ => (ev i).mul (ew i).star)).div
    (continuousOn_finsetSum _ (fun i _ => (ew i).mul (ew i).star))
    (fun x hx => normSum_ne_zero' (nw x hx))

def patch (c : Data r A) (b : Data d W) (M : Operator n r) :=
  (A ∩ c.V) ∩ Projection.project (rows M) ⁻¹' (W ∩ b.V)

def scene (c : Data r A) (b : Data d W) (M : Operator n r) (x : HSpace n) : Var r d :=
  let u := c.coord x
  let v := b.coord (Projection.project (rows M) x)
  (u,v,ratio (M (c.z u)) (b.z v))

def point (c : Data r A) (p : Var r d) := projPt (c.z p.1)

lemma patch_open (ac : ProjAlg n A) (nb : NoBase A (rows M)) (c : Data r A) (b : Data d W) :
    ∃ V, IsOpen V ∧ patch c b M = inside A (rows M) W ∩ V := by
  obtain ⟨T,op,eq⟩ := continuousOn_iff'.mp (Projection.continuous ac nb) b.V b.openV
  refine ⟨c.V ∩ T,c.openV.inter op,?_⟩
  ext y
  have h : (Projection.project (rows M) y ∈ b.V ∧ y ∈ A) ↔ y ∈ T ∧ y ∈ A :=
    Set.ext_iff.mp eq y
  simp only [patch,inside,mem_inter_iff,mem_preimage]
  tauto

lemma scene_cont (ac : ProjAlg n A) (nb : NoBase A (rows M)) (c : Data r A) (b : Data d W) :
    ContinuousOn (scene c b M) (patch c b M) := by
  have cc : ContinuousOn c.coord (patch c b M) :=
    c.continuousCoord.mono inter_subset_left
  have cp : ContinuousOn (Projection.project (rows M)) (patch c b M) :=
    (Projection.continuous ac nb).mono (fun _ h => h.1.1)
  have bc := b.continuousCoord.comp cp (show MapsTo _ (patch c b M) (W ∩ b.V) from
    fun _ h => h.2)
  have g := c.lift.2.1.continuousOn.comp cc (fun _ h => (c.section_on h.1).1)
  have h := b.lift.2.1.continuousOn.comp bc (fun _ h => (b.section_on h.2).1)
  exact cc.prodMk (bc.prodMk (ratio_cont (M.continuous.comp_continuousOn g) h
    (fun _ hy => (b.lift.2.2 _ (b.section_on hy.2).1).1)))

lemma point_scaled (hp : p ∈ openPart c b) (eq : equation c b M p = 0) :
    Projection.project (rows M) (point c p) = projPt (b.z p.2.1) := by
  have e : M (c.z p.1) = p.2.2 • b.z p.2.1 := sub_eq_zero.mp eq
  rw [point,project_point _ (c.lift.2.2 _ hp.1).1,value_rows,e,projPt_smul _ hp.2.2]

lemma to_patch (hp : p ∈ openPart c b) (eq : equation c b M p = 0) :
    point c p ∈ patch c b M ∧ scene c b M (point c p) = p := by
  have e : M (c.z p.1) = p.2.2 • b.z p.2.1 := sub_eq_zero.mp eq
  have q := point_scaled hp eq
  refine ⟨⟨c.geom_mem hp.1,?_⟩,?_⟩
  · rw [mem_preimage,q]
    exact b.geom_mem hp.2.1
  have hc : c.coord (point c p) = p.1 := c.left _ hp.1
  simp only [scene,q,hc,b.left _ hp.2.1,e,ratio_smul (b.lift.2.2 _ hp.2.1).1,
    Prod.mk.eta]

lemma from_patch (nb : NoBase A (rows M)) (hx : x ∈ patch c b M) :
    scene c b M x ∈ openPart c b ∧ equation c b M (scene c b M x) = 0 ∧
      point c (scene c b M x) = x := by
  let u := c.coord x
  let v := b.coord (Projection.project (rows M) x)
  obtain ⟨hu,cu⟩ := c.section_on hx.1
  obtain ⟨hv,bv⟩ := b.section_on hx.2
  obtain ⟨ng,hg⟩ := c.lift.2.2 _ hu
  have nh := (b.lift.2.2 _ hv).1
  have m : M (c.z u) ≠ 0 := by rw [← value_rows]; exact nb _ ng hg
  have eq : projPt (M (c.z u)) = projPt (b.z v) := by
    change projPt (c.z u) = x at cu
    change projPt (b.z v) = Projection.project (rows M) x at bv
    rw [bv,← value_rows,← project_point _ ng,cu]
  obtain ⟨a,na,par⟩ := (ProjectiveImages.projPt_eq_iff m nh).mp eq
  have e : M (c.z u) = a • b.z v := funext par
  have h : scene c b M x = (u,v,a) := by
    change (u,v,ratio (M (c.z u)) (b.z v)) = _
    rw [e,ratio_smul nh]
  rw [h]
  exact ⟨⟨hu,hv,na⟩,sub_eq_zero.mpr e,cu⟩

end Route04.Transverse
end
end

/- H3CutImmersion -/
section
/-!
## Immersion of the transverse inverse image

For a tangent vector with zero first chart coordinate, the remaining
linearized equation is the second affine cone derivative applied to
the scalar direction and a nonzero multiple of the second coordinate.
The second projective chart is immersive, so both vanish.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection RegularLevel Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r}
    {p w : Var r d} {u : HChartSpace d}

lemma kernel_fst (hp : p ∈ openPart c b) (df : fderiv ℂ (equation c b M) p w = 0)
    (fst : w.1 = 0) : w = 0 := by
  rw [equation_d M hp,fst,map_zero,map_zero,zero_sub,neg_eq_zero] at df
  have e : frame (b.z p.2.1) (fderiv ℂ b.z p.2.1) (w.2.2,p.2.2 • w.2.1) = 0 := by
    rw [frame_apply,map_smul,add_comm (w.2.2 • b.z p.2.1)]
    exact df
  have q := frame_inj b hp.2.1 (e.trans (map_zero _).symm)
  have hs : p.2.2 • w.2.1 = 0 := congrArg Prod.snd q
  exact Prod.ext fst (Prod.ext ((smul_eq_zero.mp hs).resolve_left hp.2.2) (congrArg Prod.fst q))

variable (q : Slice (equation c b M) d p)

def chartDomain := q.domain ∩ q.param ⁻¹' openPart c b
def first := Prod.fst ∘ q.param
def chartLift := c.z ∘ first q

lemma chart_open : IsOpen (chartDomain q) := by
  have h : ContinuousOn q.param q.domain := fun _ hu => (q.dp _ hu).continuousAt.continuousWithinAt
  exact h.isOpen_inter_preimage q.openDomain (part_open c b)

lemma first_mem (hu : u ∈ chartDomain q) : first q u ∈ c.U := hu.2.1

lemma first_diff (hu : u ∈ chartDomain q) : DifferentiableAt ℂ (first q) u :=
  differentiableAt_fst.comp u ((q.dp u hu.1).differentiableAt one_ne_zero)

lemma first_inj (hu : u ∈ chartDomain q) : Injective (fderiv ℂ (first q) u) := by
  have hp : q.param u ∈ openPart c b := hu.2
  have dp := (q.dp u hu.1).differentiableAt one_ne_zero
  have de := (equation_smooth M hp).differentiableAt one_ne_zero
  have dc := (q.dc.differentiable one_ne_zero) (q.param u)
  have zero : equation c b M ∘ q.param =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [q.openDomain.mem_nhds hu.1] with v hv
    exact (q.into v hv).2
  have left : q.coord ∘ q.param =ᶠ[𝓝 u] id := by
    filter_upwards [q.openDomain.mem_nhds hu.1] with v hv
    exact q.left v hv
  have h0 := zero.fderiv_eq (𝕜:=ℂ)
  have hi := left.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp u de dp,fderiv_const_apply] at h0
  rw [fderiv_comp u dc dp,fderiv_id] at hi
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [first,fderiv_comp u differentiableAt_fst dp,fderiv_fst] at hv
  have z := kernel_fst (w:=fderiv ℂ q.param u v) (M:=M) hp (DFunLike.congr_fun h0 v) hv
  have e := DFunLike.congr_fun hi v
  rw [ContinuousLinearMap.comp_apply,z,map_zero] at e
  exact e.symm

theorem chart_imm (hu : u ∈ chartDomain q) :
    Injective (fderiv ℝ (fun t => projPt (chartLift q t)) u) := by
  have h := first_mem q hu
  have dm := first_diff q hu
  have dg := c.lift.2.1.differentiableAt (c.lift.1.mem_nhds h)
  have ng := (c.lift.2.2 _ h).1
  have dp := (GeometricExtension.contDiffAt_projPt ng 1).differentiableAt one_ne_zero
  have de : DifferentiableAt ℝ (fun t => projPt (c.z t)) (first q u) :=
    dp.comp _ (dg.restrictScalars ℝ)
  change Injective (fderiv ℝ ((fun t => projPt (c.z t)) ∘ first q) u)
  rw [fderiv_comp _ de (dm.restrictScalars ℝ),dm.fderiv_restrictScalars ℝ]
  exact (c.injective _ h).comp (first_inj q hu)

end Route04.Transverse
end
end

/- H3CutLevi -/
section
/-!
## Strictly negative Levi trace on the kernel of the incidence derivative

Write the squared-length function as N. For t positive we apply the
local criterion to N(Mz-w)^2 - t N(z) N(w). On the kernel of the
derivative of Mz-w the first term has zero trace. The derivative of
z tensor w cannot vanish there on a nonzero vector, by the immersion
of the two projective charts. The kernel has dimension at least d,
regardless of transversality.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection Barrier
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r}
    {p w : Var r d} {t : ℝ}

def leftLift (c : Data r A) (p : Var r d) := c.z p.1
def rightLift (b : Data d W) (p : Var r d) := p.2.2 • b.z p.2.1

def testLevel (c : Data r A) (b : Data d W) (M : Operator n r) (t : ℝ) (p : Var r d) :=
  mass (equation c b M p) * mass (equation c b M p) -
    t * (mass (leftLift c p) * mass (rightLift b p))

lemma left_c2 (hp : p ∈ openPart c b) : ContDiffAt ℂ 2 (leftLift (d:=d) c) p :=
  (chart_c2 c hp.1).comp p contDiffAt_fst

lemma right_c2 (hp : p ∈ openPart c b) : ContDiffAt ℂ 2 (rightLift (r:=r) b) p := by
  have dv : ContDiffAt ℂ 2 (fun q : Var r d => q.2.1) p := by fun_prop
  have da : ContDiffAt ℂ 2 (fun q : Var r d => q.2.2) p := by fun_prop
  exact da.smul ((chart_c2 b hp.2.1).comp p dv)

lemma eq_c2 (M : Operator n r) (hp : p ∈ openPart c b) :
    ContDiffAt ℂ 2 (equation c b M) p :=
  (M.contDiff.contDiffAt.comp p (left_c2 hp)).sub (right_c2 hp)

lemma level_c2 (M : Operator n r) (t : ℝ) (hp : p ∈ openPart c b) :
    ContDiffAt ℝ 2 (testLevel c b M t) p := by
  have h := mass_c2 (eq_c2 M hp)
  exact (h.mul h).sub (contDiffAt_const.mul ((mass_c2 (left_c2 hp)).mul (mass_c2 (right_c2 hp))))

lemma right_nonzero (hp : p ∈ openPart c b) : rightLift b p ≠ 0 :=
  smul_ne_zero hp.2.2 (b.lift.2.2 _ hp.2.1).1

lemma tensor_ne (hp : p ∈ openPart c b) (ker : fderiv ℂ (equation c b M) p w = 0)
    (ne : w ≠ 0) :
    fderiv ℂ (fun q : Var r d => productVec (leftLift c q) (rightLift b q)) p w ≠ 0 := by
  intro z
  obtain ⟨a,h⟩ := product_radial (left_c2 hp) (right_c2 hp) (right_nonzero hp) z
  have dl : fderiv ℂ (leftLift (d:=d) c) p w = fderiv ℂ c.z p.1 w.1 := by
    have dc := (chart_c2 c hp.1).differentiableAt (by decide)
    exact DFunLike.congr_fun (dc.hasFDerivAt.comp p hasFDerivAt_fst).fderiv w
  rw [dl] at h
  have e : frame (c.z p.1) (fderiv ℂ c.z p.1) (a,w.1) = 0 := h
  have q := frame_inj c hp.1 (e.trans (map_zero _).symm)
  exact ne (kernel_fst hp ker (congrArg Prod.snd q))

lemma kernel_dim (D : Var r d →L[ℂ] Vec r) :
    d ≤ finrank ℂ (LinearMap.ker D.toLinearMap) := by
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  have l := Submodule.finrank_le (LinearMap.range D.toLinearMap)
  have a : finrank ℂ (Var r d) = r + (d+1) := by
    simp only [Var,HChartSpace,finrank_prod,finrank_pi,finrank_self,Fintype.card_fin]
  have b : finrank ℂ (Vec r) = r+1 := by simp [Vec]
  rw [a] at h
  rw [b] at l
  omega

lemma negative_kernel (hp : p ∈ openPart c b) (pos : 0 < t)
    (ker : fderiv ℂ (equation c b M) p w = 0) (ne : w ≠ 0) :
    Levi (testLevel c b M t) p w < 0 := by
  have lh := mass_c2 (left_c2 hp)
  have rh := mass_c2 (right_c2 hp)
  have eh := mass_c2 (eq_c2 M hp)
  unfold testLevel
  rw [levi_sub (eh.mul eh) (lh.mul rh),levi_sq_zero (eq_c2 M hp) ker,
    levi_mass_product (left_c2 hp) (right_c2 hp),zero_sub,neg_lt_zero]
  exact mul_pos pos (mul_pos (by norm_num) (mass_pos (tensor_ne hp ker ne)))

theorem chart_lower (two : 2 ≤ d) (pos : 0 < t) (hp : p ∈ openPart c b)
    (low : testLevel c b M t p ≤ 0) :
    p ∈ closure (Low (openPart c b) (testLevel c b M t) 0) ∧
      LocallyLinked (Low (openPart c b) (testLevel c b M t) 0) p :=
  descent_of_levi (part_open c b) hp low (level_c2 M t hp)
    (two.trans (kernel_dim (fderiv ℂ (equation c b M) p)))
    (fun _ hw ne => negative_kernel hp pos (LinearMap.mem_ker.mp hw) ne)

end Route04.Transverse
end
end

/- H3Punctured -/
section
/-!
## Punctured projective cones

A separation of the punctured cone is constant along each nonzero
complex line. All columns of the Hermitian projector of any point in
one side belong to that side or are zero. This persists on its image's
closure. A nonzero column therefore detects any overlap of closures on
the connected projective base.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Filter
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {z : Vec n} {a : ℂ}

def punctured (A : Set (HSpace n)) : Set (Vec n) := {z | z ≠ 0 ∧ projPt z ∈ A}

lemma punctured_scale (hz : z ∈ punctured A) (ha : a ≠ 0) : a • z ∈ punctured A :=
  ⟨smul_ne_zero ha hz.1,by rw [projPt_smul _ ha]; exact hz.2⟩

lemma punctured_cont : ContinuousOn projPt (punctured A) :=
  fun _ hz => (GeometricExtension.contDiffAt_projPt hz.1 1).continuousAt.continuousWithinAt

lemma cone_closed (cl : IsClosed A) : IsClosed (insert 0 (punctured A)) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have nz : z ≠ 0 := fun e => hz (Or.inl e)
  have out : projPt z ∈ Aᶜ := fun h => hz (Or.inr ⟨nz,h⟩)
  have cont := (GeometricExtension.contDiffAt_projPt nz 1).continuousAt
  have away : ({0} : Set (Vec n))ᶜ ∈ 𝓝 z := isClosed_singleton.isOpen_compl.mem_nhds nz
  filter_upwards [away,cont.eventually (cl.isOpen_compl.mem_nhds out)] with y ne h
  exact fun k => k.elim (fun eq => ne eq) fun hy => h hy.2

def col (j : Fin (n+1)) (x : HSpace n) : Vec n := fun i => x (i,j)
lemma col_cont (j : Fin (n+1)) : Continuous (col j) :=
  continuous_pi fun i => continuous_apply (i,j)

lemma col_eq (j : Fin (n+1)) (z : Vec n) :
    col j (projPt z) = (star (z j) / Projection.normSq z) • z := by
  funext i
  simp only [col,projPt,Projection.normSq,Pi.smul_apply,smul_eq_mul]
  ring

lemma good_column (alg : ProjAlg n A) {x} (hx : x ∈ A) :
    ∃ j, col j x ∈ punctured A := by
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  refine ⟨j,?_⟩
  rw [col_eq]
  exact punctured_scale ⟨nz,hx⟩ (div_ne_zero (star_ne_zero.mpr hj) (normSum_ne_zero' nz))

lemma line_preconnected (z : Vec n) :
    IsPreconnected ((fun a : ℂ => a • z) '' ({0} : Set ℂ)ᶜ) := by
  have h := isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ)
  exact h.isPreconnected.image _ (by fun_prop)

lemma col_closure {K L : Set (Vec n)} (ck : IsClosed K) (cl : IsClosed L)
    (cover : punctured A ⊆ K ∪ L) (sep : ¬(punctured A ∩ (K ∩ L)).Nonempty)
    (j : Fin (n+1)) :
    closure (projPt '' (punctured A ∩ K)) ⊆ col j ⁻¹' insert 0 K := by
  apply closure_minimal _ ((isClosed_singleton.union ck).preimage (col_cont j))
  rintro x ⟨z,⟨hz,hk⟩,rfl⟩
  rw [mem_preimage,col_eq]
  generalize star (z j) / Projection.normSq z = a
  by_cases zero : a = 0
  · simp [zero]
  right
  let R := (fun a : ℂ => a • z) '' ({0} : Set ℂ)ᶜ
  have sub : R ⊆ punctured A := by
    rintro _ ⟨c,hc,rfl⟩
    exact punctured_scale hz hc
  have hr : z ∈ R := ⟨1,one_ne_zero,one_smul ℂ z⟩
  have ar : a • z ∈ R := ⟨a,zero,rfl⟩
  by_contra miss
  obtain ⟨u,hu,hku,hlu⟩ := isPreconnected_closed_iff.mp (line_preconnected z) K L ck cl
    (sub.trans cover) ⟨z,hr,hk⟩ ⟨_,ar,(cover (sub ar)).resolve_left miss⟩
  exact sep ⟨u,sub hu,hku,hlu⟩

theorem punctured_connected (alg : ProjAlg n A) (con : IsConnected A) :
    IsConnected (punctured A) := by
  constructor
  · obtain ⟨x,hx⟩ := con.nonempty
    obtain ⟨z,nz,rfl⟩ := representation alg hx
    exact ⟨z,nz,hx⟩
  apply isPreconnected_closed_iff.mpr
  rintro K L ck cl cov ⟨z,hz,hk⟩ ⟨w,hw,hl⟩
  by_contra sep
  let P := projPt '' (punctured A ∩ K)
  let Q := projPt '' (punctured A ∩ L)
  have sub : A ⊆ closure P ∪ closure Q := by
    intro x hx
    obtain ⟨u,nu,rfl⟩ := representation alg hx
    have hu : u ∈ punctured A := ⟨nu,hx⟩
    rcases cov hu with a | a
    · exact Or.inl (subset_closure ⟨u,⟨hu,a⟩,rfl⟩)
    exact Or.inr (subset_closure ⟨u,⟨hu,a⟩,rfl⟩)
  obtain ⟨x,hx,hp,hq⟩ := isPreconnected_closed_iff.mp con.isPreconnected _ _
    isClosed_closure isClosed_closure sub
    ⟨projPt z,hz.2,subset_closure ⟨z,⟨hz,hk⟩,rfl⟩⟩
    ⟨projPt w,hw.2,subset_closure ⟨w,⟨hw,hl⟩,rfl⟩⟩
  obtain ⟨j,hj⟩ := good_column alg hx
  have a : col j x ∈ insert 0 K := col_closure ck cl cov sep j hp
  have b : col j x ∈ insert 0 L := col_closure cl ck (by rwa [union_comm])
    (by rwa [inter_comm L K]) j hq
  exact sep ⟨_,hj,a.resolve_left hj.1,b.resolve_left hj.1⟩

end Route04.Transverse
end
end

/- H3UnitPair -/
section
/-!
## Simultaneous normalization of two nonzero lifts

We quotient out only the common positive real radius. Keeping the
remaining circle coordinate makes all the constructions literal maps
of subsets of finite-dimensional normed spaces.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Filter
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {M : Operator n r} {p : Vec n × Vec r} {a : ℂ}

def pairs (A : Set (HSpace n)) (W : Set (HSpace r)) := punctured A ×ˢ punctured W
def unitPairs (A : Set (HSpace n)) (W : Set (HSpace r)) := pairs A W ∩ {p | ‖p‖ = 1}
def unitize (p : Vec n × Vec r) := ((‖p‖ : ℂ)⁻¹) • p

lemma pair_scale (hp : p ∈ pairs A W) (ha : a ≠ 0) : a • p ∈ pairs A W :=
  ⟨punctured_scale hp.1 ha,punctured_scale hp.2 ha⟩

lemma pair_ne (hp : p ∈ pairs A W) : p ≠ 0 :=
  fun eq => hp.1.1 (congrArg Prod.fst eq)

lemma scale_ne (hp : p ∈ pairs A W) : (‖p‖ : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pair_ne hp)))

lemma unitize_mem (hp : p ∈ pairs A W) : unitize p ∈ unitPairs A W := by
  refine ⟨pair_scale hp (scale_ne hp),?_⟩
  change ‖unitize p‖ = 1
  rw [unitize,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg p)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (pair_ne hp))

lemma unitize_fix (hp : p ∈ unitPairs A W) : unitize p = p := by
  have h : ‖p‖ = 1 := hp.2
  simp [unitize,h]

lemma unitize_cont : ContinuousOn unitize (pairs A W) := by
  have c : Continuous (fun p : Vec n × Vec r => (‖p‖ : ℂ)) := by fun_prop
  exact (c.continuousOn.inv₀ (fun _ h => Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (pair_ne h)))).smul continuousOn_id

lemma unitPairs_connected (sa : SmoothProj n r A) (sw : SmoothProj r d W) :
    IsConnected (unitPairs A W) := by
  have eq : unitPairs A W = unitize '' pairs A W := by
    ext p
    exact ⟨fun h => ⟨p,h.1,unitize_fix h⟩,by rintro ⟨q,h,rfl⟩; exact unitize_mem h⟩
  rw [eq]
  exact ((punctured_connected sa.1 sa.2.1).prod (punctured_connected sw.1 sw.2.1)).image _
    unitize_cont

def diffMass (M : Operator n r) (p : Vec n × Vec r) :=
  mass (M p.1 - p.2) * mass (M p.1 - p.2)
def weight (p : Vec n × Vec r) := mass p.1 * mass p.2
def energy (M : Operator n r) (p : Vec n × Vec r) := diffMass M p / weight p

lemma weight_pos (hp : p ∈ pairs A W) : 0 < weight p :=
  mul_pos (mass_pos hp.1.1) (mass_pos hp.2.1)

lemma diffMass_cont (M : Operator n r) : Continuous (diffMass M) := by
  have q : Continuous (fun p : Vec n × Vec r => mass (M p.1 - p.2)) :=
    mass_cont.comp ((M.continuous.comp continuous_fst).sub continuous_snd)
  exact q.mul q

lemma weight_cont : Continuous (weight (n:=n) (r:=r)) :=
  (mass_cont.comp continuous_fst).mul (mass_cont.comp continuous_snd)

lemma energy_cont (M : Operator n r) : ContinuousOn (energy M) (unitPairs A W) :=
  (diffMass_cont M).continuousOn.div weight_cont.continuousOn
    (fun _ h => (weight_pos h.1).ne')

lemma energy_scale (M : Operator n r) (p : Vec n × Vec r) (ha : a ≠ 0) :
    energy M (a • p) = energy M p := by
  have h : Complex.normSq a * Complex.normSq a ≠ 0 :=
    mul_ne_zero (Complex.normSq_pos.mpr ha).ne' (Complex.normSq_pos.mpr ha).ne'
  have d : diffMass M (a • p) = (Complex.normSq a * Complex.normSq a) * diffMass M p := by
    change mass (M (a • p.1) - a • p.2) * mass (M (a • p.1) - a • p.2) = _
    rw [map_smul,← smul_sub,mass_scale,diffMass]
    ring
  have w : weight (a • p) = (Complex.normSq a * Complex.normSq a) * weight p := by
    change mass (a • p.1) * mass (a • p.2) = _
    rw [mass_scale,mass_scale,weight]
    ring
  rw [energy,d,w,mul_div_mul_left _ _ h,energy]

lemma energy_unitize (M : Operator n r) (hp : p ∈ pairs A W) :
    energy M (unitize p) = energy M p := energy_scale M p (scale_ne hp)

lemma energy_zero (hp : p ∈ pairs A W) :
    energy M p ≤ 0 ↔ M p.1 = p.2 := by
  rw [energy,div_le_iff₀ (weight_pos hp),zero_mul,diffMass]
  constructor
  · intro le
    have h := le.antisymm (mul_self_nonneg _)
    exact sub_eq_zero.mp ((mass_eq_zero _).mp (mul_self_eq_zero.mp h))
  intro e
  simp [e]

end Route04.Transverse
end
end

/- H3EnergyCompact -/
section
/-!
## Compact energy sublevels and the zero set

On the closed unit section, vanishing of either factor forces the
numerator to vanish in every finite sublevel. Absence of a base point
then forces both lifts to vanish, impossible on this section.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Metric
open VerifiedStokes.W863ProjectiveCompact
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {M : Operator n r} {p : Vec n × Vec r} {t : ℝ}

lemma cancel_mass {z : Vec r} (h : mass z * mass z ≤ 0) : z = 0 :=
  (mass_eq_zero _).mp (mul_self_eq_zero.mp (h.antisymm (mul_self_nonneg _)))

lemma no_escape (nb : NoBase A (rows M)) (sph : ‖p‖ = 1)
    (closed : p ∈ insert 0 (punctured A) ×ˢ insert 0 (punctured W))
    (low : diffMass M p ≤ t * weight p) : p ∈ pairs A W := by
  have both : ¬ (p.1 = 0 ∧ p.2 = 0) := by
    intro h
    have e : p = 0 := Prod.ext h.1 h.2
    simp [e] at sph
  have z : p.1 ∈ punctured A := by
    rcases closed.1 with hz | hz
    · have e : weight p = 0 := by rw [weight,hz,mass_zero,zero_mul]
      rw [e,mul_zero,diffMass,hz,map_zero,zero_sub] at low
      exact (both ⟨hz,neg_eq_zero.mp (cancel_mass low)⟩).elim
    exact hz
  refine ⟨z,?_⟩
  rcases closed.2 with hw | hw
  · have e : weight p = 0 := by rw [weight,hw,mass_zero,mul_zero]
    rw [e,mul_zero,diffMass,hw,sub_zero] at low
    have nonzero : M p.1 ≠ 0 := by rw [← value_rows]; exact nb _ z.1 z.2
    exact (nonzero (cancel_mass low)).elim
  exact hw

theorem energy_compact (sa : SmoothProj n r A) (sw : SmoothProj r d W)
    (nb : NoBase A (rows M)) : CompactLevels (unitPairs A W) (energy M) := by
  intro t
  have eq : Level (unitPairs A W) (energy M) t =
      (sphere (0 : Vec n × Vec r) 1 ∩ (insert 0 (punctured A) ×ˢ insert 0 (punctured W))) ∩
      {p | diffMass M p ≤ t * weight p} := by
    ext p
    constructor
    · rintro ⟨⟨hp,h1⟩,hle⟩
      exact ⟨⟨mem_sphere_zero_iff_norm.mpr h1,Or.inr hp.1,Or.inr hp.2⟩,
        (div_le_iff₀ (weight_pos hp)).mp hle⟩
    rintro ⟨⟨h1,hc⟩,hle⟩
    have h := mem_sphere_zero_iff_norm.mp h1
    have hp := no_escape nb h hc hle
    exact ⟨⟨hp,h⟩,(div_le_iff₀ (weight_pos hp)).mpr hle⟩
  rw [eq]
  have cl := (cone_closed (smoothProj_compact sa).isClosed).prod
    (cone_closed (smoothProj_compact sw).isClosed)
  exact ((isCompact_sphere _ _).inter_right cl).inter_right
    (isClosed_le (diffMass_cont M) (continuous_const.mul weight_cont))

def firstPoint (p : Vec n × Vec r) := projPt p.1

lemma first_cont : ContinuousOn firstPoint (unitPairs A W) :=
  punctured_cont.comp continuous_fst.continuousOn (fun _ h => h.1.1)

lemma first_unit (hp : p ∈ pairs A W) : firstPoint (unitize p) = projPt p.1 :=
  projPt_smul _ (scale_ne hp)

lemma zero_image (alg : ProjAlg n A) (nb : NoBase A (rows M)) :
    firstPoint '' Level (unitPairs A W) (energy M) 0 = inside A (rows M) W := by
  ext x
  constructor
  · rintro ⟨p,⟨hp,h⟩,rfl⟩
    have eq := (energy_zero hp.1).mp h
    refine ⟨hp.1.1.2,?_⟩
    change Projection.project (rows M) (projPt p.1) ∈ W
    rw [project_point _ hp.1.1.1,value_rows,eq]
    exact hp.1.2.2
  rintro ⟨hx,hw⟩
  obtain ⟨z,nz,rfl⟩ := representation alg hx
  change Projection.project (rows M) (projPt z) ∈ W at hw
  rw [project_point _ nz,value_rows] at hw
  have ne : M z ≠ 0 := by rw [← value_rows]; exact nb _ nz hx
  have hp : (z,M z) ∈ pairs A W := ⟨⟨nz,hx⟩,ne,hw⟩
  refine ⟨_,⟨unitize_mem hp,?_⟩,first_unit hp⟩
  rw [energy_unitize M hp]
  exact (energy_zero hp).mpr rfl

lemma inside_nonempty (sa : SmoothProj n r A) (sw : SmoothProj r d W)
    (nb : NoBase A (rows M)) : (inside A (rows M) W).Nonempty := by
  obtain ⟨x,hx⟩ := sw.2.1.nonempty
  have inImage : x ∈ Projection.project (rows M) '' A := by
    rw [image_eq sa nb]
    exact representation sw.1 hx
  obtain ⟨y,hy,rfl⟩ := inImage
  exact ⟨y,hy,hx⟩

end Route04.Transverse
end
end

/- H3ChartLink -/
section
/-!
## Passing compact links through products and a local section
-/
noncomputable section
namespace Route04.Barrier
open Set Function Filter
open scoped Classical Topology
variable {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    {P S U : Set T} {D V : Set B} {x y : T} {a b : B}

lemma Link.prod (h : Link S x y) (k : Link V a b) : Link (S ×ˢ V) (x,a) (y,b) := by
  obtain ⟨K,ck,pk,sk,hx,hy⟩ := h
  obtain ⟨L,cl,pl,sl,ha,hb⟩ := k
  exact ⟨K ×ˢ L,ck.prod cl,pk.prod pl,prod_mono sk sl,⟨hx,ha⟩,hy,hb⟩

lemma LocallyLinked.prod (h : LocallyLinked S x) (k : LocallyLinked V a) :
    LocallyLinked (S ×ˢ V) (x,a) := by
  obtain ⟨K,hK,u⟩ := h
  obtain ⟨L,hL,v⟩ := k
  refine ⟨K ×ˢ L,prod_mem_nhds hK hL,?_⟩
  rintro ⟨y,b⟩ ⟨⟨hy,hb⟩,sy,sb⟩ ⟨z,c⟩ ⟨⟨hz,hc⟩,sz,sc⟩
  exact (u y ⟨hy,sy⟩ z ⟨hz,sz⟩).prod (v b ⟨hb,sb⟩ c ⟨hc,sc⟩)

lemma lift_local {read : T → B} {write : B → T}
    (hp : S ⊆ P) (near : U ∈ 𝓝[P] x) (hx : x ∈ U)
    (cr : ContinuousOn read U) (cw : ContinuousOn write D) (hd : read x ∈ D)
    (right : ∀ y ∈ U, write (read y) = y)
    (into : MapsTo read (U ∩ S) V) (fromV : MapsTo write V S) (vd : V ⊆ D)
    (chart : read x ∈ closure V ∧ LocallyLinked V (read x)) :
    x ∈ closure S ∧ LocallyLinked S x := by
  constructor
  · have h := ((cw _ hd).mono vd).mem_closure chart.1 fromV
    rwa [right x hx] at h
  obtain ⟨L,hL,link⟩ := chart.2
  have m := (cr _ hx).mono_of_mem_nhdsWithin near
  obtain ⟨N,hN,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (inter_mem near (m.preimage_mem_nhdsWithin hL))
  refine ⟨N,hN,?_⟩
  rintro y ⟨yn,ys⟩ z ⟨zn,zs⟩
  obtain ⟨yu,yl⟩ := sub ⟨yn,hp ys⟩
  obtain ⟨zu,zl⟩ := sub ⟨zn,hp zs⟩
  have l := link (read y) ⟨yl,into ⟨yu,ys⟩⟩ (read z) ⟨zl,into ⟨zu,zs⟩⟩
  have h := l.map (cw.mono vd) fromV
  rwa [right _ yu,right _ zu] at h

end Route04.Barrier
end
end

/- H3PairRead -/
section
/-!
## Continuous local coordinates for unit pairs

Keep the phase by recovering both homogeneous factors separately, then
recording the first factor and the quotient of the second by the first.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {p : Vec n × Vec r} {z : Vec n}

def chunk (c : Data r A) := punctured A ∩ projPt ⁻¹' c.V
def coor (c : Data r A) (z : Vec n) := c.coord (projPt z)
def factor (c : Data r A) (z : Vec n) := ratio z (c.z (coor c z))

lemma coor_mem (hz : z ∈ chunk c) : coor c z ∈ c.U :=
  (c.section_on ⟨hz.1.2,hz.2⟩).1

lemma factor_eq (hz : z ∈ chunk c) :
    factor c z ≠ 0 ∧ factor c z • c.z (coor c z) = z := by
  have nw := (c.lift.2.2 _ (coor_mem hz)).1
  have eq : projPt z = projPt (c.z (coor c z)) := (c.section_on ⟨hz.1.2,hz.2⟩).2.symm
  obtain ⟨a,ha,h⟩ := (ProjectiveImages.projPt_eq_iff hz.1.1 nw).mp eq
  have e : z = a • c.z (coor c z) := funext h
  have f : factor c z = a := by
    unfold factor
    conv_lhs => arg 1; rw [e]
    exact ratio_smul nw _
  rw [f]
  exact ⟨ha,e.symm⟩

lemma coor_cont (c : Data r A) : ContinuousOn (coor c) (chunk c) :=
  c.continuousCoord.comp (punctured_cont.mono inter_subset_left) (fun _ h => ⟨h.1.2,h.2⟩)

lemma factor_cont (c : Data r A) : ContinuousOn (factor c) (chunk c) :=
  ratio_cont continuousOn_id
    (c.lift.2.1.continuousOn.comp (coor_cont c) (fun _ h => coor_mem h))
    (fun _ h => (c.lift.2.2 _ (coor_mem h)).1)

abbrev Extended (r d : ℕ) := Var r d × ℂ

def pairPatch (c : Data r A) (b : Data d W) :=
  unitPairs A W ∩ (chunk c ×ˢ chunk b)

def parameterSet (c : Data r A) (b : Data d W) :=
  openPart c b ×ˢ ({0} : Set ℂ)ᶜ

def readPair (c : Data r A) (b : Data d W) (p : Vec n × Vec r) : Extended r d :=
  ((coor c p.1,coor b p.2,factor b p.2 / factor c p.1),factor c p.1)

lemma patch_near (hp : p ∈ pairPatch c b) :
    pairPatch c b ∈ 𝓝[unitPairs A W] p := by
  have cp : ContinuousAt (fun q : Vec n × Vec r => projPt q.1) p :=
    (GeometricExtension.contDiffAt_projPt hp.1.1.1.1 1).continuousAt.comp continuous_fst.continuousAt
  have cq : ContinuousAt (fun q : Vec n × Vec r => projPt q.2) p :=
    (GeometricExtension.contDiffAt_projPt hp.1.1.2.1 1).continuousAt.comp continuous_snd.continuousAt
  have l := cp.eventually (c.openV.mem_nhds hp.2.1.2)
  have r' := cq.eventually (b.openV.mem_nhds hp.2.2.2)
  filter_upwards [self_mem_nhdsWithin,l.filter_mono nhdsWithin_le_nhds,
    r'.filter_mono nhdsWithin_le_nhds] with q h hc hb
  exact ⟨h,⟨h.1.1,hc⟩,h.1.2,hb⟩

lemma read_mem (hp : p ∈ pairPatch c b) : readPair c b p ∈ parameterSet c b :=
  ⟨⟨coor_mem hp.2.1,coor_mem hp.2.2,
    div_ne_zero (factor_eq hp.2.2).1 (factor_eq hp.2.1).1⟩,(factor_eq hp.2.1).1⟩

lemma read_cont (c : Data r A) (b : Data d W) :
    ContinuousOn (readPair c b) (pairPatch c b) := by
  have f : MapsTo Prod.fst (pairPatch c b) (chunk c) := fun _ h => h.2.1
  have g : MapsTo Prod.snd (pairPatch c b) (chunk b) := fun _ h => h.2.2
  have l := (coor_cont c).comp continuous_fst.continuousOn f
  have r' := (coor_cont b).comp continuous_snd.continuousOn g
  have a := (factor_cont c).comp continuous_fst.continuousOn f
  have u := (factor_cont b).comp continuous_snd.continuousOn g
  exact (l.prodMk (r'.prodMk (u.div a fun _ h => (factor_eq h.2.1).1))).prodMk a

lemma has_patch (sa : SmoothProj n r A) (sw : SmoothProj r d W) (hp : p ∈ unitPairs A W) :
    ∃ (c : Data r A) (b : Data d W), p ∈ pairPatch c b := by
  obtain ⟨U,V,g,h,i,o,a,e,k,l,m⟩ := sa.2.2 _ hp.1.1.2
  obtain ⟨R,S,u,v,j,t,w,f,q,y,z⟩ := sw.2.2 _ hp.1.2.2
  exact ⟨⟨⟨_,hp.1.1.2⟩,U,V,g,h,i,o,a,e,k,l,m⟩,
    ⟨⟨_,hp.1.2.2⟩,R,S,u,v,j,t,w,f,q,y,z⟩,hp,⟨hp.1.1,a⟩,hp.1.2,w⟩

end Route04.Transverse
end
end

/- H3PairWrite -/
section
/-!
## Realizing the local parameters without changing the energy
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r} {p : Vec n × Vec r}
    {q : Extended r d} {u : Var r d} {t : ℝ}

def rawPair (c : Data r A) (b : Data d W) (u : Var r d) := (leftLift c u,rightLift b u)

def writePair (c : Data r A) (b : Data d W) (q : Extended r d) :=
  unitize (q.2 • rawPair c b q.1)

lemma raw_mem (hu : u ∈ openPart c b) : rawPair c b u ∈ pairs A W :=
  ⟨c.lift.2.2 _ hu.1,punctured_scale (b.lift.2.2 _ hu.2.1) hu.2.2⟩

lemma raw_cont (c : Data r A) (b : Data d W) :
    ContinuousOn (rawPair c b) (openPart c b) :=
  fun _ h => ((left_c2 h).continuousAt.prodMk_nhds
    (right_c2 h).continuousAt).mono_left nhdsWithin_le_nhds

lemma write_mem (hq : q ∈ parameterSet c b) : writePair c b q ∈ unitPairs A W :=
  unitize_mem (pair_scale (raw_mem hq.1) hq.2)

lemma write_cont (c : Data r A) (b : Data d W) :
    ContinuousOn (writePair c b) (parameterSet c b) := by
  have f : MapsTo Prod.fst (parameterSet c b) (openPart c b) := fun _ h => h.1
  exact unitize_cont.comp (continuous_snd.continuousOn.smul
    ((raw_cont c b).comp continuous_fst.continuousOn f))
    (fun _ h => pair_scale (raw_mem h.1) h.2)

lemma write_read (hp : p ∈ pairPatch c b) : writePair c b (readPair c b p) = p := by
  have e : (readPair c b p).2 • rawPair c b (readPair c b p).1 = p := by
    apply Prod.ext
    · exact (factor_eq hp.2.1).2
    change factor c p.1 • ((factor b p.2 / factor c p.1) • b.z (coor b p.2)) = _
    rw [smul_smul,mul_div_cancel₀ _ (factor_eq hp.2.1).1]
    exact (factor_eq hp.2.2).2
  rw [writePair,e,unitize_fix hp.1]

lemma write_energy (M : Operator n r) (hq : q ∈ parameterSet c b) :
    energy M (writePair c b q) = energy M (rawPair c b q.1) := by
  rw [writePair,energy_unitize M (pair_scale (raw_mem hq.1) hq.2),energy_scale M _ hq.2]

lemma write_le (hq : q ∈ parameterSet c b) :
    energy M (writePair c b q) ≤ t ↔ testLevel c b M t q.1 ≤ 0 := by
  rw [write_energy M hq,energy,div_le_iff₀ (weight_pos (raw_mem hq.1)),testLevel,sub_nonpos]
  rfl

lemma write_lt (hq : q ∈ parameterSet c b) :
    energy M (writePair c b q) < t ↔ testLevel c b M t q.1 < 0 := by
  rw [write_energy M hq,energy,div_lt_iff₀ (weight_pos (raw_mem hq.1)),testLevel,sub_neg]
  rfl

end Route04.Transverse
end
end

/- H3CutConnected -/
section
/-!
## Connectedness of the inverse image

A linear projection without base points from a connected projective
r-fold to projective r-space pulls back every connected smooth
projective subvariety of dimension at least two to a connected set.
The proof uses a negative complex trace and a compact barrier argument.
Neither transversality nor the Hodge conjecture is an input.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Barrier Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r} {p : Vec n × Vec r}
    {q : Extended r d} {t : ℝ}

def lowParameter (c : Data r A) (b : Data d W) (M : Operator n r) (t : ℝ) :=
  Low (openPart c b) (testLevel c b M t) 0 ×ˢ ({0} : Set ℂ)ᶜ

lemma low_sub : lowParameter c b M t ⊆ parameterSet c b :=
  fun _ h => ⟨h.1.1,h.2⟩

lemma low_param (two : 2 ≤ d) (pos : 0 < t) (hq : q ∈ parameterSet c b)
    (le : energy M (writePair c b q) ≤ t) :
    q ∈ closure (lowParameter c b M t) ∧ LocallyLinked (lowParameter c b M t) q := by
  have h := chart_lower two pos hq.1 ((write_le hq).mp le)
  have l := link_open (isClosed_singleton.isOpen_compl.mem_nhds hq.2)
  constructor
  · rw [lowParameter,closure_prod_eq]
    exact ⟨h.1,subset_closure hq.2⟩
  exact h.2.prod l

lemma energy_local (sa : SmoothProj n r A) (sw : SmoothProj r d W) (two : 2 ≤ d)
    (M : Operator n r) : LocalLower (unitPairs A W) (energy M) := by
  intro t pos p hp
  obtain ⟨c,b,h⟩ := has_patch sa sw hp.1
  have sub : Low (unitPairs A W) (energy M) t ⊆ unitPairs A W := fun _ h => h.1
  apply lift_local sub (patch_near h) h (read_cont c b) (write_cont c b) (read_mem h)
    (fun _ hk => write_read hk) (V:=lowParameter c b M t) _ _ low_sub
  · apply low_param two pos (read_mem h)
    rw [write_read h]
    exact hp.2
  · rintro y ⟨hy,hl⟩
    have b' := read_mem hy
    have g : energy M (writePair c b (readPair c b y)) < t := by rw [write_read hy]; exact hl.2
    exact ⟨⟨b'.1,(write_lt b').mp g⟩,b'.2⟩
  intro q hq
  exact ⟨write_mem (low_sub hq),(write_lt (low_sub hq)).mpr hq.1.2⟩

theorem connected_cut (sa : SmoothProj n r A) (sw : SmoothProj r d W)
    (two : 2 ≤ d) (nb : NoBase A (rows M)) :
    IsConnected (inside A (rows M) W) := by
  refine ⟨inside_nonempty sa sw nb,?_⟩
  have zero := zero_preconnected (energy_cont M) (energy_compact sa sw nb)
    (unitPairs_connected sa sw).isPreconnected (energy_local sa sw two M)
  rw [← zero_image (W:=W) sa.1 nb]
  exact zero.image firstPoint (first_cont.mono fun _ hp => hp.1)

end Route04.Transverse
end
end

/- H3CutAtlas -/
section
/-!
## All chart clauses for a transverse algebraic inverse image

The local assertion below is the chart part of SmoothProj. It does not
include connectedness. The equivalence at the end records precisely
what still has to be supplied for this inverse image.
-/
noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Module Projection RegularLevel Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data r A} {b : Data d W} {M : Operator n r}
    {p : Var r d} {x : HSpace n}

def LocalCharts (Y : Set (HSpace n)) (d : ℕ) :=
  ∀ x ∈ Y, ∃ h : Data d Y, h.base.val = x

theorem LocalCharts.smooth {Y : Set (HSpace n)} (ch : LocalCharts Y d)
    (alg : ProjAlg n Y) (conn : IsConnected Y) : SmoothProj n d Y := by
  refine ⟨alg,conn,?_⟩
  intro y hy
  obtain ⟨h,rfl⟩ := ch y hy
  exact ⟨h.U,h.V,h.z,h.coord,h.lift,h.openV,h.base_mem,h.image,
    h.continuousCoord,h.left,h.injective⟩

variable (q : Slice (equation c b M) d p)

def visible := patch c b M ∩ scene c b M ⁻¹' q.source

lemma visible_open (ac : ProjAlg n A) (nb : NoBase A (rows M)) :
    ∃ V, IsOpen V ∧ visible q = inside A (rows M) W ∩ V := by
  obtain ⟨U,op,eq⟩ := patch_open ac nb c b
  obtain ⟨T,ot,ht⟩ := continuousOn_iff'.mp (scene_cont ac nb c b) q.source q.openSource
  refine ⟨U ∩ T,op.inter ot,?_⟩
  rw [visible,inter_comm,ht,inter_comm,eq,inter_assoc]

lemma scene_param {v} (hv : v ∈ chartDomain q) :
    point c (q.param v) ∈ visible q ∧ scene c b M (point c (q.param v)) = q.param v := by
  obtain ⟨hp,zero⟩ := q.into v hv.1
  obtain ⟨mem,eq⟩ := to_patch (show q.param v ∈ openPart c b from hv.2) zero
  exact ⟨⟨mem,by rw [mem_preimage,eq]; exact hp⟩,eq⟩

lemma visible_image (nb : NoBase A (rows M)) :
    (fun v => projPt (chartLift q v)) '' chartDomain q = visible q := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (scene_param q hv).1
  rintro ⟨hy,hv⟩
  obtain ⟨hp,eq,same⟩ := from_patch nb hy
  obtain ⟨h1,h2⟩ := q.right _ hv eq
  refine ⟨q.coord (scene c b M y),⟨h1,?_⟩,?_⟩
  · rw [mem_preimage,h2]
    exact hp
  change point c (q.param _) = y
  rw [h2,same]

lemma chart_hol :
    HolLiftInto (inside A (rows M) W) (chartDomain q) (chartLift q) := by
  refine ⟨chart_open q,?_,?_⟩
  · intro u hu
    exact ((c.lift.2.1.differentiableAt (c.lift.1.mem_nhds (first_mem q hu))).comp u
      (first_diff q hu)).differentiableWithinAt
  intro u hu
  have h := (scene_param q hu).1.1
  exact ⟨(c.lift.2.2 _ (first_mem q hu)).1,h.1.1,h.2.1⟩

lemma chart_here (ac : ProjAlg n A) (nb : NoBase A (rows M)) (hx : x ∈ patch c b M)
    (hq : scene c b M x ∈ q.source) : ∃ h : Data d (inside A (rows M) W), h.base.val = x := by
  obtain ⟨V,op,eq⟩ := visible_open q ac nb
  have hx' : x ∈ inside A (rows M) W ∩ V := eq ▸ (show x ∈ visible q from ⟨hx,hq⟩)
  have hc : ContinuousOn (q.coord ∘ scene c b M) (inside A (rows M) W ∩ V) := by
    rw [← eq]
    exact q.dc.continuous.comp_continuousOn ((scene_cont ac nb c b).mono inter_subset_left)
  have left (u) (hu : u ∈ chartDomain q) :
      (q.coord ∘ scene c b M) (projPt (chartLift q u)) = u := by
    change q.coord (scene c b M (point c (q.param u))) = u
    rw [(scene_param q hu).2,q.left u hu.1]
  exact ⟨⟨⟨x,hx'.1⟩,_,V,_,_,chart_hol q,op,hx'.2,(visible_image q nb).trans eq,hc,
    left,fun _ hu => chart_imm q hu⟩,rfl⟩

lemma cut_dim (r d : ℕ) : finrank ℂ (Var r d) = finrank ℂ (Vec r) + d := by
  simp [Var,Vec,HChartSpace,finrank_prod]
  omega

theorem Good.charts_at (good : Good A W d M) (ac : ProjAlg n A) :
    LocalCharts (inside A (rows M) W) d := by
  intro x hx
  obtain ⟨C,B,hC,hB,reg⟩ := good.charts
  obtain ⟨c,hc,cx⟩ := hC x hx.1
  obtain ⟨b,hb,bx⟩ := hB _ hx.2
  have h : x ∈ patch c b M := ⟨⟨hx.1,cx⟩,hx.2,bx⟩
  obtain ⟨part,eq,_⟩ := from_patch good.base h
  obtain ⟨q⟩ := of_regular (equation_smooth M part) eq (reg c hc b hb _ part eq) (cut_dim r d)
  exact chart_here q ac good.base h q.point

theorem Good.smooth_iff (good : Good A W d M) (ac : ProjAlg n A) (wc : ProjAlg r W) :
    SmoothProj n d (inside A (rows M) W) ↔ IsConnected (inside A (rows M) W) :=
  ⟨fun h => h.2.1,(good.charts_at ac).smooth (alg_inside ac good.base wc)⟩

end Route04.Transverse
end
end

/- H3Weight -/
section
/-!
## A dimension bound for infinitesimal weights of alternating forms

Evaluate a nonzero form on a real basis tuple of largest absolute value.
Replacing an axis by its complex rotation gives another signed basis
axis. All positions whose rotated axes are already present give zero,
and the remaining positions inject into the complementary axes.
-/
namespace Route04.Weight
open scoped BigOperators
open Complex Function
noncomputable section

abbrev CSpace (d : ℕ) := Fin d → ℂ
abbrev Idx (d : ℕ) := Σ _ : Fin d, Fin 2
abbrev Alt (d r : ℕ) := CSpace d [⋀^Fin r]→L[ℝ] ℂ
def B (d : ℕ) : Module.Basis (Idx d) ℝ (CSpace d) := Pi.basis fun _ => basisOneI

variable {d r : ℕ}

def quarter (x : Idx d) : Idx d := ⟨x.1,1 - x.2⟩

lemma quarter_inj : Injective (quarter (d := d)) := by
  have h : LeftInverse (quarter (d := d)) quarter := by
    rintro ⟨a,b⟩
    simp [quarter]
  exact h.injective

lemma quarter_ne (x : Idx d) : quarter x ≠ x := by
  obtain ⟨a,b⟩ := x
  intro h
  have eq := congrArg (fun j : Idx d => j.2) h
  change (1 : Fin 2) - b = b at eq
  fin_cases b <;> revert eq <;> decide

lemma quarter_axis (x : Idx d) :
    I • B d x = B d (quarter x) ∨ I • B d x = (-1 : ℝ) • B d (quarter x) := by
  obtain ⟨a,b⟩ := x
  fin_cases b
  · left
    change I • B d ⟨a,0⟩ = B d ⟨a,1⟩
    funext i
    by_cases h : i = a <;> simp [B,h]
  · right
    change I • B d ⟨a,1⟩ = (-1 : ℝ) • B d ⟨a,0⟩
    funext i
    by_cases h : i = a <;> simp [B,h,Complex.I_mul_I]

lemma quarter_norm (F : Alt d r) (s : Fin r → Idx d) (i : Fin r) :
    ‖F (update (B d ∘ s) i (I • B d (s i)))‖ =
      ‖F (B d ∘ update s i (quarter (s i)))‖ := by
  rw [comp_update]
  rcases quarter_axis (s i) with h | h
  · rw [h]
  rw [h,F.map_update_smul,neg_one_smul,norm_neg]

lemma nonzero_on_basis {F : Alt d r} (hf : F ≠ 0) :
    ∃ s : Fin r → Idx d, F (B d ∘ s) ≠ 0 := by
  by_contra! h
  have he : F.toAlternatingMap.toMultilinearMap = 0 := by
    apply Module.Basis.ext_multilinear (fun _ => B d)
    exact fun s => h s
  apply hf
  exact ContinuousAlternatingMap.ext fun v => MultilinearMap.congr_fun he v

theorem weight_bound {F : Alt d r} (hf : F ≠ 0) (lam : ℂ)
    (eigen : ∀ v : Fin r → CSpace d, ∑ i, F (update v i (I • v i)) = lam * F v) :
    ‖lam‖ + (r : ℝ) ≤ 2 * (d : ℝ) := by
  classical
  obtain ⟨w,hw⟩ := nonzero_on_basis hf
  obtain ⟨s,_,max⟩ := Finset.exists_max_image Finset.univ
    (fun x => ‖F (B d ∘ x)‖) ⟨w,Finset.mem_univ _⟩
  have pos : 0 < ‖F (B d ∘ s)‖ := (norm_pos_iff.mpr hw).trans_le (max w (Finset.mem_univ w))
  have inj : Injective s := by
    by_contra hn
    have ne : ¬ Injective (B d ∘ s) := fun h => hn (Injective.of_comp h)
    exact (norm_pos_iff.mp pos) (F.map_eq_zero_of_not_injective _ ne)
  let R := Finset.univ.image s
  let S := Finset.univ.filter (fun i => quarter (s i) ∉ R)
  have count : S.card + r ≤ 2*d := by
    have h : S.card ≤ ((Finset.univ : Finset (Idx d)) \ R).card := by
      apply Finset.card_le_card_of_injOn (quarter ∘ s)
      · intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (quarter_inj.comp inj).injOn
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    have card : R.card = r := by
      rw [show R = Finset.univ.image s from rfl, Finset.card_image_of_injective _ inj]
      simp
    rw [card, Finset.card_univ] at eq
    have e : Fintype.card (Idx d) = 2*d := by
      simp [Idx,Fintype.card_sigma,Nat.mul_comm]
    rw [e] at eq
    omega
  let term (i : Fin r) := F (update (B d ∘ s) i (I • B d (s i)))
  have eval : ∑ i ∈ S, term i = lam * F (B d ∘ s) := by
    refine (Finset.sum_subset (s₁ := S) (Finset.subset_univ S) ?_).trans (eigen _)
    intro i _ hi
    have hi' : quarter (s i) ∈ R := by simpa [S] using hi
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hi'
    have ne : i ≠ j := by
      intro e
      subst j
      exact quarter_ne (s i) eq.symm
    apply norm_eq_zero.mp
    unfold term
    rw [quarter_norm]
    have hz : F (B d ∘ update s i (quarter (s i))) = 0 := by
      apply F.map_eq_zero_of_eq _ _ ne
      simp [Function.comp,update_of_ne ne.symm,eq]
    rw [hz,norm_zero]
  have estimate : ‖lam‖ * ‖F (B d ∘ s)‖ ≤ (S.card : ℝ) * ‖F (B d ∘ s)‖ := by
    rw [← norm_mul, ← eval]
    apply (norm_sum_le S term).trans
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro i _
    unfold term
    rw [quarter_norm]
    exact max _ (Finset.mem_univ _)
  have le := le_of_mul_le_mul_right estimate pos
  exact (add_le_add_left le _).trans (by exact_mod_cast count)

end
end Route04.Weight

end

/- H3Infinitesimal -/
section
/-!
## Detecting the bidegree from the official circle condition

Real multilinearity extends the circle law to all nonzero complex scalars.
Differentiate at zero along t ↦ 1 + t I, which never meets zero. No choice
of a complexified exterior algebra or Hodge decomposition is needed.
-/
namespace Route04.Weight
open scoped BigOperators
open Complex Function
noncomputable section

variable {d r a b : ℕ}

def Character (F : Alt d r) (a b : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin r → CSpace d,
    F (fun i => z • v i) = (z ^ a * (star z) ^ b) * F v

lemma beyond_circle {F : Alt d r} (char : Character F a b) (degree : a+b = r)
    (z : ℂ) (nz : z ≠ 0) (v : Fin r → CSpace d) :
    F (fun i => z • v i) = (z^a * (star z)^b) * F v := by
  obtain ⟨c,w,hw,rfl⟩ : ∃ (c : ℝ) (w : ℂ), ‖w‖ = 1 ∧ c • w = z := by
    refine ⟨‖z‖,‖z‖⁻¹ • z,?_,smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) z⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  have h := F.map_smul_univ (fun _ => c) (fun i => w • v i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,char w hw] at h
  simp_rw [smul_assoc]
  have hc : c ^ r = c ^ a * c ^ b := by rw [← degree,pow_add]
  rw [h,star_smul,star_trivial c,Complex.real_smul,Complex.real_smul,Complex.real_smul,
      hc,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,mul_pow,mul_pow]
  ring

def ray (t : ℝ) : ℂ := 1 + t • I

lemma ray_nonzero (t : ℝ) : ray t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp [ray,Complex.real_smul] at e

lemma ray_deriv : HasDerivAt ray I 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const I).const_add 1
  rw [one_smul] at h
  exact h

lemma conj_ray_deriv : HasDerivAt (fun t => star (ray t)) (-I) (0 : ℝ) := by
  simpa [ray,star_smul,Complex.star_def] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const (-I)).const_add 1

theorem infinitesimal {F : Alt d r} (char : Character F a b) (degree : a+b = r)
    (v : Fin r → CSpace d) :
    ∑ i, F (update v i (I • v i)) = ((a : ℂ) - (b : ℂ)) * I * F v := by
  have base : ray 0 = 1 := by simp [ray]
  have lhs := (F.hasFDerivAt _).comp_hasDerivAt (0 : ℝ) (ray_deriv.smul_const v)
  have rhs := ((ray_deriv.pow a).mul (conj_ray_deriv.pow b)).mul_const (F v)
  have eq : F ∘ (fun t => ray t • v) =
      fun t => ((ray t)^a * (star (ray t))^b) * F v :=
    funext fun t => beyond_circle char degree _ (ray_nonzero t) v
  rw [eq] at lhs
  have ee := lhs.unique rhs
  simp only [ContinuousMultilinearMap.linearDeriv_apply,Pi.pow_apply,
    base,one_smul,star_one,one_pow,mul_one,one_mul,Pi.smul_apply] at ee
  exact ee.trans (by ring)

theorem allowable {F : Alt d r} (hf : F ≠ 0) (char : Character F a b)
    (degree : a+b = r) : a ≤ d ∧ b ≤ d := by
  have h := weight_bound hf _ (infinitesimal char degree)
  rw [norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← degree,Nat.cast_add] at h
  have la := le_abs_self ((a : ℝ) - b)
  have lb := neg_le_abs ((a : ℝ) - b)
  constructor
  · have : (a : ℝ) ≤ d := by linarith
    exact_mod_cast this
  · have : (b : ℝ) ≤ d := by linarith
    exact_mod_cast this

end
end Route04.Weight

end

/- H3Conjugate -/
section
/-!
## Complex conjugation on ambient real differential forms

Postcompose an alternating form by the continuous real-linear map of
complex conjugation. This commutes with the exterior derivative.
-/
namespace Route04
open scoped BigOperators
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}

abbrev Forms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  E → E [⋀^Fin r]→L[ℝ] ℂ

def conjOperator (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :
    (E [⋀^Fin r]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin r]→L[ℝ] ℂ) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin r)
    Complex.conjCLE.toContinuousLinearMap

def conjForm (ω : Forms E r) : Forms E r := (conjOperator E r) ∘ ω

lemma ext_conjForm {ω : Forms E r} {x : E} (h : DifferentiableAt ℝ ω x)
    (v : Fin (r+1) → E) :
    extDeriv (conjForm ω) x v = star (extDeriv ω x v) := by
  unfold extDeriv conjForm
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,star_sum,
      fderiv_comp x (conjOperator E r).differentiableAt h,
      ContinuousLinearMap.fderiv]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul,star_trivial]
  rfl

end
end Route04

end

/- H3Pure -/
section
/-!
## Operations on pure forms with prescribed tangent data

The set of tangent pairs below will consist of *every* holomorphic lift
from the official definition, including nonimmersive ones.
-/
namespace Route04
open Weight
open scoped BigOperators
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d r a b : ℕ}

abbrev TangentData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :=
  Set (E × (CSpace d →L[ℝ] E))

def IsPure (T : TangentData E d) (a b : ℕ) (ω : Forms E r) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j ω) ∧ ∀ p ∈ T,
    (∀ v : Fin (r+1) → CSpace d, extDeriv ω p.1 (fun i => p.2 (v i)) = 0) ∧
    Character ((ω p.1).compContinuousLinearMap p.2) a b

variable {T : TangentData E d} {ω η : Forms E r}

lemma IsPure.outside (h : IsPure T a b ω) (degree : a+b = r) (out : d < a ∨ d < b)
    (p) (hp : p ∈ T) (v : Fin r → CSpace d) :
    ω p.1 (fun i => p.2 (v i)) = 0 := by
  have h0 : (ω p.1).compContinuousLinearMap p.2 = 0 := by
    by_contra ne
    obtain ⟨ha,hb⟩ := allowable ne (h.2 p hp).2 degree
    omega
  change (ω p.1).compContinuousLinearMap p.2 v = 0
  rw [h0]
  rfl

end
end Route04

end

noncomputable section
namespace Route04
section
open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped Classical BigOperators ComplexConjugate
variable {n d k j a b : ℕ}
/- H3PeriodOps -/
/-!
## The official test family and its integrals

The witness for every tangent pair includes an actual HolLiftInto. No
immersion or chart assumption is added. The linearity argument works for
every simplex, since simplexExtension chooses zero off smooth simplices.
-/
def tangentData (X : Set (HSpace n)) (d : ℕ) : TangentData (HSpace n) d :=
  {p | ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g ∧ ∃ u ∈ U,
      (projPt (g u),fderiv ℝ (fun t => projPt (g t)) u) = p}

lemma off_iff {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)} :
    OffDiagonalTest X d k ω ↔
      ∃ a b, a + b = 2*k ∧ a ≠ b ∧ IsPure (tangentData X d) a b ω := by
  constructor
  · rintro ⟨sm,a,b,eq,ne,h⟩
    refine ⟨a,b,eq,ne,sm,?_⟩
    rintro _ ⟨U,g,hg,u,hu,rfl⟩
    exact h U g hg u hu
  · rintro ⟨a,b,eq,ne,sm,h⟩
    refine ⟨sm,a,b,eq,ne,?_⟩
    intro U g hg u hu
    exact h _ ⟨U,g,hg,u,hu,rfl⟩

def sampleValue (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n)) (x : Param j) :=
  ω (simplexExtension s x) (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1 : ℝ)))

lemma sample_integrable (s : Simplex j (HSpace n)) {ω : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) :
    IntegrableOn (sampleValue ω s) (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  have hg : ContDiff ℝ 2 (simplexExtension s) := by
    unfold simplexExtension
    split
    · rename_i h
      exact h.choose_spec.1 2
    · exact contDiff_const
  have ht := hg.continuous_fderiv (by decide)
  have dv (i : Fin j) : Continuous (fun x => fderiv ℝ (simplexExtension s) x
      (Pi.single i (1 : ℝ))) := ht.clm_apply continuous_const
  have cont : Continuous (sampleValue ω s) :=
    (hw.continuous.comp hg.continuous).eval (continuous_pi dv)
  have sub : OMA.S_wp_hodge_conjecture.stdSimplex j ⊆ Set.Icc (0 : Param j) (fun _ => 1) := by
    intro x hx
    exact ⟨hx.1,fun i => (Finset.single_le_sum (fun l _ => hx.1 l) (Finset.mem_univ i)).trans hx.2⟩
  exact (cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set sub

lemma simplex_mix (s : Simplex j (HSpace n)) {ω η : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) (he : ContDiff ℝ 1 η) (c : ℝ) :
    simplexPeriod (ω + c • η) s = simplexPeriod ω s + c • simplexPeriod η s := by
  let μ := volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex j)
  change (∫ t, sampleValue ω s t + c • sampleValue η s t ∂μ) =
    (∫ t, sampleValue ω s t ∂μ) + c • (∫ t, sampleValue η s t ∂μ)
  have i : Integrable (sampleValue ω s) μ := sample_integrable s hw
  have j' : Integrable (fun t => c • sampleValue η s t) μ :=
    (sample_integrable s he).smul c
  rw [integral_add i j',integral_smul]

lemma period_mix {ω η : AmbientForm (HSpace n) j}
    (hw : ContDiff ℝ 1 ω) (he : ContDiff ℝ 1 η) (c : ℝ) (u : Chain j (HSpace n)) :
    period (ω + c • η) u = period ω u + c • period η u := by
  unfold period Finsupp.sum
  rw [Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [simplex_mix s hw he c,Complex.real_smul,Complex.real_smul]
  ring

lemma simplex_conj (s : Simplex j (HSpace n)) (ω : AmbientForm (HSpace n) j) :
    simplexPeriod (conjForm ω) s = star (simplexPeriod ω s) := by
  exact integral_conj (f := sampleValue ω s)

lemma period_conj (ω : AmbientForm (HSpace n) j) (u : Chain j (HSpace n)) :
    period (conjForm ω) u = star (period ω u) := by
  unfold period Finsupp.sum
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [simplex_conj,star_mul']
  simp
end
section
open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GeometricExtension
open scoped Classical BigOperators Topology
variable {n d k j a b : ℕ} {X : Set (HSpace n)}
/- H3Chart -/
/-!
## Actual chart tangents from one derivative

The inverse in SmoothProj is only continuous on X ∩ V. Apply Mathlib's
HasFDerivAt.of_comp_of_leftInverse to the continuous chart coordinates
of the simplex. No smooth inverse, manifold instance, tubular neighborhood
or regularity of chart derivatives away from the point is needed.
The elementary localization and barycentric-coordinate substitution use
@William7743's SimplexStokes.tangent_lift and simplex_compute constructions.
-/
lemma tangent_once {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hx : SmoothProj n d X) {g : A → HSpace n} {x : A}
    (hg : DifferentiableAt ℝ g x) (inside : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ p ∈ tangentData X d, p.1 = g x ∧ ∃ L : A →L[ℝ] HChartSpace d,
      fderiv ℝ g x = p.2.comp L := by
  obtain ⟨U,V,z,h,hl,ho,hv,eq,cont,left,inj⟩ := hx.2.2 _ inside.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := inside.and (hg.continuousAt (ho.mem_nhds hv))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,e⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl,← e,left u hu]
    rw [ev]
    exact ⟨hu,e⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have cv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have dz : DifferentiableAt ℝ z (v x) :=
    ((hl.2.1 (v x) hp).differentiableAt (hl.1.mem_nhds hp)).restrictScalars ℝ
  have df : DifferentiableAt ℝ F (v x) :=
    ((contDiffAt_projPt (hl.2.2 (v x) hp).1 1).differentiableAt one_ne_zero).comp _ dz
  let D := fderiv ℝ F (v x)
  obtain ⟨l,el⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj _ hp))
  let L : HSpace n →L[ℝ] HChartSpace d := ⟨l, l.continuous_of_finiteDimensional⟩
  have back : Function.LeftInverse L D := fun w => LinearMap.congr_fun el w
  have dv := HasFDerivAt.of_comp_of_leftInverse cv df.hasFDerivAt hg.hasFDerivAt he back
  refine ⟨(F (v x),D),⟨U,z,hl,v x,hp,rfl⟩,he.eq_of_nhds,L.comp (fderiv ℝ g x),?_⟩
  exact ((df.hasFDerivAt.comp x dv).congr_of_eventuallyEq he.symm).fderiv

lemma outside_simplex (hx : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) j} (hw : IsPure (tangentData X d) a b ω)
    (deg : a+b = j) (out : d < a ∨ d < b) {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (hin : ∀ t, s t ∈ X) : simplexPeriod ω s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute ω s g hg he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := j)] with x hxi
  have into : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hy
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, y i) y, fun i => Fin.cases (sub_nonneg.mpr hy.2)
        (fun i => hy.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = y := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, y i) y i
    have et := he t
    rw [e] at et
    rw [et]
    exact hin t
  obtain ⟨p,hp,e,L,l⟩ := tangent_once hx ((hg 1).differentiable one_ne_zero x) into
  rw [← e,l]
  exact hw.outside deg out p hp (fun i => L (Pi.single i (1:ℝ)))

lemma outside_period (hx : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) j} (hw : IsPure (tangentData X d) a b ω)
    (deg : a+b = j) (out : d < a ∨ d < b) (c : Chain j (HSpace n))
    (ic : ChainIn X c) (sc : IsSmoothChain c) : period ω c = 0 := by
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hs
  have ne := Finsupp.mem_support_iff.mp hs
  dsimp only
  rw [outside_simplex hx hw deg out (sc s ne) (ic s ne),mul_zero]
end
section
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {n d k j a b : ℕ} {X : Set (HSpace n)}
/- H3Canonical -/
/-!
## At most one test per permitted unordered off-diagonal type

The only topological inputs in this module are explicitly quantified:
finite Betti numbers, and descent across arbitrary continuous fillings.
No vanishing on small supports is needed. H3ClosedInputs supplies both inputs.
The statement of ShortRank is adapted from @Falcury's original H3.
-/
def smoothCycles (X : Set (HSpace n)) (k : ℕ) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}

lemma smoothCycles_iff {c : Chain (2*k) (HSpace n)} :
    c ∈ smoothCycles X k ↔ ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  obtain ⟨S,mem⟩ := smooth_space n (2*k) X
  have sub : smoothCycles X k ≤ S := Submodule.span_le.mpr (fun y hy => (mem y).mpr hy)
  exact ⟨fun h => (mem c).mp (sub h),fun h => Submodule.subset_span h⟩
end
section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n d k : ℕ} {X : Set (HSpace n)}
/- H3Ends -/
/-!
## Removing both endpoints in every dimension

The support of a degree-zero chain is contained in finitely many projective
points. In top degree the countable-chart argument supplies d+1 hyperplanes.
We prove both statements directly in the official support-and-filling model
and remove the corresponding rank hypotheses. No Stokes assumption.
-/
/-- Projective union argument from @zxcipo753, common_projection, R3. -/
lemma alg_union {Y Z : Set (HSpace n)} (hy : ProjAlg n Y) (hz : ProjAlg n Z) :
    ProjAlg n (Y ∪ Z) := by
  · obtain ⟨A, hA, a⟩ := hy
    obtain ⟨B, hB, b⟩ := hz
    refine ⟨Set.image2 (· * ·) A B, ?_, ?_⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hA u hu
      obtain ⟨j, hj⟩ := hB v hv
      exact ⟨i+j, hi.mul hj⟩
    intro x
    rw [Set.mem_union, a, b]
    constructor
    · rintro (⟨z, hn, e, h⟩ | ⟨z, hn, e, h⟩)
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, hu, v, _, rfl⟩
        rw [map_mul, h u hu, zero_mul]
      · refine ⟨z, hn, e, ?_⟩
        rintro _ ⟨u, _, v, hv, rfl⟩
        rw [map_mul, h v hv, mul_zero]
    · rintro ⟨z, hn, e, h⟩
      by_cases ha : ∀ u ∈ A, MvPolynomial.eval z u = 0
      · exact .inl ⟨z, hn, e, ha⟩
      push Not at ha
      obtain ⟨u, hu, hne⟩ := ha
      refine .inr ⟨z, hn, e, fun v hv => ?_⟩
      have hprod := h (u*v) ⟨u, hu, v, hv, rfl⟩
      rw [map_mul] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left hne

lemma point_rep (h : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨z,hz,ez,_⟩ := (e x).mp hx
  exact ⟨z,hz,ez⟩

lemma alg_finite (h : ProjAlg n X) (T : Finset (HSpace n)) (sub : (T : Set _) ⊆ X) :
    ProjAlg n (T : Set _) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{1},?_,?_⟩
    · intro f hf
      obtain rfl := Set.mem_singleton_iff.mp hf
      exact ⟨0,MvPolynomial.isHomogeneous_one _ _⟩
    · intro x
      simp
  | @insert a T ha ih =>
    have hx : a ∈ X := sub (Finset.mem_insert_self _ _)
    have tx : (T : Set _) ⊆ X := fun _ ht => sub (Finset.mem_insert_of_mem ht)
    obtain ⟨z,nz,e⟩ := point_rep h hx
    rw [Finset.coe_insert,← Set.singleton_union]
    apply alg_union _ (ih tx)
    rw [← e]
    exact projAlg_singleton nz

lemma small_finite (h : ProjAlg n X) (T : Finset (HSpace n)) (sub : (T : Set _) ⊆ X) :
    SmallSupport n 0 (T : Set _) := by
  have alg := alg_finite h T sub
  choose z nz e using (fun p : T => point_rep alg p.property)
  have dense : Dense (GoodRows (T : Set (HSpace n)) 0) := by
    apply dense_by_charts (d := 0) (fun _ : T => univ) (fun p _ => z p)
    · intro p
      exact ⟨isOpen_univ,differentiableOn_const _,fun _ _ => ⟨nz p,by rw [e]; exact p.property⟩⟩
    · intro p hp
      exact ⟨⟨p,hp⟩,0,mem_univ _,e _⟩
  exact ⟨alg,dense.nonempty⟩
end
end Route04
end

noncomputable section
namespace Route04.Projection
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n d r : ℕ} {X : Set (HSpace n)} {L : Rows n r}
/- H3FiniteEvery -/
/-!
## Every base-point-free linear map has finite fibres

A support of dimension zero admits some finite projection to the
one-point projective space.  Pulling back a single point now suffices
for an arbitrary projection, without any genericity assumption.
-/
lemma space_alg (n : ℕ) : ProjAlg n (space n) := by
  refine ⟨∅,by simp,?_⟩
  intro x
  simp [space]

lemma unique_zero {z : Vec 0} (nz : z ≠ 0) : projPt z = projPt (1 : Vec 0) := by
  have un (i : Fin (0+1)) : i = 0 := Fin.ext (by omega)
  have h : z 0 ≠ 0 := by
    intro eq
    apply nz
    funext i
    rw [un i,eq,Pi.zero_apply]
  have e : z = z 0 • (1 : Vec 0) := by
    funext i
    simp [un i]
  exact (congrArg projPt e).trans (projPt_smul _ h)

lemma finite_of_zero (small : SmallSupport n 0 X) : X.Finite := by
  obtain ⟨L,ok,fin⟩ := finite_system small
  apply (finite_fibre small.1 ok fin (projPt (1 : Vec 0))).subset
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation small.1 hx
  exact ⟨hx,(project_point L nz).trans (unique_zero (ok _ nz hx))⟩

theorem zero_iff : SmallSupport n 0 X ↔ X ⊆ space n ∧ X.Finite := by
  refine ⟨fun h => ⟨fun _ hx => representation h.1 hx,finite_of_zero h⟩,?_⟩
  rintro ⟨sub,fin⟩
  exact fin.coe_toFinset ▸ small_finite (space_alg n) fin.toFinset (by simpa using sub)

theorem NoBase.finite (ok : NoBase X L) (ax : ProjAlg n X) (y : HSpace r) :
    {x ∈ X | project L x = y}.Finite := by
  by_cases hy : y ∈ space r
  · have point := zero_iff.mpr ⟨singleton_subset_iff.mpr hy,Set.finite_singleton y⟩
    exact finite_of_zero (small_inside ax ok point)
  apply Set.finite_empty.subset
  rintro _ ⟨hx,rfl⟩
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  exact (hy ⟨_,ok _ nz hx,(project_point L nz).symm⟩).elim
end Route04.Projection
end

noncomputable section
namespace Route04.Moving
section
open OMA.S_wp_hodge_conjecture Incidence Set
open scoped Classical BigOperators
variable {n k : ℕ}
/- H3Avoid -/
/-!
## Projecting a smooth rational 2k-chain without base points

Every nonzero column of a rank-one projector is a homogeneous lift.
All such column maps, over all simplices of the chain, are covered by
finitely many globally differentiable functions of 2k real variables.
A dense set of systems of k+1 linear forms avoids their common zero.
-/
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end
section
open OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical
variable {n : ℕ}
/- H3MoveMatrix -/
/-!
## Moving projectors using a linear path

The raw matrix is L x L* in entries. On a projective point where L z
is nonzero its trace is positive. Dividing by this trace recovers the
exact registered Hermitian projector without any choice of a local lift.
-/
abbrev End (n : ℕ) := Module.End ℂ (Vec n)
def unitVec (i : Fin (n+1)) : Vec n := Pi.single i 1

lemma vec_expand (z : Vec n) : z = ∑ i, z i • unitVec i := by
  funext j
  simp [unitVec,Finset.sum_apply,Pi.single_apply]

lemma entries (L : End n) (z : Vec n) (a : Fin (n+1)) :
    (∑ i, L (unitVec i) a * z i) = L z a := by
  conv => rhs; rw [vec_expand z,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm])

def path (P : End n) (t : ℝ) : End n :=
  (1 - (t:ℂ)) • LinearMap.id + (t:ℂ) • P

lemma path_apply (P : End n) (t : ℝ) (z : Vec n) :
    path P t z = (1 - (t:ℂ)) • z + (t:ℂ) • P z := rfl

@[simp] lemma path_zero (P : End n) (z : Vec n) : path P 0 z = z := by
  simp [path_apply]

@[simp] lemma path_one (P : End n) (z : Vec n) : path P 1 z = P z := by
  simp [path_apply]

def raw (L : End n) (x : HSpace n) : HSpace n :=
  fun a => ∑ i, ∑ j, L (unitVec i) a.1 * star (L (unitVec j) a.2) * x (i,j)

def tr (x : HSpace n) : ℂ := ∑ i, x (i,i)

def norm2 (z : Vec n) : ℂ := ∑ i, z i * star (z i)

def motion (P : End n) (p : ℝ × HSpace n) : HSpace n :=
  let y := raw (path P p.1) p.2
  fun a => y a / tr y

lemma raw_point (L : End n) (z : Vec n) (a : Fin (n+1) × Fin (n+1)) :
    raw L (projPt z) a = L z a.1 * star (L z a.2) / norm2 z := by
  unfold raw projPt norm2
  rw [← entries L z a.1,← entries L z a.2,star_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul']
  ring

lemma tr_raw (L : End n) (z : Vec n) :
    tr (raw L (projPt z)) = norm2 (L z) / norm2 z := by
  unfold tr
  simp_rw [raw_point]
  rw [← Finset.sum_div]
  rfl

lemma motion_point (P : End n) (t : ℝ) {z : Vec n} (nz : z ≠ 0) :
    motion P (t,projPt z) = projPt (path P t z) := by
  funext a
  unfold motion
  dsimp only
  rw [raw_point,tr_raw,div_div_div_cancel_right₀ (show norm2 z ≠ 0 from normSum_ne_zero' nz)]
  rfl

lemma raw_continuous (P : End n) (a : Fin (n+1) × Fin (n+1)) :
    Continuous (fun p : ℝ × HSpace n => raw (path P p.1) p.2 a) := by
  simp only [raw,path_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma motion_at (P : End n) (t : ℝ) {z : Vec n} (nz : z ≠ 0) (ne : path P t z ≠ 0) :
    ContinuousAt (motion P) (t,projPt z) := by
  have c : Continuous (fun p : ℝ × HSpace n => tr (raw (path P p.1) p.2)) :=
    continuous_finsetSum _ fun i _ => raw_continuous P (i,i)
  have nt : tr (raw (path P t) (projPt z)) ≠ 0 := by
    rw [tr_raw]
    exact div_ne_zero (normSum_ne_zero' ne) (normSum_ne_zero' nz)
  apply continuousAt_pi.mpr
  intro a
  exact (raw_continuous P a).continuousAt.div c.continuousAt nt
end
end Route04.Moving
end

noncomputable section
namespace Route04.Tube
open OMA.S_wp_hodge_conjecture Set Moving Metric
open scoped Classical BigOperators Topology
variable {n d : ℕ} {X : Set (HSpace n)}
/- H3Tube -/
/-!
## Ambient extensions of local projective contractions

Every point of a smooth projective set has a closed neighbourhood on
which a contraction to the centre is defined. Extend its displacement
to the entire ambient matrix space. Subtracting the displacement at
time zero ensures exact stationarity for time zero even off the chart.
-/
lemma continuous_projective (n : ℕ) :
    ContinuousOn (projPt (n:=n)) {z : Vec n | z ≠ 0} := by
  apply continuousOn_pi.mpr
  intro a
  apply ContinuousOn.div
  · fun_prop
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_apply j).star).continuousOn
  exact fun z nz => normSum_ne_zero' nz

/-- Compactness via the unit sphere, cf. @scipher888, R3.H2.R1.H1. -/
lemma compact (alg : ProjAlg n X) : IsCompact X := by
  obtain ⟨S,hom,desc⟩ := alg
  let Y := sphere (0 : Vec n) 1 ∩ {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0}
  have cl : IsClosed {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0} := by
    rw [show {z : Vec n | ∀ f ∈ S, MvPolynomial.eval z f = 0} =
      ⋂ f ∈ S, {z | MvPolynomial.eval z f = 0} by ext; simp]
    exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have comp : IsCompact Y := (isCompact_sphere _ _).inter_right cl
  have nz : Y ⊆ {z | z ≠ 0} := by
    rintro z ⟨hz,_⟩ eq
    simp [eq] at hz
  have e : X = projPt '' Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,nz,rfl,hz⟩ := (desc x).mp hx
      let a := ((‖z‖⁻¹:ℝ):ℂ)
      have na : a ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr nz))
      refine ⟨a • z,⟨?_,?_⟩,projPt_smul _ na⟩
      · simp [a,norm_smul,norm_ne_zero_iff.mpr nz]
      intro f hf
      obtain ⟨j,hj⟩ := hom f hf
      rw [Segre.eval_scale hj,hz _ hf,mul_zero]
    rintro ⟨z,hz,rfl⟩
    exact (desc _).mpr ⟨z,nz hz,rfl,hz.2⟩
  rw [e]
  exact comp.image_of_continuousOn ((continuous_projective _).mono nz)
end Route04.Tube
end

noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N : ℕ}
/- H3BiTensor -/
/-!
## Segre products with two different ambient dimensions

All coordinates, projections and matrix identities use the projectors
from the problem statement. The two ambient dimensions are independent.
-/
abbrev Index (n m N : ℕ) := Fin (N+1) ≃ Fin (n+1) × Fin (m+1)
end Route04.Bi
end

noncomputable section
namespace Route04.Segre
section
open OMA.S_wp_hodge_conjecture GeometricExtension Set Filter
open scoped Classical Topology BigOperators
variable {n N m d D : ℕ} {X : Set (HSpace n)}
/- H3ProductChart -/
/-!
## Holomorphic product chart and its injective derivative

Recover each factor by the ambient partial trace. This simultaneously
constructs the continuous inverse and proves immersivity by differentiating
the projection identity. There is no appeal to Kunneth or a product
assumption for the registered model.
-/
abbrev Combined (m d : ℕ) := HChartSpace ((m+1)*d)

def split (m d : ℕ) : Combined m d ≃L[ℂ] (Slot m → HChartSpace d) :=
  (LinearEquiv.ofFinrankEq (R := ℂ) (M := Combined m d) (M' := Slot m → HChartSpace d)
    (by simp [Combined,HChartSpace,Slot,Module.finrank_pi_fintype])).toContinuousLinearEquiv

def part (d : ℕ) (i : Slot m) : Combined m d →L[ℂ] HChartSpace d :=
  (ContinuousLinearMap.proj i).comp (split m d).toContinuousLinearMap

def combinedOpen (m : ℕ) (U : Slot m → Set (HChartSpace d)) : Set (Combined m d) :=
  ⋂ i : Slot m, part d i ⁻¹' U i

def combinedLift (e : Label n m N) (g : Slot m → HChartSpace d → Row n ℂ)
    (x : Combined m d) := rowProd e (fun i => g i (part d i x))

lemma hol_prod {f : Slot m → Combined m d → ℂ} {S : Set (Combined m d)}
    (diff : ∀ i, DifferentiableOn ℂ (f i) S) (t : Finset (Slot m)) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ t, f i x) S := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (diff i).mul ih

lemma combined_hol (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i)) :
    HolLiftInto (power e X) (combinedOpen m U) (combinedLift e g) := by
  refine ⟨isOpen_iInter_of_finite fun i => (hol i).1.preimage (part d i).continuous,?_,?_⟩
  · apply differentiableOn_pi.mpr
    intro a
    refine hol_prod (S := combinedOpen m U) (f := fun i x => g i (part d i x) (e a i)) ?_ Finset.univ
    intro i
    apply (differentiableOn_pi.mp (hol i).2.1 _).comp (part d i).differentiable.differentiableOn
    exact fun _ hu => mem_iInter.mp hu i
  intro u hu
  have data (i : Slot m) := (hol i).2.2 _ (show part d i u ∈ U i from mem_iInter.mp hu i)
  exact ⟨nz_row e _ (fun i => (data i).1),_,data,(line_product e _).symm⟩

lemma project_combined (e : Label n m N) (i : Slot m) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {x : Combined m d} (hx : x ∈ combinedOpen m U) :
    project e i (projPt (combinedLift e g x)) = projPt (g i (part d i x)) := by
  let z := fun t => g t (part d t x)
  have eq : projPt (combinedLift e g x) = matProd e (fun t => projPt (z t)) :=
    line_product e z
  rw [eq]
  exact trace_product e i _ (fun t =>
    trace_point ((hol t).2.2 _ (show part d t x ∈ U t from mem_iInter.mp hx t)).1)

lemma project_diff (e : Label n m N) (i : Slot m) : Differentiable ℝ (project e i) := by
  intro x
  apply differentiableAt_pi.mpr
  intro a
  change DifferentiableAt ℝ (fun y : HSpace N =>
    ∑ b : Fin m → Fin (n+1), y (slice e i b a.1,slice e i b a.2)) x
  apply DifferentiableAt.fun_sum
  intro b _
  fun_prop

lemma hol_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Row n ℂ}
    (h : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) x :=
  ((contDiffAt_projPt (h.2.2 x hx).1 1).differentiableAt one_ne_zero).comp x
    ((h.2.1.differentiableAt (h.1.mem_nhds hx)).restrictScalars ℝ)

lemma combined_immersive (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    (imm : ∀ i, ∀ u ∈ U i, Function.Injective (fderiv ℝ (fun t => projPt (g i t)) u))
    (x : Combined m d) (hx : x ∈ combinedOpen m U) :
    Function.Injective (fderiv ℝ (fun t => projPt (combinedLift e g t)) x) := by
  have hg := combined_hol e hol
  intro v w eq
  apply (split m d).injective
  funext i
  have ui : part d i x ∈ U i := mem_iInter.mp hx i
  apply imm i _ ui
  let F := fun t => projPt (combinedLift e g t)
  let P := (part d i).restrictScalars ℝ
  have localEq : (project e i ∘ F) =ᶠ[𝓝 x] ((fun t => projPt (g i t)) ∘ P) := by
    filter_upwards [hg.1.mem_nhds hx] with y hy
    exact project_combined e i hol hy
  have de := localEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (project_diff e i _) (hol_differentiable hg hx),
    fderiv_comp (f := P) x (hol_differentiable (hol i) ui) P.differentiableAt,
    ContinuousLinearMap.fderiv] at de
  have same := congrArg (fderiv ℝ (project e i) (F x)) eq
  exact (DFunLike.congr_fun de v).symm.trans (same.trans (DFunLike.congr_fun de w))
end
section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n N m d : ℕ} {X : Set (HSpace n)}
/- H3Product -/
/-! Assembly of the product charts in the original `SmoothProj` predicate. -/
lemma reconstruct (e : Label n m N) {y : HSpace N} (hy : y ∈ power e X) :
    matProd e (fun i => project e i y) = y := by
  obtain ⟨z,hz,rfl⟩ := hy
  have h (i : Slot m) : project e i (matProd e (fun j => projPt (z j))) = projPt (z i) :=
    trace_product e i _ (fun j => trace_point (hz j).1)
  simp_rw [h]

def rowOpen (e : Label n m N) (V : Slot m → Set (HSpace n)) : Set (HSpace N) :=
  ⋂ i, project e i ⁻¹' V i

lemma chart_image (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {V : Slot m → Set (HSpace n)}
    (eq : ∀ i, (fun t => projPt (g i t)) '' U i = X ∩ V i) :
    (fun t => projPt (combinedLift e g t)) '' combinedOpen m U = power e X ∩ rowOpen e V := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨((combined_hol e hol).2.2 x hx).2,mem_iInter.mpr ?_⟩
    intro i
    change project e i _ ∈ V i
    rw [project_combined e i hol hx]
    have h : projPt (g i (part d i x)) ∈ X ∩ V i := by
      rw [← eq]
      exact ⟨_,mem_iInter.mp hx i,rfl⟩
    exact h.2
  rintro ⟨hy,hv⟩
  have pre (i : Slot m) : ∃ t ∈ U i, projPt (g i t) = project e i y := by
    have h : project e i y ∈ X ∩ V i := ⟨project_power e i X hy,mem_iInter.mp hv i⟩
    rwa [← eq] at h
  choose t ht et using pre
  let x := (split m d).symm t
  have part_x (i : Slot m) : part d i x = t i :=
    congrFun ((split m d).apply_symm_apply t) i
  refine ⟨x,mem_iInter.mpr (fun i => ?_),?_⟩
  · change part d i x ∈ U i
    rw [part_x]; exact ht i
  · have form : projPt (combinedLift e g x) =
        matProd e (fun i => projPt (g i (part d i x))) := line_product e _
    change projPt (combinedLift e g x) = y
    rw [form]
    simp_rw [part_x,et]
    exact reconstruct e hy

def combinedInverse (e : Label n m N) (h : Slot m → HSpace n → HChartSpace d)
    (y : HSpace N) : Combined m d :=
  (split m d).symm (fun i => h i (project e i y))

lemma inverse_continuous (e : Label n m N)
    {V : Slot m → Set (HSpace n)} {h : Slot m → HSpace n → HChartSpace d}
    (cont : ∀ i, ContinuousOn (h i) (X ∩ V i)) :
    ContinuousOn (combinedInverse e h) (power e X ∩ rowOpen e V) := by
  apply (split m d).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply (cont i).comp (project e i).continuous.continuousOn
  exact fun y hy => ⟨project_power e i X hy.1,mem_iInter.mp hy.2 i⟩

lemma inverse_left (e : Label n m N) {U : Slot m → Set (HChartSpace d)}
    {g : Slot m → HChartSpace d → Row n ℂ} (hol : ∀ i, HolLiftInto X (U i) (g i))
    {h : Slot m → HSpace n → HChartSpace d}
    (left : ∀ i, ∀ u ∈ U i, h i (projPt (g i u)) = u)
    (x : Combined m d) (hx : x ∈ combinedOpen m U) :
    combinedInverse e h (projPt (combinedLift e g x)) = x := by
  apply (split m d).injective
  rw [combinedInverse,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  rw [project_combined e i hol hx]
  exact left i _ (mem_iInter.mp hx i)

theorem smooth_power (e : Label n m N) (hx : SmoothProj n d X) :
    SmoothProj N ((m+1)*d) (power e X) := by
  refine ⟨power_alg e hx.1,connected_power e hx.1 hx.2.1,?_⟩
  intro y hy
  choose U V g h data using fun i => hx.2.2 _ (project_power e i X hy)
  have hol (i : Slot m) := (data i).1
  refine ⟨combinedOpen m U,rowOpen e V,combinedLift e g,combinedInverse e h,combined_hol e hol,
    isOpen_iInter_of_finite fun i => (data i).2.1.preimage (project e i).continuous,
    mem_iInter.mpr (fun i => (data i).2.2.1),chart_image e hol (fun i => (data i).2.2.2.1),
    inverse_continuous e (fun i => (data i).2.2.2.2.1),
    inverse_left e hol (fun i => (data i).2.2.2.2.2.1),
    combined_immersive e hol (fun i => (data i).2.2.2.2.2.2)⟩
end
end Route04.Segre
end

noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N d r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
variable (e : Index n m N) {U : Set (HChartSpace d)} {V : Set (HChartSpace r)}
    {g : HChartSpace d → Vec n} {h : HChartSpace r → Vec m}
    {W : Set (HSpace n)} {T : Set (HSpace m)}
    {f : HSpace n → HChartSpace d} {l : HSpace m → HChartSpace r}
/- H3PairSmooth -/
theorem smooth_point {x : HSpace n} (alg : ProjAlg n X) (hx : x ∈ X) :
    SmoothProj n 0 {x} := by
  obtain ⟨u,nu,rfl⟩ := rep_of_mem alg hx
  refine ⟨projAlg_singleton nu,isConnected_singleton,?_⟩
  intro y _
  refine ⟨univ,univ,fun _ => u,fun _ => 0,⟨isOpen_univ,differentiableOn_const _,
    fun _ _ => ⟨nu,rfl⟩⟩,isOpen_univ,mem_univ _,?_,continuousOn_const,
    fun _ _ => Subsingleton.elim _ _,fun _ _ => Function.injective_of_subsingleton _⟩
  simp
end Route04.Bi
end

noncomputable section
namespace Route04.Prism
section
open scoped BigOperators
variable {j : ℕ}
/- H3PrismIndices -/
/-!
## An elementary signed prism

On the ith simplex duplicate vertex i. Its two middle faces differ by
the time switch at that vertex. Every other face corresponds to one
simplex of one side prism. The side permutation is an involution.
-/
def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1
def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1
def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]

variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end
section
open OMA.S_wp_hodge_conjecture
section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}
/- H3PrismPath -/
/-!
## A prism on the actual set of allowed simplices

We require continuity only along the permitted range. This covers a
rational projective contraction with a base locus disjoint from the chain.
-/
structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x

variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
private lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,if_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
end
section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)
/- H3PrismChain -/
/-!
## A supported singular homotopy formula

Simplices outside the domain receive arbitrary zero images. Faces of
each allowed simplex stay in the domain, so the formula on chains in the
domain is unaffected by that choice.
-/
def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end
section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)
/- H3PrismSupport -/
/-! The projected cycle and the signed filling stay in their respective supports. -/
def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end Route04.Prism
end

noncomputable section
namespace Route04.Transfer
open scoped Classical
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable (U B S : Submodule ℚ V) (T D : Submodule ℚ W)
/- H3Transfer -/
/-!
## Exact content of the unconstrained linear transfer

In PR #327251, R3.H2.R1.H3.R2, condition H3, I and P are arbitrary
rational linear maps on chains. They need not be chain maps or arise
from algebraic correspondences. For the source Hodge span U, boundary
space B and supported space S, put T = target relative Hodge span and
D = target supported space. A supply of independent null cycles in T ∩ D
allows the supported part of the source to be recorded separately.
The remaining obstruction is precisely an injection of defect spaces.
-/
abbrev Image (U B : Submodule ℚ V) := U.map B.mkQ

def read (U B : Submodule ℚ V) : U →ₗ[ℚ] Image U B :=
  (B.mkQ.comp U.subtype).codRestrict _ fun x => ⟨x,x.property,rfl⟩

lemma onto (U B : Submodule ℚ V) : Function.Surjective (read U B) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

def rep (U B : Submodule ℚ V) : Image U B →ₗ[ℚ] U :=
  ((read U B).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (onto U B))).choose

@[simp] lemma read_rep (U B : Submodule ℚ V) (x : Image U B) : read U B (rep U B x) = x :=
  LinearMap.congr_fun ((read U B).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto U B))).choose_spec x

lemma read_zero (U B : Submodule ℚ V) (x : U) : read U B x = 0 ↔ x.val ∈ B := by
  constructor
  · intro e
    exact (Submodule.Quotient.mk_eq_zero B).mp (congrArg Subtype.val e)
  intro h
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero B).mpr h

lemma rep_sub (U B : Submodule ℚ V) (x : U) : (rep U B (read U B x)).val - x.val ∈ B := by
  apply (read_zero U B (rep U B (read U B x) - x)).mp
  rw [map_sub,read_rep,sub_self]
end Route04.Transfer
end
/- H3ThinPeriod -/
section
/-!
## Thin boundaries have zero period against every form

The last-coordinate simplex has a smooth extension whose derivative
kills the first standard basis vector as soon as the degree is at
least two. This is independent of Stokes and of the type of the form.
The subspaces at the end are literal R2/R3 spaces from PR #327251.
-/
noncomputable section
namespace Route04.Thin
open OMA.S_wp_hodge_conjecture Prism Set
open scoped Classical BigOperators
variable {n d k j : ℕ} {X : Set (HSpace n)}
end Route04.Thin

namespace Route04.Transfer
open OMA.S_wp_hodge_conjecture Thin Set
open scoped Classical BigOperators
variable {n d k : ℕ} {X Y : Set (HSpace n)}

def bound (X : Set (HSpace n)) (k : ℕ) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}

def supp (X : Set (HSpace n)) (k : ℕ) :=
  bound X k ⊔ Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}

def hodge (X : Set (HSpace n)) (d k : ℕ) :=
  Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
end Route04.Transfer
end
end

noncomputable section
namespace Route04.Transfer
open OMA.S_wp_hodge_conjecture Set Cardinal
open scoped Classical BigOperators
/- H3Relative -/
/-!
## Audit of the unrestricted transfer in PR #327251, reduction R2

All spaces and quantifiers agree with the declarations in H3R2Source.
There is no finite-dimensionality assumption in the equivalence below.
It compares cardinal ranks, so no infinite rank is coerced to zero.
-/
section Modules
variable {V : Type} [AddCommGroup V] [Module ℚ V]
end Modules

variable {n N d k t : ℕ} {X : Set (HSpace n)} {Y A : Set (HSpace N)}

def sg (n : ℕ) (X : Set (HSpace n)) (r : ℕ) :=
  let N := (n+1)^r-1
  let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
    (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
  {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
    ∀ i j, y (i,j) = ∏ q, x q (a i q,a j q)}

abbrev defect (X : Set (HSpace n)) (d k : ℕ) :=
  Image (hodge X d k) (supp X k)
end Route04.Transfer
end

noncomputable section
namespace Route04
open OMA.S_wp_hodge_conjecture Set Filter GeometricExtension
open scoped BigOperators Classical Topology
variable {n m N d k D : ℕ}
/- H3Analytic -/
/-!
## Analytic transfer to a factor inclusion

A holomorphic lift on one factor gives a lift of the fixed-factor inclusion
by tensoring with constant vectors. Padding the chart restores the dimension
required by OffDiagonalTest, including the exterior derivative clause.
-/
/-- Padding and differentiation adapted from @William7743,
https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/reductions/wp-hodge-conjecture.R3.H2.R3.lean#L2010-L2067 -/
lemma axis_tangent (e : Label n m N) (i : Slot m)
    {X : Set (HSpace n)} (alg : ProjAlg n X) {p : HSpace n} (hp : p ∈ X)
    (le : d ≤ D) (U : Set (HChartSpace d)) (g : HChartSpace d → Row n ℂ)
    (hg : HolLiftInto X U g) (u : HChartSpace d) (hu : u ∈ U) :
    ∃ (V : Set (HChartSpace D)) (h : HChartSpace D → Row N ℂ),
      HolLiftInto (power e X) V h ∧ ∃ w ∈ V, projPt (h w) = axis e p i (projPt (g u)) ∧
        ∃ L : HChartSpace d →ₗ[ℂ] HChartSpace D, ∀ v,
          fderiv ℝ (axis e p i) (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
            fderiv ℝ (fun t => projPt (h t)) w (L v) := by
  have padding {r : ℕ} {d : ℕ} (le : r ≤ d) :
      ∃ (E : HChartSpace r →L[ℂ] HChartSpace d)
        (R : HChartSpace d →L[ℂ] HChartSpace r), ∀ u, R (E u) = u := by
    let R : HChartSpace d →L[ℂ] HChartSpace r :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castLE le)
    let E : HChartSpace r →ₗ[ℂ] HChartSpace d :=
      { toFun := fun u i => if h : i.val < r then u ⟨i.val,h⟩ else 0
        map_add' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi]
        map_smul' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi] }
    refine ⟨E.toContinuousLinearMap,R,?_⟩
    intro u
    funext i
    change (if h : i.val < r then u ⟨i.val,h⟩ else 0) = u i
    simp [i.isLt]

  have diff_proj {m r : ℕ} {Z : Set (HSpace m)} {U : Set (HChartSpace r)}
      {g : HChartSpace r → (Fin (m+1) → ℂ)} (hg : HolLiftInto Z U g)
      {u : HChartSpace r} (hu : u ∈ U) :
      DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    ((contDiffAt_projPt (hg.2.2 _ hu).1 1).differentiableAt one_ne_zero).comp u
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)

  obtain ⟨z,nz,ez⟩ := rep_of_mem alg hp
  let q : HChartSpace d → Row N ℂ := fun t => rowProd e (atSlot z i (g t))
  have hq : HolLiftInto (power e X) U q :=
    hol_axis e i alg nz (by rwa [ez]) hg
  obtain ⟨E,R,re⟩ := padding le
  let h := q ∘ R
  let V := R ⁻¹' U
  have hh : HolLiftInto (power e X) V h :=
    ⟨hq.1.preimage R.continuous,
      hq.2.1.comp R.differentiable.differentiableOn (mapsTo_preimage _ _),
      fun t ht => hq.2.2 _ ht⟩
  have hw : E u ∈ V := by change R (E u) ∈ U; rwa [re]
  have loc : (axis e p i ∘ (fun t => projPt (g t))) =ᶠ[𝓝 u]
      ((fun t => projPt (h t)) ∘ (E.restrictScalars ℝ)) := by
    filter_upwards with t
    change axis e p i (projPt (g t)) = projPt (q (R (E t)))
    rw [re]
    unfold q
    rw [axis_lift,ez]
  refine ⟨V,h,hh,E u,hw,loc.eq_of_nhds.symm,E.toLinearMap,?_⟩
  intro v
  have dx : Differentiable ℝ (axis e p i) := (smooth_axis e p i 1).differentiable (by simp)
  have eq := loc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (dx _) (diff_proj hg hu),
    fderiv_comp (f := (E.restrictScalars ℝ)) u (diff_proj hh hw)
      (E.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv] at eq
  exact DFunLike.congr_fun eq v

lemma axis_test (e : Label n m N) (i : Slot m)
    {X : Set (HSpace n)} (alg : ProjAlg n X) {p : HSpace n} (hp : p ∈ X)
    (le : d ≤ D) (ω : AmbientForm (HSpace N) (2*k)) (hω : OffDiagonalTest (power e X) D k ω) :
    OffDiagonalTest X d k
      (fun x => (ω (axis e p i x)).compContinuousLinearMap (fderiv ℝ (axis e p i) x)) := by
  obtain ⟨sm,a,b,ab,ne,test⟩ := hω
  obtain ⟨sm',test'⟩ := character_pull (k := k) (a := a) (b := b)
    (axis e p i) (smooth_axis e p i) (axis_tangent e i alg hp le) ω ⟨sm,test⟩
  exact ⟨sm',a,b,ab,ne,test'⟩

/-- Chain action is the actual pushforward on finitely supported simplices. -/
def push {s t : ℕ} (j : ℕ) (F : C(HSpace s,HSpace t)) :
    Chain j (HSpace s) →ₗ[ℚ] Chain j (HSpace t) :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace s) => F.comp v)

lemma push_comp_on {s t b j : ℕ} {Z : Set (HSpace s)}
    (F : C(HSpace s,HSpace t)) (G : C(HSpace t,HSpace b)) (H : C(HSpace s,HSpace b))
    (agree : ∀ x ∈ Z, G (F x) = H x) {c : Chain j (HSpace s)} (hc : ChainIn Z c) :
    push j G (push j F c) = push j H c := by
  simp only [push,Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
  apply Finsupp.mapDomain_congr
  intro v hv
  exact ContinuousMap.ext fun u => agree _ (hc v (Finsupp.mem_support_iff.mp hv) u)

lemma push_id {s j : ℕ} (c : Chain j (HSpace s)) :
    push j (ContinuousMap.id (HSpace s)) c = c := by
  change Finsupp.mapDomain id c = c
  exact Finsupp.mapDomain_id

def Good (X : Set (HSpace n)) (d k : ℕ) (c : Chain (2*k) (HSpace n)) : Prop :=
  ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ ω, OffDiagonalTest X d k ω → period ω c = 0

/-- Membership in this linear subspace is equivalent to literal smoothness,
cycle, and period conditions. This does not assume a homological descent. -/
def smoothHodge (X : Set (HSpace n)) (d k : ℕ) : Submodule ℚ (Chain (2*k) (HSpace n)) :=
  Submodule.span ℚ {c | Good X d k c}

lemma lin_period (ω : AmbientForm (HSpace n) k) (c : Chain k (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) c = period ω c := by
  simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]

lemma mem_smoothHodge {X : Set (HSpace n)} {c : Chain (2*k) (HSpace n)} :
    c ∈ smoothHodge X d k ↔ Good X d k c := by
  refine ⟨fun hc => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨S,hS⟩ := smooth_space n (2*k) X
  have sub : smoothHodge X d k ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨iy,sy,zy,_⟩
    exact (hS y).mpr ⟨iy,sy,zy⟩
  obtain ⟨i,s,z⟩ := (hS c).mp (sub hc)
  refine ⟨i,s,z,fun ω hω => ?_⟩
  have van : smoothHodge X d k ≤ LinearMap.ker
      (Finsupp.linearCombination ℚ (simplexPeriod ω)) := by
    apply Submodule.span_le.mpr
    rintro y ⟨_,_,_,periods⟩
    exact LinearMap.mem_ker.mpr ((lin_period _ _).trans (periods _ hω))
  exact (lin_period _ _).symm.trans (LinearMap.mem_ker.mp (van hc))

lemma axis_good (e : Label n m N) (i : Slot m)
    {X : Set (HSpace n)} (alg : ProjAlg n X) {p : HSpace n} (hp : p ∈ X)
    (le : d ≤ D) {c : Chain (2*k) (HSpace n)} (hc : Good X d k c) :
    push (2*k) (axis e p i) c ∈ smoothHodge (power e X) D k := by
  obtain ⟨ic,sc,zc,hc⟩ := hc
  apply mem_smoothHodge.mpr
  refine ⟨chainIn_mono (axis_maps e i alg hp).image_subset (push_in _ ic),
    smooth_push _ (smooth_axis e p i) sc, push_cycle _ zc, ?_⟩
  intro ω hω
  exact (chain_pull _ (smooth_axis e p i) ω c sc).trans (hc _ (axis_test e i alg hp le ω hω))
end Route04
end

noncomputable section
namespace Route04.Transfer
section
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
section
variable {n d k m N : ℕ} {X : Set (HSpace n)}
/- H3Permute -/
/-!
## Coordinate changes in the first Segre power

Fintype.equivOfCardEq need not evaluate to the standard labelling.
We verify transport of the exact Hodge, boundary and support spaces
without choosing a preferred labelling.
-/
def canonical (n m : ℕ) : Label n m ((n+1)^(m+1)-1) :=
  Fintype.equivOfCardEq (by
    simp [Slot,Nat.sub_add_cancel (Nat.one_le_pow (m+1) (n+1) (by omega))])

theorem sg_eq (alg : ProjAlg n X) (m : ℕ) : sg n X (m+1) = power (canonical n m) X := by
  ext y
  constructor
  · rintro ⟨x,hx,eq⟩
    have same : y = matProd (canonical n m) x := funext fun i => eq i.1 i.2
    rw [same]
    exact power_of_mem _ alg hx
  rintro ⟨z,hz,rfl⟩
  exact ⟨fun i => projPt (z i),fun i => (hz i).2,fun _ _ => rfl⟩

lemma sg_smooth (sm : SmoothProj n d X) (p : 0 < m) :
    SmoothProj ((n+1)^m-1) (m*d) (sg n X m) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sg_eq sm.1]
    exact Segre.smooth_power _ sm

variable (f : Fin (N+1) ≃ Fin (n+1))

def relabel : C(HSpace n,HSpace N) :=
  ⟨fun x a => x (f a.1,f a.2),continuous_pi fun _ => continuous_apply _⟩

def asLabel : Label n 0 N where
  toFun a _ := f a
  invFun z := f.symm (z 0)
  left_inv := fun a => f.symm_apply_apply a
  right_inv z := by
    funext i
    change f (f.symm (z 0)) = z i
    rw [f.apply_symm_apply,Fin.eq_zero i]

def slotKey (e : Label n 0 N) : Fin (N+1) ≃ Fin (n+1) where
  toFun a := e a 0
  invFun i := e.symm (fun _ => i)
  left_inv a := by
    exact e.injective (by rw [e.apply_symm_apply]; funext i; rw [Fin.eq_zero i])
  right_inv i := by
    change e (e.symm (fun _ => i)) 0 = i
    rw [e.apply_symm_apply]

lemma relabel_inv (x : HSpace n) : relabel f.symm (relabel f x) = x := by
  funext i
  simp [relabel]

lemma relabel_axis (p : HSpace n) : relabel f = axis (asLabel f) p 0 := by
  ext x a
  simp [relabel,axis,matProd,asLabel,atSlot,Slot]

lemma relabel_power (e : Label n 0 N) (alg : ProjAlg n X) :
    relabel (slotKey e) '' X = power e X := by
  have eq (x : Slot 0 → HSpace n) : matProd e x = relabel (slotKey e) (x 0) := by
    funext a
    simp [matProd,Slot,relabel,slotKey]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := power_of_mem e alg (x:=fun _ => x) (fun _ => hx)
    rwa [eq] at h
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,(hz 0).2,(eq (fun i => projPt (z i))).symm⟩

lemma relabel_image (alg : ProjAlg n X) :
    relabel f '' X = power (asLabel f) X := by
  exact relabel_power (asLabel f) alg

lemma relabel_alg (alg : ProjAlg n X) : ProjAlg N (relabel f '' X) := by
  rw [relabel_image f alg]
  exact Segre.power_alg _ alg

lemma relabel_proj (z : Fin (n+1) → ℂ) :
    relabel f (projPt z) = projPt (z ∘ f) := by
  have e : (∑ j, z (f j) * star (z (f j))) = ∑ j, z j * star (z j) :=
    Fintype.sum_equiv f _ _ (fun _ => rfl)
  funext a
  simp only [relabel,ContinuousMap.coe_mk,projPt,Function.comp_apply,e]

lemma relabel_small (sm : SmallSupport n k X) :
    SmallSupport N k (relabel f '' X) := by
  obtain ⟨alg,L,hL⟩ := sm
  refine ⟨relabel_alg f alg,fun j => L j ∘ f,?_⟩
  rintro z nz ⟨x,hx,e⟩
  have hx' : projPt (z ∘ f.symm) ∈ X := by
    rw [← relabel_proj,← e,relabel_inv]
    exact hx
  have ne : z ∘ f.symm ≠ 0 := by
    intro h
    apply nz
    funext a
    simpa using congrFun h (f a)
  obtain ⟨j,hj⟩ := hL _ ne hx'
  refine ⟨j,fun h => hj ?_⟩
  refine Eq.trans ?_ h
  exact Fintype.sum_equiv f.symm _ _ (fun i => by simp)

lemma relabel_hodge (alg : ProjAlg n X) (ne : X.Nonempty)
    {c : Chain (2*k) (HSpace n)} (hc : c ∈ hodge X d k) :
    push (2*k) (relabel f) c ∈ hodge (relabel f '' X) d k := by
  obtain ⟨p,hp⟩ := ne
  rw [relabel_image f alg,relabel_axis f p]
  exact axis_good _ _ alg hp le_rfl (mem_smoothHodge.mp hc)

lemma relabel_bound {c : Chain (2*k) (HSpace n)} (hc : c ∈ bound X k) :
    push (2*k) (relabel f) c ∈ bound (relabel f '' X) k := by
  have sub : bound X k ≤ (bound (relabel f '' X) k).comap (push (2*k) (relabel f)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact Submodule.subset_span ⟨_,push_in _ hb,push_boundary _ _⟩
  exact sub hc

lemma relabel_supp {c : Chain (2*k) (HSpace n)} (hc : c ∈ supp X k) :
    push (2*k) (relabel f) c ∈ supp (relabel f '' X) k := by
  have sub : supp X k ≤ (supp (relabel f '' X) k).comap (push (2*k) (relabel f)) := by
    apply sup_le
    · exact fun _ hb => Submodule.mem_sup_left (relabel_bound f hb)
    apply Submodule.span_le.mpr
    rintro x ⟨Z,sub,sm,hx,cy⟩
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨_,Set.image_mono sub,relabel_small f sm,push_in _ hx,push_cycle _ cy⟩)
  exact sub hc
end
section
variable {n N d k t : ℕ} {X A : Set (HSpace n)}
/- H3AllRelative -/
/-!
## The first power already identifies the two target defects

The all-powers condition makes the relative quotient exactly the full
one, including on the initial variety. No identification by an
unverified convention on finite labels is used.
-/
theorem sg_one (X : Set (HSpace n)) : sg n X 1 = relabel (slotKey (canonical n 0)) '' X := by
  let e := canonical n 0
  have eq (x : Slot 0 → HSpace n) : matProd e x = relabel (slotKey e) (x 0) := by
    funext a
    simp [Slot,matProd,relabel,slotKey]
  ext y
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x 0,hx 0,(eq x).symm.trans (funext fun i => (h i.1 i.2).symm)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨fun _ => x,fun _ => hx,fun i j => congrFun (eq (fun _ => x)).symm (i,j)⟩

theorem relabel_back (f : Fin (N+1) ≃ Fin (n+1)) (X : Set (HSpace n)) :
    relabel f.symm '' (relabel f '' X) = X := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [relabel_inv]
  intro hx
  exact ⟨_,⟨x,hx,rfl⟩,relabel_inv _ _⟩
end
end
section
open OMA.S_wp_hodge_conjecture Set Bi
open scoped Classical BigOperators
variable {n m r j : ℕ} {X : Set (HSpace n)}
/- H3Blocks -/
/-!
## Splitting the registered Segre power into two blocks

This is a coordinate identity for the actual labels used by the PR.
It works for arbitrary sets and all block sizes.
-/
abbrev size (n m : ℕ) := (n+1)^m-1
end
end Route04.Transfer
end

noncomputable section
namespace Route04.Flags
open OMA.S_wp_hodge_conjecture Moving
open scoped Classical BigOperators
variable {n m N k : ℕ}
/- H3Skeleton -/
/-!
## The projective k-skeleton and k+1 separating linear forms

Inside a Segre power, cut out all entries whose sum of indices exceeds
k. The k+1 forms are the sums along the remaining levels. For a nonzero
pure tensor the first nonvanishing entry of each vector determines a
unique lowest entry of the tensor, so its level sum cannot vanish.
-/
def ambient (n : ℕ) : Set (HSpace n) := {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x}

theorem alg_ambient (n : ℕ) : ProjAlg n (ambient n) := by
  refine ⟨∅,by simp,?_⟩
  simp [ambient]

lemma diag_zero {z : Vec n} (nz : z ≠ 0) (j : Fin (n+1)) :
    projPt z (j,j) = 0 ↔ z j = 0 := by
  constructor
  · intro h
    by_contra ne
    exact (div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)) h
  intro eq
  simp [projPt,eq]
end Route04.Flags
end

noncomputable section
namespace Route04.Transfer
open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators
variable {n N d k t m : ℕ} {X : Set (HSpace n)} {Y A : Set (HSpace N)}
/- H3Retract -/
/-!
## A genuine obstruction to the proposed transfer

A section with an ambient retraction can never carry a nonzero
relative defect. This follows from actual continuous filling chains.
The all-powers condition on such a section says that the full Hodge
defect vanishes on every positive power. We also construct a smooth
retract of the specified dimension in each of the prescribed powers.
-/
lemma image_bot {V : Type} [AddCommGroup V] [Module ℚ V] {U B : Submodule ℚ V} :
    Image U B = ⊥ ↔ U ≤ B := by
  constructor
  · intro eq x hx
    have h : B.mkQ x ∈ Image U B := ⟨x,hx,rfl⟩
    rw [eq,Submodule.mem_bot] at h
    exact (Submodule.Quotient.mk_eq_zero B).mp h
  intro sub
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  rw [Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero B).mpr (sub hx)
end Route04.Transfer
end

noncomputable section
namespace Route04.Full
open OMA.S_wp_hodge_conjecture Set Moving Flags
open scoped Classical BigOperators
variable {n : ℕ}
/- H3Ambient -/
/-! The concrete full projective space satisfies all of SmoothProj. -/
def lift (j : Fin (n+1)) (u : HChartSpace n) : Vec n :=
  j.insertNth (α := fun _ => ℂ) 1 u

def coord (j : Fin (n+1)) (y : HSpace n) : HChartSpace n :=
  fun i => y (j.succAbove i,j) / y (j,j)

def patch (j : Fin (n+1)) := {y : HSpace n | y (j,j) ≠ 0}

lemma lift_ne (j : Fin (n+1)) (u : HChartSpace n) : lift j u ≠ 0 := by
  intro h
  simpa [lift] using congrFun h j

lemma hol (j : Fin (n+1)) : HolLiftInto (ambient n) univ (lift j) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨lift_ne _ _,_,lift_ne _ _,rfl⟩⟩
  apply Differentiable.differentiableOn
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [lift,Fin.insertNth_apply_same]
    exact differentiable_const _
  intro t
  simp only [lift,Fin.insertNth_apply_succAbove]
  fun_prop

lemma coord_proj (j : Fin (n+1)) {z : Vec n} (nz : z ≠ 0) (hj : z j ≠ 0) (i : Fin n) :
    coord j (projPt z) i = z (j.succAbove i) / z j := by
  unfold coord projPt
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' nz),
    mul_div_mul_right _ _ (star_ne_zero.mpr hj)]

lemma coord_left (j : Fin (n+1)) (u : HChartSpace n) :
    coord j (projPt (lift j u)) = u := by
  funext i
  have hj : lift j u j ≠ 0 := by simp [lift]
  rw [coord_proj _ (lift_ne j u) hj]
  simp [lift]

lemma chart_image (j : Fin (n+1)) :
    (fun u => projPt (lift j u)) '' univ = ambient n ∩ patch j := by
  ext y
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨⟨_,lift_ne j u,rfl⟩,?_⟩
    exact mt (diag_zero (lift_ne j u) j).mp (by simp [lift])
  rintro ⟨⟨z,nz,rfl⟩,h⟩
  have hj : z j ≠ 0 := mt (diag_zero nz j).mpr h
  refine ⟨coord j (projPt z),mem_univ _,?_⟩
  have eq : lift j (coord j (projPt z)) = (z j)⁻¹ • z := by
    apply funext
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp [lift,hj]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,lift,Fin.insertNth_apply_succAbove,coord_proj _ nz hj]
    rw [div_eq_mul_inv,mul_comm]
  change projPt (lift j (coord j (projPt z))) = _
  rw [eq,projPt_smul _ (inv_ne_zero hj)]

lemma contains (n : ℕ) : projPt (1 : Vec n) ∈ ambient n :=
  ⟨1,one_ne_zero,rfl⟩

lemma first {x : HSpace n} (hx : x ∈ ambient n) : ∃ j, x ∈ patch j := by
  obtain ⟨z,nz,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  exact ⟨j,mt (diag_zero nz j).mp hj⟩

lemma connected (n : ℕ) : IsConnected (ambient n) := by
  refine ⟨⟨_,contains n⟩,?_⟩
  have all : ambient n = ⋃ j : Fin (n+1), ambient n ∩ patch j := by
    ext y
    exact ⟨fun h => (first h).elim (fun j hj => mem_iUnion.mpr ⟨j,h,hj⟩),
      fun h => (mem_iUnion.mp h).elim (fun _ hj => hj.1)⟩
  rw [all]
  apply isPreconnected_iUnion
  · exact ⟨_,mem_iInter.mpr fun j =>
      ⟨contains n,mt (diag_zero (show (1 : Vec n) ≠ 0 from one_ne_zero) j).mp (by simp)⟩⟩
  intro j
  rw [← chart_image]
  exact (isConnected_univ.image _ (fun u hu =>
    (Segre.hol_differentiable (hol j) hu).continuousAt.continuousWithinAt)).isPreconnected

lemma coord_diff {j : Fin (n+1)} {y : HSpace n} (h : y ∈ patch j) :
    DifferentiableAt ℝ (coord j) y := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [coord,div_eq_mul_inv]
  have d : DifferentiableAt ℝ (fun w : HSpace n => w (j,j)) y := by fun_prop
  exact DifferentiableAt.fun_mul (by fun_prop) (d.inv h)

lemma inject (j : Fin (n+1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (lift j v)) u) := by
  let g := fun v => projPt (lift j v)
  have img : g u ∈ patch j :=
    (show g u ∈ ambient n ∩ patch j by rw [← chart_image]; exact ⟨u,mem_univ _,rfl⟩).2
  have eq : coord j ∘ g = id := funext (coord_left j)
  have diff : DifferentiableAt ℝ g u := Segre.hol_differentiable (hol j) (mem_univ u)
  have h := congrArg (fun f => fderiv ℝ f u) eq
  rw [fderiv_comp u (coord_diff img) diff,fderiv_id] at h
  intro v w he
  have same := congrArg (fderiv ℝ (coord j) (g u)) he
  exact (DFunLike.congr_fun h v).symm.trans (same.trans (DFunLike.congr_fun h w))

theorem smooth_ambient (n : ℕ) : SmoothProj n n (ambient n) := by
  refine ⟨alg_ambient n,connected n,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := first hx
  refine ⟨univ,patch j,lift j,coord j,hol j,?_,hj,chart_image j,?_,
    fun u _ => coord_left j u,fun u _ => inject j u⟩
  · exact isOpen_ne_fun (continuous_apply _) continuous_const
  exact fun y hy => (coord_diff hy.2).continuousAt.continuousWithinAt
end Route04.Full
end

noncomputable section
namespace Route04.LocalInverse
open Function Set Filter Module
open scoped Classical Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {f : E → F} {x : E}
/- H3LocalInverse -/
/-!
## Local holomorphic inverse in equal dimensions

The inverse and both identities are kept on neighborhoods. This form
also applies to a linear left inverse composed with an immersion.
-/
theorem regular (h : ContDiffAt ℂ 1 f x)
    (dim : finrank ℂ E = finrank ℂ F) (surj : Surjective (fderiv ℂ f x)) :
    ∃ g : F → E, ContDiffAt ℂ 1 g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let D := fderiv ℂ f x
  have inj : Injective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj
  let L := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (L : E →L[ℂ] F) x := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hs := h.hasStrictFDerivAt' df one_ne_zero
  exact ⟨h.localInverse df one_ne_zero,h.to_localInverse df one_ne_zero,
    h.localInverse_apply_image df one_ne_zero,hs.eventually_right_inverse,hs.eventually_left_inverse⟩
end Route04.LocalInverse
end

noncomputable section
namespace Route04.Transverse
open OMA.S_wp_hodge_conjecture Function Set Projection Module Filter
open VerifiedStokes.W863ProjectiveAtlas
open scoped Classical Topology
variable {n r d : ℕ} {A : Set (HSpace n)} {W : Set (HSpace r)}
    {c : Data d A} {z : Vec n} {q : ℂ × HChartSpace d}
/- H3ConeChart -/
/-!
## The affine cone chart at a regular point fibre
-/
def coneChart (c : Data d A) (q : ℂ × HChartSpace d) : Vec n := q.1 • c.z q.2
def coneRead (c : Data d A) (z : Vec n) : ℂ × HChartSpace d := (factor c z,coor c z)
def coneDomain (c : Data d A) := ({0} : Set ℂ)ᶜ ×ˢ c.U

lemma cone_open (c : Data d A) : IsOpen (coneDomain c) :=
  isClosed_singleton.isOpen_compl.prod c.lift.1

lemma cone_mem (h : q ∈ coneDomain c) : coneChart c q ∈ punctured A :=
  punctured_scale (c.lift.2.2 _ h.2) h.1

lemma read_cone (h : z ∈ chunk c) :
    coneRead c z ∈ coneDomain c ∧ coneChart c (coneRead c z) = z :=
  ⟨⟨(factor_eq h).1,coor_mem h⟩,(factor_eq h).2⟩

lemma chunk_near (h : z ∈ chunk c) : chunk c ∈ 𝓝[punctured A] z :=
  inter_mem self_mem_nhdsWithin ((punctured_cont _ h.1).preimage_mem_nhdsWithin
    (c.openV.mem_nhds h.2))

lemma coneRead_cont (h : z ∈ chunk c) :
    ContinuousWithinAt (coneRead c) (punctured A) z :=
  (((factor_cont c).prodMk (coor_cont c)) _ h).mono_of_mem_nhdsWithin (chunk_near h)

lemma cone_c1 (h : q ∈ coneDomain c) : ContDiffAt ℂ 1 (coneChart c) q :=
  contDiffAt_fst.smul (((chart_c2 c h.2).of_le (by decide)).comp q contDiffAt_snd)

lemma cone_d (h : q ∈ coneDomain c) (v : ℂ × HChartSpace d) :
    fderiv ℂ (coneChart c) q v =
      q.1 • fderiv ℂ c.z q.2 v.2 + v.1 • c.z q.2 := by
  have dz := ((chart_c2 c h.2).differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun (hasFDerivAt_fst.smul (dz.comp q hasFDerivAt_snd)).fderiv v

variable {M : Operator n r} {a : Data r A} {b : Data 0 W} {p : Var r 0} {s : ℂ}

lemma cone_onto (hp : p ∈ openPart a b) (eq : equation a b M p = 0)
    (reg : Surjective (fderiv ℂ (equation a b M) p)) (hs : s ≠ 0) :
    Surjective (fderiv ℂ (M ∘ coneChart a) (s,p.1)) := by
  intro y
  obtain ⟨w,hw⟩ := reg y
  have z : w.2.1 = 0 := Subsingleton.elim _ _
  rw [equation_d M hp,z,map_zero,smul_zero,zero_add] at hw
  have h : (s,p.1) ∈ coneDomain a := ⟨hs,hp.1⟩
  have d := M.hasFDerivAt.comp _ ((cone_c1 h).differentiableAt one_ne_zero).hasFDerivAt
  have e : M (a.z p.1) = p.2.2 • b.z p.2.1 := sub_eq_zero.mp eq
  refine ⟨(-(w.2.2 / p.2.2),s⁻¹ • w.1),?_⟩
  rw [d.fderiv,ContinuousLinearMap.comp_apply,cone_d h]
  simp only [map_smul,smul_inv_smul₀ hs,map_sub,e,smul_smul,div_mul_cancel₀ _ hp.2.2,
    neg_smul,← sub_eq_add_neg]
  exact hw

theorem good_cone {v : Vec r} (good : Good A {projPt v} 0 M)
    (hz : z ∈ punctured A) (e : M z = v) :
    ∃ a : Data r A, z ∈ chunk a ∧ Surjective (fderiv ℂ (M ∘ coneChart a) (coneRead a z)) := by
  obtain ⟨C,B,hc,hb,reg⟩ := good.charts
  obtain ⟨a,ha,hza⟩ := hc _ hz.2
  obtain ⟨b,hb',hvb⟩ := hb (projPt v) rfl
  have h : z ∈ chunk a := ⟨hz,hza⟩
  have p : projPt z ∈ patch a b M := by
    refine ⟨⟨hz.2,hza⟩,?_⟩
    rw [mem_preimage,project_point _ hz.1,value_rows,e]
    exact ⟨rfl,hvb⟩
  obtain ⟨hp,eq,_⟩ := from_patch good.base p
  exact ⟨a,h,cone_onto hp eq (reg a ha b hb' _ hp eq) (factor_eq h).1⟩
end Route04.Transverse
end

noncomputable section
namespace Route04.Morphism
open OMA.S_wp_hodge_conjecture Function Set Projection Transverse Filter
open scoped Classical Topology ContDiff Manifold
variable {n m : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
    {f : HSpace n → HSpace m} {z : Vec n}
/- H3SmoothExtension -/
/-!
## Smooth ambient extensions from local holomorphic cone formulas

The extension is required to agree only on the indicated closed set.
Smoothness is global. The proof glues local extensions with the
convex-valued smooth selection theorem from partitions of unity.
-/
lemma glue (closed : IsClosed X)
    (localF : ∀ x ∈ X, ∃ G : HSpace n → HSpace m,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y) ∧ (∀ᶠ y in 𝓝[X] x, G y = f y)) :
    ∃ F : C(HSpace n,HSpace m), (∀ k : ℕ, ContDiff ℝ k F) ∧ EqOn F f X := by
  let T : HSpace n → Set (HSpace m) := fun x => if x ∈ X then {f x} else univ
  have cv (x) : Convex ℝ (T x) := by
    unfold T
    split
    · exact convex_singleton _
    exact convex_univ
  have loc (x) : ∃ U ∈ 𝓝 x, ∃ g : HSpace n → HSpace m,
      ContMDiffOn 𝓘(ℝ,HSpace n) 𝓘(ℝ,HSpace m) ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
    by_cases hx : x ∈ X
    · obtain ⟨g,d,e⟩ := localF x hx
      let U := {y | ContDiffAt ℝ ∞ g y ∧ (y ∈ X → g y = f y)}
      have h : U ∈ 𝓝 x := d.and (eventually_nhdsWithin_iff.mp e)
      refine ⟨U,h,g,contMDiffOn_iff_contDiffOn.mpr
        (fun _ hy => hy.1.contDiffWithinAt),?_⟩
      intro y hy
      by_cases a : y ∈ X
      · simp [T,a,hy.2 a]
      simp [T,a]
    exact ⟨Xᶜ,closed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun _ hy => by simp [T,show _ ∉ X from hy]⟩
  obtain ⟨F,hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (n:=(⊤ : ℕ∞)) 𝓘(ℝ,HSpace n) cv loc
  have d : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp F.contMDiff
  refine ⟨⟨F,d.continuous⟩,contDiff_infty.mp d,?_⟩
  intro x hx
  have e := hF x
  simpa [T,hx] using e

lemma complex_smooth {G : Vec n → Vec m} (h : ContDiffAt ℂ 1 G z) :
    ContDiffAt ℝ ∞ G z := by
  have near : {y | DifferentiableAt ℂ G y} ∈ 𝓝 z :=
    (h.eventually (by decide)).mono fun _ e => e.differentiableAt one_ne_zero
  let U := interior {y | DifferentiableAt ℂ G y}
  have op : IsOpen U := isOpen_interior
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr near
  have dg : DifferentiableOn ℂ G U := fun y hy =>
    (show DifferentiableAt ℂ G y from (show y ∈ {a | DifferentiableAt ℂ G a} from interior_subset hy)).differentiableWithinAt
  apply contDiffAt_infty.mpr
  intro k
  exact ((VerifiedStokes.W863HolomorphicCharts.finite_order op dg k).contDiffAt
    (op.mem_nhds hu)).restrict_scalars ℝ

/-- Local homogeneous representatives of a projective map. -/
def HasLifts (X : Set (HSpace n)) (Y : Set (HSpace m)) (f : HSpace n → HSpace m) :=
  ∀ z ∈ punctured X, ∃ G : Vec n → Vec m, ContDiffAt ℂ 1 G z ∧
    ∀ᶠ w in 𝓝[punctured X] z, G w ∈ punctured Y ∧ projPt (G w) = f (projPt w)

lemma HasLifts.maps (h : HasLifts X Y f) (ax : ProjAlg n X) : MapsTo f X Y := by
  intro x hx
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  obtain ⟨_,_,e⟩ := h z ⟨nz,hx⟩
  obtain ⟨hg,p⟩ := e.self_of_nhdsWithin ⟨nz,hx⟩
  rw [← p]
  exact hg.2

lemma lifts_linear (M : Operator n m) (nb : NoBase X (rows M)) :
    HasLifts X (Projection.project (rows M) '' X) (Projection.project (rows M)) := by
  intro z _
  refine ⟨M,M.contDiff.contDiffAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w h
  have e : Projection.project (rows M) (projPt w) = projPt (M w) := by
    rw [project_point _ h.1,value_rows]
  exact ⟨⟨by rw [← value_rows]; exact nb _ h.1 h.2,_,h.2,e⟩,e.symm⟩

lemma col_project (ax : ProjAlg n X) {x} (hx : x ∈ X) {j : Fin (n+1)}
    (ne : col j x ≠ 0) : projPt (col j x) = x := by
  obtain ⟨z,nz,rfl⟩ := representation ax hx
  rw [col_eq] at ne ⊢
  exact projPt_smul _ (fun e => ne (by rw [e,zero_smul]))

lemma col_smooth (j : Fin (n+1)) : ContDiff ℝ ∞ (col j) :=
  contDiff_pi.mpr fun i => by unfold col; fun_prop

theorem HasLifts.extend (h : HasLifts X Y f) (ax : ProjAlg n X) (closed : IsClosed X) :
    ∃ F : C(HSpace n,HSpace m), (∀ k : ℕ, ContDiff ℝ k F) ∧ EqOn F f X := by
  apply glue closed
  intro x hx
  obtain ⟨j,hj⟩ := good_column ax hx
  obtain ⟨G,dG,near⟩ := h _ hj
  have cc := (col_cont j).continuousAt (x:=x)
  have nz := cc.eventually_ne hj.1
  have g0 := (near.self_of_nhdsWithin hj).1.1
  have ng := cc.eventually (dG.continuousAt.eventually_ne g0)
  refine ⟨fun y => projPt (G (col j y)),?_,?_⟩
  · filter_upwards [ng,cc.eventually (dG.eventually (by decide))] with y ne d
    exact (GeometricExtension.contDiffAt_projPt ne ∞).comp y
      ((complex_smooth d).comp y (col_smooth j).contDiffAt)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nz,cc.eventually (eventually_nhdsWithin_iff.mp near)] with y ne e hy
  have eq := col_project ax hy ne
  have p := e (show col j y ∈ punctured X from ⟨ne,by rwa [eq]⟩)
  exact p.2.trans (congrArg f eq)
end Route04.Morphism
end

noncomputable section
namespace Route04.Envelope
open Set Function Filter Module OMA.S_wp_hodge_conjecture
open GeometricExtension Transfer Morphism
open scoped Topology Classical BigOperators
variable {n N d D p k j : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {F G : C(HSpace n,HSpace N)}

def Regular (X : Set (HSpace n)) (F : HSpace n → HSpace N) : Prop :=
  ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X →
    ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ X →
        (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)

lemma poly (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ) :
    ContDiff ℂ 1 (fun z => fun i => MvPolynomial.eval z (P i)) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℂ 1 (fun z => MvPolynomial.eval z (P i))
  induction (P i) using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X f j a =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact a.mul (contDiff_apply ℂ ℂ j)

lemma lifts (r : Regular X F) (m : MapsTo F X Y) : HasLifts X Y F := by
  intro z hz
  obtain ⟨_,P,_,nz,h⟩ := r z hz.1 hz.2
  refine ⟨_,(poly P).contDiffAt,?_⟩
  have ne := (poly P).continuous.continuousAt.eventually_ne nz
  filter_upwards [self_mem_nhdsWithin, ne.filter_mono nhdsWithin_le_nhds] with w hw a
  have e := h w hw.1 hw.2 a
  exact ⟨⟨a,e.symm ▸ m hw.2⟩,e⟩

lemma replace (r : Regular X F) (e : EqOn G F X) : Regular X G := by
  intro z nz i
  obtain ⟨k,P,b,u,h⟩ := r z nz i
  exact ⟨k,P,b,u,fun w nw a g => (h w nw a g).trans (e a).symm⟩

/-- A nonzero homogeneous presentation near each lift suffices. The padding
argument is adapted from Route04.axis_tangent, by @William7743. -/
lemma tangent (r : Regular X F) (m : MapsTo F X Y)
    (s : ∀ j : ℕ, ContDiff ℝ j F) (le : d ≤ D)
    (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (hg : HolLiftInto X U g) (u : HChartSpace d) (hu : u ∈ U) :
    ∃ (V : Set (HChartSpace D)) (h : HChartSpace D → (Fin (N+1) → ℂ)),
      HolLiftInto Y V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
        ∃ L : HChartSpace d →ₗ[ℂ] HChartSpace D, ∀ v,
          fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
            fderiv ℝ (fun t => projPt (h t)) w (L v) := by
  have padding {r : ℕ} {d : ℕ} (le : r ≤ d) :
      ∃ (E : HChartSpace r →L[ℂ] HChartSpace d)
        (R : HChartSpace d →L[ℂ] HChartSpace r), ∀ u, R (E u) = u := by
    let R : HChartSpace d →L[ℂ] HChartSpace r :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castLE le)
    let E : HChartSpace r →ₗ[ℂ] HChartSpace d :=
      { toFun := fun u i => if h : i.val < r then u ⟨i.val,h⟩ else 0
        map_add' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi]
        map_smul' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi] }
    refine ⟨E.toContinuousLinearMap,R,?_⟩
    intro u
    funext i
    change (if h : i.val < r then u ⟨i.val,h⟩ else 0) = u i
    simp [i.isLt]

  have diff_proj {m r : ℕ} {Z : Set (HSpace m)} {U : Set (HChartSpace r)}
      {g : HChartSpace r → (Fin (m+1) → ℂ)} (hg : HolLiftInto Z U g)
      {u : HChartSpace r} (hu : u ∈ U) :
      DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    ((contDiffAt_projPt (hg.2.2 _ hu).1 1).differentiableAt one_ne_zero).comp u
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)


  obtain ⟨_,P,_,nu,read⟩ := r (g u) (hg.2.2 u hu).1 (hg.2.2 u hu).2
  let a : HChartSpace d → (Fin (N+1) → ℂ) := fun x i => MvPolynomial.eval (g x) (P i)
  have da : DifferentiableOn ℂ a U :=
    ((poly P).differentiable one_ne_zero).comp_differentiableOn hg.2.1
  let A := {x ∈ U | a x ≠ 0}
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨i,v⟩
    exact inter_mem (hg.1.mem_nhds i) ((da.continuousOn.continuousAt (hg.1.mem_nhds i)).eventually_ne v)
  have au : u∈A := ⟨hu,nu⟩
  have eq (x) (i : x∈A) : projPt (a x) = F (projPt (g x)) :=
    read _ (hg.2.2 x i.1).1 (hg.2.2 x i.1).2 i.2
  have ha' : HolLiftInto Y A a :=
    ⟨ha,da.mono (fun _ h => h.1),fun x i => ⟨i.2,(eq x i).symm ▸ m (hg.2.2 x i.1).2⟩⟩
  obtain ⟨E,R,re⟩ := padding le
  let h := a ∘ R
  let V := R ⁻¹' A
  have hh : HolLiftInto Y V h :=
    ⟨ha.preimage R.continuous,
      ha'.2.1.comp R.differentiable.differentiableOn (mapsTo_preimage _ _),
      fun t ht => ha'.2.2 _ ht⟩
  have hw : E u ∈ V := by change R (E u) ∈ A; rwa [re]
  have loc : (F ∘ (fun t => projPt (g t))) =ᶠ[𝓝 u]
      ((fun t => projPt (h t)) ∘ (E.restrictScalars ℝ)) := by
    filter_upwards [ha.mem_nhds au] with t ht
    change F (projPt (g t)) = projPt (a (R (E t)))
    rw [re,eq t ht]
  refine ⟨V,h,hh,E u,hw,loc.eq_of_nhds.symm,E.toLinearMap,?_⟩
  intro v
  have dx : Differentiable ℝ F := (s 1).differentiable (by simp)
  have der := loc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (dx _) (diff_proj hg hu),
    fderiv_comp (f := (E.restrictScalars ℝ)) u (diff_proj hh hw)
      (E.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv] at der
  exact DFunLike.congr_fun der v

end Route04.Envelope
end

noncomputable section
namespace Route04.Envelope
open Set Function Module OMA.S_wp_hodge_conjecture Transfer
open scoped Topology Classical BigOperators
variable {n N d D p k j : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace N)}
  {F G : C(HSpace n,HSpace N)}

def Reads (X : Set (HSpace n)) (d k : ℕ) (f : Dual ℚ (Chain (2*k) (HSpace n))) :=
  let B := bound X k
  let Z := fun x : Chain (2*k) (HSpace n) => ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x
  B ≤ f.ker ∧ ∃ η : AmbientForm (HSpace n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k * star z^k * η (a x) (D ∘ v)) ∧
      ∀ x, Z x → (f x:ℂ)=period η x


lemma move_bound (m : MapsTo F X Y) :
    bound X k ≤ (bound Y k).comap (push (2*k) F) := by
  apply Submodule.span_le.mpr
  rintro c ⟨b,i,rfl⟩
  exact Submodule.subset_span ⟨_,chainIn_mono m.image_subset (push_in F i),push_boundary F b⟩

lemma move_small (r : Regular X F) (m : MapsTo F X Y) :
    supp X k ≤ (supp Y k).comap (push (2*k) F) := by
  apply sup_le
  · exact (move_bound m).trans (Submodule.comap_mono le_sup_left)
  apply Submodule.span_le.mpr
  rintro c ⟨Z,i,w,h,z⟩
  have a : SmallSupport N k (F '' Z) :=
    ProjectiveImages.mapped_bound w (by
      intro t nt ht
      obtain ⟨e,P,b,u,v⟩ := r t nt (i ht)
      exact ⟨e,P,b,u,fun y ny hy => v y ny (i hy)⟩)
  exact Submodule.mem_sup_right (Submodule.subset_span
    ⟨F '' Z,(m.mono_left i).image_subset,a,push_in F h,push_cycle F z⟩)

lemma move_hodge (r : Regular X F) (m : MapsTo F X Y)
    (s : ∀ j : ℕ, ContDiff ℝ j F) (le : d ≤ D) :
    smoothHodge X d k ≤ (smoothHodge Y D k).comap (push (2*k) F) := by
  intro c e
  obtain ⟨i,csm,z,v⟩ := mem_smoothHodge.mp e
  refine mem_smoothHodge.mpr ⟨chainIn_mono m.image_subset (push_in F i),
    smooth_push _ s csm,push_cycle F z,?_⟩
  rintro ω ⟨η,a,b,ab,ne,t⟩
  obtain ⟨u,w⟩ := character_pull (k:=k) (a:=a) (b:=b) F s
    (tangent r m s le) ω ⟨η,t⟩
  exact (chain_pull F s ω c csm).trans (v _ ⟨u,a,b,ab,ne,w⟩)

lemma move_dual (r : Regular X F) (m : MapsTo F X Y)
    (s : ∀ j : ℕ, ContDiff ℝ j F) (le : d ≤ D)
    {q : Dual ℚ (Chain (2*k) (HSpace N))} (h : Reads Y D k q) :
    Reads X d k (q.comp (push (2*k) F)) := by
  obtain ⟨u,η,t,b,a⟩ := h
  obtain ⟨v,w⟩ := character_pull (k:=k) (a:=k) (b:=k) F s
    (tangent r m s le) η ⟨t,b⟩
  refine ⟨fun _ i => u (move_bound m i),_,v,w,?_⟩
  rintro c ⟨i,csm,z⟩
  have j := a _ ⟨chainIn_mono m.image_subset (push_in F i),smooth_push F s csm,push_cycle F z⟩
  exact j.trans (chain_pull F s η c csm)

theorem compatible (sx : SmoothProj n d X) (le : d ≤ D) (m : MapsTo F X Y)
    (r : Regular X F) (k : ℕ) :
    ∃ G : C(HSpace n,HSpace N), EqOn G F X ∧
      (∀ b∈supp X k, push (2*k) G b ∈ supp Y k) ∧
      (∀ b∈smoothHodge X d k, push (2*k) G b ∈ smoothHodge Y D k) ∧
      ∀ q, Reads Y D k q → Reads X d k (q.comp (push (2*k) G)) := by
  obtain ⟨G,s,e⟩ := (lifts r m).extend sx.1
    (VerifiedStokes.W863ProjectiveCompact.smoothProj_compact sx).isClosed
  have g := replace r e
  have b : MapsTo G X Y := fun _ i => (e i).symm ▸ m i
  exact ⟨G,e,fun _ h => move_small g b h,fun _ h => move_hodge g b s le h,
    fun _ h => move_dual g b s le h⟩

end Route04.Envelope
end

-- Segre smoothness and support, from @William7743, Apache-2.0.
/- H3BiTensor -/
section
/-!
## Segre products with two different ambient dimensions

All coordinates, projections and matrix identities use the projectors
from the problem statement. The two ambient dimensions are independent.
-/
noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N : ℕ}

def column (e : Index n m N) (b : Fin (m+1)) (i : Fin (n+1)) := e.symm (i,b)
def row (e : Index n m N) (a : Fin (n+1)) (j : Fin (m+1)) := e.symm (a,j)

def pureRow (e : Index n m N) (u : Vec n) (v : Vec m) : Vec N :=
  fun a => u (e a).1 * v (e a).2

def tensor (e : Index n m N) (x : HSpace n) (y : HSpace m) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)

def pair (e : Index n m N) (X : Set (HSpace n)) (Y : Set (HSpace m)) : Set (HSpace N) :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, tensor e x y = z}

def base (e : Index n m N) (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (column e j a.1,column e j a.2)

def fibre (e : Index n m N) (z : HSpace N) : HSpace m :=
  fun b => ∑ i, z (row e i b.1,row e i b.2)

lemma diff_base (e : Index n m N) : Differentiable ℝ (base e) := by
  unfold base
  fun_prop

lemma diff_fibre (e : Index n m N) : Differentiable ℝ (fibre e) := by
  unfold fibre
  fun_prop

lemma continuous_tensor (e : Index n m N) :
    Continuous (fun p : HSpace n × HSpace m => tensor e p.1 p.2) := by
  unfold tensor
  fun_prop

lemma pure_ne (e : Index n m N) {u : Vec n} {v : Vec m} (nu : u ≠ 0) (nv : v ≠ 0) :
    pureRow e u v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
  intro eq
  have h := congrFun eq (e.symm (i,j))
  simp only [pureRow,Equiv.apply_symm_apply,Pi.zero_apply] at h
  exact (mul_ne_zero hi hj) h

lemma pure_norm (e : Index n m N) (u : Vec n) (v : Vec m) :
    norm2 (pureRow e u v) = norm2 u * norm2 v := by
  unfold norm2
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun i j => u i * star (u i) * (v j * star (v j)))]
  apply Fintype.sum_equiv e
  intro a
  simp only [pureRow,star_mul']
  ring

lemma proj_tensor (e : Index n m N) (u : Vec n) (v : Vec m) :
    projPt (pureRow e u v) = tensor e (projPt u) (projPt v) := by
  funext a
  change pureRow e u v a.1 * star (pureRow e u v a.2) / norm2 (pureRow e u v) = _
  rw [pure_norm]
  simp only [tensor,projPt,pureRow,star_mul',norm2,div_mul_div_comm]
  ring

lemma trace_mem {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∑ j, x (j,j) = 1 := by
  obtain ⟨w,nw,rfl⟩ := rep_of_mem alg hx
  exact trace_point nw

lemma base_tensor (e : Index n m N) (x : HSpace n) {y : HSpace m}
    (h : ∑ j, y (j,j) = 1) : base e (tensor e x y) = x := by
  funext a
  simp only [base,column,tensor,Equiv.apply_symm_apply,← Finset.mul_sum,h,mul_one]

lemma fibre_tensor (e : Index n m N) {x : HSpace n} (y : HSpace m)
    (h : ∑ j, x (j,j) = 1) : fibre e (tensor e x y) = y := by
  funext a
  simp only [fibre,row,tensor,Equiv.apply_symm_apply,← Finset.sum_mul,h,one_mul]

end Route04.Bi
end
end

/- H3BiAlgebra -/
section
/-! Homogeneous equations for two unequal Segre factors. -/
noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set MvPolynomial
open scoped Classical BigOperators
variable {n m N : ℕ}

def minor (e : Index n m N) (a b : Fin (N+1)) : MvPolynomial (Fin (N+1)) ℂ :=
  X a * X b - X (column e (e b).2 (e a).1) * X (row e (e b).1 (e a).2)

lemma minor_zero (e : Index n m N) (a b : Fin (N+1)) (u : Vec n) (v : Vec m) :
    eval (pureRow e u v) (minor e a b) = 0 := by
  simp only [minor,map_sub,map_mul,eval_X,pureRow,column,row,Equiv.apply_symm_apply]
  ring

lemma homogeneous_minor (e : Index n m N) (a b : Fin (N+1)) :
    (minor e a b).IsHomogeneous 2 :=
  ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

lemma pull_column (e : Index n m N) (u : Vec n) (v : Vec m) (b : Fin (m+1))
    {f : MvPolynomial (Fin (n+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : eval u f = 0) : eval (pureRow e u v) (rename (column e b) f) = 0 := by
  have eq : pureRow e u v ∘ column e b = v b • u := by
    funext i; simp [pureRow,column,mul_comm]
  rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

lemma pull_row (e : Index n m N) (u : Vec n) (v : Vec m) (a : Fin (n+1))
    {f : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : eval v f = 0) : eval (pureRow e u v) (rename (row e a) f) = 0 := by
  have eq : pureRow e u v ∘ row e a = u a • v := by
    funext j; simp [pureRow,row]
  rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

def equations (e : Index n m N) (S : Set (MvPolynomial (Fin (n+1)) ℂ))
    (T : Set (MvPolynomial (Fin (m+1)) ℂ)) : Set (MvPolynomial (Fin (N+1)) ℂ) :=
  {p | (∃ a b, p = minor e a b) ∨ (∃ b, ∃ f ∈ S, p = rename (column e b) f) ∨
    (∃ a, ∃ f ∈ T, p = rename (row e a) f)}

theorem alg_pair (e : Index n m N) {X : Set (HSpace n)} {Y : Set (HSpace m)}
    (ax : ProjAlg n X) (ay : ProjAlg m Y) : ProjAlg N (pair e X Y) := by
  obtain ⟨S,hs,descX⟩ := ax
  obtain ⟨T,ht,descY⟩ := ay
  refine ⟨equations e S T,?_,?_⟩
  · rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
    · exact ⟨2,homogeneous_minor _ _ _⟩
    · obtain ⟨d,hd⟩ := hs f hf
      exact ⟨d,hd.rename_isHomogeneous⟩
    obtain ⟨d,hd⟩ := ht f hf
    exact ⟨d,hd.rename_isHomogeneous⟩
  intro z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨u,nu,rfl,zu⟩ := (descX _).mp hx
    obtain ⟨v,nv,rfl,zv⟩ := (descY _).mp hy
    refine ⟨_,pure_ne e nu nv,proj_tensor e _ _,?_⟩
    rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
    · exact minor_zero _ _ _ _ _
    · obtain ⟨d,hd⟩ := hs f hf
      exact pull_column _ _ _ _ hd (zu _ hf)
    obtain ⟨d,hd⟩ := ht f hf
    exact pull_row _ _ _ _ hd (zv _ hf)
  rintro ⟨w,nw,rfl,zero⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
  have nb : w b ≠ 0 := hb
  let u := w ∘ column e (e b).2
  let v := w ∘ row e (e b).1
  have nu : u ≠ 0 := by
    intro h
    exact nb (by simpa [u,column] using congrFun h (e b).1)
  have nv : v ≠ 0 := by
    intro h
    exact nb (by simpa [v,row] using congrFun h (e b).2)
  have fact : pureRow e u v = w b • w := by
    funext a
    have h := zero _ (Or.inl ⟨a,b,rfl⟩)
    simp only [minor,map_sub,map_mul,eval_X,sub_eq_zero] at h
    rw [Pi.smul_apply,smul_eq_mul,mul_comm (w b)]
    exact h.symm
  refine ⟨projPt u,(descX _).mpr ⟨u,nu,rfl,?_⟩,projPt v,(descY _).mpr ⟨v,nv,rfl,?_⟩,?_⟩
  · intro f hf
    have h := zero _ (Or.inr (Or.inl ⟨(e b).2,f,hf,rfl⟩))
    rwa [eval_rename] at h
  · intro f hf
    have h := zero _ (Or.inr (Or.inr ⟨(e b).1,f,hf,rfl⟩))
    rwa [eval_rename] at h
  rw [← proj_tensor,fact,projPt_smul _ nb]

end Route04.Bi
end
end

/- H3PairChart -/
section
/-!
## Smoothness of the Segre product of two different varieties

The partial traces recover the two factors as ambient linear maps.
We use these projections both for the topological chart inverse
and to detect vectors in the kernel of its derivative.
-/
noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set Filter
open scoped Classical BigOperators Topology
variable {n m N d r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}

def pack (d r : ℕ) : HChartSpace (d+r) ≃L[ℂ] HChartSpace d × HChartSpace r :=
  (LinearEquiv.ofFinrankEq (R:=ℂ) (M:=HChartSpace (d+r)) (M':=HChartSpace d × HChartSpace r)
    (by simp [HChartSpace,Module.finrank_prod])).toContinuousLinearEquiv

def left (d r : ℕ) : HChartSpace (d+r) →L[ℂ] HChartSpace d :=
  (ContinuousLinearMap.fst ℂ _ _).comp (pack d r).toContinuousLinearMap

def right (d r : ℕ) : HChartSpace (d+r) →L[ℂ] HChartSpace r :=
  (ContinuousLinearMap.snd ℂ _ _).comp (pack d r).toContinuousLinearMap

def joint (U : Set (HChartSpace d)) (V : Set (HChartSpace r)) :=
  pack d r ⁻¹' (U ×ˢ V)

def jointLift (e : Index n m N) (g : HChartSpace d → Vec n) (h : HChartSpace r → Vec m)
    (z : HChartSpace (d+r)) := pureRow e (g (left d r z)) (h (right d r z))

def both (e : Index n m N) (U : Set (HSpace n)) (V : Set (HSpace m)) :=
  base e ⁻¹' U ∩ fibre e ⁻¹' V

def jointRead (e : Index n m N) (f : HSpace n → HChartSpace d) (l : HSpace m → HChartSpace r)
    (z : HSpace N) : HChartSpace (d+r) := (pack d r).symm (f (base e z),l (fibre e z))

theorem connected_pair (e : Index n m N) (hx : IsConnected X) (hy : IsConnected Y) :
    IsConnected (pair e X Y) := by
  have eq : pair e X Y = (fun p : HSpace n × HSpace m => tensor e p.1 p.2) '' (X ×ˢ Y) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  rw [eq]
  exact (hx.prod hy).image _ (continuous_tensor e).continuousOn

variable (e : Index n m N) {U : Set (HChartSpace d)} {V : Set (HChartSpace r)}
    {g : HChartSpace d → Vec n} {h : HChartSpace r → Vec m}

lemma joint_hol (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h) :
    HolLiftInto (pair e X Y) (joint U V) (jointLift e g h) := by
  refine ⟨(hg.1.prod hh.1).preimage (pack d r).continuous,?_,?_⟩
  · intro z hz
    have dg := (hg.2.1.differentiableAt (hg.1.mem_nhds (show left d r z ∈ U from hz.1))).comp
      z (left d r).differentiableAt
    have dh := (hh.2.1.differentiableAt (hh.1.mem_nhds (show right d r z ∈ V from hz.2))).comp
      z (right d r).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp dg (e i).1).mul (differentiableAt_pi.mp dh (e i).2)
  intro z hz
  obtain ⟨nu,x⟩ := hg.2.2 (left d r z) hz.1
  obtain ⟨nv,y⟩ := hh.2.2 (right d r z) hz.2
  exact ⟨pure_ne e nu nv,_,x,_,y,(proj_tensor e _ _).symm⟩

lemma first_joint (hh : HolLiftInto Y V h) (g : HChartSpace d → Vec n)
    {z : HChartSpace (d+r)} (hz : right d r z ∈ V) :
    base e (projPt (jointLift e g h z)) = projPt (g (left d r z)) := by
  rw [jointLift,proj_tensor,base_tensor _ _ (trace_point (hh.2.2 _ hz).1)]

lemma second_joint (hg : HolLiftInto X U g) (h : HChartSpace r → Vec m)
    {z : HChartSpace (d+r)} (hz : left d r z ∈ U) :
    fibre e (projPt (jointLift e g h z)) = projPt (h (right d r z)) := by
  rw [jointLift,proj_tensor,fibre_tensor _ _ (trace_point (hg.2.2 _ hz).1)]

lemma detect {d r n N : ℕ} {f : HChartSpace d → HSpace n}
    {G : HChartSpace r → HSpace N} {P : HSpace N → HSpace n}
    (L : HChartSpace r →L[ℂ] HChartSpace d)
    {x v w : HChartSpace r} (eq : P ∘ G =ᶠ[𝓝 x] f ∘ L)
    (df : DifferentiableAt ℝ f (L x)) (dG : DifferentiableAt ℝ G x)
    (dP : DifferentiableAt ℝ P (G x))
    (inj : Function.Injective (fderiv ℝ f (L x)))
    (same : fderiv ℝ G x v = fderiv ℝ G x w) : L v = L w := by
  let R := L.restrictScalars ℝ
  have he : fderiv ℝ (P ∘ G) x = fderiv ℝ (f ∘ R) x := eq.fderiv_eq
  rw [fderiv_comp x dP dG,fderiv_comp (f:=R) x df R.differentiableAt,
    ContinuousLinearMap.fderiv] at he
  exact inj ((DFunLike.congr_fun he v).symm.trans ((congrArg (fderiv ℝ P (G x)) same).trans
    (DFunLike.congr_fun he w)))

lemma joint_immersive (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (ig : ∀ x ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) x))
    (ih : ∀ y ∈ V, Function.Injective (fderiv ℝ (fun t => projPt (h t)) y))
    {z : HChartSpace (d+r)} (hz : z ∈ joint U V) :
    Function.Injective (fderiv ℝ (fun t => projPt (jointLift e g h t)) z) := by
  let G := fun t => projPt (jointLift e g h t)
  have hol := joint_hol e hg hh
  have dg := Segre.hol_differentiable hol hz
  have e1 : base e ∘ G =ᶠ[𝓝 z] (fun u => projPt (g u)) ∘ left d r := by
    filter_upwards [hol.1.mem_nhds hz] with x hx
    exact first_joint e hh g hx.2
  have e2 : fibre e ∘ G =ᶠ[𝓝 z] (fun u => projPt (h u)) ∘ right d r := by
    filter_upwards [hol.1.mem_nhds hz] with x hx
    exact second_joint e hg h hx.1
  intro v w eq
  apply (pack d r).injective
  exact Prod.ext
    (detect _ e1 (Segre.hol_differentiable hg hz.1) dg (diff_base e _) (ig _ hz.1) eq)
    (detect _ e2 (Segre.hol_differentiable hh hz.2) dg (diff_fibre e _) (ih _ hz.2) eq)

end Route04.Bi
end
end

/- H3PairSmooth -/
section
noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Moving Set
open scoped Classical BigOperators
variable {n m N d r : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}
variable (e : Index n m N) {U : Set (HChartSpace d)} {V : Set (HChartSpace r)}
    {g : HChartSpace d → Vec n} {h : HChartSpace r → Vec m}
    {W : Set (HSpace n)} {T : Set (HSpace m)}
    {f : HSpace n → HChartSpace d} {l : HSpace m → HChartSpace r}

lemma left_pack (u : HChartSpace d) (v : HChartSpace r) :
    left d r ((pack d r).symm (u,v)) = u :=
  congrArg Prod.fst ((pack d r).apply_symm_apply _)

lemma right_pack (u : HChartSpace d) (v : HChartSpace r) :
    right d r ((pack d r).symm (u,v)) = v :=
  congrArg Prod.snd ((pack d r).apply_symm_apply _)

lemma joint_image (ax : ProjAlg n X) (ay : ProjAlg m Y)
    (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (ig : (fun t => projPt (g t)) '' U = X ∩ W)
    (ih : (fun t => projPt (h t)) '' V = Y ∩ T) :
    (fun t => projPt (jointLift e g h t)) '' joint U V = pair e X Y ∩ both e W T := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨((joint_hol e hg hh).2.2 _ hu).2,?_⟩
    have gmem : projPt (g (left d r u)) ∈ X ∩ W := by rw [← ig]; exact ⟨_,hu.1,rfl⟩
    have hmem : projPt (h (right d r u)) ∈ Y ∩ T := by rw [← ih]; exact ⟨_,hu.2,rfl⟩
    unfold both
    rw [mem_inter_iff,mem_preimage,mem_preimage,first_joint e hh g hu.2,second_joint e hg h hu.1]
    exact ⟨gmem.2,hmem.2⟩
  rintro ⟨⟨x,hx,y,hy,rfl⟩,hxw,hyt⟩
  have xw : x ∈ X ∩ W := ⟨hx,by
    rw [mem_preimage,base_tensor _ _ (trace_mem ay hy)] at hxw
    exact hxw⟩
  have yt : y ∈ Y ∩ T := ⟨hy,by
    rw [mem_preimage,fibre_tensor _ _ (trace_mem ax hx)] at hyt
    exact hyt⟩
  rw [← ig] at xw
  rw [← ih] at yt
  obtain ⟨u,hu,rfl⟩ := xw
  obtain ⟨v,hv,rfl⟩ := yt
  refine ⟨(pack d r).symm (u,v),?_,?_⟩
  · rw [joint,mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hu,hv⟩
  simp only [jointLift,left_pack,right_pack,proj_tensor]

lemma joint_cont (ax : ProjAlg n X) (ay : ProjAlg m Y)
    (cf : ContinuousOn f (X ∩ W)) (cl : ContinuousOn l (Y ∩ T)) :
    ContinuousOn (jointRead e f l) (pair e X Y ∩ both e W T) := by
  apply (pack d r).symm.continuous.comp_continuousOn
  apply ContinuousOn.prodMk
  · apply cf.comp (diff_base e).continuous.continuousOn
    rintro _ ⟨⟨x,hx,y,hy,rfl⟩,hw,_⟩
    exact ⟨by rwa [base_tensor _ _ (trace_mem ay hy)],hw⟩
  apply cl.comp (diff_fibre e).continuous.continuousOn
  rintro _ ⟨⟨x,hx,y,hy,rfl⟩,_,ht⟩
  exact ⟨by rwa [fibre_tensor _ _ (trace_mem ax hx)],ht⟩

lemma joint_left (hg : HolLiftInto X U g) (hh : HolLiftInto Y V h)
    (lf : ∀ x ∈ U, f (projPt (g x)) = x) (ll : ∀ y ∈ V, l (projPt (h y)) = y)
    (z : HChartSpace (d+r)) (hz : z ∈ joint U V) :
    jointRead e f l (projPt (jointLift e g h z)) = z := by
  apply (pack d r).injective
  rw [jointRead,ContinuousLinearEquiv.apply_symm_apply,first_joint e hh g hz.2,
    second_joint e hg h hz.1,lf (left d r z) hz.1,ll (right d r z) hz.2]
  rfl

theorem smooth_pair (sx : SmoothProj n d X) (sy : SmoothProj m r Y) :
    SmoothProj N (d+r) (pair e X Y) := by
  refine ⟨alg_pair e sx.1 sy.1,connected_pair e sx.2.1 sy.2.1,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨U,W,g,f,hg,ow,xw,ig,cf,lf,dg⟩ := sx.2.2 _ hx
  obtain ⟨V,T,h,l,hh,ot,yt,ih,cl,ll,dh⟩ := sy.2.2 _ hy
  exact ⟨joint U V,both e W T,jointLift e g h,jointRead e f l,joint_hol e hg hh,
    (ow.preimage (diff_base e).continuous).inter (ot.preimage (diff_fibre e).continuous),
    ⟨by rwa [mem_preimage,base_tensor _ _ (trace_mem sy.1 hy)],
      by rwa [mem_preimage,fibre_tensor _ _ (trace_mem sx.1 hx)]⟩,
    joint_image e sx.1 sy.1 hg hh ig ih,joint_cont e sx.1 sy.1 cf cl,
    joint_left e hg hh lf ll,fun _ hz => joint_immersive e hg hh dg dh hz⟩

end Route04.Bi
end
end

/- H3SegreRead -/
section
/-!
## Reading the first factor of a Segre product

A nonzero column gives a linear homogeneous formula. This proves
both holomorphicity and the dimension bound on images of arbitrary
small supports, including singular ones.
-/
noncomputable section
namespace Route04.Bi
open OMA.S_wp_hodge_conjecture Set Function Filter Projection Morphism
open scoped Classical Topology BigOperators
variable {n m N k : ℕ} (e : Index n m N) {X : Set (HSpace n)} {Y : Set (HSpace m)}
    {z : Vec N}

def readCol (b : Fin (m+1)) (z : Vec N) := z ∘ column e b

lemma has_col (nz : z ≠ 0) : ∃ b, readCol e b z ≠ 0 := by
  obtain ⟨a,h⟩ := Function.ne_iff.mp nz
  refine ⟨(e a).2,fun eq => h ?_⟩
  simpa [readCol,column] using congrFun eq (e a).1

lemma read_point (ax : ProjAlg n X) (ay : ProjAlg m Y)
    (nz : z ≠ 0) (h : projPt z ∈ pair e X Y)
    {b} (ne : readCol e b z ≠ 0) :
    projPt (readCol e b z) = base e (projPt z) := by
  obtain ⟨x,hx,y,hy,eq⟩ := h
  obtain ⟨u,nu,rfl⟩ := representation ax hx
  obtain ⟨v,nv,rfl⟩ := representation ay hy
  have t : projPt z = projPt (pureRow e u v) := eq.symm.trans (proj_tensor e _ _).symm
  obtain ⟨a,_,p⟩ := (ProjectiveImages.projPt_eq_iff nz (pure_ne e nu nv)).mp t
  have col : readCol e b z = (a * v b) • u := by
    funext i
    simp only [readCol,Function.comp_apply,p,pureRow,column,Equiv.apply_symm_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [← eq,base_tensor e _ (trace_mem ay hy),col]
  exact projPt_smul _ (fun h0 => ne (by rw [col,h0,zero_smul]))

lemma base_lands (ay : ProjAlg m Y) : MapsTo (base e) (pair e X Y) X := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rwa [base_tensor e x (trace_mem ay hy)]

lemma fibre_lands (ax : ProjAlg n X) : MapsTo (fibre e) (pair e X Y) Y := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rwa [fibre_tensor e y (trace_mem ax hx)]

def baseMap : C(HSpace N,HSpace n) := ⟨base e,(diff_base e).continuous⟩

end Route04.Bi
end
end

noncomputable section
namespace Route04.Envelope
open Set Function Module OMA.S_wp_hodge_conjecture Transfer
open Bi Morphism Projection
open scoped Topology Classical BigOperators
variable {n N m M d D u k : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
  {Y : Set (HSpace N)} {F : C(HSpace n,HSpace N)}

/-- Multiply a local tuple by a nonzero entry of the chosen column.
This also handles constant (degree zero) presentations when evaluated
at a zero column elsewhere. -/
lemma pad_regular (r : Regular X F) (ax : ProjAlg n X) (az : ProjAlg m Z)
    (e : Index n m M) : Regular (pair e X Z) (F.comp (baseMap e)) := by
  intro z nz hz
  obtain ⟨b,hb⟩ := has_col e nz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hb
  have h : projPt (readCol e b z) ∈ X := by
    rw [read_point e ax az nz hz hb]
    exact base_lands e az hz
  obtain ⟨j,P,t,v,c⟩ := r _ hb h
  let Q := fun i => MvPolynomial.X (column e b a) * MvPolynomial.rename (column e b) (P i)
  let φ := fun w i => MvPolynomial.eval w (P i)
  have eq (w : Vec M) : (fun i => MvPolynomial.eval w (Q i)) =
      readCol e b w a • φ (readCol e b w) := by
    funext i
    simp only [Q,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_rename,Pi.smul_apply,
      smul_eq_mul,φ,readCol,Function.comp_apply]
  refine ⟨1+j,Q,fun i =>
    (MvPolynomial.isHomogeneous_X _ _).mul (t i).rename_isHomogeneous,?_,?_⟩
  · rw [eq]
    exact smul_ne_zero ha v
  intro w nw iw hw
  rw [eq] at hw ⊢
  have hw' : readCol e b w a ≠ 0 := fun q => hw (by rw [q,zero_smul])
  have nw' : readCol e b w ≠ 0 := fun q => hw' (congrFun q a)
  have hu : φ (readCol e b w) ≠ 0 := fun q => hw (by rw [q,smul_zero])
  have g := read_point e ax az nw iw nw'
  have i : projPt (readCol e b w) ∈ X := by rw [g]; exact base_lands e az iw
  rw [projPt_smul _ hw']
  exact (c _ nw' i hu).trans (congrArg F g)

/-- A single projective space pads the dimension of any smooth source.
The section realizes the original pushforward even for nonsmooth cycles. -/
theorem padded (sx : SmoothProj n d X) (lu : d ≤ u) (le : u ≤ D)
    (m : MapsTo F X Y) (r : Regular X F) (k : ℕ) :
    ∃ (M : ℕ) (U : Set (HSpace M)), SmoothProj M u U ∧
      ∃ (G : C(HSpace M,HSpace N)) (σ : C(HSpace n,HSpace M)),
        MapsTo σ X U ∧ G '' U ⊆ F '' X ∧ (∀ x ∈ X, G (σ x) = F x) ∧
        (∀ b∈supp U k, push (2*k) G b ∈ supp Y k) ∧
        (∀ b∈smoothHodge U u k, push (2*k) G b ∈ smoothHodge Y D k) ∧
        ∀ q, Reads Y D k q → Reads U u k (q.comp (push (2*k) G)) := by
  let a := u-d
  let M := (n+1)*(a+1)-1
  let e : Index n a M := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos a)))
  let Z := Flags.ambient a
  have sz : SmoothProj a a Z := Full.smooth_ambient a
  obtain ⟨z,iz⟩ := sz.2.1.nonempty
  let U := Bi.pair e X Z
  let σ : C(HSpace n,HSpace M) :=
    ⟨fun x => tensor e x z,(continuous_tensor e).comp (continuous_id.prodMk continuous_const)⟩
  have sσ : MapsTo σ X U := fun x i => ⟨x,i,z,iz,rfl⟩
  have s : SmoothProj M u U := by
    have eq : d+a=u := Nat.add_sub_of_le lu
    exact eq ▸ smooth_pair e sx sz
  let R := F.comp (baseMap e)
  have t : MapsTo R U Y := m.comp (base_lands e sz.1)
  obtain ⟨G,b,c,v,w⟩ := compatible s le t (pad_regular r sx.1 sz.1 e) k
  refine ⟨M,U,s,G,σ,sσ,?_,?_,c,v,w⟩
  · rintro _ ⟨x,i,rfl⟩
    exact ⟨base e x,base_lands e sz.1 i,(b i).symm⟩
  intro x i
  exact (b (sσ i)).trans (congrArg F (base_tensor e x (trace_mem sz.1 iz)))

end Route04.Envelope
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro n d u m N T Y s le h F i a k
  exact Route04.Envelope.padded s le h i a k
