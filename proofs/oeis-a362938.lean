import OMAStatements.S_oeis_a362938
import Mathlib

-- Credit: @nbtedit
/-!
# Dissecting a regular even polygon into a monotile (OEIS A362938)

For n = 2t, t ≥ 2, the minimum is floor(t/2).
The lower bound is the new part of this proof. The upper construction is due
to Sloane and Theobald (arXiv:2309.14866, Remark 1.6), formalized by @para1lel
in PR 320164. The reduction into the two bounds was recorded by @green1052.
All proofs are included here. No reduction hypotheses are used.

For the lower bound assign a signed score to a piece at corners with two
noncollinear straight boundary arms of length a and a locally conical germ.
We sample the occupied fraction of a disk of radius b. Both scales can be
chosen small after fixing a finite patch, first a and then b. We do not
assume rectifiability or area zero for simple arcs. A planar incidence
bound controls the number of exceptional points and the total excess
of multiplicities over two. At a double point the two scores cancel.

The outside of the original polygon counts as one additional region. For
a dissection into k pieces the sum of their scores is at least n - 2k - 2.
In the plane we take all tile centres up to distance R and a surrounding
ring of neighbours. Disk packing makes the boundary error per tile less
than one, giving a sum below 2k + 1. Thus n ≤ 4k + 2.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d7ca2e95f211ed4edb7a91df5054844f3e53138/proofs/mo-273408.lean#L1950-L2938 (via LTS Wiki)
/-! ## Part G: bipartite Euler bound (adapted from @JaviSoto, Erdős 604 R2.H1) -/

/- # Euler's edge bound for simple graphs drawn by arcs in the plane

Split each arc into two vertex branches and a middle connector. Rounding the compact pieces
together to a fine square grid preserves their intersections and connectedness. This realizes
the graph as a minor of a finite grid subgraph. Discrete integration identifies grid circulations
with the differences of face potentials, a property preserved by contracting connected branch
sets. Rank-nullity and counting the nonzero entries of face boundaries give the Euler bound.
Credit: @JaviSoto. Sharp bipartite rank corrections by @nbtedit. -/

section

/- Discretization of compact connected drawings by connected subgraphs of the square lattice. -/

open Set Filter Topology

namespace OMA.Grid652

/-- Integer lattice with the four axis-aligned unit steps. -/
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

/-- The nine grid vertices centered on the lower-left corner of the unit square containing p. -/
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)

/-- A finite family of compact connected plane sets admits finite connected lattice models
    with exactly the same intersection relation, and the mesh may be chosen arbitrarily fine. -/
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

open scoped EuclideanGeometry

def coords (p : (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- Joint rasterization for the formal conjecture's Euclidean-space model, including empty sets. -/
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩

end OMA.Grid652

/- Face potentials under deletion and contraction of finite directed networks. -/

open scoped BigOperators

namespace OMA.Grid652

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

/-- Push a function of finite support forward, summing its coefficients over each fiber. -/
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

/-- An exact dual means the divergence-free flows are exactly the edge differences of
    face potentials. The face on either side need not be different. -/
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

/-- Connectedness of a fiber is needed only to route the difference of two unit sources
    along its internal edges. The equivalence closure of edge endpoint pairs suffices. -/
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

/-- Contract connected internal branch sets by forgetting their edges in the dual. -/
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

/-- Each oriented edge is indexed by its head, with horizontal edges in the left summand. -/
def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id

/-- A discrete integral on all integer coordinates, based at zero. -/
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

/-- Every finite subgraph of the infinite square lattice has an exact dual. Faces are
    obtained by identifying neighboring unit squares across all omitted grid edges. -/
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]

end OMA.Grid652

/- A linear-algebraic Euler bound from the two faces on either side of an edge.
    Neither facial walks nor a choice of spanning trees are required. -/

open Set Matrix Module
open scoped BigOperators

namespace OMA.Grid652

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
/-- A nonzero circulation on a finite simple graph uses at least three edges. Both the
    ordinary oriented incidence matrix and the unsigned matrix over ZMod 2 satisfy this. -/
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

omit [Fintype V] in
/-- Bipartite variant (added for mo-273408): a nonzero circulation on a finite simple bipartite
    graph uses at least four edges, since three support edges with no vertex of support degree one
    form a triangle. -/
lemma circulation_support_card4 [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (col : V → Bool) (bip : ∀ e, ∀ v ∈ edge e, ∀ w ∈ edge e, v ≠ w → col v ≠ col w)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    4 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e, he⟩ := hz
  have hem : e ∈ S := hs.mpr he
  obtain ⟨u, w, huw, hew⟩ := Finset.card_eq_two.mp (two e)
  have hu : u ∈ edge e := by rw [hew]; simp
  have hw : w ∈ edge e := by rw [hew]; simp
  obtain ⟨f, hf, huf⟩ := another hem hu
  obtain ⟨g, hg, hwg⟩ := another hem hw
  have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
  have hge : g ≠ e := (Finset.mem_erase.mp hg).1
  have hfS : f ∈ S := (Finset.mem_erase.mp hf).2
  have hgS : g ∈ S := (Finset.mem_erase.mp hg).2
  have notboth : ∀ h : E, h ≠ e → u ∈ edge h → w ∈ edge h → False := by
    intro h hh hu' hw'
    have sub : edge e ⊆ edge h := by
      rw [hew]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu'
      · exact hw'
    exact hh (simple (Finset.eq_of_subset_of_card_le sub (by rw [two, two]))).symm
  have hwf : w ∉ edge f := fun h => notboth f hfe huf h
  have hug : u ∉ edge g := fun h => notboth g hge h hwg
  have hfg : f ≠ g := fun h => hug (h ▸ huf)
  obtain ⟨a, b, hab, hfab⟩ := Finset.card_eq_two.mp (two f)
  obtain ⟨x, hxu, hxf⟩ : ∃ x, x ≠ u ∧ x ∈ edge f := by
    by_cases hau : a = u
    · exact ⟨b, fun h => hab (hau.trans h.symm), by rw [hfab]; simp⟩
    · exact ⟨a, hau, by rw [hfab]; simp⟩
  have hxw : x ≠ w := fun h => hwf (h ▸ hxf)
  have hxe : x ∉ edge e := by
    rw [hew]
    simp [hxu, hxw]
  obtain ⟨h, hh, hxh⟩ := another hfS hxf
  have hhf : h ≠ f := (Finset.mem_erase.mp hh).1
  have hhS : h ∈ S := (Finset.mem_erase.mp hh).2
  have hhe : h ≠ e := fun hc => hxe (hc ▸ hxh)
  have hsub : ({e, f, g} : Finset E) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hem
    · exact hfS
    · exact hgS
  have hcard3 : ({e, f, g} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hfe.symm, hge.symm]),
      Finset.card_pair_eq_two_iff.mpr hfg]
  have hSle : S.card ≤ 3 := by
    change S.card < 4 at hcard
    omega
  have hSeq : ({e, f, g} : Finset E) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hSle)
  have hhg : h = g := by
    have hmem : h ∈ ({e, f, g} : Finset E) := hSeq ▸ hhS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · exact absurd h1 hhe
    · exact absurd h1 hhf
    · exact h1
  have hxg : x ∈ edge g := hhg ▸ hxh
  have c1 := bip e u hu w hw huw
  have c2 := bip f u huf x hxf hxu.symm
  have c3 := bip g w hwg x hxg hxw.symm
  revert c1 c2 c3
  cases col u <;> cases col w <;> cases col x <;> simp

/-- A two-colouring that separates the ends of an edge separates any two distinct points of it. -/
lemma bip_pair {α : Type*} [DecidableEq α] (col : α → Bool) {a b : α} (h : col a ≠ col b) :
    ∀ v ∈ ({a, b} : Finset α), ∀ w ∈ ({a, b} : Finset α), v ≠ w → col v ≠ col w := by
  intro v hv w hw hvw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hvw
  · exact h
  · exact fun e => h e.symm
  · exact absurd rfl hvw

/-- Boundary of one dual face. Its value on a primal edge is determined by the two
    adjacent faces, which may coincide. -/
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

/-- Sharp bipartite Euler bound for graphs whose cycle space is generated by edge differences
    of face potentials and whose individual face boundaries have zero divergence. -/
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge)
    (col : V → Bool) (bip : ∀ e, ∀ v ∈ edge e, ∀ w ∈ edge e, v ≠ w → col v ≠ col w)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (sumZero : ∀ z : E → k, ∑ v, M.mulVec z v = 0)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (4 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card4 edge two simple col bip M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  intro size
  have rank_bound (D : Finset F) (omitAt : ∀ c : F → k, ∃ t : k, ∀ f ∈ A, f ∉ D → c f = t) :
      finrank k (LinearMap.ker M.mulVecLin) ≤ D.card := by
    let column (f : D) := B f.val
    have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
      intro z hz
      obtain ⟨c,hc⟩ := hfill z (by exact hz)
      obtain ⟨t, ht⟩ := omitAt c
      have hcomb : z = ∑ f : F, (c f - t) • B f := by
        ext e
        rw [hc]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
          mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        simp
      rw [hcomb]
      apply Submodule.sum_mem
      intro f _
      by_cases hf : f ∈ D
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
      by_cases ha : f ∈ A
      · simp [ht f ha hf]
      · have hzero : B f = 0 := by simpa [A] using ha
        simp [hzero]
    simpa using (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hr : LinearMap.range M.mulVecLin ≠ ⊤ := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    intro htop
    obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp htop (fun w => if w = v then (1:k) else 0)
    change M.mulVec z = _ at hz
    have h := sumZero z
    rw [hz] at h
    simp at h
  have hrange := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hr)
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_top, finrank_pi] at hrange htotal
  have hcount : A.card * 4 ≤ Fintype.card E * 2 := by simpa using doubleCount
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hker := rank_bound (A.erase a) (by
      intro c
      refine ⟨c a, fun f hf hn => ?_⟩
      have hfa : f = a := by
        by_contra hne
        exact hn (Finset.mem_erase.mpr ⟨hne,hf⟩)
      rw [hfa])
    rw [Finset.card_erase_of_mem ha] at hker
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
    omega
  · have hker := rank_bound A (fun c => ⟨0,fun _ h hn => (hn h).elim⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty] at hker
    omega

end OMA.Grid652

/- Every simple graph represented by disjoint connected branch sets in a finite square-grid
    subgraph has at most three times as many edges as vertices. -/

open Set Matrix Module

namespace OMA.Grid652

variable {W V E J F : Type*}

lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (l r : E → F) (hD : ExactDual s t l r) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  have hsum (z : E → ℚ) : ∑ v, Matrix.mulVec M z v = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Finset.sum_mul]
    have ha (w : V) : ∑ v, atom w v = 1 := by
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
      · simp [atom]
      · exact fun v _ h => by simp [atom, Ne.symm h]
    simp [M, Finset.sum_sub_distrib, ha]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple col (fun e => bip_pair col (bip e)) M _ hsum L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']

/-- Extending a finite network along an injective vertex map leaves its cycle space unchanged. -/
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

/-- Exact planar edge bound for any simple grid minor: the finite network has one
    extra edge per desired graph edge and arbitrary connected internal branch edges. -/
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V)))
    (col : V → Bool) (bip : ∀ e : E, col (π (s (.inl e))) ≠ col (π (t (.inl e)))) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple col bip _ _ (exactDual_contract s t l r hD π anchor internal joined)

end OMA.Grid652

/- Turn a family of disjoint vertex patches and disjoint edge connectors into a grid minor. -/

open Set

namespace OMA.Grid652

variable {X V E : Type*}

/-- Follow a walk until it first touches the target, retaining its connected prefix. -/
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)

/-- A bipartite incidence model whose connector patches meet only their two prescribed
    end patches can be refined to disjoint connected branch sets with a single adjacency
    for each edge. -/
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩

/-- An undirected grid adjacency has a canonical horizontal or vertical orientation. -/
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩

/-- Construct the finite grid minor from the branch-set formulation. The orientation of
    each selected bridge follows the canonical orientation of its lattice edge. -/
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  have hbip (e : E) : col (src (.inl e)).1 ≠ col (dst (.inl e)).1 := by
    show col (a e).1 ≠ col (b e).1
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha, hb]; exact bip e
    · rw [ha, hb]; exact fun h => bip e h.symm
  refine euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) ?joined distinct ?simple col hbip
  case simple =>
    intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  case joined =>
    rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

open scoped EuclideanGeometry

/-- The Euler edge bound directly in terms of disjoint compact connected Euclidean patches
    and disjoint compact connected edge corridors with the prescribed incidence relation. -/
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (B : V → Set (EuclideanSpace ℝ (Fin 2))) (C : E → Set (EuclideanSpace ℝ (Fin 2)))
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  let K : V ⊕ E → Set (EuclideanSpace ℝ (Fin 2)) := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple col bip R hR hdis hbridge

end OMA.Grid652

end

/- From compact connected vertex sets and disjoint paths to a bipartite graph bound. -/
/- Incidence counting for connected open regions which may have curved boundaries. -/
noncomputable section
namespace Tile
open Set Metric Filter Topology
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

lemma sum_patch {A B : Set ℂ} (hA : A.Nonempty) (hC : IsCompact A)
    (hP : IsPreconnected A) {X : Type} [Finite X]
    (L : X → Set ℂ) (hc : ∀ x, IsCompact (L x))
    (hp : ∀ x, IsPreconnected (L x)) (ha : ∀ x, (A ∩ L x).Nonempty)
    (hB : B = A ∪ ⋃ x, L x) : B.Nonempty ∧ IsCompact B ∧ IsPreconnected B := by
  subst B
  refine ⟨hA.mono subset_union_left, hC.union (isCompact_iUnion hc), ?_⟩
  obtain ⟨z,hz⟩ := hA
  let M : Option X → Set ℂ := fun q => match q with
    | none => A
    | some x => A ∪ L x
  have he : A ∪ ⋃ x, L x = ⋃ q, M q := by
    ext y
    by_cases h : y ∈ A <;> simp [M, iUnion_option, h]
  rw [he]
  apply isPreconnected_iUnion
  · refine ⟨z, mem_iInter.mpr ?_⟩
    rintro (_ | x)
    · exact hz
    · exact Or.inl hz
  · rintro (_ | x)
    · exact hP
    · obtain ⟨w,hw,hx⟩ := ha x
      exact hP.union w hw hx (hp x)

lemma path_core {U : Set ℂ} (hu : IsPathConnected U) {X : Type} [Finite X]
    (p : X → ℂ) (hp : ∀ x, p x ∈ U) :
    ∃ K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ IsPreconnected K ∧ K ⊆ U ∧ ∀ x, p x ∈ K := by
  obtain ⟨a,ha⟩ := hu.nonempty
  let w (x : X) := hu.joinedIn a ha (p x) (hp x)
  let P (x : X) := Set.range (w x).somePath
  have hP (x : X) : a ∈ P x := ⟨0, (w x).somePath.source⟩
  let K := {a} ∪ ⋃ x, P x
  have pack : K.Nonempty ∧ IsCompact K ∧ IsPreconnected K :=
    sum_patch (singleton_nonempty a) isCompact_singleton isPreconnected_singleton
      P (fun x => isCompact_range (w x).somePath.continuous)
      (fun x => (isConnected_range (w x).somePath.continuous).isPreconnected)
      (fun x => ⟨a,rfl,hP x⟩) rfl
  refine ⟨K,pack.1,pack.2.1,pack.2.2,?_,fun x => Or.inr (mem_iUnion.mpr
    ⟨x,1,(w x).somePath.target⟩)⟩
  refine union_subset (singleton_subset_iff.mpr ha) (iUnion_subset fun x => ?_)
  rintro _ ⟨t, rfl⟩
  exact (w x).somePath_mem t

lemma cutoff_leg (g : ℝ → ℂ) (hg : Continuous g) (K : Set ℂ)
    (hk : IsCompact K) (h0 : g 0 ∉ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Disjoint (g '' Icc 0 r) K := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds h0) :
      g ⁻¹' Kᶜ ∈ 𝓝 (0 : ℝ))
  refine ⟨min (ε/2) 1, by positivity, min_le_right _ _, disjoint_left.mpr ?_⟩
  rintro _ ⟨t,ht,rfl⟩ htK
  apply (show g t ∉ K from he ?_) htK
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_left _ _)).trans_lt (by linarith)

lemma complex_patch {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (B : V → Set ℂ) (C : E → Set ℂ)
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    3 ≤ Fintype.card V → Fintype.card E + 4 ≤ 2 * Fintype.card V := by
  let l := Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine OMA.Grid652.grid_patch_bound s t hne simple col bip (fun v => l '' B v)
    (fun e => l '' C e) (fun v => ⟨(Bprop v).1.image _,
      (Bprop v).2.1.image l.continuous, (Bprop v).2.2.image l l.continuous.continuousOn⟩)
    (fun e => ⟨(Cprop e).1.image l.continuous,(Cprop e).2.image l l.continuous.continuousOn⟩)
    (fun v w h => (Set.disjoint_image_iff l.injective).mpr (BB v w h))
    (fun e f h => (Set.disjoint_image_iff l.injective).mpr (CC e f h))
    (fun e v => (not_congr (Set.disjoint_image_iff l.injective)).trans (touch e v))

/-- Connect each hub H inside its own neighbourhood N to the indicated
    path-connected sets. A path only has to be in the set after time zero. -/
theorem patch_count (S : J → Finset I) (U : I → Set ℂ) (H N : J → Set ℂ)
    (uconn : ∀ i, IsPathConnected (U i))
    (udis : Pairwise fun i i' => Disjoint (U i) (U i'))
    (nsep : Pairwise fun j j' => Disjoint (N j) (N j'))
    (hsub : ∀ j, H j ⊆ N j) (hdis : ∀ i j, Disjoint (U i) (H j))
    (hconn : ∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ IsPreconnected (H j))
    (leg : ∀ j, ∀ i ∈ S j, ∃ g : ℝ → ℂ, Continuous g ∧ g 0 ∈ H j ∧
      MapsTo g (Icc 0 1) (N j) ∧ MapsTo g (Ioc 0 1) (U i))
    (size : 3 ≤ Fintype.card I + Fintype.card J) :
    (∑ j, (S j).card) + 4 ≤ 2 * (Fintype.card I + Fintype.card J) := by
  classical
  let E := Σ j, ↥(S j)
  let row (e : E) := e.2.val
  let col (e : E) := e.1
  have le' (e : E) := leg (col e) (row e) e.2.property
  choose g hg gh gn gu using le'
  have core (i : I) : ∃ K : Set ℂ, K.Nonempty ∧ IsCompact K ∧ IsPreconnected K ∧
      K ⊆ U i ∧ ∀ e : E, row e = i → g e 1 ∈ K := by
    let Z := {e : E // row e = i}
    have h (e : Z) : g e.val 1 ∈ U i := by
      exact (le_of_eq (congrArg U e.property) : U (row e.val) ⊆ U i)
        (gu e.val (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩))
    obtain ⟨K,k₁,k₂,k₃,k₄,k₅⟩ := path_core (uconn i) (fun e : Z => g e.val 1) h
    exact ⟨K,k₁,k₂,k₃,k₄,fun e he => k₅ ⟨e,he⟩⟩
  choose K kne kc kp ku kg using core
  have cut (e : E) := cutoff_leg (g e) (hg e) (⋃ i, K i) (isCompact_iUnion kc) (by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hdis i (col e)) (ku i hi) (gh e))
  choose r rp ru rd using cut
  let L (e : E) := g e '' Icc 0 (r e)
  let C (e : E) := g e '' Icc (r e) 1
  let D (j : J) := H j ∪ ⋃ i : ↥(S j), L ⟨j,i⟩
  have nD (j : J) : D j ⊆ N j := by
    refine union_subset (hsub j) (iUnion_subset fun i => image_subset_iff.mpr fun u hu =>
      gn ⟨j,i⟩ ⟨hu.1,hu.2.trans (ru _)⟩)
  have dK (i : I) (j : J) : Disjoint (K i) (D j) := by
    exact disjoint_union_right.mpr ⟨(hdis i j).mono_left (ku i),
      disjoint_iUnion_right.mpr fun a => (rd ⟨j,a⟩).symm.mono_left (subset_iUnion K i)⟩
  have nC (e : E) : C e ⊆ N (col e) :=
    image_subset_iff.mpr fun _ hu => gn e ⟨(rp e).le.trans hu.1,hu.2⟩
  have uC (e : E) : C e ⊆ U (row e) :=
    image_subset_iff.mpr fun _ hu => gu e ⟨(rp e).trans_le hu.1,hu.2⟩
  let s (e : E) : I ⊕ J := Sum.inl (row e)
  let t (e : E) : I ⊕ J := Sum.inr (col e)
  have rc (e f : E) (h : row e = row f) (h' : col e = col f) : e = f := by
    rcases e with ⟨j,i⟩
    rcases f with ⟨k,a⟩
    change j = k at h'
    subst k
    exact congrArg (Sigma.mk j) (Subtype.ext h)
  have simple : Function.Injective fun e => ({s e, t e} : Finset (I ⊕ J)) := by
    intro e f eq
    dsimp only at eq
    have h : s e ∈ ({s f,t f} : Finset (I ⊕ J)) := eq ▸ (by simp : s e ∈ ({s e,t e} : Finset (I ⊕ J)))
    have l : t e ∈ ({s f,t f} : Finset (I ⊕ J)) := eq ▸ (by simp : t e ∈ ({s e,t e} : Finset (I ⊕ J)))
    simp [s,t] at h l
    exact rc e f h l
  have Bprop (v : I ⊕ J) : (Sum.elim K D v).Nonempty ∧ IsCompact (Sum.elim K D v) ∧
      IsPreconnected (Sum.elim K D v) := by
    cases v with
    | inl i => exact ⟨kne i,kc i,kp i⟩
    | inr j =>
      exact sum_patch (hconn j).1 (hconn j).2.1 (hconn j).2.2
        (fun i : ↥(S j) => L ⟨j,i⟩)
        (fun i => isCompact_Icc.image (hg ⟨j,i⟩))
        (fun i => isPreconnected_Icc.image _ (hg ⟨j,i⟩).continuousOn)
        (fun i => ⟨_,gh ⟨j,i⟩,0,⟨le_rfl,(rp ⟨j,i⟩).le⟩,rfl⟩) rfl
  have BB (v w : I ⊕ J) (h : v ≠ w) : Disjoint (Sum.elim K D v) (Sum.elim K D w) := by
    rcases v with i|j <;> rcases w with a|b
    · exact (udis (fun ha => h (congrArg Sum.inl ha))).mono (ku i) (ku a)
    · exact dK i b
    · exact (dK a j).symm
    · exact (nsep (fun ha => h (congrArg Sum.inr ha))).mono (nD j) (nD b)
  have CC (e f : E) (h : e ≠ f) : Disjoint (C e) (C f) := by
    by_cases hr : row e = row f
    · exact (nsep (fun c => h (rc e f hr c))).mono (nC e) (nC f)
    · exact (udis hr).mono (uC e) (uC f)
  have touch (e : E) (v : I ⊕ J) :
      ¬ Disjoint (C e) (Sum.elim K D v) ↔ s e = v ∨ t e = v := by
    cases v with
    | inl i =>
      simp only [s,t,Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun hn => by_contra fun h => hn ((udis h).mono (uC e) (ku i)), fun h =>
        not_disjoint_iff.mpr ⟨g e 1,⟨1,⟨ru e,le_rfl⟩,rfl⟩,kg i e h⟩⟩
    | inr j =>
      simp only [s,t,Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, false_or]
      refine ⟨fun hn => by_contra fun h => hn ((nsep h).mono (nC e) (nD j)), ?_⟩
      rintro rfl
      exact not_disjoint_iff.mpr ⟨g e (r e),⟨_,⟨le_rfl,ru e⟩,rfl⟩,
        Or.inr (mem_iUnion.mpr ⟨e.2,_,⟨(rp e).le,le_rfl⟩,rfl⟩)⟩
  have bound := complex_patch s t (fun _ => by simp [s,t]) simple
    (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => Bool.false_ne_true)
    (Sum.elim K D) C Bprop
    (fun e => ⟨isCompact_Icc.image (hg e), isPreconnected_Icc.image _ (hg e).continuousOn⟩)
    BB CC touch (by rwa [Fintype.card_sum])
  simpa only [E,Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe] using bound

end Tile
end

/- Incidences at a finite set of seam points. Boundary arcs need not be rectifiable. -/
noncomputable section
namespace Tile
open Set Metric Filter Topology
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

def Hubs (F : Set ℂ) : Prop :=
  ∀ z : ℂ, ∀ W ∈ 𝓝 z, ∃ K : Set ℂ,
    z ∈ K ∧ IsCompact K ∧ IsPreconnected K ∧ K ⊆ insert z F ∧
    K ⊆ W ∧ ∀ᶠ x in 𝓝 z, x ∈ F → x ∈ K

lemma Hubs.iUnion {F : I → Set ℂ} (h : ∀ i, Hubs (F i)) : Hubs (⋃ i, F i) := by
  intro z W hw
  choose K hz hc hp hf hs hn using fun i => h i z W hw
  have hK := sum_patch (singleton_nonempty z) isCompact_singleton
    isPreconnected_singleton K hc hp (fun i => ⟨z,rfl,hz i⟩) rfl
  refine ⟨{z} ∪ ⋃ i, K i,Or.inl rfl,hK.2.1,hK.2.2,?_,?_,?_⟩
  · exact union_subset (singleton_subset_iff.mpr (mem_insert _ _))
      (iUnion_subset fun i => (hf i).trans (insert_subset_insert (subset_iUnion F i)))
  · exact union_subset (singleton_subset_iff.mpr (mem_of_mem_nhds hw)) (iUnion_subset hs)
  · filter_upwards [eventually_all.mpr hn] with x hx
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,hx i hi⟩)

lemma hubs_arc (g : unitInterval → ℂ) (hg : Continuous g) (hi : Function.Injective g) :
    Hubs (range g) := by
  intro z W hw
  by_cases hz : z ∈ range g
  · obtain ⟨t,rfl⟩ := hz
    obtain ⟨b,c,hbc,hm,hs⟩ := exists_Icc_mem_subset_of_mem_nhds
      (hg.continuousAt.preimage_mem_nhds hw : g ⁻¹' W ∈ 𝓝 t)
    refine ⟨g '' Icc b c, mem_image_of_mem g hbc,isCompact_Icc.image hg,
      isPreconnected_Icc.image _ hg.continuousOn, (image_subset_range _ _).trans
        (subset_insert _ _),image_subset_iff.mpr hs,?_⟩
    rw [← mem_nhdsWithin_iff_eventually, ← (hg.isClosedEmbedding hi).isEmbedding.map_nhds_eq]
    exact mem_map.mpr (mem_of_superset hm (subset_preimage_image g _))
  · refine ⟨{z},rfl,isCompact_singleton,isPreconnected_singleton,
      singleton_subset_iff.mpr (mem_insert _ _),singleton_subset_iff.mpr (mem_of_mem_nhds hw),?_⟩
    filter_upwards [(isCompact_range hg).isClosed.isOpen_compl.mem_nhds hz] with x hx
    exact fun h => (hx h).elim

lemma piece_hubs {P : Set ℂ} (h : OMA.S_oeis_a362938.IsPiece P) : Hubs (frontier P) := by
  obtain ⟨_,_,_,m,a,ha,he⟩ := h
  rw [he]
  exact Hubs.iUnion (fun i => hubs_arc _ (ha i).1 (ha i).2)

lemma line_leg {U H N : Set ℂ} {z : ℂ} (hu : IsOpen U) (hz : z ∈ frontier U)
    (hn : N ∈ 𝓝 z) (hh : ∀ᶠ x in 𝓝 z, x ∈ frontier U → x ∈ H) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 ∈ H ∧
      MapsTo g (Icc 0 1) N ∧ MapsTo g (Ioc 0 1) U := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hh)
  obtain ⟨x,hx,hxr⟩ := Metric.mem_closure_iff.mp hz.1 r hr
  let l (s : ℝ) := z + s • (x-z)
  have hl : Continuous l := by unfold l; fun_prop
  have lb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : l s ∈ ball z r := by
    rw [mem_ball,dist_eq_norm]
    simp only [l,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    rw [dist_comm,dist_eq_norm] at hxr
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hxr
  let A := Icc (0:ℝ) 1 ∩ l ⁻¹' Uᶜ
  have ha : IsCompact A := isCompact_Icc.inter_right (hu.isClosed_compl.preimage hl)
  have ha0 : (0:ℝ) ∈ A := by
    have hz' : z ∉ U := hu.interior_eq ▸ hz.2
    exact ⟨⟨le_rfl,zero_le_one⟩,show l 0 ∉ U by simpa [l] using hz'⟩
  obtain ⟨c,hc,hm⟩ := ha.exists_isMaxOn ⟨0,ha0⟩ continuousOn_id
  have hc1 : c < 1 := lt_of_le_of_ne hc.1.2 (by
    intro e
    have : l c ∈ U := by simpa [e,l] using hx
    exact hc.2 this)
  let b (s : ℝ) := c + (1 - c)*s
  have hb0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : b s ∈ Icc (0:ℝ) 1 := by
    have hb' := hc.1.1
    unfold b
    exact ⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩
  have hi : MapsTo (l ∘ b) (Ioc 0 1) U := by
    intro s hs
    by_contra h
    have lt : c < b s := by unfold b; nlinarith [hs.1]
    exact lt.not_ge (hm (a := b s) ⟨hb0 s ⟨hs.1.le,hs.2⟩,h⟩)
  have hg : Continuous (l ∘ b) := hl.comp (by unfold b; fun_prop)
  have he : b 0 = c := by simp [b]
  have hcF : l c ∈ frontier U := by
    refine ⟨?_,fun h => hc.2 (interior_subset h)⟩
    have cl : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl,zero_le_one⟩
    simpa only [Function.comp_apply,he] using hi.closure hg cl
  refine ⟨_,hg,?_,fun s hs => (hb (lb _ (hb0 s hs))).1,hi⟩
  simp only [Function.comp_apply,he]
  exact (hb (lb _ hc.1)).2 hcF

lemma sep_nodes (z : J → ℂ) (hz : Function.Injective z) (W : J → Set ℂ)
    (hw : ∀ j, W j ∈ 𝓝 (z j)) : ∃ N : J → Set ℂ, (∀ j, N j ∈ 𝓝 (z j)) ∧
      (∀ j, N j ⊆ W j) ∧ Pairwise (fun j k => Disjoint (N j) (N k)) := by
  let N j := W j ∩ {x | ∀ k, j ≠ k → dist x (z j) < dist x (z k)}
  refine ⟨N,fun j => inter_mem (hw j) ?_,fun _ => inter_subset_left,?_⟩
  · apply eventually_all.mpr
    intro k
    by_cases h : j = k
    · exact Eventually.of_forall fun _ hk => (hk h).elim
    · have ev : ∀ᶠ x in 𝓝 (z j), dist x (z j) < dist x (z k) :=
        (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds
          (by simpa using dist_pos.mpr (hz.ne h))
      exact ev.mono fun _ hx _ => hx
  · intro j k h
    exact disjoint_left.mpr fun _ a b => (a.2 k h).not_ge (b.2 j h.symm).le

structure Region (A : Set ℂ) : Prop where
  closed : IsClosed A
  full : closure (interior A) = A
  conn : IsPathConnected (interior A)
  hubs : Hubs (frontier A)

structure Family (P : I → Set ℂ) : Prop where
  region : ∀ i, Region (P i)
  sep : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))

def seams (P : I → Set ℂ) : Set ℂ := ⋃ i, frontier (P i)

def owners (P : I → Set ℂ) (z : ℂ) : Finset I :=
  Finset.univ.filter fun i => z ∈ P i

@[simp] lemma mem_owners {P : I → Set ℂ} {i : I} {z : ℂ} :
    i ∈ owners P z ↔ z ∈ P i := by simp [owners]

variable {P : I → Set ℂ}

omit [Fintype I] in
lemma Family.away (h : Family P) {i j : I} (hne : i ≠ j) :
    Disjoint (interior (P i)) (P j) := by
  have hd := (h.sep hne).closure_right isOpen_interior
  rwa [(h.region j).full] at hd

omit [Fintype I] in
lemma Family.off_seams (h : Family P) (i : I) : Disjoint (interior (P i)) (seams P) := by
  apply disjoint_iUnion_right.mpr
  intro j
  by_cases e : i = j
  · subst j
    exact disjoint_left.mpr fun _ a b => b.2 a
  · exact (h.away e).mono_right (h.region j).closed.frontier_subset

omit [Fintype I] in
lemma Family.mem_frontier (h : Family P) {p : ℂ} (hp : p ∈ seams P)
    {i : I} (hi : p ∈ P i) : p ∈ frontier (P i) :=
  ⟨subset_closure hi,fun a => disjoint_left.mp (h.off_seams i) a hp⟩

lemma Family.ge_two (h : Family P) {p : ℂ} (hp : 2 ≤ (owners P p).card) :
    p ∈ seams P := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < (owners P p).card from hp)
  exact mem_iUnion.mpr ⟨i,subset_closure (mem_owners.mp hi),
    fun a => disjoint_left.mp (h.away hij) a (mem_owners.mp hj)⟩

omit [Fintype I] in
lemma Family.conduit (h : Family P) {z : ℂ} (hz : z ∈ seams P) {i : I} (hi : z ∈ P i)
    {H N : Set ℂ} (hn : N ∈ 𝓝 z) (hh : ∀ᶠ x in 𝓝 z, x ∈ seams P → x ∈ H) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 ∈ H ∧
      MapsTo g (Icc 0 1) N ∧ MapsTo g (Ioc 0 1) (interior (P i)) := by
  apply line_leg isOpen_interior (z := z) _ hn
  · exact hh.mono fun x hx hf => hx (mem_iUnion.mpr ⟨i,frontier_interior_subset hf⟩)
  · rw [frontier, (h.region i).full,interior_interior]
    exact ⟨hi,(h.mem_frontier hz hi).2⟩

lemma Family.incidence (h : Family P) (z : J → ℂ) (hz : Function.Injective z)
    (hs : ∀ j, z j ∈ seams P)
    (size : 3 ≤ Fintype.card I + Fintype.card J) :
    (∑ j, (owners P (z j)).card) + 4 ≤ 2 * (Fintype.card I + Fintype.card J) := by
  obtain ⟨N,hn,_,nd⟩ := sep_nodes z hz (fun _ => univ) (fun _ => univ_mem)
  have hf : Hubs (seams P) := Hubs.iUnion fun i => (h.region i).hubs
  choose K hk hc hp hu hs' hl using fun j => hf (z j) (N j) (hn j)
  apply patch_count (fun j => owners P (z j)) (fun i => interior (P i)) K N
    (fun i => (h.region i).conn) h.sep nd hs' _ (fun j => ⟨⟨_,hk j⟩,hc j,hp j⟩) _ size
  · exact fun i j => (h.off_seams i).mono_right
      ((hu j).trans (insert_subset (hs j) (Subset.refl _)))
  · exact fun j i hi => h.conduit (hs j) (mem_owners.mp hi) (hn j) (hl j)

def joins (P : I → Set ℂ) : Set ℂ := {p | 3 ≤ (owners P p).card}

lemma Family.incidence_fin (h : Family P) (s : Finset ℂ)
    (hs : ∀ p ∈ s, p ∈ seams P) (size : 3 ≤ Fintype.card I + s.card) :
    (∑ p ∈ s, (owners P p).card) + 4 ≤ 2 * (Fintype.card I + s.card) := by
  have b := h.incidence (fun p : ↥s => p.val) Subtype.val_injective
    (fun p => hs _ p.2) (by rwa [Fintype.card_coe])
  simpa only [Fintype.card_coe, Finset.univ_eq_attach, Finset.sum_attach s
    (fun p => (owners P p).card)] using b

lemma Family.finite_joins (h : Family P) : (joins P).Finite := by
  by_contra hinf
  obtain ⟨s,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * Fintype.card I + 3)
  have h3 (p : ℂ) (hp : p ∈ s) : 3 ≤ (owners P p).card := hsub hp
  have hlim := h.incidence_fin s (fun p hp => h.ge_two (by have := h3 p hp; omega)) (by omega)
  have hsum := Finset.sum_le_sum h3
  rw [Finset.sum_const,smul_eq_mul] at hsum
  omega

lemma Family.excess (h : Family P) (s : Finset ℂ) (hs : ∀ p ∈ s, p ∈ seams P)
    (hb : 2 ≤ Fintype.card I) :
    ∑ p ∈ s, (((owners P p).card : ℝ) - 2) ≤ 2 * Fintype.card I - 4 := by
  by_cases he : s = ∅
  · have : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hb
    rw [he,Finset.sum_empty]
    linarith
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hlim := h.incidence_fin s hs (by omega)
  have hlim' : (∑ p ∈ s, ((owners P p).card : ℝ)) + 4 ≤
      2 * ((Fintype.card I : ℝ) + s.card) := by exact_mod_cast hlim
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

end Tile
end

/- Count additional boundary rays by the same incidence argument. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
variable {P : I → Set ℂ}

def covered (P : I → Set ℂ) (z : ℂ) : Prop := (⋃ i, P i) ∈ 𝓝 z

lemma Family.upper (h : Family P) (z : ℂ) :
    ∀ᶠ x in 𝓝 z, owners P x ⊆ owners P z := by
  have ev : ∀ᶠ x in 𝓝 z, ∀ i, x ∈ P i → z ∈ P i := by
    apply eventually_all.mpr
    intro i
    by_cases hz : z ∈ P i
    · exact Eventually.of_forall fun _ _ => hz
    · filter_upwards [(h.region i).closed.isOpen_compl.mem_nhds hz] with x hx
      exact fun a => (hx a).elim
  exact ev.mono fun _ hx i hi => mem_owners.mpr (hx i (mem_owners.mp hi))

lemma Family.two (h : Family P) {z : ℂ} (hz : covered P z) (hf : z ∈ seams P) :
    2 ≤ (owners P z).card := by
  by_contra! hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp hf
  have hm := mem_owners.mpr ((h.region i).closed.frontier_subset hi)
  apply hi.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.upper z, hz] with x hx hU
  obtain ⟨j,hj⟩ := mem_iUnion.mp hU
  have eq := Finset.card_le_one.mp (show (owners P z).card ≤ 1 by omega)
    j (hx (mem_owners.mpr hj)) i hm
  exact eq ▸ hj

def arm (F : Set ℂ) (z v : ℂ) (a : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) a, z + s • v ∈ F

def directions (F : Set ℂ) (z : ℂ) : Set ℂ :=
  {v | ‖v‖ = 1 ∧ ∃ a : ℝ, 0 < a ∧ arm F z v a}

lemma arm.mono {F : Set ℂ} {z v : ℂ} {a b : ℝ} (h : arm F z v a) (hba : b ≤ a) :
    arm F z v b := fun s hs => h s ⟨hs.1,hs.2.trans hba⟩

lemma arm_dist {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    dist (z + r • v) z = r := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg hr]

lemma star_leg {F H K N : Set ℂ} {z : ℂ} (hz : z ∉ H) (hk : IsCompact K)
    (hsub : K ⊆ H) (hn : ∀ x ∈ K, N ∈ 𝓝 x) (g : ℝ → ℂ) (hg : Continuous g)
    (h0 : g 0 = z) (h1 : g 1 ∈ K) (hf : MapsTo g (Icc 0 1) F)
    (hh : ∀ s ∈ Icc (0:ℝ) 1, g s ∈ H → g s ∈ K) :
    ∃ l : ℝ → ℂ, Continuous l ∧ l 0 ∈ K ∧
      MapsTo l (Icc 0 1) N ∧ MapsTo l (Ioc 0 1) (pathComponentIn (F \ H) z) := by
  let A := Icc (0:ℝ) 1 ∩ g ⁻¹' K
  have ha : IsCompact A := isCompact_Icc.inter_right (hk.isClosed.preimage hg)
  obtain ⟨c,hc,hm⟩ := ha.exists_isMinOn ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩ continuousOn_id
  have hc' : g c ∈ K := hc.2
  have hp : 0 < c := lt_of_le_of_ne hc.1.1 fun e => hz (h0 ▸ hsub (e.symm ▸ hc' : g 0 ∈ K))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (hn _ hc') : g ⁻¹' N ∈ 𝓝 c)
  let b (s : ℝ) := c - min c (δ / 2) * s
  have hmin : 0 < min c (δ / 2) := by positivity
  have hbs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      0 ≤ b s ∧ b s ≤ c ∧ b s ∈ ball c δ := by
    have l : 0 ≤ min c (δ/2) * s := mul_nonneg hmin.le hs.1
    have u := mul_le_of_le_one_right hmin.le hs.2
    have le := min_le_left c (δ/2)
    have lr := min_le_right c (δ/2)
    unfold b
    rw [mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg l]
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨g ∘ b,hg.comp (by unfold b; fun_prop),by simpa [b] using hc',
    fun s hs => hd (hbs _ hs).2.2,?_⟩
  intro s hs
  have hb := (hbs s ⟨hs.1.le,hs.2⟩).1
  have lt : b s < c := sub_lt_self _ (mul_pos hmin hs.1)
  have sub : g '' Icc 0 (b s) ⊆ F \ H := by
    rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (lt.le.trans hc.1.2)⟩
    exact ⟨hf ht',fun h => (ht.2.trans_lt lt).not_ge (hm (a := t) ⟨ht',hh _ ht' h⟩)⟩
  have hcon := ((convex_Icc (0:ℝ) (b s)).isPathConnected (nonempty_Icc.mpr hb)).image hg
  exact hcon.subset_pathComponentIn ⟨0,⟨le_rfl,hb⟩,h0⟩ sub ⟨_,⟨hb,le_rfl⟩,rfl⟩

lemma sep_nodes_open (z : J → ℂ) (hz : Function.Injective z) (W : J → Set ℂ)
    (hw : ∀ j, W j ∈ 𝓝 (z j)) : ∃ N : J → Set ℂ, (∀ j, N j ∈ 𝓝 (z j)) ∧
      (∀ j, N j ⊆ W j) ∧ Pairwise (fun j k => Disjoint (N j) (N k)) ∧ ∀ j, IsOpen (N j) := by
  obtain ⟨V,hv,hs,hd⟩ := sep_nodes z hz W hw
  exact ⟨fun j => interior (V j), fun j => interior_mem_nhds.mpr (hv j),
    fun j => interior_subset.trans (hs j),
    fun _ _ ne => (hd ne).mono interior_subset interior_subset,fun _ => isOpen_interior⟩

lemma Family.star_count (h : Family P) {z : ℂ} (hz : z ∈ seams P)
    (hcov : covered P z) (q : J → ℂ) (g : J → ℝ → ℂ)
    (hg : ∀ j, Continuous (g j)) (h0 : ∀ j, g j 0 = z) (h1 : ∀ j, g j 1 = q j)
    (hf : ∀ j, MapsTo (g j) (Icc 0 1) (seams P))
    (havoid : ∀ j k, j ≠ k → q j ∉ g k '' Icc 0 1)
    (hne : ∀ j, q j ≠ z)
    (hq : ∀ j, covered P (q j) ∧ owners P (q j) ⊆ owners P z) :
    Fintype.card J + 2 ≤ 2 * (owners P z).card := by
  classical
  have hqi : Function.Injective q :=
    fun j k eq => by_contra fun ne => havoid j k ne ⟨1,⟨zero_le_one,le_rfl⟩,(h1 k).trans eq.symm⟩
  let W (j : J) : Set ℂ := {x | x ≠ z ∧ ∀ k, j ≠ k → x ∉ g k '' Icc 0 1}
  have hw (j : J) : W j ∈ 𝓝 (q j) := by
    apply inter_mem (isClosed_singleton.isOpen_compl.mem_nhds (hne j))
    apply eventually_all.mpr
    intro k
    by_cases ne : j = k
    · exact Eventually.of_forall fun _ he => (he ne).elim
    · filter_upwards [(isCompact_Icc.image (hg k)).isClosed.isOpen_compl.mem_nhds
        (havoid j k ne)] with _ hx
      exact fun _ => hx
  obtain ⟨N,hn,nw,nd,no⟩ := sep_nodes_open q hqi W hw
  have qf (j : J) : q j ∈ seams P := h1 j ▸ hf j (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hf1 : Hubs (seams P) := Hubs.iUnion fun i => (h.region i).hubs
  choose K hk hc hp hu hs hl using fun j => hf1 (q j) (N j) (hn j)
  have kf (j : J) : K j ⊆ seams P := (hu j).trans (insert_subset (qf j) (Subset.refl _))
  let H := ⋃ j, K j
  have z0 : z ∉ H := by
    intro H'
    obtain ⟨j,hj⟩ := mem_iUnion.mp H'
    exact (nw j (hs j hj)).1 rfl
  let A := pathComponentIn (seams P \ H) z
  let U : Option ↥(owners P z) → Set ℂ := fun i => match i with
    | none => A
    | some a => interior (P a.val)
  let S : J → Finset (Option ↥(owners P z)) := fun j =>
    Finset.univ.filter fun i => ∀ a, i = some a → q j ∈ P a.val
  have sizeS (j) : 3 ≤ (S j).card := by
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (h.two (hq j).1 (qf j))
    let x : ↥(owners P z) := ⟨a,(hq j).2 ha⟩
    let y : ↥(owners P z) := ⟨b,(hq j).2 hb⟩
    apply Finset.two_lt_card_iff.mpr
    refine ⟨none,some x,some y,by simp [S],?_,?_,by simp,by simp,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi =>
        (congrArg (fun t : ↥(owners P z) => P t.val) (Option.some.inj hi)) ▸
        (show q j ∈ P x.val from mem_owners.mp ha)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi =>
        (congrArg (fun t : ↥(owners P z) => P t.val) (Option.some.inj hi)) ▸
        (show q j ∈ P y.val from mem_owners.mp hb)⟩
    · exact fun e => ne (congrArg Subtype.val (Option.some.inj e))
  have ucon : ∀ i, IsPathConnected (U i) := by
    rintro (_ | i)
    · exact isPathConnected_pathComponentIn ⟨hz,z0⟩
    · exact (h.region i).conn
  have asub : A ⊆ seams P := pathComponentIn_subset.trans sdiff_subset
  have ud : Pairwise fun i i' => Disjoint (U i) (U i') := by
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact (h.off_seams j).symm.mono_left asub
    · exact (h.off_seams i).mono_right asub
    · exact h.sep (fun e => ne (congrArg some (Subtype.ext e)))
  have kd : ∀ i j, Disjoint (U i) (K j) := by
    rintro (_ | i) j
    · exact disjoint_left.mpr fun x hx he =>
        (show x ∈ seams P \ H from pathComponentIn_subset hx).2 (mem_iUnion.mpr ⟨j,he⟩)
    · exact (h.off_seams i).mono_right (kf j)
  have size : 3 ≤ Fintype.card (Option ↥(owners P z)) + Fintype.card J := by
    rw [Fintype.card_option, Fintype.card_coe]
    have := h.two hcov hz
    omega
  have lim := patch_count S U K N ucon ud nd hs kd
    (fun j => ⟨⟨_,hk j⟩,hc j,hp j⟩) (by
      rintro j (_|i) hi
      · refine star_leg z0 (hc j) (subset_iUnion K j) (fun _ hx => (no j).mem_nhds (hs j hx))
          (g j) (hg j) (h0 j) (by rw [h1]; exact hk j) (hf j) ?_
        intro t ht H'
        obtain ⟨k,hk'⟩ := mem_iUnion.mp H'
        by_cases eq : k = j
        · exact eq ▸ hk'
        · exact ((nw k (hs k hk')).2 j eq ⟨t,ht,rfl⟩).elim
      · exact h.conduit (qf j) ((Finset.mem_filter.mp hi).2 i rfl) (hn j) (hl j)) size
  have bs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sizeS j)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at bs
  rw [Fintype.card_option,Fintype.card_coe] at lim
  omega

lemma ray_inj {z v w : ℂ} {r s : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 < r) (hs : 0 ≤ s) (e : z + r • v = z + s • w) : v = w := by
  have he : r = s := (arm_dist hv z hr.le).symm.trans
    ((congrArg (fun x => dist x z) e).trans (arm_dist hw z hs))
  subst s
  exact (smul_right_inj hr.ne').mp (add_left_cancel e)

lemma Family.dir_count (h : Family P) {z : ℂ} (hc : covered P z)
    (s : Finset ℂ) (hs : ∀ v ∈ s, v ∈ directions (seams P) z)
    (hz : z ∈ seams P) : s.card + 2 ≤ 2 * (owners P z).card := by
  have ev : ∀ᶠ x in 𝓝 z, covered P x := by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hc)] with x hx
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem ev (h.upper z))
  have hv (j : ↥s) := (hs j j.property).1
  choose a ha aa using fun j : ↥s => (hs j j.property).2
  let r (j : ↥s) := min (a j) (ε/2)
  have hr (j : ↥s) : 0 < r j := lt_min (ha j) (by positivity)
  let q (j : ↥s) := z + r j • j.val
  let g (j : ↥s) (u : ℝ) := z + (u * r j) • j.val
  have he (j : ↥s) : dist (q j) z = r j := arm_dist (hv j) z (hr j).le
  have hp := h.star_count hz hc q g (fun j => by unfold g; fun_prop)
    (fun j => by simp [g]) (fun j => by simp [g,q])
    (fun j u hu => aa j (u*r j) ⟨mul_nonneg hu.1 (hr j).le,
      (mul_le_of_le_one_left (hr j).le hu.2).trans (min_le_left _ _)⟩)
    (by
      rintro i j ne ⟨u,hu,eq⟩
      exact ne (Subtype.ext (ray_inj (hv i) (hv j) (hr i) (mul_nonneg hu.1 (hr j).le)
        eq.symm)))
    (fun j => dist_pos.mp (by rw [he]; exact hr j))
    (fun j => hb (show q j ∈ ball z ε from by
      rw [mem_ball,he]
      exact (min_le_right _ _).trans_lt (by linarith)))
  simpa only [Fintype.card_coe] using hp

lemma Family.dir_finite (h : Family P) {z : ℂ} (hc : covered P z) :
    (directions (seams P) z).Finite := by
  by_contra hn
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hn (2 * (owners P z).card + 1)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨_,a,ha,af⟩ := (show v ∈ directions (seams P) z from hs hv)
  have hz : z ∈ seams P := by simpa using af 0 ⟨le_rfl,ha.le⟩
  have b := h.dir_count hc s (fun _ h' => hs h') hz
  omega

lemma Family.only_two (h : Family P) {z : ℂ} (hc : covered P z)
    (h2 : (owners P z).card = 2) {v w u : ℂ}
    (hv : v ∈ directions (seams P) z) (hw : w ∈ directions (seams P) z)
    (hu : u ∈ directions (seams P) z) (hvw : v ≠ w) : u = v ∨ u = w := by
  by_contra! ne
  let s : Finset ℂ := {v,w,u}
  have b := h.dir_count hc s (by
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption) (h.ge_two h2.ge)
  have hs : 2 < s.card :=
    Finset.two_lt_card_iff.mpr ⟨v,w,u,by simp [s],by simp [s],by simp [s],
      hvw,ne.1.symm,ne.2.symm⟩
  omega

end Tile
end

/- At multiplicity two, two independent long arms are shared by both regions. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric
open scoped Classical
variable {I : Type} [Fintype I] {P : I → Set ℂ}

def Active (A : Set ℂ) (z : ℂ) (a : ℝ) : Prop :=
  ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ w ≠ v ∧ w ≠ -v ∧
      arm (frontier A) z v a ∧ arm (frontier A) z w a

def LongAt (F : Set ℂ) (z : ℂ) (a : ℝ) : Prop :=
  ∀ v ∈ directions F z, arm F z v a

def Scale (P : I → Set ℂ) (a : ℝ) : Prop :=
  ∀ z ∈ joins P, covered P z → ∀ i, LongAt (frontier (P i)) z (2*a)

lemma Active.at_frontier {A : Set ℂ} {z : ℂ} {a : ℝ} (ha : 0 < a) (h : Active A z a) :
    z ∈ frontier A := by
  obtain ⟨v,w,_,_,_,_,hv,_⟩ := h
  simpa using hv 0 ⟨le_rfl,ha.le⟩

lemma arm.subset {F G : Set ℂ} {z v : ℂ} {a : ℝ} (h : arm F z v a) (hs : F ⊆ G) :
    arm G z v a := fun s ht => hs (h s ht)

omit [Fintype I] in
lemma Family.dir_sub (i : I) (z : ℂ) :
    directions (frontier (P i)) z ⊆ directions (seams P) z := by
  rintro v ⟨hv,a,ha,h⟩
  exact ⟨hv,a,ha,h.subset (subset_iUnion (fun j => frontier (P j)) i)⟩

lemma Family.small_scale (h : Family P) : ∀ᶠ a in 𝓝[>] (0:ℝ), Scale P a := by
  change ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ z ∈ joins P, covered P z → ∀ i,
    LongAt (frontier (P i)) z (2*a)
  refine (eventually_all_finite h.finite_joins).mpr fun z _ => ?_
  by_cases hz : covered P z
  · simp only [hz, true_implies]
    refine eventually_all.mpr fun i => ?_
    have fin := (h.dir_finite hz).subset (Family.dir_sub i z)
    unfold LongAt
    apply (eventually_all_finite fin).mpr
    rintro v ⟨_,r,hr,hv⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))] with a ha
    exact hv.mono (by change a < r/2 at ha; linarith)
  · exact Eventually.of_forall fun _ e => (hz e).elim

lemma Family.owners_const (h : Family P) {S : Set ℂ} (hc : IsPreconnected S)
    (h2 : ∀ z ∈ S, (owners P z).card = 2) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    owners P x = owners P y := by
  let : TopologicalSpace (Finset I) := ⊥
  let : DiscreteTopology (Finset I) := ⟨rfl⟩
  apply hc.constant (f := owners P) _ hx hy
  intro z hz
  refine (continuousWithinAt_const (b := owners P z)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.upper z)] with p hp hs
  exact Finset.eq_of_subset_of_card_le hs (by rw [h2 p hp,h2 z hz])

lemma arm.backwards {F : Set ℂ} {z v : ℂ} {r s : ℝ} (h : arm F z v r)
    (hs : s ≤ r) : arm F (z + s • v) (-v) s := by
  intro u hu
  have he : z + s • v + u • (-v) = z + (s-u) • v := by
    rw [smul_neg,sub_smul,sub_eq_add_neg,add_assoc]
  rw [he]
  exact h _ ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans hs⟩

lemma arm.continue_back {F : Set ℂ} {z v : ℂ} {a s : ℝ}
    (h : arm F (z + s • v) (-v) (2*a)) (hs : s ∈ Icc (0:ℝ) a) :
    arm F z (-v) a := by
  intro u hu
  have he : z + u • (-v) = z + s • v + (s+u) • (-v) := by
    rw [add_smul,smul_neg s,← add_assoc,add_neg_cancel_right]
  rw [he]
  exact h _ ⟨add_nonneg hs.1 hu.1,by linarith [hs.2,hu.2]⟩

lemma Family.share_arm (h : Family P) {a : ℝ} (ha : 0 < a) (scale : Scale P a)
    {z : ℂ} (hc : ∀ x ∈ closedBall z a, covered P x)
    (h2 : (owners P z).card = 2) {i j : I} (hj : z ∈ P j)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (vw : v ≠ w) (ne : -v ≠ w) (av : arm (frontier (P i)) z v a)
    (aw : arm (frontier (P i)) z w a) : arm (frontier (P j)) z v a := by
  have hcz := hc z (mem_closedBall_self ha.le)
  have dv : v ∈ directions (seams P) z := Family.dir_sub i z ⟨hv,a,ha,av⟩
  have dw : w ∈ directions (seams P) z := Family.dir_sub i z ⟨hw,a,ha,aw⟩
  have hnot : v ≠ -v := by
    intro he
    have he' : v = 0 := by
      have := congrArg (fun x => x + v) he
      simp at this
      exact this
    simp [he'] at hv
  let r (s : ℝ) := z + s • v
  have hcard (x : ℂ) (hx : x ∈ r '' Icc 0 a) : (owners P x).card = 2 := by
    obtain ⟨s,hs,rfl⟩ := hx
    have hc' := hc (r s) (show r s ∈ closedBall z a by
      rw [mem_closedBall,arm_dist hv _ hs.1]; exact hs.2)
    have lo := h.two hc' (mem_iUnion.mpr ⟨i,av s hs⟩)
    by_contra he
    have hj' : r s ∈ joins P := show 3 ≤ (owners P (r s)).card by omega
    have pos : 0 < s := lt_of_le_of_ne hs.1 (by
      intro e
      subst s
      exact he (by simpa [r] using h2))
    have dneg : -v ∈ directions (frontier (P i)) (r s) :=
      ⟨by rw [norm_neg,hv],s,pos,av.backwards hs.2⟩
    have hn := (scale _ hj' hc' i _ dneg).continue_back hs
    have dn : -v ∈ directions (seams P) z :=
      Family.dir_sub i z ⟨by rw [norm_neg,hv],a,ha,hn⟩
    exact (h.only_two hcz h2 dv dw dn vw).elim hnot.symm ne
  intro s hs
  have hp : IsPreconnected (r '' Icc 0 a) :=
    isPreconnected_Icc.image _ (by unfold r; fun_prop)
  have hz' : z ∈ r '' Icc 0 a := ⟨0,⟨le_rfl,ha.le⟩,by simp [r]⟩
  have hy := h.owners_const hp hcard hz' (mem_image_of_mem r hs)
  apply h.mem_frontier (mem_iUnion.mpr ⟨i,av s hs⟩)
  exact mem_owners.mp (show j ∈ owners P (r s) from hy ▸ mem_owners.mpr hj)

lemma Family.share_active (h : Family P) {a : ℝ} (ha : 0 < a) (scale : Scale P a)
    {z : ℂ} (hc : ∀ x ∈ closedBall z a, covered P x)
    (h2 : (owners P z).card = 2) {i j : I} (hj : z ∈ P j)
    (act : Active (P i) z a) : Active (P j) z a := by
  obtain ⟨v,w,hv,hw,ne,hn,av,aw⟩ := act
  exact ⟨v,w,hv,hw,ne,hn,
    h.share_arm ha scale hc h2 hj hv hw ne.symm hn.symm av aw,
    h.share_arm ha scale hc h2 hj hw hv ne (by intro e; exact hn (by rw [← e,neg_neg])) aw av⟩

end Tile
end

/- Finiteness of the set of corners at each fixed positive scale. -/
/- A finite union of simple arcs has only finitely many supporting lines
   of straight subsegments of a given positive length. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric
open scoped Classical

def straight (z v : ℂ) (t : ℝ) := z + t • v
def carrier (z v : ℂ) : Set ℂ := range (straight z v)

lemma straight_cont (z v : ℂ) : Continuous (straight z v) := by
  unfold straight
  fun_prop

lemma straight_inj (z : ℂ) {v : ℂ} (hv : ‖v‖ = 1) : Function.Injective (straight z v) := by
  intro t u h
  have h' := add_left_cancel (show z + t • v = z + u • v from h)
  exact (smul_left_injective ℝ (norm_ne_zero_iff.mp (by rw [hv]; norm_num))) h'

def HasWindow (F : Set ℂ) : Prop :=
  ∀ z v : ℂ, ‖v‖ = 1 → ∀ a b : ℝ, a < b →
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      ∀ t ∈ Ioo c d, ∀ᶠ y in 𝓝 (straight z v t), y ∈ F → y ∈ carrier z v

lemma subwindow {f : ℝ → ℂ} {G : Set ℂ} (hf : Continuous f)
    {a b t : ℝ} (ht : t ∈ Ioo a b) (hg : G ∈ 𝓝 (f t)) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ ∀ u ∈ Ioo c d, G ∈ 𝓝 (f u) := by
  have h : Ioo a b ∩ f ⁻¹' interior G ∈ 𝓝 t :=
    inter_mem (isOpen_Ioo.mem_nhds ht) (hf.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.mpr hg))
  obtain ⟨l,r,⟨hlt,htr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨c,hlc,hct⟩ := exists_between hlt
  obtain ⟨d,htd,hdr⟩ := exists_between htr
  exact ⟨c,d,(hs ⟨hlc,hct.trans htr⟩).1.1,hct.trans htd,(hs ⟨hlt.trans htd,hdr⟩).1.2,
    fun _ hu => mem_interior_iff_mem_nhds.mp
      (hs ⟨hlc.trans hu.1,hu.2.trans hdr⟩).2⟩

lemma arc_window (g : unitInterval → ℂ) (hg : Continuous g) (hi : Function.Injective g) :
    HasWindow (range g) := by
  intro z v hv a b hab
  let r := straight z v
  let G := {y | y ∈ range g → y ∈ carrier z v}
  suffices ∃ t ∈ Ioo a b, G ∈ 𝓝 (r t) by
    obtain ⟨t,ht,h⟩ := this
    exact subwindow (straight_cont z v) ht h
  by_cases h : r '' Ioo a b ⊆ range g
  · let A := g ⁻¹' (r '' Ioo a b)
    have emb := (hg.isClosedEmbedding hi).isEmbedding
    have pc : IsPreconnected A := by
      apply emb.isInducing.isPreconnected_image.mp
      rw [show g '' A = r '' Ioo a b from image_preimage_eq_of_subset h]
      exact isPreconnected_Ioo.image _ (straight_cont z v).continuousOn
    obtain ⟨s,has,hsb⟩ := exists_between hab
    obtain ⟨u,hsu,hub⟩ := exists_between hsb
    obtain ⟨p,hp⟩ := h (mem_image_of_mem r (show s ∈ Ioo a b from ⟨has,hsb⟩))
    obtain ⟨q,hq⟩ := h (mem_image_of_mem r (show u ∈ Ioo a b from ⟨has.trans hsu,hub⟩))
    have pq : p ≠ q := fun e => hsu.ne (straight_inj z hv
      (hp.symm.trans ((congrArg g e).trans hq)))
    have pm : p ∈ A := ⟨s,⟨has,hsb⟩,hp.symm⟩
    have qm : q ∈ A := ⟨u,⟨has.trans hsu,hub⟩,hq.symm⟩
    have ne : ∃ c : unitInterval, A ∈ 𝓝 c := by
      rcases lt_or_gt_of_ne pq with e | e
      · obtain ⟨c,lc,cr⟩ := exists_between e
        exact ⟨c,mem_of_superset (Icc_mem_nhds lc cr) (pc.ordConnected.out pm qm)⟩
      · obtain ⟨c,lc,cr⟩ := exists_between e
        exact ⟨c,mem_of_superset (Icc_mem_nhds lc cr) (pc.ordConnected.out qm pm)⟩
    obtain ⟨c,hc⟩ := ne
    obtain ⟨t,ht,he⟩ := (show g c ∈ r '' Ioo a b from (show c ∈ A from mem_of_mem_nhds hc))
    refine ⟨t,ht,?_⟩
    rw [he]
    change ∀ᶠ y in 𝓝 (g c), y ∈ range g → y ∈ carrier z v
    rw [← mem_nhdsWithin_iff_eventually,← emb.map_nhds_eq]
    apply mem_map.mpr
    exact mem_of_superset hc (preimage_mono (image_subset_range r (Ioo a b)))
  · obtain ⟨y,⟨t,ht,rfl⟩,hn⟩ := not_subset.mp h
    exact ⟨t,ht,mem_of_superset ((isCompact_range hg).isClosed.isOpen_compl.mem_nhds hn)
      (fun _ hy he => (hy he).elim)⟩

lemma HasWindow.union {F G : Set ℂ} (h : HasWindow F) (g : HasWindow G) :
    HasWindow (F ∪ G) := by
  intro z v hv a b ab
  obtain ⟨c,d,ac,cd,db,hf⟩ := h z v hv a b ab
  obtain ⟨e,f,ce,ef,fd,hg⟩ := g z v hv c d cd
  refine ⟨e,f,ac.trans ce,ef,fd.trans db,fun t ht => ?_⟩
  filter_upwards [hf t ⟨ce.trans ht.1,ht.2.trans fd⟩,hg t ht] with y hy hy'
  exact fun h => h.elim hy hy'

lemma HasWindow.iUnion {ι : Type} [Fintype ι] {F : ι → Set ℂ} (h : ∀ i, HasWindow (F i)) :
    HasWindow (⋃ i, F i) := by
  have H (s : Finset ι) : HasWindow (⋃ i ∈ s, F i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      intro z v hv a b hab
      obtain ⟨c,ac,cb⟩ := exists_between hab
      obtain ⟨d,cd,db⟩ := exists_between cb
      exact ⟨c,d,ac,cd,db,fun _ _ => Eventually.of_forall fun _ h => h.elim⟩
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i).union ih
  simpa using H Finset.univ

lemma piece_window {P : Set ℂ} (h : OMA.S_oeis_a362938.IsPiece P) :
    HasWindow (frontier P) := by
  obtain ⟨_,_,_,m,a,ha,he⟩ := h
  rw [he]
  exact HasWindow.iUnion (fun i => arc_window _ (ha i).1 (ha i).2)

lemma carrier_sub {z v p w : ℂ} {u t : ℝ} (ne : t ≠ u)
    (hu : straight z v u ∈ carrier p w) (ht : straight z v t ∈ carrier p w) :
    carrier z v ⊆ carrier p w := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,hc⟩ := ht
  rintro _ ⟨s,rfl⟩
  let k := (s-u)/(t-u)
  have hk : k * (t-u) = s-u := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  refine ⟨b + k*(c-b),?_⟩
  calc
    _ = straight p w b + k • (straight p w c - straight p w b) := by
      unfold straight; module
    _ = straight z v u + k • (straight z v t - straight z v u) := by rw [hb,hc]
    _ = straight z v s := by
      unfold straight
      rw [add_sub_add_left_eq_sub,← sub_smul,smul_smul,hk,sub_smul]
      abel

lemma carrier_eq {z v p w : ℂ} {u t : ℝ} (ne : t ≠ u) (hv : ‖v‖ = 1)
    (hu : straight z v u ∈ carrier p w) (ht : straight z v t ∈ carrier p w) :
    carrier z v = carrier p w := by
  refine Subset.antisymm (carrier_sub ne hu ht) ?_
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,hc⟩ := ht
  have hcb : c ≠ b := fun e => ne (straight_inj z hv
    (hc.symm.trans ((congrArg (straight p w) e).trans hb)))
  exact carrier_sub hcb ⟨u,hb.symm⟩ ⟨t,hc.symm⟩

def rods (F : Set ℂ) (a : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ F ∧ ‖p.2‖ = 1 ∧ arm F p.1 p.2 a}

lemma compact_rods {F : Set ℂ} (hf : IsCompact F) (a : ℝ) : IsCompact (rods F a) := by
  have he : rods F a = (F ×ˢ sphere (0:ℂ) 1) ∩
      ⋂ t ∈ Icc (0:ℝ) a, {p : ℂ × ℂ | straight p.1 p.2 t ∈ F} := by
    ext p
    simp [rods,arm,straight,and_assoc]
  rw [he]
  apply (hf.prod (isCompact_sphere _ _)).inter_right
  refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact hf.isClosed.preimage (f := fun p : ℂ × ℂ => straight p.1 p.2 t)
    (by unfold straight; fun_prop)

lemma local_finite_on_compact {X Y : Type} [TopologicalSpace X] {A : Set X}
    (h : IsCompact A) (f : X → Y)
    (hf : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ A → f y = f x) :
    (f '' A).Finite := by
  let U (p : A) := interior {y | y ∈ A → f y = f p.val}
  have sub : A ⊆ ⋃ p : A, U p :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hf x hx)⟩
  obtain ⟨s,hs⟩ := h.elim_finite_subcover U (fun _ => isOpen_interior) sub
  apply (s.finite_toSet.image (fun p => f p.val)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,hpx⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨p,hp,(show f x = f p.val from interior_subset hpx hx).symm⟩

lemma finite_lines {F : Set ℂ} {a : ℝ} (h : IsCompact F) (hw : HasWindow F) (ha : 0 < a) :
    ((fun p : ℂ × ℂ => carrier p.1 p.2) '' rods F a).Finite := by
  apply local_finite_on_compact (compact_rods h a)
  intro x hx
  obtain ⟨c,d,hc,hcd,hd,hwin⟩ := hw _ _ hx.2.1 0 a ha
  obtain ⟨u,hcu,hud⟩ := exists_between hcd
  obtain ⟨t,hut,htd⟩ := exists_between hud
  have ev (s : ℝ) (hs : s ∈ Ioo c d) :
      ∀ᶠ p in 𝓝 x, p ∈ rods F a → straight p.1 p.2 s ∈ carrier x.1 x.2 := by
    have co : Continuous (fun p : ℂ × ℂ => straight p.1 p.2 s) := by unfold straight; fun_prop
    have ht := co.continuousAt (x := x) |>.tendsto
    filter_upwards [ht.eventually (hwin s hs)] with p hp
    intro hm
    exact hp (hm.2.2 s ⟨(hc.trans hs.1).le,(hs.2.trans hd).le⟩)
  filter_upwards [ev u ⟨hcu,hud⟩,ev t ⟨hcu.trans hut,htd⟩] with p hu ht
  exact fun hp => carrier_eq hut.ne' hp.2.1 (hu hp) (ht hp)

lemma carrier_ne {z v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (he : w ≠ v) (hn : w ≠ -v) : carrier z v ≠ carrier z w := by
  intro e
  have h : straight z w 1 ∈ carrier z v := by rw [e]; exact ⟨1,rfl⟩
  obtain ⟨t,ht⟩ := h
  have eq : t • v = w := by simpa [straight] using ht
  have a := congrArg norm eq
  rw [norm_smul,hv,hw,mul_one,Real.norm_eq_abs] at a
  rcases (abs_eq zero_le_one).mp a with rfl|rfl
  · exact he (by simpa using eq.symm)
  · exact hn (by simpa using eq.symm)

lemma carrier_unique {z v p w : ℂ} (hv : ‖v‖ = 1)
    (ne : carrier z v ≠ carrier p w) : (carrier z v ∩ carrier p w).Subsingleton := by
  rintro x ⟨⟨t,rfl⟩,ht⟩ y ⟨⟨u,rfl⟩,hu⟩
  by_cases e : t = u
  · rw [e]
  · exact (ne (carrier_eq e hv hu ht)).elim

lemma active_finite {A : Set ℂ} {a : ℝ} (h : IsCompact (frontier A))
    (hw : HasWindow (frontier A)) (ha : 0 < a) : {p | Active A p a}.Finite := by
  let L := (fun p : ℂ × ℂ => carrier p.1 p.2) '' rods (frontier A) a
  have fl : L.Finite := finite_lines h hw ha
  let W := ⋃ l ∈ L, ⋃ k ∈ (L \ {l}), l ∩ k
  have hf : W.Finite := by
    refine fl.biUnion fun l hl => (show (L \ {l}).Finite from fl.sdiff).biUnion fun k hk => ?_
    have hne : l ≠ k := (show k ≠ l from hk.2).symm
    obtain ⟨⟨z,v⟩,hv,rfl⟩ := hl
    obtain ⟨⟨p,w⟩,_,rfl⟩ := hk.1
    exact (carrier_unique hv.2.1 hne).finite
  apply hf.subset
  intro z hz
  have hm := Active.at_frontier ha (show Active A z a from hz)
  obtain ⟨v,w,hv,hw',e,n,av,aw⟩ := hz
  have lv : carrier z v ∈ L := ⟨(z,v),⟨hm,hv,av⟩,rfl⟩
  have lw : carrier z w ∈ L := ⟨(z,w),⟨hm,hw',aw⟩,rfl⟩
  exact mem_iUnion₂.mpr ⟨_,lv,mem_iUnion₂.mpr
    ⟨_,⟨lw,(carrier_ne hv hw' e n).symm⟩,⟨0,by simp [straight]⟩,⟨0,by simp [straight]⟩⟩⟩

end Tile
end

/- Local invariance under radial contraction. A single missing conical germ is forced. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric
open scoped Classical

variable {I : Type} [Fintype I] {P : I → Set ℂ} {A B : Set ℂ} {z x : ℂ}

/-- The homothety with centre z and ratio s. -/
def shrink (z : ℂ) (s : ℝ) (x : ℂ) : ℂ := z + s • (x-z)

lemma shrink_cont (z : ℂ) (s : ℝ) : Continuous (shrink z s) := by unfold shrink; fun_prop

lemma shrink_open (z : ℂ) {s : ℝ} (hs : 0 < s) : IsOpenMap (shrink z s) :=
  (isOpenMap_add_left z).comp ((isOpenMap_smul₀ hs.ne').comp (isOpenMap_sub_right z))

lemma shrink_dist (z x : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    dist (shrink z s x) z = s * dist x z := by
  rw [shrink, dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,dist_eq_norm x z]

def Cone (A : Set ℂ) (z : ℂ) : Prop :=
  ∀ᶠ x in 𝓝 z, ∀ s ∈ Ioc (0:ℝ) 1, shrink z s x ∈ A ↔ x ∈ A

lemma Cone.compl (h : Cone A z) : Cone Aᶜ z :=
  h.mono fun _ hx s hs => not_congr (hx s hs)

lemma Cone.inter (h : Cone A z) (h' : Cone B z) : Cone (A ∩ B) z :=
  (h.and h').mono fun _ h s hs => and_congr (h.1 s hs) (h.2 s hs)

lemma Cone.union (h : Cone A z) (h' : Cone B z) : Cone (A ∪ B) z :=
  (h.and h').mono fun _ h s hs => or_congr (h.1 s hs) (h.2 s hs)

lemma Cone.congr (h : Cone A z) (he : ∀ᶠ y in 𝓝 z, y ∈ A ↔ y ∈ B) : Cone B z := by
  obtain ⟨r,_,hr⟩ := Metric.eventually_nhds_iff.mp he
  have rpos : 0 < r := by assumption
  filter_upwards [h,ball_mem_nhds z rpos] with x hx hb
  intro s hs
  have lt : dist (shrink z s x) z < r := by
    rw [shrink_dist _ _ hs.1.le]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt hb
  exact (hr lt).symm.trans ((hx s hs).trans (hr (mem_ball.mp hb)))

lemma Cone.outside (h : IsClosed A) (hz : z ∉ A) : Cone A z := by
  exact (show Cone (∅ : Set ℂ) z from Eventually.of_forall fun _ _ _ => Iff.rfl).congr
    ((h.isOpen_compl.eventually_mem hz).mono fun _ hx => iff_of_false (by simp) hx)

lemma Cone.inside (h : A ∈ 𝓝 z) : Cone A z := by
  apply (show Cone (univ : Set ℂ) z from Eventually.of_forall fun _ _ _ => Iff.rfl).congr
  filter_upwards [h] with x hx
  exact iff_of_true trivial hx

lemma Cone.interior (h : Cone A z) : Cone (interior A) z := by
  unfold Cone at *
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  intro s hs
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  constructor
  · intro m
    filter_upwards [hx,(shrink_cont z s).continuousAt.preimage_mem_nhds m] with p hp h'
    exact (hp s hs).mp h'
  · intro m
    refine mem_of_superset ((shrink_open z hs.1).image_mem_nhds (inter_mem m hx)) ?_
    rintro _ ⟨p,⟨hp,hp'⟩,rfl⟩
    exact (hp' s hs).mpr hp

lemma Cone.closure (h : Cone A z) : Cone (closure A) z := by
  simpa only [interior_compl,compl_compl] using h.compl.interior.compl

lemma Cone.boundary (h : Cone A z) : Cone (frontier A) z :=
  h.closure.inter h.interior.compl

lemma Cone.iUnion {F : I → Set ℂ} (h : ∀ i, Cone (F i) z) : Cone (⋃ i, F i) z := by
  unfold Cone at *
  filter_upwards [eventually_all.mpr h] with x hx
  intro s hs
  simp only [mem_iUnion]
  exact exists_congr fun i => hx i s hs

lemma Family.interior_at (h : Family P) (hc : covered P z) (i : I) :
    z ∈ interior (P i) ↔ ∀ j, j ≠ i → z ∉ P j := by
  constructor
  · exact fun a j hne => disjoint_left.mp (h.away hne.symm) a
  intro hn
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h.upper z,hc] with y hy hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  by_cases he : j = i
  · exact he ▸ hj
  · exact (hn j he (mem_owners.mp (hy (mem_owners.mpr hj)))).elim

lemma Family.last_cone (h : Family P) (hc : covered P z) (i : I)
    (co : ∀ j, j ≠ i → Cone (P j) z) : Cone (P i) z := by
  have H := (Cone.iUnion (F := fun j : {j // j ≠ i} => P j.val)
    (fun j => co _ j.property)).compl
  have hi : Cone (interior (P i)) z := by
    apply H.congr
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hc)] with x hx
    rw [h.interior_at (mem_interior_iff_mem_nhds.mp hx) i]
    simp
  simpa only [(h.region i).full] using hi.closure

def unitDir (z x : ℂ) := (dist x z)⁻¹ • (x-z)

lemma dir_norm {z x : ℂ} (h : x ≠ z) : ‖unitDir z x‖ = 1 := by
  have hp := dist_pos.mpr h
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← dist_eq_norm,
    inv_mul_cancel₀ hp.ne']

lemma dir_eq {z x : ℂ} (h : x ≠ z) : straight z (unitDir z x) (dist x z) = x := by
  rw [straight,unitDir,smul_inv_smul₀ (dist_pos.mpr h).ne',add_sub_cancel]

lemma Cone.see (h : Cone A z) (hz : z ∈ frontier A) :
    ∀ᶠ x in 𝓝 z, x ∈ frontier A → x ≠ z → unitDir z x ∈ directions (frontier A) z := by
  filter_upwards [h.boundary] with x hx
  intro hf hn
  have d := dist_pos.mpr hn
  refine ⟨dir_norm hn,dist x z,d,?_⟩
  intro s hs
  by_cases e : s = 0
  · simpa [e] using hz
  have pos := lt_of_le_of_ne hs.1 (Ne.symm e)
  have hi : s / dist x z ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos pos d,(div_le_one d).mpr hs.2⟩
  simpa only [shrink,div_eq_mul_inv,mul_smul,unitDir] using (hx _ hi).mpr hf

def Flat (A : Set ℂ) (z : ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ y in 𝓝 z, y ∈ frontier A → y ∈ carrier z v

lemma carrier_center (z v : ℂ) : z ∈ carrier z v := ⟨0,by simp [straight]⟩

lemma Cone.flat_or_active (h : Cone A z) (hz : z ∈ frontier A)
    {a : ℝ} (hl : LongAt (frontier A) z a) : Flat A z ∨ Active A z a := by
  by_cases H : (directions (frontier A) z).Nonempty
  · obtain ⟨v,hv⟩ := H
    by_cases H' : ∃ w ∈ directions (frontier A) z, w ≠ v ∧ w ≠ -v
    · obtain ⟨w,hw,e,e'⟩ := H'
      exact Or.inr ⟨v,w,hv.1,hw.1,e,e',hl v hv,hl w hw⟩
    · refine Or.inl ⟨v,hv.1,?_⟩
      filter_upwards [h.see hz] with y hy
      intro hf
      by_cases e : y = z
      · exact e.symm ▸ carrier_center z v
      have eq : unitDir z y = v ∨ unitDir z y = -v := by
        by_contra! hn
        exact H' ⟨_,hy hf e,hn⟩
      rcases eq with d|d
      · exact ⟨dist y z,by simpa [d] using dir_eq e⟩
      · exact ⟨-dist y z,by simpa [straight,d] using dir_eq e⟩
  · refine Or.inl ⟨1,norm_one,?_⟩
    filter_upwards [h.see hz] with y hy
    intro hf
    by_cases e : y = z
    · rw [e]; exact carrier_center _ _
    exact (H ⟨_,hy hf e⟩).elim

lemma Family.line_cover (h : Family P) (hc : covered P z) {i : I}
    (hz : z ∈ frontier (P i)) (co : Cone (P i) z) :
    ∃ L : Set ℂ, L.Finite ∧ ∀ᶠ x in 𝓝 z, x ∈ frontier (P i) →
      x ∈ ({z} ∪ ⋃ v ∈ L, carrier z v) := by
  refine ⟨directions (seams P) z,h.dir_finite hc,?_⟩
  filter_upwards [co.see hz] with y hy
  intro hf
  by_cases e : y = z
  · exact Or.inl e
  · exact Or.inr (mem_iUnion₂.mpr ⟨_,Family.dir_sub i z (hy hf e),dist y z,dir_eq e⟩)

end Tile
end

/- Disk fractions sum to one when all incident germs are conical. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

variable {I : Type} [Fintype I] {P : I → Set ℂ} {A B : Set ℂ} {z x : ℂ}

lemma move_area (g : ℂ ≃ᵢ ℂ) (A : Set ℂ) :
    volume (g '' A) = volume A := by
  have h : MeasurePreserving g volume volume := by
    have H := (measurePreserving_add_right volume (g 0)).comp
      g.toRealLinearIsometryEquiv.measurePreserving
    simpa [Function.comp_def] using H
  rw [← h.measure_preimage_emb g.toHomeomorph.measurableEmbedding, g.injective.preimage_image]

lemma line_null (z v : ℂ) : volume (carrier z v) = 0 := by
  by_cases hn : v = 0
  · subst v
    apply measure_mono_null (t := {z}) _ (by simp)
    rintro _ ⟨s,rfl⟩
    simp [straight]
  have hh : (ℝ ∙ v) ≠ (⊤ : Submodule ℝ ℂ) := by
    intro e
    have eq := finrank_span_singleton (K := ℝ) hn
    rw [e,finrank_top,Complex.finrank_real_complex] at eq
    contradiction
  have he : carrier z v = (IsometryEquiv.addLeft z) '' (↑(ℝ ∙ v) : Set ℂ) := by
    ext w
    simp only [carrier,mem_range,straight,mem_image,SetLike.mem_coe,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,⟨s,rfl⟩,rfl⟩
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨s,rfl⟩
  rw [he,move_area,Measure.addHaar_submodule _ _ hh]

lemma disk_area (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = r^2 * Real.pi := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  rfl

lemma disk_pos (z : ℂ) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball z r) := by
  rw [disk_area z hr.le]
  positivity

def frac (A : Set ℂ) (z : ℂ) (b : ℝ) :=
  volume.real (A ∩ ball z b) / volume.real (ball z b)

lemma frac_bounds (A : Set ℂ) (z : ℂ) {b : ℝ} (hb : 0 < b) : frac A z b ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg (disk_pos z hb).le,
    (div_le_one (disk_pos z hb)).mpr (measureReal_mono inter_subset_right measure_ball_ne_top)⟩

lemma frac_move (g : ℂ ≃ᵢ ℂ) (A : Set ℂ) (z : ℂ) (b : ℝ) :
    frac (g '' A) (g z) b = frac A z b := by
  rw [frac,frac,← g.image_ball,← image_inter g.injective]
  simp only [measureReal_def,move_area]

lemma tiny_disks {p : ℂ → Prop} (h : ∀ᶠ x in 𝓝 z, p x) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ x ∈ ball z b, p x := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with b hb
  exact fun x hx => hr' ((mem_ball.mp hx).trans hb)

lemma ae_out {S : Set ℂ} (h : volume S = 0) : ∀ᵐ y : ℂ, y ∉ S := by
  simpa [ae_iff] using h

lemma Family.cut_ae (h : Family P) (hc : covered P z) {i : I}
    (hz : z ∈ frontier (P i)) (co : Cone (P i) z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), (P i ∩ ball z b : Set ℂ) =ᵐ[volume] (interior (P i) ∩ ball z b : Set ℂ) := by
  obtain ⟨L,hL,hl⟩ := h.line_cover hc hz co
  have out : ∀ᵐ y : ℂ, ∀ v ∈ L, y ∉ carrier z v :=
    (ae_ball_iff hL.countable).mpr fun v _ => ae_out (line_null z v)
  filter_upwards [tiny_disks hl] with b hb
  filter_upwards [out,ae_out (show volume ({z} : Set ℂ) = 0 by simp)] with y hy hn
  apply propext
  refine ⟨fun hyi => ⟨?_,hyi.2⟩,fun h => ⟨interior_subset h.1,h.2⟩⟩
  by_contra he
  rcases hb y hyi.2 ⟨subset_closure hyi.1,he⟩ with ha|ha
  · exact hn ha
  obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp ha
  exact hy v hv hv'

lemma Family.frac_sum (h : Family P) (hc : covered P z) (hz : z ∈ seams P)
    (co : ∀ i, Cone (P i) z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∑ i ∈ owners P z, frac (P i) z b = 1 := by
  have HA : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ i ∈ owners P z,
      (P i ∩ ball z b : Set ℂ) =ᵐ[volume] (interior (P i) ∩ ball z b : Set ℂ) :=
    (eventually_all_finset _).mpr fun i hi =>
      h.cut_ae hc (h.mem_frontier hz (mem_owners.mp hi)) (co i)
  filter_upwards [HA,tiny_disks (h.upper z),tiny_disks (show ∀ᶠ x in 𝓝 z, x ∈ ⋃ i, P i from hc),
    self_mem_nhdsWithin] with b ha hb hu hpos
  have ae : (⋃ i ∈ owners P z, interior (P i) ∩ ball z b) =ᵐ[volume] ball z b := by
    filter_upwards [(ae_ball_iff (owners P z).countable_toSet).mpr
      (show ∀ i ∈ (↑(owners P z) : Set I), ∀ᵐ y : ℂ,
        (y ∈ P i ∩ ball z b) = (y ∈ interior (P i) ∩ ball z b) from ha)] with y hy
    apply propext
    change y ∈ (⋃ i ∈ owners P z, interior (P i) ∩ ball z b) ↔ y ∈ ball z b
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨_,_,h⟩; exact h.2
    intro hyb
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu y hyb)
    have hj' := hb y hyb (mem_owners.mpr hj)
    exact ⟨j,hj',cast (hy j hj') ⟨hj,hyb⟩⟩
  have H := measureReal_congr ae
  rw [measureReal_biUnion_finset] at H
  · unfold frac
    rw [← Finset.sum_div,div_eq_iff (disk_pos z hpos).ne',one_mul,← H]
    exact Finset.sum_congr rfl fun i hi => measureReal_congr (ha i hi)
  · exact fun i _ j _ hij => (h.sep hij).mono inter_subset_left inter_subset_left
  · exact fun i _ => (isOpen_interior.inter isOpen_ball).measurableSet

end Tile
end

/- A flat germ of a regular closed region occupies half of a sufficiently small disk. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

variable {A S : Set ℂ} {z v : ℂ} {b : ℝ}

def side (z v x : ℂ) : ℝ := ((x-z)/v).im

lemma side_zero {x : ℂ} (hv : v ≠ 0) : side z v x = 0 ↔ x ∈ carrier z v := by
  constructor
  · intro h
    refine ⟨((x-z)/v).re,?_⟩
    have e : (↑((x-z)/v).re : ℂ) = (x-z)/v := Complex.ext rfl h.symm
    rw [straight,Complex.real_smul,e,div_mul_cancel₀ _ hv,add_sub_cancel]
  · rintro ⟨s,rfl⟩
    rw [side,straight,add_sub_cancel_left,Complex.real_smul,mul_div_cancel_right₀ _ hv]
    exact Complex.ofReal_im _

def halfDisk (z v : ℂ) (b : ℝ) : Set ℂ := ball z b ∩ {x | 0 < side z v x}

lemma halfDisk_convex : Convex ℝ (halfDisk z v b) := by
  apply (convex_ball z b).inter
  intro x hx y hy r s hr hs e
  change 0 < side z v x at hx
  change 0 < side z v y at hy
  change 0 < side z v _
  have he : r • x + s • y - z = r • (x-z) + s • (y-z) := by
    rw [smul_sub,smul_sub,←add_sub_add_comm,←add_smul,e,one_smul]
  rw [side,he,add_div,smul_div_assoc,smul_div_assoc,Complex.add_im,
    Complex.smul_im,Complex.smul_im,smul_eq_mul,smul_eq_mul]
  change 0 < r * side z v x + s * side z v y
  rcases lt_or_eq_of_le hr with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hs hy.le)
  · simp [← h] at e
    simpa [←h,e] using hy

lemma side_neg (z v x : ℂ) : side z (-v) x = - side z v x := by
  simp [side,div_neg]

def flipAt (z : ℂ) := (IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft (z+z))

lemma flip_apply (z x : ℂ) : flipAt z x = z+z-x := by rfl

lemma flip_disk (z v : ℂ) (b : ℝ) :
    flipAt z '' halfDisk z v b = halfDisk z (-v) b := by
  ext y
  obtain ⟨x,rfl⟩ := (flipAt z).surjective y
  rw [(flipAt z).injective.mem_set_image]
  have hz : flipAt z z = z := by rw [flip_apply,add_sub_cancel_right]
  have hd : dist (flipAt z x) z = dist x z := by
    calc
      _ = dist (flipAt z x) (flipAt z z) := by rw [hz]
      _ = _ := (flipAt z).dist_eq _ _
  have he : flipAt z x - z = -(x-z) := by rw [flip_apply]; ring
  simp only [halfDisk,mem_inter_iff,mem_ball,hd,mem_ofPred_eq,side,he,div_neg,neg_div,neg_neg]

lemma half_disk_area (z : ℂ) (hv : v ≠ 0) (b : ℝ) :
    volume.real (halfDisk z v b) + volume.real (halfDisk z v b) = volume.real (ball z b) := by
  have eq : volume.real (halfDisk z v b) = volume.real (halfDisk z (-v) b) := by
    rw [measureReal_def,measureReal_def,← flip_disk,move_area]
  have hd : Disjoint (halfDisk z v b) (halfDisk z (-v) b) := by
    rw [disjoint_left]
    rintro x ⟨_,h⟩ ⟨_,k⟩
    change 0 < side z v x at h
    change 0 < side z (-v) x at k
    rw [side_neg] at k
    linarith
  have hm : MeasurableSet (halfDisk z (-v) b) := by
    apply isOpen_ball.measurableSet.inter
    exact (isOpen_lt continuous_const (show Continuous (side z (-v)) by unfold side; fun_prop)).measurableSet
  nth_rw 2 [eq]
  have fin (w : ℂ) : volume (halfDisk z w b) ≠ ⊤ :=
    ne_of_lt ((measure_mono (show halfDisk z w b ⊆ ball z b from inter_subset_left)).trans_lt
      (lt_top_iff_ne_top.mpr measure_ball_ne_top))
  rw [← measureReal_union hd hm (fin _) (fin _)]
  apply measureReal_congr
  filter_upwards [ae_out (line_null z v)] with y hy
  have ne := mt (side_zero hv).mp hy
  apply propext
  change y ∈ halfDisk z v b ∪ halfDisk z (-v) b ↔ y ∈ ball z b
  simp only [halfDisk,mem_union,mem_inter_iff,mem_ofPred_eq,side_neg,neg_pos,← and_or_left]
  simp [Ne.symm ne]

lemma off_line_hit (ho : IsOpen S) (hz : z ∈ closure S) (hb : 0 < b) (v : ℂ) :
    ∃ y ∈ S ∩ ball z b, y ∉ carrier z v := by
  obtain ⟨x,hx,hx'⟩ := Metric.mem_closure_iff.mp hz b hb
  have pos := (ho.inter isOpen_ball).measure_pos volume
    (show (S ∩ ball z b).Nonempty from ⟨x,hx,by rw [mem_ball,dist_comm]; exact hx'⟩)
  by_contra! h
  exact pos.ne' (measure_mono_null (fun y hy => h y hy) (line_null z v))

lemma half_alternative (h : IsClosed A) (hv : v ≠ 0)
    (hs : ∀ x ∈ ball z b, x ∈ frontier A → x ∈ carrier z v) :
    halfDisk z v b ⊆ interior A ∨ halfDisk z v b ⊆ Aᶜ := by
  apply halfDisk_convex.isPreconnected.subset_or_subset isOpen_interior h.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  rintro x ⟨hx,hp⟩
  by_cases hxA : x ∈ A
  · left
    by_contra n
    exact (ne_of_gt hp) ((side_zero hv).mpr (hs x hx ⟨subset_closure hxA,n⟩))
  · exact Or.inr hxA

lemma carrier_neg (z v : ℂ) : carrier z (-v) = carrier z v := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩; exact ⟨-s,by simp [straight]⟩
  · rintro ⟨s,rfl⟩; exact ⟨-s,by simp [straight]⟩

lemma two_sides {x : ℂ} (hv : v ≠ 0) (h : x ∈ ball z b) (hn : x ∉ carrier z v) :
    x ∈ halfDisk z v b ∨ x ∈ halfDisk z (-v) b := by
  rcases lt_or_gt_of_ne (mt (side_zero hv).mp hn) with a|a
  · exact Or.inr ⟨h,by change 0 < side z (-v) x; rw [side_neg]; exact neg_pos.mpr a⟩
  · exact Or.inl ⟨h,a⟩

lemma frac_half (hv : v ≠ 0) (hb : 0 < b) (h1 : halfDisk z v b ⊆ interior A)
    (h2 : halfDisk z (-v) b ⊆ Aᶜ) : frac A z b = 1/2 := by
  have e : volume.real (A ∩ ball z b) = volume.real (halfDisk z v b) := by
    apply measureReal_congr
    filter_upwards [ae_out (line_null z v)] with y hy
    apply propext
    change y ∈ A ∩ ball z b ↔ y ∈ halfDisk z v b
    refine ⟨fun h => ?_, fun h => ⟨interior_subset (h1 h),h.1⟩⟩
    exact (two_sides hv h.2 hy).resolve_right fun hh => h2 hh h.1
  rw [frac,e,div_eq_iff (disk_pos z hb).ne']
  linarith [half_disk_area z hv b]

lemma Flat.half (f : Flat A z) (h : Region A) (hz : z ∈ frontier A) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), frac A z b = 1/2 := by
  obtain ⟨v,hv,hf⟩ := f
  have ne := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; norm_num)
  filter_upwards [tiny_disks hf,self_mem_nhdsWithin] with b hball hb
  have a := half_alternative h.closed ne hball
  have c := half_alternative h.closed (neg_ne_zero.mpr ne)
    (z := z) (b := b) (by rw [carrier_neg]; exact hball)
  obtain ⟨x,⟨hxi,hxb⟩,hxn⟩ := off_line_hit isOpen_interior
    (show z ∈ closure (interior A) by rw [h.full]; exact h.closed.frontier_subset hz) hb v
  obtain ⟨y,⟨hyi,hyb⟩,hyn⟩ := off_line_hit h.closed.isOpen_compl
    (show z ∈ closure Aᶜ by rw [closure_compl]; exact hz.2) hb v
  rcases a with a|a <;> rcases c with c|c
  · rcases two_sides ne hyb hyn with k|k
    · exact (hyi (interior_subset (a k))).elim
    · exact (hyi (interior_subset (c k))).elim
  · exact frac_half ne hb a c
  · exact frac_half (neg_ne_zero.mpr ne) hb c (by rw [neg_neg]; exact a)
  · rcases two_sides ne hxb hxn with k|k
    · exact (a k (interior_subset hxi)).elim
    · exact (c k (interior_subset hxi)).elim

end Tile
end

/- The local score and the pointwise bound by the excess multiplicity. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

variable {I : Type} {D : Finset I} {u : I → ℝ} {A : Set ℂ} {p : ℂ} {a b : ℝ}

/-- Signed local contribution, in terms of the occupied fraction of a disk. -/
def score (t : ℝ) : ℝ := if t < 1/2 then 4*t-1 else if 1/2 < t then 4*t-3 else 0

lemma score_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : |score t| ≤ 1 := by
  obtain ⟨h1,h2⟩ := ht
  rw [abs_le]
  unfold score
  split_ifs <;> constructor <;> linarith

lemma score_rev (t : ℝ) : score (1-t) = - score t := by
  unfold score
  split_ifs <;> linarith

lemma score_pair (h2 : D.card = 2) (hu : ∑ i ∈ D, u i = 1) :
    ∑ i ∈ D, score (u i) = 0 := by
  obtain ⟨j,k,hne,rfl⟩ := Finset.card_eq_two.mp h2
  simp [hne] at hu ⊢
  rw [show u j = 1-u k by linarith,score_rev,neg_add_cancel]

lemma score_bound_many (hd : 3 ≤ D.card) (hu : ∑ i ∈ D, u i = 1)
    (hp : ∀ i ∈ D, 0 ≤ u i) :
    |∑ i ∈ D, score (u i)| ≤ (D.card : ℝ) - 2 := by
  have hd' : (3:ℝ) ≤ D.card := by exact_mod_cast hd
  rw [abs_le]
  constructor
  · by_cases H : ∀ i ∈ D, u i ≤ 1/2
    · have e := Finset.sum_le_sum (s := D) (f := fun i => 2*u i-1)
        (g := fun i => score (u i)) (by
          intro i hi
          have := H i hi
          have := hp i hi
          unfold score
          split_ifs <;> linarith)
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,Finset.sum_const,nsmul_eq_mul] at e
      linarith
    push Not at H
    obtain ⟨j,hj,h⟩ := H
    have e : ∀ i ∈ D.erase j, u i < 1/2 := by
      intro i hi
      have e := Finset.single_le_sum (f := u) (s := D.erase j)
        (fun k hk => hp k (Finset.mem_of_mem_erase hk)) hi
      rw [← Finset.add_sum_erase D u hj] at hu
      linarith
    rw [← Finset.add_sum_erase D u hj] at hu
    rw [← Finset.add_sum_erase D (fun i => score (u i)) hj]
    rw [Finset.sum_congr rfl (show ∀ i ∈ D.erase j, score (u i) = 4*u i-1 from
      fun i hi => if_pos (e i hi))]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      score,if_neg (not_lt.mpr h.le),if_pos h]
    have hc : ((D.erase j).card : ℝ) + 1 = D.card := by
      exact_mod_cast Finset.card_erase_add_one hj
    linarith
  · have e := Finset.sum_le_sum (s := D) (f := fun i => score (u i))
      (g := fun i => 4*u i-1) (by
        intro i hi
        unfold score
        split_ifs <;> linarith)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,Finset.sum_const,nsmul_eq_mul] at e
    linarith

lemma two_dropped (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1)
    {i j : I} (hi : i ∈ D) (hj : j ∈ D) (hne : j ≠ i) (wi : w i = 0) (wj : w j = 0) :
    |∑ k ∈ D, w k| ≤ (D.card : ℝ) - 2 := by
  have hj' : j ∈ D.erase i := Finset.mem_erase.mpr ⟨hne,hj⟩
  rw [← Finset.add_sum_erase D w hi,← Finset.add_sum_erase (D.erase i) w hj',wi,wj,zero_add,zero_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := (D.erase i).erase j) (fun k _ => hw k)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((D.erase i).card : ℝ) + 1 = D.card := by exact_mod_cast Finset.card_erase_add_one hi
  have hc' : (((D.erase i).erase j).card : ℝ) + 1 = (D.erase i).card := by
    exact_mod_cast Finset.card_erase_add_one hj'
  linarith

def weight (A : Set ℂ) (p : ℂ) (a b : ℝ) :=
  if Active A p a ∧ Cone A p then score (frac A p b) else 0

lemma weight_bound (A : Set ℂ) (p : ℂ) (a : ℝ) (hb : 0 < b) : |weight A p a b| ≤ 1 := by
  unfold weight
  split
  · exact score_bound (frac_bounds _ _ hb)
  · simp

lemma weight_ne (h : weight A p a b ≠ 0) : Active A p a ∧ Cone A p := by
  by_contra n
  exact h (if_neg n)

lemma weight_zero (h : ¬ Active A p a) : weight A p a b = 0 :=
  if_neg fun t => h t.1

variable [Fintype I] {P : I → Set ℂ}

lemma Family.local_bound (h : Family P) (ha : 0 < a) (scale : Scale P a)
    (hz : p ∈ seams P) (cov : ∀ y ∈ closedBall p a, covered P y) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), |∑ i ∈ owners P p, weight (P i) p a b| ≤
      ((owners P p).card : ℝ) - 2 := by
  have hc := cov p (mem_closedBall_self ha.le)
  have ht := h.two hc hz
  by_cases co : ∀ i, Cone (P i) p
  · by_cases h2 : (owners P p).card = 2
    · filter_upwards [h.frac_sum hc hz co] with b hb
      rw [h2]
      by_cases he : ∃ i, Active (P i) p a
      · obtain ⟨i,hi⟩ := he
        have e (j : I) (hj : j ∈ owners P p) : weight (P j) p a b = score (frac (P j) p b) :=
          if_pos ⟨h.share_active ha scale cov h2 (mem_owners.mp hj) hi,co j⟩
        rw [Finset.sum_congr rfl e,score_pair (u := fun j => frac (P j) p b) h2 hb]
        norm_num
      · push Not at he
        simp [weight,he]
    have h3 : 3 ≤ (owners P p).card := by omega
    have e : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ j ∈ owners P p,
        weight (P j) p a b = score (frac (P j) p b) := by
      apply (eventually_all_finset _).mpr
      intro j hj
      have f := h.mem_frontier hz (mem_owners.mp hj)
      have ll : LongAt (frontier (P j)) p a :=
        fun v hv => (scale p h3 hc j v hv).mono (by linarith)
      rcases (co j).flat_or_active f ll with flat|act
      · filter_upwards [flat.half (h.region j) f] with b hb
        simp [weight,hb,score]
      · exact Eventually.of_forall fun _ => if_pos ⟨act,co j⟩
    filter_upwards [e,h.frac_sum hc hz co,self_mem_nhdsWithin] with b he hb hp
    rw [Finset.sum_congr rfl he]
    exact score_bound_many (u := fun i => frac (P i) p b) h3 hb
      (fun i _ => (frac_bounds _ _ hp).1)
  · push Not at co
    obtain ⟨i,hi⟩ := co
    have other : ¬ ∀ j, j ≠ i → Cone (P j) p := fun hn => hi (h.last_cone hc i hn)
    push Not at other
    obtain ⟨j,hne,hj⟩ := other
    have own (k : I) (hk : ¬ Cone (P k) p) : k ∈ owners P p :=
      mem_owners.mpr (by_contra fun he => hk (Cone.outside (h.region k).closed he))
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact two_dropped (fun k => weight (P k) p a b) (fun k => weight_bound _ _ _ hb)
      (own i hi) (own j hj) hne (if_neg fun h => hi h.2) (if_neg fun h => hj h.2)

end Tile
end

/- Sum over a finite patch, then specialize to finite partitions of the whole plane. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

variable {I : Type} [Fintype I] {P : I → Set ℂ} {A : Set ℂ} {p : ℂ} {a b : ℝ}

def total (A : Set ℂ) (a b : ℝ) := ∑ᶠ p : ℂ, weight A p a b

lemma total_eq (s : Finset ℂ) (h : ∀ p, Active A p a → p ∈ s) :
    total A a b = ∑ p ∈ s, weight A p a b :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff.mpr
    fun p hp => h p (weight_ne hp).1)

lemma Family.balance (h : Family P) (ha : 0 < a) (sc : Scale P a)
    (s : Finset ℂ) (hs : ∀ p ∈ s, p ∈ seams P)
    (hc : ∀ p ∈ s, ∀ x ∈ closedBall p a, covered P x) (hd : 2 ≤ Fintype.card I) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), |∑ i, ∑ p ∈ s, weight (P i) p a b| ≤
      2 * Fintype.card I - 4 := by
  have bound : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ p ∈ s,
      |∑ i ∈ owners P p, weight (P i) p a b| ≤ ((owners P p).card : ℝ) - 2 :=
    (eventually_all_finset s).mpr fun p hp => h.local_bound ha sc (hs p hp) (hc p hp)
  filter_upwards [bound] with b hb
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (h.excess s hs hd))
  intro p hp
  rw [← Finset.sum_subset (Finset.subset_univ (owners P p))]
  · exact hb p hp
  · intro i _ hn
    exact weight_zero (fun hw => hn (mem_owners.mpr
      ((h.region i).closed.frontier_subset (hw.at_frontier ha))))

lemma Family.balance_weak (h : Family P) (ha : 0 < a) (sc : Scale P a)
    (s : Finset ℂ) (hs : ∀ p ∈ s, p ∈ seams P)
    (hc : ∀ p ∈ s, ∀ x ∈ closedBall p a, covered P x) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), (∑ i, ∑ p ∈ s, weight (P i) p a b) ≤
      2 * Fintype.card I := by
  by_cases he : s = ∅
  · simp [he]
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hd := (h.two (hc p hp _ (mem_closedBall_self ha.le)) (hs p hp)).trans
    (Finset.card_le_univ _)
  filter_upwards [h.balance ha sc s hs hc hd] with b hb
  exact (le_abs_self _).trans (hb.trans (by linarith))

lemma Family.entire (h : Family P) (hc : (⋃ i, P i) = univ)
    (hf : ∀ i, ∀ a > 0, {p | Active (P i) p a}.Finite) (hd : 2 ≤ Fintype.card I) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      |∑ i, total (P i) a b| ≤ 2 * Fintype.card I - 4 := by
  filter_upwards [h.small_scale,self_mem_nhdsWithin] with a ha hp
  have fin := Set.finite_iUnion (fun i => hf i a hp)
  have hs : ∀ p ∈ fin.toFinset, p ∈ seams P := by
    intro p hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp (fin.mem_toFinset.mp hm)
    exact mem_iUnion.mpr ⟨i,Active.at_frontier hp hi⟩
  have cov (p : ℂ) : covered P p := by rw [covered,hc]; exact univ_mem
  filter_upwards [h.balance hp ha _ hs (fun _ _ x _ => cov x) hd] with b hb
  have e (i : I) : total (P i) a b = ∑ p ∈ fin.toFinset, weight (P i) p a b :=
    total_eq _ (fun _ m => fin.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,m⟩))
  simpa only [e] using hb

open OMA.S_oeis_a362938

lemma piece_region (h : IsPiece A) : Region A :=
  ⟨h.1.isClosed,h.2.2.1,(isOpen_interior.isConnected_iff_isPathConnected.mp h.2.1),piece_hubs h⟩

lemma piece_fin (h : IsPiece A) (a : ℝ) (ha : 0 < a) :
    {p | Active A p a}.Finite := active_finite (h.1.of_isClosed_subset isClosed_frontier h.1.isClosed.frontier_subset) (piece_window h) ha

end Tile
end

/- Invariance under arbitrary isometries, including reflections. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

variable {A : Set ℂ} {p v : ℂ} {a b : ℝ} (g : ℂ ≃ᵢ ℂ)

lemma move_fr (A : Set ℂ) : g '' frontier A = frontier (g '' A) :=
  g.toHomeomorph.image_frontier _

lemma move_in (A : Set ℂ) : g '' interior A = interior (g '' A) :=
  g.toHomeomorph.image_interior _

lemma move_cl (A : Set ℂ) : g '' closure A = closure (g '' A) :=
  g.toHomeomorph.image_closure _

lemma move_symm (A : Set ℂ) : g.symm '' (g '' A) = A := by
  rw [image_image]
  simp

lemma move_shift (p v : ℂ) (s : ℝ) :
    g (p + s • v) = g p + s • g.toRealLinearIsometryEquiv v := by
  have e := map_add g.toRealLinearIsometryEquiv p (s • v)
  rw [map_smul,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply] at e
  exact sub_left_inj.mp (e.trans (by abel))

lemma move_shrink (p x : ℂ) (s : ℝ) :
    g (shrink p s x) = shrink (g p) s (g x) := by
  rw [shrink,shrink,move_shift,map_sub,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    IsometryEquiv.toRealLinearIsometryEquiv_apply,sub_sub_sub_cancel_right]

lemma Cone.move (h : Cone A p) : Cone (g '' A) (g p) := by
  filter_upwards [g.toHomeomorph.isOpenMap.image_mem_nhds h] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  intro s hs
  change shrink (g p) s (g x) ∈ g '' A ↔ g x ∈ g '' A
  rw [← move_shrink,g.injective.mem_set_image,g.injective.mem_set_image]
  exact hx s hs

lemma arm.move (h : arm A p v a) :
    arm (g '' A) (g p) (g.toRealLinearIsometryEquiv v) a := by
  intro s hs
  rw [← move_shift]
  exact mem_image_of_mem g (h _ hs)

lemma Active.move (h : Active A p a) : Active (g '' A) (g p) a := by
  obtain ⟨v,w,hv,hw,e,n,av,aw⟩ := h
  refine ⟨_,_,?_,?_,?_,?_,move_fr g A ▸ av.move g,move_fr g A ▸ aw.move g⟩
  · rw [LinearIsometryEquiv.norm_map,hv]
  · rw [LinearIsometryEquiv.norm_map,hw]
  · exact g.toRealLinearIsometryEquiv.injective.ne e
  · rw [← map_neg]
    exact g.toRealLinearIsometryEquiv.injective.ne n

lemma weight_move (A : Set ℂ) (p : ℂ) (a b : ℝ) :
    weight (g '' A) (g p) a b = weight A p a b := by
  have e : Active (g '' A) (g p) a ∧ Cone (g '' A) (g p) ↔ Active A p a ∧ Cone A p := by
    refine ⟨fun h => ?_,fun h => ⟨h.1.move g,h.2.move g⟩⟩
    simpa only [move_symm,g.symm_apply_apply] using And.intro (h.1.move g.symm) (h.2.move g.symm)
  simp only [weight,e,frac_move]

lemma total_move (A : Set ℂ) (a b : ℝ) : total (g '' A) a b = total A a b := by
  unfold total
  rw [← finsum_comp_equiv g.toEquiv]
  exact finsum_congr (fun p => weight_move g A p a b)

open OMA.S_oeis_a362938

lemma piece_move (h : IsPiece A) : IsPiece (g '' A) := by
  obtain ⟨h1,h2,h3,m,f,h4,h5⟩ := h
  refine ⟨h1.image g.continuous,?_,?_,m,fun i => g ∘ f i,?_,?_⟩
  · rw [← move_in]; exact h2.image g g.continuous.continuousOn
  · rw [← move_in,← move_cl,h3]
  · exact fun i => ⟨g.continuous.comp (h4 i).1,g.injective.comp (h4 i).2⟩
  · rw [← move_fr,h5,image_iUnion]
    simp_rw [range_comp]

lemma move_sep {B : Set ℂ} (h : Disjoint (interior A) (interior B)) :
    Disjoint (interior (g '' A)) (interior (g '' B)) := by
  rw [← move_in,← move_in]
  exact Set.disjoint_image_of_injective g.injective h

end Tile
end

/- A polygonal tile has only finitely many possible corner positions on its boundary. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938
variable {I : Type} [Fintype I] {P : I → Set ℂ} {T : Set ℂ} {p v : ℂ} {a : ℝ}

def corners (T : Set ℂ) := {p | ∃ a > 0, Active T p a}

lemma polygon_corners (ht : IsPolygon T) : (corners T).Finite := by
  obtain ⟨m,x,y,hxy⟩ := ht.2.2.2.2
  let L := Set.range (fun i => carrier (x i) (y i - x i))
  have fl : L.Finite := finite_range _
  let H := {l ∈ L | ∃ z v, ‖v‖ = 1 ∧ l = carrier z v}
  have fh : H.Finite := fl.subset (fun _ h => h.1)
  have sub : frontier T ⊆ ⋃ l ∈ L, l := by
    rw [hxy]
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    rw [segment_eq_image'] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    exact mem_iUnion₂.mpr ⟨_,⟨i,rfl⟩,s,rfl⟩
  have incl (p v : ℂ) (hv : ‖v‖ = 1) (a : ℝ) (ha : 0 < a) (armv : arm (frontier T) p v a) :
      carrier p v ∈ H := by
    refine ⟨?_,p,v,hv,rfl⟩
    by_contra hn
    have fin : (⋃ l ∈ L, carrier p v ∩ l).Finite := by
      apply fl.biUnion
      rintro l hl
      have ne : carrier p v ≠ l := by rintro rfl; exact hn hl
      obtain ⟨i,rfl⟩ := hl
      exact (carrier_unique hv ne).finite
    apply (Icc_infinite ha).image (straight_inj p hv).injOn
    refine fin.subset ?_
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp (sub (armv s hs))
    exact mem_iUnion₂.mpr ⟨l,hl,⟨s,rfl⟩,h⟩
  have fin : (⋃ l ∈ H, ⋃ k ∈ H \ {l}, l ∩ k).Finite := by
    refine fh.biUnion fun l hl => (show (H \ {l}).Finite from fh.sdiff).biUnion fun k hk => ?_
    obtain ⟨z,v,hv,rfl⟩ := hl.2
    obtain ⟨u,w,_,rfl⟩ := hk.1.2
    exact (carrier_unique hv (Ne.symm hk.2)).finite
  apply fin.subset
  rintro p ⟨a,ha,v,w,hv,hw,e,n,av,aw⟩
  exact mem_iUnion₂.mpr ⟨_,incl p v hv a ha av,mem_iUnion₂.mpr
    ⟨_,⟨incl p w hw a ha aw,(carrier_ne hv hw e n).symm⟩,carrier_center _ _,carrier_center _ _⟩⟩

lemma arm_cut {F G : Set ℂ} (h : ∀ᶠ x in 𝓝 p, x ∈ F → x ∈ G)
    (ha : 0 < a) : ∃ r > 0, ∀ v : ℂ, ‖v‖ = 1 → arm F p v a → arm G p v r := by
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min a (s/2),lt_min ha (half_pos hs),?_⟩
  intro v hv hv' t ht
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht.2
  apply hs' _ (hv' t ⟨ht.1,h1⟩)
  rw [dist_self_add_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
  linarith

lemma corner_sub {A : Set ℂ} (h : ∀ᶠ x in 𝓝 p, x ∈ frontier A → x ∈ frontier T)
    (ha : 0 < a) (act : Active A p a) : p ∈ corners T := by
  obtain ⟨r,hr,hsub⟩ := arm_cut h ha
  obtain ⟨v,w,hv,hw,e,n,av,aw⟩ := act
  exact ⟨r,hr,v,w,hv,hw,e,n,hsub v hv av,hsub w hw aw⟩

lemma Family.single_owner (h : Family P) (hu : (⋃ i, P i) = T)
    {i : I} (h1 : ∀ j, j ≠ i → p ∉ P j) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier (P i) → x ∈ frontier T := by
  filter_upwards [eventually_eventually_nhds.mpr (h.upper p)] with x hx
  intro hx'
  have sub : P i ⊆ T := hu ▸ subset_iUnion P i
  refine ⟨closure_mono sub hx'.1,?_⟩
  intro hi
  apply hx'.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hx,mem_interior_iff_mem_nhds.mp hi] with y hy hym
  rw [← hu] at hym
  obtain ⟨j,hj⟩ := mem_iUnion.mp hym
  by_cases he : j = i
  · exact he ▸ hj
  · exact (h1 j he (mem_owners.mp (hy (mem_owners.mpr hj)))).elim

def edgeMarks (P : I → Set ℂ) (T : Set ℂ) :=
  {p ∈ frontier T | ∃ i, p ∈ corners (P i)}

def multiMarks (P : I → Set ℂ) (T : Set ℂ) :=
  {p ∈ frontier T | ∃ i j, j ≠ i ∧ p ∈ P i ∧ p ∈ P j}

lemma Family.finite_marks (h : Family P) (hu : (⋃ i, P i) = T) (ht : IsPolygon T)
    (hf : (multiMarks P T).Finite) : (edgeMarks P T).Finite := by
  apply (hf.union (polygon_corners ht)).subset
  rintro p ⟨hp,i,a,ha,act⟩
  by_cases he : ∀ j, j ≠ i → p ∉ P j
  · exact Or.inr (corner_sub (h.single_owner hu he) ha act)
  · push Not at he
    obtain ⟨j,hj,hj'⟩ := he
    exact Or.inl ⟨hp,i,j,hj,(h.region i).closed.frontier_subset (act.at_frontier ha),hj'⟩

end Tile
end

/- Finite patches of an arbitrary tiling and a uniform bound on boundary contributions. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938
variable {I J : Type} [Fintype I] {P : I → Set ℂ} {T : Set ℂ}
  {g : J → ℂ ≃ᵢ ℂ} {c : ℂ} {r L : ℝ}

structure Layout (P : I → Set ℂ) (T : Set ℂ) : Prop where
  piece : ∀ i, IsPiece (P i)
  cover : (⋃ i, P i) = T
  sep : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))

omit [Fintype I] in
lemma Layout.fam (h : Layout P T) : Family P :=
  ⟨fun i => piece_region (h.piece i),h.sep⟩

omit [Fintype I] in
lemma Layout.sub (h : Layout P T) (i : I) : P i ⊆ T :=
  h.cover ▸ subset_iUnion P i

structure Board (T : Set ℂ) (g : J → ℂ ≃ᵢ ℂ) (c : ℂ) (r L : ℝ) : Prop where
  poly : IsPolygon T
  cover : ∀ x : ℂ, ∃ j, x ∈ g j '' T
  sep : Pairwise (fun i j => Disjoint (interior (g i '' T)) (interior (g j '' T)))
  rp : 0 < r
  rl : r < L
  small : ball c r ⊆ T
  big : T ⊆ ball c L

def batch (P : I → Set ℂ) (g : J → ℂ ≃ᵢ ℂ) (s : Finset J) (k : ↥s × I) :=
  g k.1.val '' P k.2

lemma Board.inside (h : Board T g c r L) (j : J) :
    ball (g j c) r ⊆ interior (g j '' T) := by
  apply interior_maximal _ isOpen_ball
  rw [← IsometryEquiv.image_ball]
  exact image_mono h.small

lemma Board.outside (h : Board T g c r L) (j : J) : g j '' T ⊆ ball (g j c) L := by
  rw [← IsometryEquiv.image_ball]
  exact image_mono h.big

omit [Fintype I] in
lemma Board.batch_family (h : Board T g c r L) (q : Layout P T) (s : Finset J) :
    Family (batch P g s) := by
  refine ⟨fun k => piece_region (piece_move (g k.1) (q.piece k.2)),?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ hn
  by_cases e : i = j
  · subst j
    exact move_sep (g i) (q.sep (show u ≠ v by intro hh; exact hn (by rw [hh])))
  · exact (h.sep (Subtype.val_injective.ne e)).mono
      (interior_mono (image_mono (q.sub u))) (interior_mono (image_mono (q.sub v)))

omit [Fintype I] in
lemma Layout.in_copy (q : Layout P T) (f : ℂ ≃ᵢ ℂ) {x : ℂ} (hx : x ∈ f '' T) :
    ∃ i, x ∈ f '' P i := by
  rwa [← q.cover,image_iUnion,mem_iUnion] at hx

lemma Board.center_fin (h : Board T g c r L) (R : ℝ) :
    {j | dist (g j c) 0 ≤ R}.Finite := by
  let U := fun x : ℂ => ball x r
  have cover : closedBall (0 : ℂ) R ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self h.rp⟩
  obtain ⟨s,hs⟩ := (isCompact_closedBall _ _).elim_finite_subcover U (fun _ => isOpen_ball) cover
  have fin : (⋃ x ∈ s, {j | x ∈ ball (g j c) r}).Finite := by
    apply s.finite_toSet.biUnion
    intro x _
    apply Set.Subsingleton.finite
    intro i hi j hj
    by_contra hn
    exact disjoint_left.mp (h.sep hn) (h.inside i hi) (h.inside j hj)
  refine fin.subset ?_
  intro j hj
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hs (show g j c ∈ closedBall 0 R from hj))
  exact mem_iUnion₂.mpr ⟨x,hx,show dist x (g j c) < r by rw [dist_comm]; exact hx'⟩

def Board.disc (h : Board T g c r L) (R : ℝ) := (h.center_fin R).toFinset

@[simp] lemma Board.mem_disc (h : Board T g c r L) {R : ℝ} {j : J} :
    j ∈ h.disc R ↔ dist (g j c) 0 ≤ R := (h.center_fin R).mem_toFinset

lemma Board.disc_mono (h : Board T g c r L) {R S : ℝ} (hs : R ≤ S) :
    h.disc R ⊆ h.disc S :=
  fun _ hm => h.mem_disc.mpr ((h.mem_disc.mp hm).trans hs)

lemma Board.tile_cover (h : Board T g c r L) {R : ℝ} :
    ball (0:ℂ) (R-L) ⊆ ⋃ j ∈ h.disc R, g j '' T := by
  intro x hx
  obtain ⟨j,hj⟩ := h.cover x
  refine mem_iUnion₂.mpr ⟨j,h.mem_disc.mpr ?_,hj⟩
  have he := mem_ball.mp (h.outside j hj)
  rw [mem_ball] at hx
  rw [dist_comm] at he
  linarith [dist_triangle (g j c) x 0]

omit [Fintype I] in
lemma Board.near (h : Board T g c r L) (q : Layout P T) {R : ℝ} {x : ℂ}
    (hx : dist x 0 < R-L) : covered (batch P g (h.disc R)) x := by
  apply mem_of_superset (isOpen_ball.mem_nhds (show x ∈ ball 0 (R-L) from hx))
  intro y hy
  obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp (h.tile_cover hy)
  obtain ⟨i,hi⟩ := q.in_copy _ hyj
  exact mem_iUnion.mpr ⟨(⟨j,hj⟩,i),hi⟩

lemma Board.has_neighbour (h : Board T g c r L) {R : ℝ} {j : J} {x : ℂ}
    (hx : dist x 0 < R-L) (hf : x ∈ frontier (g j '' T)) :
    ∃ k ∈ h.disc R, k ≠ j ∧ x ∈ g k '' T := by
  by_contra! hn
  have ho (k : ↥(h.disc R)) : ∀ᶠ y in 𝓝 x, k.val ≠ j → y ∉ g k.val '' T := by
    by_cases he : k.val = j
    · simp [he]
    · have closed := (h.poly.1.image (g k.val).continuous).isClosed
      filter_upwards [closed.isOpen_compl.mem_nhds (hn k k.2 he)] with y hy
      exact fun _ => hy
  apply hf.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_all.mpr ho,
    isOpen_ball.mem_nhds (show x ∈ ball 0 (R-L) from hx)] with y hy hy'
  obtain ⟨k,hk,hm⟩ := mem_iUnion₂.mp (h.tile_cover hy')
  by_cases he : k = j
  · exact he ▸ hm
  · exact (hy ⟨k,hk⟩ he hm).elim

lemma Board.lp (h : Board T g c r L) : 0 < L := h.rp.trans h.rl

lemma Board.marks (h : Board T g c r L) (q : Layout P T) : (edgeMarks P T).Finite := by
  apply q.fam.finite_marks q.cover h.poly
  obtain ⟨j,_⟩ := h.cover 0
  let R := dist (g j c) 0 + 2*L
  let s := h.disc R
  have hj : j ∈ s := h.mem_disc.mpr (by dsimp [R]; linarith [h.lp])
  apply Set.Finite.of_finite_image (f := g j) _ (g j).injective.injOn
  apply (h.batch_family q s).finite_joins.subset
  rintro _ ⟨x,⟨hx,i,l,hil,hi,hl⟩,rfl⟩
  have hf : g j x ∈ frontier (g j '' T) := by
    rw [← move_fr]; exact mem_image_of_mem _ hx
  have hb := mem_ball.mp (h.outside j (mem_image_of_mem _ (h.poly.1.isClosed.frontier_subset hx)))
  have hd : dist (g j x) 0 < R-L := by
    dsimp [R]
    linarith [dist_triangle (g j x) (g j c) 0]
  obtain ⟨k,hk,ne,hk'⟩ := h.has_neighbour hd hf
  obtain ⟨u,hu⟩ := q.in_copy _ hk'
  change 2 < (owners (batch P g s) (g j x)).card
  apply Finset.two_lt_card_iff.mpr
  refine ⟨(⟨j,hj⟩,i),(⟨j,hj⟩,l),(⟨k,hk⟩,u),mem_owners.mpr (mem_image_of_mem _ hi),
    mem_owners.mpr (mem_image_of_mem _ hl),mem_owners.mpr hu,?_,?_,?_⟩
  · exact fun e => hil (congrArg Prod.snd e).symm
  · exact fun e => ne (congrArg (fun t : ↥s × I => t.1.val) e).symm
  · exact fun e => ne (congrArg (fun t : ↥s × I => t.1.val) e).symm

omit [Fintype I] in
lemma Layout.mark_pull (q : Layout P T) (f : ℂ ≃ᵢ ℂ) {i : I} {x : ℂ} {a b : ℝ}
    (ha : 0 < a) (hx : x ∉ interior (f '' T)) (hw : weight (f '' P i) x a b ≠ 0) :
    f.symm x ∈ edgeMarks P T := by
  have act := (weight_ne hw).1
  have hm := (q.piece i).1.image f.continuous |>.isClosed.frontier_subset (act.at_frontier ha)
  have hf : x ∈ frontier (f '' T) := ⟨subset_closure ((image_mono (q.sub i)) hm),hx⟩
  have hfr : f.symm x ∈ frontier T := by
    simpa only [move_fr,move_symm] using mem_image_of_mem f.symm hf
  exact ⟨hfr,i,a,ha,by simpa only [move_symm] using act.move f.symm⟩

omit [Fintype I] in
lemma Layout.error_bound (q : Layout P T) (f : ℂ ≃ᵢ ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : (edgeMarks P T).Finite) (s : Finset ℂ)
    (hs : ∀ x ∈ s, x ∉ interior (f '' T)) (i : I) :
    -((edgeMarks P T).ncard : ℝ) ≤ ∑ x ∈ s, weight (f '' P i) x a b := by
  let D := s.filter fun x => weight (f '' P i) x a b ≠ 0
  have hD : D.card ≤ (edgeMarks P T).ncard := by
    have sub : (↑D : Set ℂ) ⊆ f '' edgeMarks P T := by
      intro x hx
      obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hx
      exact ⟨_,q.mark_pull f ha (hs x hm) hw,f.apply_symm_apply _⟩
    simpa only [Set.ncard_coe_finset,Set.ncard_image_of_injective _ f.injective] using
      Set.ncard_le_ncard sub (hf.image f)
  rw [← Finset.sum_subset (show D ⊆ s from Finset.filter_subset _ _)
    (fun x hm hn => by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hm,h⟩))]
  have bd : ∀ x ∈ D, (-1:ℝ) ≤ weight (f '' P i) x a b :=
    fun x _ => (abs_le.mp (weight_bound _ _ _ hb)).1
  have hD' : (D.card : ℝ) ≤ (edgeMarks P T).ncard := by exact_mod_cast hD
  exact le_trans (by rw [Finset.sum_const,nsmul_eq_mul]; linarith) (Finset.sum_le_sum bd)

end Tile
end

/- Retain the full scores of inner tiles, and bound partial scores on the outer ring. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938
variable {I J : Type} [Fintype I] {P : I → Set ℂ} {T : Set ℂ}
  {g : J → ℂ ≃ᵢ ℂ} {c : ℂ} {r L : ℝ}

def tally (P : I → Set ℂ) (f : ℂ ≃ᵢ ℂ) (s : Finset ℂ) (a b : ℝ) :=
  ∑ i, ∑ p ∈ s, weight (f '' P i) p a b

lemma Board.tally_low (h : Board T g c r L) (q : Layout P T) (s t : Finset J)
    (sub : t ⊆ s) (D : Finset ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ j ∈ t, ∀ i p, Active (g j '' P i) p a → p ∈ D)
    (ht : ∀ p ∈ D, ∃ j ∈ t, p ∈ g j '' T) :
    t.card * (∑ i, total (P i) a b) -
      (s \ t).card * (Fintype.card I : ℝ) * (edgeMarks P T).ncard ≤
      ∑ j ∈ s, tally P (g j) D a b := by
  have inner (j : J) (hj : j ∈ t) : tally P (g j) D a b = ∑ i, total (P i) a b := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← total_move (g j) (P i),total_eq D (hs j hj i)]
  have outer (j : J) (hj : j ∈ s \ t) :
      (Fintype.card I : ℝ) * -((edgeMarks P T).ncard : ℝ) ≤ tally P (g j) D a b := by
    have dis (x : ℂ) (hx : x ∈ D) : x ∉ interior (g j '' T) := by
      obtain ⟨k,hk,hxk⟩ := ht x hx
      have ne : j ≠ k := fun e => (Finset.mem_sdiff.mp hj).2 (e.symm ▸ hk)
      have hh : closure (interior (g k '' T)) = g k '' T := by
        rw [← move_in,← move_cl,h.poly.2.2.1]
      exact disjoint_left.mp (show Disjoint (g k '' T) (interior (g j '' T)) from by
        nth_rw 1 [← hh]; exact (h.sep ne.symm).closure_left isOpen_interior) hxk
    have H := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => q.error_bound (g j) ha hb (h.marks q) D dis i)
    simpa only [tally,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using H
  rw [← Finset.sum_sdiff sub,Finset.sum_congr rfl inner,Finset.sum_const,nsmul_eq_mul]
  have H := Finset.sum_le_sum outer
  rw [Finset.sum_const,nsmul_eq_mul] at H
  linarith

lemma Board.batch_bound (h : Board T g c r L) (q : Layout P T) (R : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      (h.disc R).card * ((∑ i, total (P i) a b) - 2 * Fintype.card I) ≤
        (h.disc (R+3*L) \ h.disc R).card * (Fintype.card I : ℝ) *
          ((edgeMarks P T).ncard + 2) := by
  let t := h.disc R
  let s := h.disc (R+3*L)
  have sub : t ⊆ s := h.disc_mono (by linarith [h.lp])
  have fam := h.batch_family q s
  filter_upwards [fam.small_scale,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h.lp)] with a sc ha hal
  change 0 < a at ha
  change a < L at hal
  have fin : (⋃ j ∈ t, ⋃ i, {p | Active (g j '' P i) p a}).Finite :=
    t.finite_toSet.biUnion fun j _ => Set.finite_iUnion
      (fun i => piece_fin (piece_move (g j) (q.piece i)) a ha)
  let D := fin.toFinset
  have hs (j : J) (hj : j ∈ t) (i : I) (p : ℂ) (hm : Active (g j '' P i) p a) : p ∈ D :=
    fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨i,hm⟩⟩)
  have ht (p : ℂ) (hp : p ∈ D) : ∃ j ∈ t, p ∈ g j '' T := by
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp (fin.mem_toFinset.mp hp)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact ⟨j,hj,image_mono (q.sub i) (((q.piece i).1.image (g j).continuous).isClosed.frontier_subset
      (Active.at_frontier ha hi))⟩
  have seam (p : ℂ) (hp : p ∈ D) : p ∈ seams (batch P g s) := by
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp (fin.mem_toFinset.mp hp)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨(⟨j,sub hj⟩,i),Active.at_frontier ha hi⟩
  have cov (p : ℂ) (hp : p ∈ D) (x : ℂ) (hx : x ∈ closedBall p a) :
      covered (batch P g s) x := by
    apply h.near q
    obtain ⟨j,hj,hm⟩ := ht p hp
    have hh := h.mem_disc.mp hj
    have hpm := mem_ball.mp (h.outside j hm)
    rw [mem_closedBall] at hx
    linarith [dist_triangle x p 0,dist_triangle p (g j c) 0]
  filter_upwards [fam.balance_weak ha sc D seam cov,self_mem_nhdsWithin] with b bound hb
  have lo := h.tally_low q s t sub D ha hb hs ht
  have he : (∑ k : ↥s × I, ∑ p ∈ D, weight (batch P g s k) p a b) =
      ∑ j ∈ s, tally P (g j) D a b := by
    rw [Fintype.sum_prod_type,Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun j => tally P (g j) D a b)
  rw [he,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul] at bound
  have e : (s.card : ℝ) = (s \ t).card + (t.card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card sub).symm
  rw [e] at bound
  change (t.card : ℝ) * _ ≤ ((s \ t).card : ℝ) * _ * _
  linarith

end Tile
end

/- A finite disk and annulus comparison suffices. Periodicity is never used. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938
variable {I J : Type} [Fintype I] {P : I → Set ℂ} {T : Set ℂ}
  {g : J → ℂ ≃ᵢ ℂ} {c : ℂ} {r L : ℝ}

lemma Board.main_area (h : Board T g c r L) {Y : ℝ} (hy : L < Y) :
    Y^2 ≤ ((h.disc (Y+L)).card : ℝ) * L^2 := by
  let s := h.disc (Y+L)
  have sub : ball (0:ℂ) Y ⊆ ⋃ j ∈ s, ball (g j c) L := by
    intro x hx
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp (h.tile_cover (R := Y+L) (by simpa using hx))
    exact mem_iUnion₂.mpr ⟨j,hj,h.outside j hm⟩
  have bd : (⋃ j ∈ s, ball (g j c) L) ⊆ ball (0:ℂ) (Y+2*L) := by
    intro x hx
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp hx
    exact mem_ball.mpr (by linarith [mem_ball.mp hm,h.mem_disc.mp hj,dist_triangle x (g j c) 0])
  have H := (measureReal_mono (μ := volume) sub
    (measure_ne_top_of_subset bd measure_ball_ne_top)).trans
    (measureReal_biUnion_finset_le s (fun j => ball (g j c) L))
  simp only [disk_area _ (h.lp.trans hy).le,disk_area _ h.lp.le,Finset.sum_const,nsmul_eq_mul] at H
  exact le_of_mul_le_mul_right (by rw [mul_assoc]; exact H) Real.pi_pos

lemma Board.ring_area (h : Board T g c r L) {Y : ℝ} (hy : L < Y) :
    ((h.disc (Y+L+3*L) \ h.disc (Y+L)).card : ℝ) * r^2 ≤ 35 * L * Y := by
  let s := h.disc (Y+L+3*L) \ h.disc (Y+L)
  have sub : (⋃ j ∈ s, ball (g j c) r) ⊆ ball (0:ℂ) (Y+5*L) \ ball 0 Y := by
    intro x hx
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨hj,hk⟩ := Finset.mem_sdiff.mp hj
    have hin := h.mem_disc.mp hj
    have hout := lt_of_not_ge (mt h.mem_disc.mpr hk)
    rw [mem_ball] at hm
    constructor
    · rw [mem_ball]; linarith [dist_triangle x (g j c) 0,h.rl]
    · rw [mem_ball,not_lt]
      rw [dist_comm] at hm
      linarith [dist_triangle (g j c) x 0,h.rl]
  have dis : (↑s : Set J).PairwiseDisjoint (fun j => ball (g j c) r) :=
    fun i _ j _ ne => (h.sep ne).mono (h.inside i) (h.inside j)
  have H := measureReal_mono (μ := volume) sub
    (measure_ne_top_of_subset sdiff_subset measure_ball_ne_top)
  rw [measureReal_biUnion_finset dis (fun _ _ => isOpen_ball.measurableSet)
        (fun _ _ => measure_ball_ne_top),
    measureReal_sdiff (ball_subset_ball (by linarith [h.lp])) isOpen_ball.measurableSet
      measure_ball_ne_top] at H
  simp only [disk_area _ h.rp.le,disk_area _ (h.lp.trans hy).le,
    disk_area _ (show 0 ≤ Y+5*L by linarith [h.lp]),Finset.sum_const,nsmul_eq_mul] at H
  have e : (s.card : ℝ)*r^2 ≤ (Y+5*L)^2 - Y^2 :=
    le_of_mul_le_mul_right (by rw [mul_assoc,sub_mul]; exact H) Real.pi_pos
  exact e.trans (by nlinarith [mul_lt_mul_of_pos_left hy h.lp])

lemma Board.good_disc (h : Board T g c r L) (M : ℝ) (hm : 0 ≤ M) :
    ∃ R : ℝ, ((h.disc (R+3*L) \ h.disc R).card : ℝ) * M < (h.disc R).card := by
  obtain ⟨Y,hY⟩ := exists_gt (max L (35*L^3*M/r^2))
  obtain ⟨hy,hlarge⟩ := max_lt_iff.mp hY
  refine ⟨Y+L,?_⟩
  have hr := h.rp
  have hl := h.lp
  have hy0 := hl.trans hy
  have H := (div_lt_iff₀ (by positivity : 0 < r^2)).mp hlarge
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ L^2 * r^2 by positivity)
  calc
    _ = (((h.disc (Y+L+3*L) \ h.disc (Y+L)).card : ℝ) * r^2) * (L^2*M) := by ring
    _ ≤ 35 * L * Y * (L^2*M) := mul_le_mul_of_nonneg_right (h.ring_area hy) (by positivity)
    _ = Y * (35 * L^3 * M) := by ring
    _ < Y * (Y*r^2) := mul_lt_mul_of_pos_left H hy0
    _ = Y^2 * r^2 := by ring
    _ ≤ ((h.disc (Y+L)).card : ℝ) * L^2 * r^2 :=
      mul_le_mul_of_nonneg_right (h.main_area hy) (by positivity)
    _ = _ := by ring

lemma Board.limit_score (h : Board T g c r L) (q : Layout P T) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      (∑ i, total (P i) a b) < 2 * Fintype.card I + 1 := by
  obtain ⟨R,hR⟩ := h.good_disc ((Fintype.card I : ℝ) * ((edgeMarks P T).ncard + 2)) (by positivity)
  filter_upwards [h.batch_bound q R] with a ha
  filter_upwards [ha] with b hb
  rw [mul_assoc] at hb
  have e := hb.trans_lt hR
  have mp : (0:ℝ) ≤ (h.disc R).card := by positivity
  by_contra! he
  exact e.not_ge (le_mul_of_one_le_right mp (by linarith))

lemma tiling_limit (q : Layout P T) (poly : IsPolygon T) (tile : TilesPlane T) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      (∑ i, total (P i) a b) < 2 * Fintype.card I + 1 := by
  obtain ⟨c,hc⟩ := poly.2.1.nonempty
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨L,hL⟩ := poly.1.isBounded.subset_ball c
  obtain ⟨A,hu,hm,hd⟩ := tile
  choose g hg using (fun j : A => hm j.val j.property)
  have B : Board T g c r (max L (r+1)) := by
    refine ⟨poly,?_,?_,hr,by linarith [le_max_right L (r+1)],hs,
      hL.trans (ball_subset_ball (le_max_left _ _))⟩
    · intro x
      obtain ⟨U,hU,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ A by rw [hu]; trivial)
      exact ⟨⟨U,hU⟩,by rwa [hg]⟩
    · intro i j ne
      rw [hg,hg]
      exact hd i.property j.property (Subtype.val_injective.ne ne)
  exact B.limit_score q

lemma tiling_upper {k : ℕ} {P : Fin k → Set ℂ} {f : Fin k → ℂ ≃ᵢ ℂ}
    (hp : ∀ i, IsPiece (P i)) (poly : IsPolygon T) (tile : TilesPlane T)
    (part : Partitions (fun i => f i '' P i) T) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      (∑ i, total (P i) a b) < 2*k + 1 := by
  have q : Layout (fun i => f i '' P i) T :=
    ⟨fun i => piece_move (f i) (hp i),part.1,part.2⟩
  simpa only [total_move,Fintype.card_fin] using tiling_limit q poly tile

end Tile
end

/- Area of a sector by polar integration. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open Real
variable {δ b : ℝ}

/-- Symmetric sector about the positive real axis, with half angle π/2 - δ. -/
def wedge (δ : ℝ) : Set ℂ := {x | |x.im| ≤ (cos δ / sin δ)*x.re}

lemma wedge_closed (δ : ℝ) : IsClosed (wedge δ) :=
  isClosed_le Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re)

lemma wedge_polar (hδ : 0 < δ) (hd : δ < π/2) {p : ℝ × ℝ}
    (hp : p ∈ Complex.polarCoord.target) :
    Complex.polarCoord.symm p ∈ wedge δ ↔ |p.2| ≤ π/2 - δ := by
  have hp1 : 0 < p.1 := hp.1
  have hp2 : |p.2| < π := abs_lt.mpr hp.2
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have es : sin |p.2| = |sin p.2| := by
    have nn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg p.2) hp2.le
    rcases le_total 0 p.2 with h|h
    · rw [abs_of_nonneg h] at nn ⊢
      rw [abs_of_nonneg nn]
    · rw [abs_of_nonpos h,sin_neg] at nn ⊢
      rw [abs_of_nonpos (by linarith : sin p.2 ≤ 0)]
  have ec : cos |p.2| = cos p.2 := by
    rcases le_total 0 p.2 with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,cos_neg]
  have eq : 0 ≤ cos (|p.2|+δ) ↔ |p.2| ≤ π/2-δ := by
    constructor
    · intro H
      by_contra! e
      exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith : π / 2 < |p.2|+δ) (by linarith)).not_ge H
    · intro H
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg p.2]) (by linarith)
  rw [← eq,cos_add,es,ec,Complex.polarCoord_symm_apply]
  simp only [wedge,mem_ofPred_eq,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
    zero_add,add_zero,sub_zero,abs_mul,abs_of_pos hp1]
  rw [mul_left_comm (cos δ / sin δ),mul_le_mul_iff_right₀ hp1,div_mul_eq_mul_div,le_div_iff₀ hs]
  constructor <;> intro h <;> linarith

lemma wedge_area (hδ : 0 < δ) (hd : δ < π/2) (hb : 0 < b) :
    volume.real (wedge δ ∩ ball 0 b) = b^2 * (π/2-δ) := by
  let w := π/2 - δ
  let S := wedge δ ∩ ball 0 b
  let D := Ioo (0:ℝ) b ×ˢ Icc (-w) w
  have hw : 0 < w := sub_pos.mpr hd
  have hw' : w < π := by dsimp [w]; linarith
  have ms : MeasurableSet S := (wedge_closed δ).measurableSet.inter isOpen_ball.measurableSet
  have md : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Icc
  have hsub : D ⊆ Complex.polarCoord.target := by
    rintro p ⟨⟨h1,_⟩,h2,h3⟩
    exact ⟨h1,by change -π < p.2; linarith,by change p.2 < π; linarith⟩
  have H : ∀ p ∈ Complex.polarCoord.target, Complex.polarCoord.symm p ∈ S ↔ p ∈ D := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    simp only [S,D,mem_inter_iff,wedge_polar hδ hd hp,mem_ball,dist_zero_right,
      Complex.norm_polarCoord_symm,abs_of_pos h1,mem_prod,mem_Ioo,h1,true_and,mem_Icc,abs_le,w]
    exact and_comm
  change volume.real S = b^2*w
  rw [← integral_indicator_one ms,← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in Complex.polarCoord.target, D.indicator (fun q => q.1 * (1:ℝ)) p := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      dsimp only
      by_cases he : p ∈ D
      · rw [indicator_of_mem he,indicator_of_mem ((H p hp).mpr he)]
        rfl
      · rw [indicator_of_notMem he,indicator_of_notMem (mt (H p hp).mp he),smul_zero]
    _ = (∫ x in Ioo (0:ℝ) b, x) * (∫ _y in Icc (-w) w, (1:ℝ)) := by
      rw [setIntegral_indicator md,inter_eq_self_of_subset_right hsub,Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun x => x) (fun _ => (1:ℝ)) _ _
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb.le,integral_id,
        setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
      ring

end Tile
end

/- Count the exterior of the original convex polygon as a single region. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938
variable {A : Set ℂ}

lemma radial_escape (hc : Convex ℝ A) (h0 : 0 ∈ A) {x : ℂ} (hx : x ∈ Aᶜ)
    {R : ℝ} (hR : ‖x‖ < R) : ∃ y ∈ sphere (0:ℂ) R, JoinedIn Aᶜ x y := by
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx h0)
  let t := R / ‖x‖
  have ht : 1 ≤ t := (one_le_div nx).mpr hR.le
  let y := t • x
  have hy : y ∈ sphere (0:ℂ) R := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (show 0 ≤ t by linarith)]
    exact div_mul_cancel₀ R nx.ne'
  refine ⟨y,hy,?_⟩
  have pc := (convex_segment (𝕜 := ℝ) x y).isPathConnected ⟨x,left_mem_segment _ _ _⟩
  refine (pc.joinedIn x (left_mem_segment _ _ _) y (right_mem_segment _ _ _)).mono ?_
  rintro _ ⟨a,b,ha,hb,e,rfl⟩
  change a • x + b • (t • x) ∉ A
  rw [smul_smul,← add_smul]
  intro hm
  have hk : 1 ≤ a+b*t := by nlinarith
  have hk' : 0 < a+b*t := by linarith
  have h := hc.smul_mem_of_zero_mem h0 hm
    (show (a+b*t)⁻¹ ∈ Icc (0:ℝ) 1 from ⟨(inv_pos.mpr hk').le,inv_le_one_of_one_le₀ hk⟩)
  rw [inv_smul_smul₀ hk'.ne'] at h
  exact hx h

lemma convex_out (hc : Convex ℝ A) (h0 : 0 ∈ A) (hb : IsCompact A) :
    IsPathConnected Aᶜ := by
  obtain ⟨L,hL⟩ := hb.isBounded.subset_ball 0
  have lp : 0 < L := by simpa only [mem_ball,dist_self] using hL h0
  have pc (R : ℝ) (hr : L ≤ R) : IsPathConnected (sphere (0:ℂ) R) :=
    isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      rw [Complex.finrank_real_complex]; norm_num)) _ (lp.le.trans hr)
  have sub (R : ℝ) (hr : L ≤ R) : sphere (0:ℂ) R ⊆ Aᶜ := by
    intro y hy hm
    exact (not_le.mpr (mem_ball.mp (hL hm))) (hr.trans (mem_sphere.mp hy).ge)
  refine isPathConnected_iff.mpr ⟨(pc L le_rfl).nonempty.mono (sub L le_rfl),?_⟩
  intro x hx y hy
  let R := ‖x‖ + ‖y‖ + L
  have hR : L ≤ R := by dsimp [R]; linarith [norm_nonneg x,norm_nonneg y]
  obtain ⟨u,hu,pu⟩ := radial_escape hc h0 hx (show ‖x‖ < R by dsimp [R]; linarith [norm_nonneg y])
  obtain ⟨v,hv,pv⟩ := radial_escape hc h0 hy (show ‖y‖ < R by dsimp [R]; linarith [norm_nonneg x])
  exact pu.trans (((pc R hR).joinedIn _ hu _ hv).mono (sub R hR) |>.trans pv.symm)

def outer (A : Set ℂ) := (interior A)ᶜ

lemma outer_in (h : IsPiece A) : interior (outer A) = Aᶜ := by
  rw [outer,interior_compl,h.2.2.1]

lemma outer_fr (h : IsPiece A) : frontier (outer A) = frontier A := by
  rw [outer,frontier_compl,frontier,frontier,h.2.2.1,interior_interior,h.1.isClosed.closure_eq]

lemma outer_region (h : IsPiece A) (hc : Convex ℝ A) (h0 : 0 ∈ A) : Region (outer A) := by
  refine ⟨isOpen_interior.isClosed_compl,?_,?_,?_⟩
  · rw [outer_in h,closure_compl]; rfl
  · rw [outer_in h]; exact convex_out hc h0 h.1
  · rw [outer_fr h]; exact piece_hubs h

lemma outer_fin (h : IsPiece A) (a : ℝ) (ha : 0 < a) :
    {p | Active (outer A) p a}.Finite := by
  apply active_finite _ _ ha
  · rw [outer_fr h]; exact h.1.of_isClosed_subset isClosed_frontier h.1.isClosed.frontier_subset
  · rw [outer_fr h]; exact piece_window h

variable {I : Type} [Fintype I] {P : I → Set ℂ}

def withOuter (P : I → Set ℂ) (A : Set ℂ) : Option I → Set ℂ
  | none => outer A
  | some i => P i

lemma Layout.with_outer (q : Layout P A) (h : IsPiece A) (hc : Convex ℝ A) (h0 : 0 ∈ A)
    (hi : 1 ≤ Fintype.card I) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      |total (outer A) a b + ∑ i, total (P i) a b| ≤ 2*Fintype.card I - 2 := by
  have sep (i : I) : Disjoint (interior (P i)) (interior (outer A)) := by
    rw [outer_in h]
    exact disjoint_compl_right.mono_left (interior_subset.trans (q.sub i))
  have fam : Family (withOuter P A) := by
    constructor
    · rintro (_|i)
      · exact outer_region h hc h0
      · exact piece_region (q.piece i)
    · rintro (_|i) (_|j) ne
      · exact (ne rfl).elim
      · exact (sep j).symm
      · exact sep i
      · exact q.sep (fun e => ne (congrArg some e))
  have cover : (⋃ i, withOuter P A i) = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ interior A
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (show p ∈ ⋃ i, P i by rw [q.cover]; exact interior_subset hp)
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hp⟩
  have hf : ∀ i, ∀ a > 0, {p | Active (withOuter P A i) p a}.Finite := by
    rintro (_|i)
    · exact outer_fin h
    · exact piece_fin (q.piece i)
  have ht : 2 ≤ Fintype.card (Option I) := by rw [Fintype.card_option]; omega
  filter_upwards [fam.entire cover hf ht] with a ha
  filter_upwards [ha] with b hb
  rw [Fintype.sum_option,Fintype.card_option,Nat.cast_add,Nat.cast_one] at hb
  simp only [withOuter] at hb
  linarith

lemma cancel_outer (h : IsPiece A) (hc : Convex ℝ A) (h0 : 0 ∈ A) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      total (outer A) a b + total A a b = 0 := by
  have q : Layout (fun _ : Unit => A) A :=
    ⟨fun _ => h,by ext x; simp,fun _ _ hn => (hn (Subsingleton.elim _ _)).elim⟩
  filter_upwards [q.with_outer h hc h0 (by simp)] with a ha
  filter_upwards [ha] with b hb
  simpa using hb

end Tile
end

-- Upper bound and regular polygon coordinates by @para1lel (Apache-2.0).
-- From https://github.com/lefttosolve2/open-math-agents/pull/320164
-- proofs/oeis-a362938.R1.H2.lean at dbb37b01d972a04844ab0eaca0ec03b0c381ac93.
-- Main lemma renamed for this stand-alone proof, with the H2 type written out.
-- Proves Feasible (2 * t) (t / 2) for every t >= 2 via the Sloane-Theobald
-- (arXiv:2309.14866 Remark 1.6) nested crescent-chain dissection into k = t / 2
-- x-monotone pieces that reassemble by rotations and translations into an
-- x-monotone lattice-tiling polygonal monotile.

namespace OeisA362938H2

open OMA.S_oeis_a362938

-- ============================================================================
-- Section 1: General x-monotone strip regions, isometries, and segment unions
-- ============================================================================

/-- Closed x-monotone region between lower graph `D` and upper graph `U` over `[a, b]`. -/
private def strip (a b : ℝ) (D U : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ D z.re ≤ z.im ∧ z.im ≤ U z.re}

/-- Open x-monotone region strictly between `D` and `U` over `(a, b)`. -/
private def stripOpen (a b : ℝ) (D U : ℝ → ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ D z.re < z.im ∧ z.im < U z.re}

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a, g a⟩ : ℂ)) := by
  have heq : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * Complex.I := by
    funext a; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private lemma isClosed_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsClosed (strip a b D U) := by
  have h1 : IsClosed {z : ℂ | a ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ b} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | D z.re ≤ z.im} :=
    isClosed_le (hD.comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsClosed {z : ℂ | z.im ≤ U z.re} :=
    isClosed_le Complex.continuous_im (hU.comp Complex.continuous_re)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_stripOpen {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsOpen (stripOpen a b D U) := by
  have h1 : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | D z.re < z.im} :=
    isOpen_lt (hD.comp Complex.continuous_re) Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < U z.re} :=
    isOpen_lt Complex.continuous_im (hU.comp Complex.continuous_re)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isCompact_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    IsCompact (strip a b D U) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_strip hD hU) ?_
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := (hcomp.image hD).isBounded.subset_closedBall 0
  obtain ⟨M2, hM2⟩ := (hcomp.image hU).isBounded.subset_closedBall 0
  let R : ℝ := max (|a|) (|b|) + max (max M1 M2) 0 + 1
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ max (|a|) (|b|) := by
    rw [abs_le]
    constructor
    · have := le_max_left (|a|) (|b|)
      have := neg_abs_le a
      linarith [hz.1]
    · have := le_max_right (|a|) (|b|)
      have := le_abs_self b
      linarith [hz.2.1]
  have hDz : |D z.re| ≤ M1 := by
    have hm := hM1 (Set.mem_image_of_mem D ⟨hz.1, hz.2.1⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  have hUz : |U z.re| ≤ M2 := by
    have hm := hM2 (Set.mem_image_of_mem U ⟨hz.1, hz.2.1⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  have him : |z.im| ≤ max M1 M2 := by
    rw [abs_le]
    have hD1 := (abs_le.mp hDz).1
    have hU2 := (abs_le.mp hUz).2
    constructor
    · linarith [hz.2.2.1, le_max_left M1 M2]
    · linarith [hz.2.2.2, le_max_right M1 M2]
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h0 : max M1 M2 ≤ max (max M1 M2) 0 := le_max_left _ _
  linarith

private lemma interior_strip {a b : ℝ} {D U : ℝ → ℝ} (hD : Continuous D) (hU : Continuous U) :
    interior (strip a b D U) = stripOpen a b D U := by
  apply Set.Subset.antisymm
  · intro z hz
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨ε, hε, hball⟩ := hz
    have hmem : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ strip a b D U := by
      intro w hw
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using hw
    have h1 := hmem (⟨-(ε / 2), 0⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [neg_sq, zero_pow (by decide : 2 ≠ 0),
        add_zero, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h2 := hmem (⟨ε / 2, 0⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [zero_pow (by decide : 2 ≠ 0),
        add_zero, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h3 := hmem (⟨0, -(ε / 2)⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [neg_sq, zero_pow (by decide : 2 ≠ 0),
        zero_add, Real.sqrt_sq (half_pos hε).le]; linarith)
    have h4 := hmem (⟨0, ε / 2⟩ : ℂ) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [zero_pow (by decide : 2 ≠ 0),
        zero_add, Real.sqrt_sq (half_pos hε).le]; linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h1.1; simp at this; linarith
    · have := h2.2.1; simp at this; linarith
    · have := h3.2.2.1; simp at this; linarith
    · have := h4.2.2.2; simp at this; linarith
  · refine interior_maximal ?_ (isOpen_stripOpen hD hU)
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

private lemma isConnected_stripOpen {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) :
    IsConnected (stripOpen a b D U) := by
  let φ : ℝ × ℝ → ℂ := fun p => ⟨p.1, (1 - p.2) * D p.1 + p.2 * U p.1⟩
  have hφ_cont : Continuous φ :=
    continuous_complex_mk continuous_fst
      (((continuous_const.sub continuous_snd).mul (hD.comp continuous_fst)).add
        (continuous_snd.mul (hU.comp continuous_fst)))
  have him : φ '' (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) = stripOpen a b D U := by
    ext z
    constructor
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have hlt := hDU x hx
      refine ⟨hx.1, hx.2, ?_, ?_⟩
      · simp only [φ]; nlinarith [hs.1, hs.2]
      · simp only [φ]; nlinarith [hs.1, hs.2]
    · intro hz
      have hlt : 0 < U z.re - D z.re := by linarith [hz.2.2.1, hz.2.2.2]
      let s := (z.im - D z.re) / (U z.re - D z.re)
      refine ⟨(z.re, s), ⟨⟨hz.1, hz.2.1⟩, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith [hz.2.2.1]) hlt
      · rw [div_lt_one hlt]; linarith [hz.2.2.2]
      · apply Complex.ext
        · rfl
        · simp only [φ, s]
          field_simp [hlt.ne']
          ring
  rw [← him]
  exact ((isConnected_Ioo hab).prod (isConnected_Ioo zero_lt_one)).image φ hφ_cont.continuousOn

private lemma closure_stripOpen {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    closure (stripOpen a b D U) = strip a b D U := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_strip hD hU)
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxa : z.re = a
    · have hym : z.im = (D a + U a) / 2 := by
        have h1 := hz.2.2.1; have h2 := hz.2.2.2; rw [hxa] at h1 h2; linarith
      have hcont : Continuous (fun x => (⟨x, (D x + U x) / 2⟩ : ℂ)) :=
        continuous_complex_mk continuous_id ((hD.add hU).div_const 2)
      rw [Metric.continuous_iff] at hcont
      obtain ⟨δ, hδ, hmap⟩ := hcont a ε hε
      let x := a + min (δ / 2) ((b - a) / 2)
      have hx_in : x ∈ Set.Ioo a b := by
        constructor
        · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
          linarith
        · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
          linarith
      refine ⟨⟨x, (D x + U x) / 2⟩, ?_, ?_⟩
      · have hlt := hDU x hx_in
        exact ⟨hx_in.1, hx_in.2, by linarith, by linarith⟩
      · have hzeq : z = ⟨a, (D a + U a) / 2⟩ := Complex.ext hxa hym
        rw [hzeq, dist_comm]
        apply hmap
        rw [Real.dist_eq]
        have h1 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
        have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
        rw [show x - a = min (δ / 2) ((b - a) / 2) by ring, abs_of_pos h1]
        linarith
    · by_cases hxb : z.re = b
      · have hym : z.im = (D b + U b) / 2 := by
          have h1 := hz.2.2.1; have h2 := hz.2.2.2; rw [hxb] at h1 h2; linarith
        have hcont : Continuous (fun x => (⟨x, (D x + U x) / 2⟩ : ℂ)) :=
          continuous_complex_mk continuous_id ((hD.add hU).div_const 2)
        rw [Metric.continuous_iff] at hcont
        obtain ⟨δ, hδ, hmap⟩ := hcont b ε hε
        let x := b - min (δ / 2) ((b - a) / 2)
        have hx_in : x ∈ Set.Ioo a b := by
          constructor
          · have : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
            linarith
          · have : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
            linarith
        refine ⟨⟨x, (D x + U x) / 2⟩, ?_, ?_⟩
        · have hlt := hDU x hx_in
          exact ⟨hx_in.1, hx_in.2, by linarith, by linarith⟩
        · have hzeq : z = ⟨b, (D b + U b) / 2⟩ := Complex.ext hxb hym
          rw [hzeq, dist_comm]
          apply hmap
          rw [Real.dist_eq]
          have h1 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (by linarith))
          have h2 : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
          rw [show x - b = -min (δ / 2) ((b - a) / 2) by ring, abs_neg, abs_of_pos h1]
          linarith
      · have hxin : z.re ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne hz.1 (Ne.symm hxa), lt_of_le_of_ne hz.2.1 hxb⟩
        have hlt := hDU z.re hxin
        let m := (D z.re + U z.re) / 2
        let δ := min (1 / 2) (ε / (2 * (|m - z.im| + 1)))
        have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let y := (1 - δ) * z.im + δ * m
        refine ⟨⟨z.re, y⟩, ?_, ?_⟩
        · refine ⟨hxin.1, hxin.2, ?_, ?_⟩
          · dsimp only [y, m]; nlinarith [hz.2.2.1, hδpos, hδlt1]
          · dsimp only [y, m]; nlinarith [hz.2.2.2, hδpos, hδlt1]
        · rw [Complex.dist_eq]
          have hsub : z - ⟨z.re, y⟩ = ⟨0, z.im - y⟩ := Complex.ext (by simp) (by simp)
          rw [hsub, Complex.norm_eq_sqrt_sq_add_sq]
          simp only [zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
          have hdiff : z.im - y = -(δ * (m - z.im)) := by dsimp only [y]; ring
          rw [hdiff, abs_neg, abs_mul, abs_of_pos hδpos]
          have hle : δ ≤ ε / (2 * (|m - z.im| + 1)) := min_le_right _ _
          have hpos : 0 < |m - z.im| + 1 := by positivity
          have h1 : δ * |m - z.im| ≤ ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) := by
            have := mul_le_mul_of_nonneg_right hle (abs_nonneg (m - z.im))
            have h2 : ε / (2 * (|m - z.im| + 1)) * |m - z.im| ≤
                ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
            linarith
          have hsimp : ε / (2 * (|m - z.im| + 1)) * (|m - z.im| + 1) = ε / 2 := by
            field_simp [hpos.ne']
          linarith

private lemma frontier_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    frontier (strip a b D U) =
      {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ (z.im = D z.re ∨ z.im = U z.re)} := by
  have hle : ∀ x ∈ Set.Icc a b, D x ≤ U x := by
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, hL]
    · by_cases hxb : x = b
      · rw [hxb, hR]
      · exact (hDU x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩).le
  rw [frontier, (isClosed_strip hD hU).closure_eq, interior_strip hD hU]
  ext z
  simp only [Set.mem_sdiff, strip, stripOpen, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨ha, hb, hDz, hUz⟩, hnot⟩
    refine ⟨ha, hb, ?_⟩
    by_cases hxa : z.re = a
    · left; rw [hxa] at hDz hUz ⊢; linarith
    · by_cases hxb : z.re = b
      · left; rw [hxb] at hDz hUz ⊢; linarith
      · have hlt_a : a < z.re := lt_of_le_of_ne ha (Ne.symm hxa)
        have hlt_b : z.re < b := lt_of_le_of_ne hb hxb
        by_contra hne
        push Not at hne
        exact hnot ⟨hlt_a, hlt_b, lt_of_le_of_ne hDz (Ne.symm hne.1),
          lt_of_le_of_ne hUz hne.2⟩
  · rintro ⟨ha, hb, heq | heq⟩
    · exact ⟨⟨ha, hb, le_of_eq heq.symm, heq ▸ hle z.re ⟨ha, hb⟩⟩,
        fun h => ne_of_gt h.2.2.1 heq⟩
    · exact ⟨⟨ha, hb, heq ▸ hle z.re ⟨ha, hb⟩, le_of_eq heq⟩,
        fun h => ne_of_lt h.2.2.2 heq⟩

private lemma isPiece_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    IsPiece (strip a b D U) := by
  refine ⟨isCompact_strip hD hU, ?_, ?_, 2, ?_, ?_, ?_⟩
  · rw [interior_strip hD hU]
    exact isConnected_stripOpen hab hD hU hDU
  · rw [interior_strip hD hU]
    exact closure_stripOpen hab hD hU hDU hL hR
  · exact fun i s =>
      let x := a + (s : ℝ) * (b - a)
      if i = 0 then ⟨x, D x⟩ else ⟨x, U x⟩
  · intro i
    have hx_cont : Continuous (fun s : Set.Icc (0 : ℝ) 1 => a + (s : ℝ) * (b - a)) :=
      continuous_const.add (continuous_subtype_val.mul continuous_const)
    fin_cases i
    · constructor
      · simpa using continuous_complex_mk hx_cont (hD.comp hx_cont)
      · intro s₁ s₂ h
        have hre : a + (s₁ : ℝ) * (b - a) = a + (s₂ : ℝ) * (b - a) := by
          simpa using congrArg Complex.re h
        apply Subtype.ext
        have hba : b - a ≠ 0 := by linarith
        nlinarith
    · constructor
      · simpa using continuous_complex_mk hx_cont (hU.comp hx_cont)
      · intro s₁ s₂ h
        have hre : a + (s₁ : ℝ) * (b - a) = a + (s₂ : ℝ) * (b - a) := by
          simpa using congrArg Complex.re h
        apply Subtype.ext
        have hba : b - a ≠ 0 := by linarith
        nlinarith
  · rw [frontier_strip hD hU hDU hL hR]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Fin.exists_fin_two]
    constructor
    · rintro ⟨ha, hb, heq | heq⟩
      · left
        have hba : 0 < b - a := by linarith
        refine ⟨⟨(z.re - a) / (b - a), div_nonneg (by linarith) hba.le,
          (div_le_one hba).mpr (by linarith)⟩, ?_⟩
        have hxe : a + (z.re - a) / (b - a) * (b - a) = z.re := by
          field_simp [hba.ne']; ring
        apply Complex.ext <;> simp [hxe, heq]
      · right
        have hba : 0 < b - a := by linarith
        refine ⟨⟨(z.re - a) / (b - a), div_nonneg (by linarith) hba.le,
          (div_le_one hba).mpr (by linarith)⟩, ?_⟩
        have hxe : a + (z.re - a) / (b - a) * (b - a) = z.re := by
          field_simp [hba.ne']; ring
        apply Complex.ext <;> simp [hxe, heq]
    · rintro (⟨⟨s, hs0, hs1⟩, rfl⟩ | ⟨⟨s, hs0, hs1⟩, rfl⟩)
      · refine ⟨by simp; nlinarith, by simp; nlinarith, Or.inl (by simp)⟩
      · refine ⟨by simp; nlinarith, by simp; nlinarith, Or.inr (by simp)⟩

private lemma simpleClosedCurve_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b) :
    ∃ γ : Metric.sphere (0 : ℂ) 1 → ℂ,
      Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier (strip a b D U) := by
  let x : Metric.sphere (0 : ℂ) 1 → ℝ := fun w => ((1 - w.1.re) * a + (1 + w.1.re) * b) / 2
  let γ : Metric.sphere (0 : ℂ) 1 → ℂ := fun w =>
    ⟨x w, if 0 ≤ w.1.im then U (x w) else D (x w)⟩
  have hnorm_sq : ∀ w : Metric.sphere (0 : ℂ) 1, w.1.re ^ 2 + w.1.im ^ 2 = 1 := by
    intro w
    have hw : ‖w.1‖ = 1 := by simp
    have hsq := Complex.sq_norm w.1
    rw [hw, one_pow, Complex.normSq_apply] at hsq
    nlinarith
  have hx_cont : Continuous x := by
    have hre : Continuous (fun w : Metric.sphere (0 : ℂ) 1 => w.1.re) :=
      Complex.continuous_re.comp continuous_subtype_val
    exact (((continuous_const.sub hre).mul continuous_const).add
      ((continuous_const.add hre).mul continuous_const)).div_const 2
  have him_cont : Continuous (fun w : Metric.sphere (0 : ℂ) 1 => w.1.im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hγ_cont : Continuous γ := by
    refine continuous_complex_mk hx_cont ?_
    refine continuous_if_le continuous_const him_cont (hU.comp hx_cont).continuousOn
      (hD.comp hx_cont).continuousOn ?_
    intro w hw
    have hsq := hnorm_sq w
    have him0 : w.1.im = 0 := hw.symm
    rw [him0] at hsq
    have hre1 : w.1.re = 1 ∨ w.1.re = -1 := by
      have : (w.1.re - 1) * (w.1.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with h | h
    · have hxb : x w = b := by dsimp only [x]; rw [h]; ring
      rw [hxb, hR]
    · have hxa : x w = a := by dsimp only [x]; rw [h]; ring
      rw [hxa, hL]
  have hγ_inj : Function.Injective γ := by
    intro w₁ w₂ heq
    have hre : x w₁ = x w₂ := congrArg Complex.re heq
    have hwre : w₁.1.re = w₂.1.re := by
      dsimp only [x] at hre
      nlinarith
    have hsq1 := hnorm_sq w₁
    have hsq2 := hnorm_sq w₂
    have him_sq : w₁.1.im ^ 2 = w₂.1.im ^ 2 := by rw [hwre] at hsq1; linarith
    have him_eq : w₁.1.im = w₂.1.im ∨ w₁.1.im = -w₂.1.im := by
      have : (w₁.1.im - w₂.1.im) * (w₁.1.im + w₂.1.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases him_eq with him | him
    · exact Subtype.ext (Complex.ext hwre him)
    · by_cases hz : w₁.1.im = 0
      · exact Subtype.ext (Complex.ext hwre (by linarith))
      · have hre_lt : w₁.1.re ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hz]
        have hre_bounds : -1 < w₁.1.re ∧ w₁.1.re < 1 := by
          constructor <;> nlinarith
        have hxin : x w₁ ∈ Set.Ioo a b := by
          dsimp only [x]; constructor <;> nlinarith
        have hlt := hDU (x w₁) hxin
        have him_val : (if 0 ≤ w₁.1.im then U (x w₁) else D (x w₁)) =
            (if 0 ≤ w₂.1.im then U (x w₂) else D (x w₂)) := congrArg Complex.im heq
        rw [← hre] at him_val
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · have hpos2 : 0 ≤ w₂.1.im := by linarith
          simp only [not_le.mpr hneg, hpos2, ↓reduceIte] at him_val
          linarith
        · have hneg2 : ¬ (0 ≤ w₂.1.im) := by linarith
          simp only [hpos.le, hneg2, ↓reduceIte] at him_val
          linarith
  refine ⟨γ, hγ_cont, hγ_inj, ?_⟩
  rw [frontier_strip hD hU hDU hL hR]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have hsq := hnorm_sq w
    have hre_bounds : -1 ≤ w.1.re ∧ w.1.re ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg w.1.im]
    refine ⟨by dsimp only [γ, x]; nlinarith, by dsimp only [γ, x]; nlinarith, ?_⟩
    dsimp only [γ]
    split_ifs <;> [right; left] <;> rfl
  · rintro ⟨ha, hb, hbot | htop⟩
    · let u := (2 * z.re - a - b) / (b - a)
      have hba : 0 < b - a := by linarith
      have hu_bounds : -1 ≤ u ∧ u ≤ 1 := by
        dsimp only [u]
        constructor
        · rw [le_div_iff₀ hba]; linarith
        · rw [div_le_iff₀ hba]; linarith
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      let s := Real.sqrt (1 - u ^ 2)
      have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
      let w : Metric.sphere (0 : ℂ) 1 := ⟨⟨u, -s⟩, by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
        have : u ^ 2 + s ^ 2 = 1 := by linarith [hs_sq]
        simp [this]⟩
      have hxw : x w = z.re := by
        dsimp only [x, w, u]; field_simp [hba.ne']; ring
      refine ⟨w, ?_⟩
      apply Complex.ext
      · exact hxw
      · dsimp only [γ]
        rw [hxw]
        by_cases hs0 : s = 0
        · have hu1 : u = 1 ∨ u = -1 := by
            have : (u - 1) * (u + 1) = 0 := by nlinarith
            rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
          have hz_end : z.re = b ∨ z.re = a := by
            rcases hu1 with hu1 | hu1
            · left; dsimp only [u] at hu1; rw [div_eq_iff hba.ne'] at hu1; linarith
            · right; dsimp only [u] at hu1; rw [div_eq_iff hba.ne'] at hu1; linarith
          simp only [w, hs0, neg_zero, le_refl, ↓reduceIte]
          rcases hz_end with h | h
          · rw [h, ← hR, ← h, hbot]
          · rw [h, ← hL, ← h, hbot]
        · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
          have hneg : ¬ (0 ≤ (-s)) := by linarith
          simp only [w, hneg, ↓reduceIte, hbot]
    · let u := (2 * z.re - a - b) / (b - a)
      have hba : 0 < b - a := by linarith
      have hu_bounds : -1 ≤ u ∧ u ≤ 1 := by
        dsimp only [u]
        constructor
        · rw [le_div_iff₀ hba]; linarith
        · rw [div_le_iff₀ hba]; linarith
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      let s := Real.sqrt (1 - u ^ 2)
      have hs_sq : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
      let w : Metric.sphere (0 : ℂ) 1 := ⟨⟨u, s⟩, by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
        have : u ^ 2 + s ^ 2 = 1 := by nlinarith
        simp [this]⟩
      have hxw : x w = z.re := by
        dsimp only [x, w, u]; field_simp [hba.ne']; ring
      refine ⟨w, ?_⟩
      apply Complex.ext
      · exact hxw
      · dsimp only [γ]
        rw [hxw]
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        simp only [w, hs0, ↓reduceIte, htop]

private def IsSegUnion (S : Set ℂ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℂ), S = ⋃ i, segment ℝ (a i) (b i)

private lemma isSegUnion_empty : IsSegUnion (∅ : Set ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

private lemma isSegUnion_segment (p q : ℂ) : IsSegUnion (segment ℝ p q) :=
  ⟨1, fun _ => p, fun _ => q, (Set.iUnion_const _).symm⟩

private lemma isSegUnion_union {S₁ S₂ : Set ℂ} (h₁ : IsSegUnion S₁) (h₂ : IsSegUnion S₂) :
    IsSegUnion (S₁ ∪ S₂) := by
  rcases h₁ with ⟨m₁, a₁, b₁, rfl⟩
  rcases h₂ with ⟨m₂, a₂, b₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
  ext z
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd m₂ i, by simpa using hi⟩
    · exact ⟨Fin.natAdd m₁ j, by simpa using hj⟩
  · rintro ⟨k, hk⟩
    refine Fin.addCases (fun i hi => Or.inl ⟨i, by simpa using hi⟩)
      (fun j hj => Or.inr ⟨j, by simpa using hj⟩) k hk

private lemma isSegUnion_biUnion_range {n : ℕ} {S : ℕ → Set ℂ}
    (h : ∀ i < n, IsSegUnion (S i)) : IsSegUnion (⋃ i ∈ Finset.range n, S i) := by
  induction n with
  | zero => simpa using isSegUnion_empty
  | succ n ih =>
    have hsplit : (⋃ i ∈ Finset.range (n + 1), S i) =
        (⋃ i ∈ Finset.range n, S i) ∪ S n := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hz⟩
        by_cases hlt : i < n
        · exact Or.inl ⟨i, hlt, hz⟩
        · have : i = n := by omega
          exact Or.inr (this ▸ hz)
      · rintro (⟨i, hi, hz⟩ | hz)
        · exact ⟨i, by omega, hz⟩
        · exact ⟨n, by omega, hz⟩
    rw [hsplit]
    exact isSegUnion_union (ih fun i hi => h i (by omega)) (h n (by omega))

private lemma graph_affine_eq_segment {p q α β : ℝ} (hpq : p ≤ q) :
    {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = α * z.re + β} =
      segment ℝ (⟨p, α * p + β⟩ : ℂ) (⟨q, α * q + β⟩ : ℂ) := by
  ext z
  rw [segment_eq_image]
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨hp, hq, him⟩
    by_cases heq : p = q
    · have hzre : z.re = q := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      apply Complex.ext
      · simp [heq, hzre]
      · simp [heq, him, hzre]
    · have hlt : 0 < q - p := sub_pos.mpr (lt_of_le_of_ne hpq heq)
      refine ⟨(z.re - p) / (q - p), ⟨div_nonneg (by linarith) hlt.le,
        (div_le_one hlt).mpr (by linarith)⟩, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hlt.ne']; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        rw [him]
        field_simp [hlt.ne']; ring
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    refine ⟨by nlinarith, by nlinarith, by ring⟩

private lemma isSegUnion_graph_affine {p q α β : ℝ} (hpq : p ≤ q) (f : ℝ → ℝ)
    (haff : ∀ x ∈ Set.Icc p q, f x = α * x + β) :
    IsSegUnion {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = f z.re} := by
  have heq : {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = f z.re} =
      {z : ℂ | p ≤ z.re ∧ z.re ≤ q ∧ z.im = α * z.re + β} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hp, hq, him⟩ <;> exact ⟨hp, hq, by rw [him, haff z.re ⟨hp, hq⟩]⟩
  rw [heq, graph_affine_eq_segment hpq]
  exact isSegUnion_segment _ _

private lemma isPolygon_strip {a b : ℝ} {D U : ℝ → ℝ}
    (hab : a < b) (hD : Continuous D) (hU : Continuous U)
    (hDU : ∀ x ∈ Set.Ioo a b, D x < U x) (hL : D a = U a) (hR : D b = U b)
    (hsegD : IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = D z.re})
    (hsegU : IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = U z.re}) :
    IsPolygon (strip a b D U) := by
  refine ⟨isCompact_strip hD hU, ?_, ?_, simpleClosedCurve_strip hab hD hU hDU hL hR, ?_⟩
  · rw [interior_strip hD hU]
    exact isConnected_stripOpen hab hD hU hDU
  · rw [interior_strip hD hU]
    exact closure_stripOpen hab hD hU hDU hL hR
  · rw [frontier_strip hD hU hDU hL hR]
    have hsplit : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ (z.im = D z.re ∨ z.im = U z.re)} =
        {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = D z.re} ∪
        {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = U z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [hsplit]
    exact isSegUnion_union hsegD hsegU

private noncomputable def rotTransIso (u : ℂ) (hu : ‖u‖ = 1) (b : ℂ) : ℂ ≃ᵢ ℂ where
  toFun z := u * z + b
  invFun w := u⁻¹ * (w - b)
  left_inv z := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    field_simp [hne]; ring
  right_inv w := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    field_simp [hne]; ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    simp [Complex.dist_eq, ← mul_sub, hu]

private def transIso (b : ℂ) : ℂ ≃ᵢ ℂ where
  toFun z := z + b
  invFun w := w - b
  left_inv z := by ring
  right_inv w := by ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by simp [Complex.dist_eq]

private lemma isPiece_of_isometryEquiv {S : Set ℂ} (hS : IsPiece S) (g : ℂ ≃ᵢ ℂ) :
    IsPiece (g '' S) := by
  rcases hS with ⟨hcomp, hconn, hclos, m, arc, harc, hfr⟩
  have hgh : (g : ℂ → ℂ) = g.toHomeomorph := rfl
  refine ⟨hcomp.image g.continuous, ?_, ?_, m, fun i s => g (arc i s), ?_, ?_⟩
  · rw [hgh, ← g.toHomeomorph.image_interior]
    exact hconn.image g.toHomeomorph g.toHomeomorph.continuous.continuousOn
  · rw [hgh, ← g.toHomeomorph.image_interior, ← g.toHomeomorph.image_closure, hclos]
  · intro i
    exact ⟨g.continuous.comp (harc i).1, g.injective.comp (harc i).2⟩
  · rw [hgh, ← g.toHomeomorph.image_frontier, hfr, Set.image_iUnion]
    congr 1
    ext i
    rw [← Set.range_comp]
    rfl

-- ============================================================================
-- Section 2: Regular 2t-gon envelope fP and half-space characterization
-- ============================================================================

private noncomputable def θ (t : ℕ) (r : ℝ) : ℝ := r * Real.pi / t

private noncomputable def v (t : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (↑(θ t m) * Complex.I)

private lemma norm_v (t : ℕ) (m : ℤ) : ‖v t m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (θ t m)

private lemma v_re (t : ℕ) (m : ℤ) : (v t m).re = Real.cos (θ t m) :=
  Complex.exp_ofReal_mul_I_re (θ t m)

private lemma v_im (t : ℕ) (m : ℤ) : (v t m).im = Real.sin (θ t m) :=
  Complex.exp_ofReal_mul_I_im (θ t m)

private lemma v_add (t : ℕ) (m n : ℤ) : v t (m + n) = v t m * v t n := by
  unfold v θ
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma v_pow_two_mul (t : ℕ) (ht : 0 < t) (m : ℤ) : (v t m) ^ (2 * t) = 1 := by
  unfold v θ
  rw [← Complex.exp_nat_mul]
  rw [Complex.exp_eq_one_iff]
  refine ⟨m, ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0]

private lemma θ_pos {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr : 0 < r) : 0 < θ t r :=
  div_pos (mul_pos hr Real.pi_pos) (by positivity)

private lemma θ_lt_pi {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr : r < t) : θ t r < Real.pi := by
  unfold θ
  have ht0 : (0 : ℝ) < t := by positivity
  rw [div_lt_iff₀ ht0]
  nlinarith [Real.pi_pos]

private lemma sin_θ_pos {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr0 : 0 < r) (hrt : r < t) :
    0 < Real.sin (θ t r) :=
  Real.sin_pos_of_pos_of_lt_pi (θ_pos ht hr0) (θ_lt_pi ht hrt)

private lemma sin_θ_nonneg {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    0 ≤ Real.sin (θ t r) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact div_nonneg (mul_nonneg hr0 Real.pi_pos.le) (by positivity)
  · unfold θ
    have ht0 : (0 : ℝ) < t := by positivity
    rw [div_le_iff₀ ht0]
    nlinarith [Real.pi_pos]

private noncomputable def c1 (t : ℕ) : ℝ := Real.cos (θ t 1)
private noncomputable def s1 (t : ℕ) : ℝ := Real.sin (θ t 1)
private noncomputable def W (t : ℕ) : ℝ := 2 * s1 t
private noncomputable def cStep (t : ℕ) : ℝ := 1 - c1 t
private noncomputable def κ (t : ℕ) : ℝ := Real.cos (θ t (1 / 2)) / Real.sin (θ t (1 / 2))

private lemma s1_pos {t : ℕ} (ht : 2 ≤ t) : 0 < s1 t :=
  sin_θ_pos ht (by norm_num) (by exact_mod_cast ht)

private lemma W_pos {t : ℕ} (ht : 2 ≤ t) : 0 < W t := by
  unfold W; linarith [s1_pos ht]

private lemma c1_lt_one {t : ℕ} (ht : 2 ≤ t) : c1 t < 1 := by
  have h1 := Real.sin_sq_add_cos_sq (θ t 1)
  have hs := s1_pos ht
  unfold s1 at hs
  unfold c1
  nlinarith

private lemma cStep_pos {t : ℕ} (ht : 2 ≤ t) : 0 < cStep t := by
  unfold cStep; linarith [c1_lt_one ht]

private lemma half_lt_t {t : ℕ} (ht : 2 ≤ t) : (1 / 2 : ℝ) < t := by
  have : (2 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

private lemma κ_pos {t : ℕ} (ht : 2 ≤ t) : 0 < κ t := by
  unfold κ
  apply div_pos
  · apply Real.cos_pos_of_mem_Ioo
    have h1 := θ_pos ht (show (0 : ℝ) < 1 / 2 by norm_num)
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h2 : θ t (1 / 2) < Real.pi / 2 := by
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_lt_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith, h2⟩
  · exact sin_θ_pos ht (by norm_num) (half_lt_t ht)

private lemma κ_mul_cStep {t : ℕ} (ht : 2 ≤ t) : κ t * cStep t = s1 t := by
  have hα : θ t 1 = 2 * θ t (1 / 2) := by unfold θ; ring
  have hs : Real.sin (θ t (1 / 2)) ≠ 0 :=
    (sin_θ_pos ht (by norm_num) (half_lt_t ht)).ne'
  have hsc := Real.sin_sq_add_cos_sq (θ t (1 / 2))
  unfold κ cStep c1 s1
  rw [hα, Real.cos_two_mul', Real.sin_two_mul]
  have h1 : 1 - (Real.cos (θ t (1 / 2)) ^ 2 - Real.sin (θ t (1 / 2)) ^ 2) =
      2 * Real.sin (θ t (1 / 2)) ^ 2 := by linarith
  rw [h1, div_mul_eq_mul_div]
  have h2 : Real.cos (θ t (1 / 2)) * (2 * Real.sin (θ t (1 / 2)) ^ 2) =
      (2 * Real.sin (θ t (1 / 2)) * Real.cos (θ t (1 / 2))) * Real.sin (θ t (1 / 2)) := by ring
  rw [h2, mul_div_cancel_right₀ _ hs]

/-- Affine line supporting the `m`-th upper edge of the regular `2t`-gon. -/
private noncomputable def ℓ (t : ℕ) (m : Fin t) (x : ℝ) : ℝ :=
  (Real.cos (θ t (1 / 2)) - x * Real.cos (θ t ((m : ℝ) + 1 / 2))) /
    Real.sin (θ t ((m : ℝ) + 1 / 2))

private lemma sin_ell_pos {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hm : (m : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
  exact sin_θ_pos ht (by positivity) (by linarith)

private lemma ell_zero {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    ℓ t ⟨0, by omega⟩ x = κ t * (1 - x) := by
  unfold ℓ κ
  simp only [Nat.cast_zero, zero_add]
  ring

private lemma ell_last {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    ℓ t ⟨t - 1, by omega⟩ x = κ t * (1 + x) := by
  unfold ℓ κ
  have hcast : ((t - 1 : ℕ) : ℝ) + 1 / 2 = (t : ℝ) - 1 / 2 := by
    have : (1 : ℕ) ≤ t := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hang : θ t (((t - 1 : ℕ) : ℝ) + 1 / 2) = Real.pi - θ t (1 / 2) := by
    rw [hcast]
    unfold θ
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht0]
  rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

private lemma ell_eval_cos_sub_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    ℓ t m (Real.cos (θ t r)) - Real.sin (θ t r) =
      (Real.cos (θ t (1 / 2)) - Real.cos (θ t ((m : ℝ) + 1 / 2 - r))) /
        Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hs := (sin_ell_pos ht m).ne'
  have hsub : θ t ((m : ℝ) + 1 / 2 - r) = θ t ((m : ℝ) + 1 / 2) - θ t r := by
    unfold θ; ring
  unfold ℓ
  rw [hsub, Real.cos_sub, sub_div, sub_div, add_div, mul_div_cancel_left₀ _ hs]
  ring

private lemma ell_eval_cos_add_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    ℓ t m (Real.cos (θ t r)) + Real.sin (θ t r) =
      (Real.cos (θ t (1 / 2)) - Real.cos (θ t ((m : ℝ) + 1 / 2 + r))) /
        Real.sin (θ t ((m : ℝ) + 1 / 2)) := by
  have hs := (sin_ell_pos ht m).ne'
  have hadd : θ t ((m : ℝ) + 1 / 2 + r) = θ t ((m : ℝ) + 1 / 2) + θ t r := by
    unfold θ; ring
  unfold ℓ
  rw [hadd, Real.cos_add, sub_div, sub_div, sub_div, mul_div_cancel_left₀ _ hs]
  ring

private lemma cos_half_int_le {t : ℕ} (ht : 2 ≤ t) (r : ℤ) :
    Real.cos (θ t ((r : ℝ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) := by
  have h2t : (0 : ℤ) < 2 * t := by omega
  let s : ℤ := r % (2 * t)
  let q : ℤ := r / (2 * t)
  have hs0 : 0 ≤ s := Int.emod_nonneg r h2t.ne'
  have hslt : s < 2 * t := Int.emod_lt_of_pos r h2t
  have hr_eq : r = 2 * t * q + s := (Int.mul_ediv_add_emod r (2 * t)).symm
  have hper : θ t ((r : ℝ) + 1 / 2) = θ t ((s : ℝ) + 1 / 2) + (q : ℝ) * (2 * Real.pi) := by
    have hrR : (r : ℝ) = 2 * (t : ℝ) * (q : ℝ) + (s : ℝ) := by exact_mod_cast hr_eq
    unfold θ
    rw [hrR]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht0]
    ring
  rw [hper, Real.cos_add_int_mul_two_pi]
  by_cases hst : s < t
  · apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · have : (s : ℝ) + 1 / 2 ≤ t := by
        have : s + 1 ≤ t := by omega
        have : (s : ℝ) + 1 ≤ t := by exact_mod_cast this
        linarith
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    · unfold θ
      have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs0
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · let s' : ℤ := 2 * t - 1 - s
    have hs'0 : 0 ≤ s' := by omega
    have hs't : s' < t := by omega
    have hflip : θ t ((s : ℝ) + 1 / 2) = 2 * Real.pi - θ t ((s' : ℝ) + 1 / 2) := by
      have hs'R : (s' : ℝ) = 2 * (t : ℝ) - 1 - (s : ℝ) := by
        dsimp only [s']; push_cast; ring
      unfold θ
      rw [hs'R]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]
      ring
    rw [hflip, Real.cos_two_pi_sub]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · have : (s' : ℝ) + 1 / 2 ≤ t := by
        have : s' + 1 ≤ t := by omega
        have : (s' : ℝ) + 1 ≤ t := by exact_mod_cast this
        linarith
      unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    · unfold θ
      have hs'R : (0 : ℝ) ≤ s' := by exact_mod_cast hs'0
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma ell_eval_ge_abs_sin {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (r : ℤ) :
    |Real.sin (θ t r)| ≤ ℓ t m (Real.cos (θ t r)) := by
  rw [abs_le]
  have hs := sin_ell_pos ht m
  constructor
  · have h := ell_eval_cos_add_sin ht m r
    have hc : Real.cos (θ t (((m : ℤ) + r : ℤ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) :=
      cos_half_int_le ht ((m : ℤ) + r)
    have hcast : ((m : ℤ) + r : ℤ) + (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 + r := by push_cast; ring
    rw [hcast] at hc
    have hnn : 0 ≤ ℓ t m (Real.cos (θ t r)) + Real.sin (θ t r) := by
      rw [h]; exact div_nonneg (by linarith) hs.le
    linarith
  · have h := ell_eval_cos_sub_sin ht m r
    have hc : Real.cos (θ t (((m : ℤ) - r : ℤ) + 1 / 2)) ≤ Real.cos (θ t (1 / 2)) :=
      cos_half_int_le ht ((m : ℤ) - r)
    have hcast : ((m : ℤ) - r : ℤ) + (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 - r := by push_cast; ring
    rw [hcast] at hc
    have hnn : 0 ≤ ℓ t m (Real.cos (θ t r)) - Real.sin (θ t r) := by
      rw [h]; exact div_nonneg (by linarith) hs.le
    linarith

private lemma ell_eval_left {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    ℓ t m (Real.cos (θ t m)) = Real.sin (θ t m) := by
  have h := ell_eval_cos_sub_sin ht m m
  have hsimp : (m : ℝ) + 1 / 2 - ((m : ℤ) : ℝ) = 1 / 2 := by push_cast; ring
  have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
  rw [hsimp, hcast, sub_self, zero_div] at h
  linarith

private lemma ell_eval_right {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    ℓ t m (Real.cos (θ t ((m : ℕ) + 1))) = Real.sin (θ t ((m : ℕ) + 1)) := by
  have h := ell_eval_cos_sub_sin ht m ((m : ℕ) + 1)
  have hsimp : θ t ((m : ℝ) + 1 / 2 - (((m : ℕ) + 1 : ℤ) : ℝ)) = -θ t (1 / 2) := by
    unfold θ; push_cast; ring
  have hcast : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hsimp, Real.cos_neg, sub_self, zero_div, hcast] at h
  linarith

/-- Upper boundary envelope of the regular `2t`-gon. -/
private noncomputable def fP (t : ℕ) (ht : 2 ≤ t) (x : ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun m : Fin t => ℓ t m x)

private lemma continuous_fP {t : ℕ} (ht : 2 ≤ t) : Continuous (fP t ht) := by
  have hcont_inf : ∀ (S : Finset (Fin t)) (hS : S.Nonempty),
      Continuous (fun x => S.inf' hS (fun m => ℓ t m x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have heq : (fun x => (insert a s).inf' (Finset.insert_nonempty a s) (fun m => ℓ t m x)) =
            fun x => min (ℓ t a x) (s.inf' hs (fun m => ℓ t m x)) := by
          ext x; exact Finset.inf'_insert hs _
        rw [heq]
        have ha_c : Continuous (fun x => ℓ t a x) := by unfold ℓ; fun_prop
        exact ha_c.min (ih hs)
      · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have heq : (fun x => (insert a s).inf' (Finset.insert_nonempty a s) (fun m => ℓ t m x)) =
            fun x => ℓ t a x := by
          ext x; simp [hsempty]
        rw [heq]
        unfold ℓ; fun_prop
  exact hcont_inf Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)

private lemma fP_le_ell {t : ℕ} (ht : 2 ≤ t) (m : Fin t) (x : ℝ) :
    fP t ht x ≤ ℓ t m x :=
  Finset.inf'_le _ (Finset.mem_univ m)

private lemma le_fP_iff {t : ℕ} (ht : 2 ≤ t) {x y : ℝ} :
    y ≤ fP t ht x ↔ ∀ m : Fin t, y ≤ ℓ t m x := by
  unfold fP
  simp [Finset.le_inf'_iff]

private lemma fP_cos {t : ℕ} (ht : 2 ≤ t) (r : ℕ) (hr : r ≤ t) :
    fP t ht (Real.cos (θ t r)) = Real.sin (θ t r) := by
  apply le_antisymm
  · by_cases hlt : r < t
    · exact (fP_le_ell ht ⟨r, hlt⟩ _).trans (le_of_eq (ell_eval_left ht ⟨r, hlt⟩))
    · have heq : r = t := by omega
      rw [heq]
      have h1 := ell_eval_right ht ⟨t - 1, by omega⟩
      have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hcast] at h1
      exact (fP_le_ell ht ⟨t - 1, by omega⟩ _).trans (le_of_eq h1)
  · rw [le_fP_iff]
    intro m
    have h := ell_eval_ge_abs_sin ht m r
    have hnn : 0 ≤ Real.sin (θ t r) := sin_θ_nonneg ht (by positivity) (by exact_mod_cast hr)
    rw [show ((r : ℤ) : ℝ) = (r : ℝ) by push_cast; rfl, abs_of_nonneg hnn] at h
    exact h

private lemma fP_eq_ell_on {t : ℕ} (ht : 2 ≤ t) (m : Fin t) {x : ℝ}
    (h1 : Real.cos (θ t ((m : ℕ) + 1)) ≤ x) (h2 : x ≤ Real.cos (θ t m)) :
    fP t ht x = ℓ t m x := by
  apply le_antisymm (fP_le_ell ht m x)
  rw [le_fP_iff]
  intro m'
  let p := Real.cos (θ t ((m : ℕ) + 1))
  let q := Real.cos (θ t m)
  have hpq : p < q := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · exact (div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (by positivity))
    · unfold θ
      have hm : ((m : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_iff₀ ht0]; nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) ht0
  have hlin : ∀ (k : Fin t), ℓ t k x =
      ((q - x) / (q - p)) * ℓ t k p + ((x - p) / (q - p)) * ℓ t k q := by
    intro k
    unfold ℓ
    have hqp : q - p ≠ 0 := by linarith
    have hs := (sin_ell_pos ht k).ne'
    field_simp [hqp, hs]
    ring
  have hp_le : ℓ t m p ≤ ℓ t m' p := by
    rw [ell_eval_right ht m]
    have h := ell_eval_ge_abs_sin ht m' ((m : ℕ) + 1)
    have hnn : 0 ≤ Real.sin (θ t ((m : ℕ) + 1)) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt)
    have hcast : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, abs_of_nonneg hnn] at h
    exact h
  have hq_le : ℓ t m q ≤ ℓ t m' q := by
    rw [ell_eval_left ht m]
    have h := ell_eval_ge_abs_sin ht m' m
    have hnn : 0 ≤ Real.sin (θ t m) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt.le)
    have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
    rw [hcast, abs_of_nonneg hnn] at h
    exact h
  rw [hlin m, hlin m']
  have hα : 0 ≤ (q - x) / (q - p) := div_nonneg (by linarith) (by linarith)
  have hβ : 0 ≤ (x - p) / (q - p) := div_nonneg (by linarith) (by linarith)
  nlinarith

private lemma fP_nonneg_iff {t : ℕ} (ht : 2 ≤ t) {x : ℝ} :
    0 ≤ fP t ht x ↔ -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · intro h
    have h0 : 0 ≤ ℓ t ⟨0, by omega⟩ x := h.trans (fP_le_ell ht ⟨0, by omega⟩ x)
    have h1 : 0 ≤ ℓ t ⟨t - 1, by omega⟩ x := h.trans (fP_le_ell ht ⟨t - 1, by omega⟩ x)
    rw [ell_zero ht] at h0
    rw [ell_last ht] at h1
    have hκ := κ_pos ht
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    rw [le_fP_iff]
    intro m
    have hlin : ℓ t m x = ((1 - x) / 2) * ℓ t m (-1) + ((1 + x) / 2) * ℓ t m 1 := by
      unfold ℓ
      have hs := (sin_ell_pos ht m).ne'
      field_simp [hs]; ring
    have hm1 : 0 ≤ ℓ t m (-1) := by
      have h := ell_eval_ge_abs_sin ht m t
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hθt : θ t ((t : ℤ) : ℝ) = Real.pi := by
        unfold θ; push_cast; field_simp [ht0]
      rw [hθt, Real.cos_pi, Real.sin_pi, abs_zero] at h
      exact h
    have hp1 : 0 ≤ ℓ t m 1 := by
      have h := ell_eval_ge_abs_sin ht m 0
      have hθ0 : θ t ((0 : ℤ) : ℝ) = 0 := by unfold θ; simp
      rw [hθ0, Real.cos_zero, Real.sin_zero, abs_zero] at h
      exact h
    rw [hlin]
    nlinarith

private lemma fP_concave {t : ℕ} (ht : 2 ≤ t) {a b u w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * fP t ht u + b * fP t ht w ≤ fP t ht (a * u + b * w) := by
  rw [le_fP_iff]
  intro m
  have haff : ℓ t m (a * u + b * w) = a * ℓ t m u + b * ℓ t m w := by
    unfold ℓ
    have hnum : Real.cos (θ t (1 / 2)) - (a * u + b * w) * Real.cos (θ t ((m : ℝ) + 1 / 2)) =
        a * (Real.cos (θ t (1 / 2)) - u * Real.cos (θ t ((m : ℝ) + 1 / 2))) +
        b * (Real.cos (θ t (1 / 2)) - w * Real.cos (θ t ((m : ℝ) + 1 / 2))) := by
      linear_combination -Real.cos (θ t (1 / 2)) * hab
    rw [hnum]
    ring
  rw [haff]
  have hu := fP_le_ell ht m u
  have hw := fP_le_ell ht m w
  nlinarith

private lemma fP_diff_antitone {t : ℕ} (ht : 2 ≤ t) {u w Δ : ℝ}
    (huw : u ≤ w) (hΔ : 0 ≤ Δ) :
    fP t ht (w + Δ) - fP t ht w ≤ fP t ht (u + Δ) - fP t ht u := by
  by_cases h0 : w - u + Δ = 0
  · have h1 : w = u := by linarith
    rw [h1]
  · have hpos : 0 < w - u + Δ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    let a := (w - u) / (w - u + Δ)
    let b := Δ / (w - u + Δ)
    have ha : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have hb : 0 ≤ b := div_nonneg hΔ hpos.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hpos.ne']
    have h1 := fP_concave ht ha hb hab (u := u) (w := w + Δ)
    have h2 := fP_concave ht hb ha (by linarith) (u := u) (w := w + Δ)
    have he1 : a * u + b * (w + Δ) = u + Δ := by
      dsimp only [a, b]; field_simp [hpos.ne']; ring
    have he2 : b * u + a * (w + Δ) = w := by
      dsimp only [a, b]; field_simp [hpos.ne']; ring
    rw [he1] at h1
    rw [he2] at h2
    have hsum : (a + b) * fP t ht u + (a + b) * fP t ht (w + Δ) ≤
        fP t ht (u + Δ) + fP t ht w := by linarith
    rw [hab, one_mul, one_mul] at hsum
    linarith

private lemma ell_slope_abs_le {t : ℕ} (ht : 2 ≤ t) (m : Fin t) :
    |Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2)) ≤ κ t := by
  unfold κ
  have hs1 : 0 < Real.sin (θ t (1 / 2)) := sin_θ_pos ht (by norm_num) (half_lt_t ht)
  have hsm : 0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := sin_ell_pos ht m
  rw [div_le_div_iff₀ hsm hs1]
  rcases le_or_gt 0 (Real.cos (θ t ((m : ℝ) + 1 / 2))) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    have hsub : Real.sin (θ t m) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) -
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t m = θ t ((m : ℝ) + 1 / 2) - θ t (1 / 2) := by unfold θ; ring
      rw [this, Real.sin_sub]
    have hnn' : 0 ≤ Real.sin (θ t m) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt.le)
    linarith
  · rw [abs_of_neg hneg]
    have hadd : Real.sin (θ t ((m : ℕ) + 1)) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) +
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t ((m : ℕ) + 1) = θ t ((m : ℝ) + 1 / 2) + θ t (1 / 2) := by unfold θ; ring
      rw [this, Real.sin_add]
    have hnn' : 0 ≤ Real.sin (θ t ((m : ℕ) + 1)) :=
      sin_θ_nonneg ht (by positivity) (by exact_mod_cast m.isLt)
    linarith

private lemma fP_lipschitz {t : ℕ} (ht : 2 ≤ t) (u w : ℝ) :
    fP t ht u - fP t ht w ≤ κ t * |u - w| := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun m : Fin t => ℓ t m w)
  have hfPw : fP t ht w = ℓ t m w := hm
  have hfPu : fP t ht u ≤ ℓ t m u := fP_le_ell ht m u
  have hdiff : ℓ t m u - ℓ t m w =
      -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) * (u - w) := by
    unfold ℓ; ring
  have habs : ℓ t m u - ℓ t m w ≤
      (|Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2))) * |u - w| := by
    calc ℓ t m u - ℓ t m w
        ≤ |ℓ t m u - ℓ t m w| := le_abs_self _
      _ = |-(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2)))| * |u - w| := by
          rw [hdiff, abs_mul]
      _ = (|Real.cos (θ t ((m : ℝ) + 1 / 2))| / Real.sin (θ t ((m : ℝ) + 1 / 2))) * |u - w| := by
          rw [abs_neg, abs_div, abs_of_pos (sin_ell_pos ht m)]
  have hsl := mul_le_mul_of_nonneg_right (ell_slope_abs_le ht m) (abs_nonneg (u - w))
  linarith

private lemma exists_interval_cos {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    ∃ m : Fin t, Real.cos (θ t ((m : ℕ) + 1)) ≤ x ∧ x ≤ Real.cos (θ t m) := by
  have hex : ∃ n : ℕ, n < t ∧ Real.cos (θ t ((n : ℕ) + 1)) ≤ x := by
    refine ⟨t - 1, by omega, ?_⟩
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hpi : θ t (((t - 1 : ℕ) : ℝ) + 1) = Real.pi := by
      rw [hcast]; unfold θ; field_simp [ht0]
    rw [hpi, Real.cos_pi]
    exact h1
  classical
  let m0 := Nat.find hex
  have hm0 : m0 < t ∧ Real.cos (θ t ((m0 : ℕ) + 1)) ≤ x := Nat.find_spec hex
  refine ⟨⟨m0, hm0.1⟩, hm0.2, ?_⟩
  by_cases hz : m0 = 0
  · simp [hz, θ, h2]
  · have hprev := Nat.find_min hex (show m0 - 1 < m0 by omega)
    push Not at hprev
    have hlt := hprev (by omega)
    have hcast : ((m0 - 1 : ℕ) : ℝ) + 1 = (m0 : ℝ) := by
      have : 1 ≤ m0 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast] at hlt
    exact hlt.le

private lemma root_eq_v {t : ℕ} (ht : 2 ≤ t) {z : ℂ} (hz : z ^ (2 * t) = 1) :
    ∃ r : ℤ, z = v t r := by
  have hnorm1 : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ (2 * t) = 1 := by rw [← norm_pow, hz, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    have hne : 2 * t ≠ 0 := by omega
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : ‖z‖ ^ (2 * t) < 1 ^ (2 * t) := pow_lt_pow_left₀ hlt hnn hne
      simp at this; linarith
    · have : 1 ^ (2 * t) < ‖z‖ ^ (2 * t) := pow_lt_pow_left₀ hgt zero_le_one hne
      simp at this; linarith
  have hz_exp : z = Complex.exp (↑(Complex.arg z) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp1 : Complex.exp (↑((2 * t : ℕ) * Complex.arg z) * Complex.I) = 1 := by
    have h1 : Complex.exp (↑((2 * t : ℕ) * Complex.arg z) * Complex.I) =
        Complex.exp (↑(Complex.arg z) * Complex.I) ^ (2 * t) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, ← hz_exp, hz]
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨r, hr⟩ := hexp1
  refine ⟨r, ?_⟩
  rw [hz_exp]
  unfold v θ
  congr 1
  have hre_eq : ((2 * t : ℕ) : ℝ) * Complex.arg z = (r : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hr
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have harg : Complex.arg z = (r : ℝ) * Real.pi / t := by
    push_cast at hre_eq
    field_simp [ht0]
    linarith
  rw [harg]

private lemma regularPolygon_eq {t : ℕ} (ht : 2 ≤ t) :
    regularPolygon (2 * t) = {z : ℂ | -fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re} := by
  let S : Set ℂ := {z : ℂ | -fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re}
  apply Set.Subset.antisymm
  · unfold regularPolygon
    refine convexHull_min ?_ ?_
    · intro z hz
      obtain ⟨r, rfl⟩ := root_eq_v ht hz
      simp only [Set.mem_ofPred_eq, v_re, v_im]
      have hall : ∀ m : Fin t, |Real.sin (θ t r)| ≤ ℓ t m (Real.cos (θ t r)) :=
        fun m => ell_eval_ge_abs_sin ht m r
      have hle : |Real.sin (θ t r)| ≤ fP t ht (Real.cos (θ t r)) := (le_fP_iff ht).mpr hall
      exact abs_le.mp hle
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero] at hx hy ⊢
      have hconc := fP_concave ht ha hb hab (u := x.re) (w := y.re)
      exact ⟨by nlinarith, by nlinarith⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have hfnn : 0 ≤ fP t ht z.re := by linarith
    obtain ⟨h1, h2⟩ := (fP_nonneg_iff ht).mp hfnn
    obtain ⟨m, hm1, hm2⟩ := exists_interval_cos ht h1 h2
    have hfeq : fP t ht z.re = ℓ t m z.re := fP_eq_ell_on ht m hm1 hm2
    let p := Real.cos (θ t ((m : ℕ) + 1))
    let q := Real.cos (θ t m)
    have hpq : p < q := by
      apply Real.cos_lt_cos_of_nonneg_of_le_pi
      · exact div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (by positivity)
      · unfold θ
        have hm : ((m : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast m.isLt
        have ht0 : (0 : ℝ) < t := by positivity
        rw [div_le_iff₀ ht0]; nlinarith [Real.pi_pos]
      · unfold θ
        have ht0 : (0 : ℝ) < t := by positivity
        exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) ht0
    have hv_mem : ∀ r : ℤ, v t r ∈ regularPolygon (2 * t) := fun r =>
      subset_convexHull ℝ _ (v_pow_two_mul t (by omega) r)
    have hconv : Convex ℝ (regularPolygon (2 * t)) := convex_convexHull ℝ _
    let α := (q - z.re) / (q - p)
    let β := (z.re - p) / (q - p)
    have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [show q - p ≠ 0 by linarith]; ring
    have htop_eq : (⟨z.re, fP t ht z.re⟩ : ℂ) = α • v t ((m : ℕ) + 1) + β • v t m := by
      have hlin : ℓ t m z.re = α * ℓ t m p + β * ℓ t m q := by
        unfold ℓ
        have hqp : q - p ≠ 0 := by linarith
        have hs := (sin_ell_pos ht m).ne'
        dsimp only [α, β]
        field_simp [hqp, hs]; ring
      rw [hfeq, hlin, ell_eval_right ht m, ell_eval_left ht m]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, v_re]
        have hcast1 : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
        rw [hcast1, hcast2]
        dsimp only [α, β, p, q]
        field_simp [show Real.cos (θ t m) - Real.cos (θ t ((m : ℕ) + 1)) ≠ 0 by linarith]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, v_im]
        have hcast1 : ((((m : ℕ) + 1 : ℤ) : ℝ)) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m : ℤ) : ℝ) = (m : ℝ) := by push_cast; rfl
        rw [hcast1, hcast2]
    have hbot_eq : (⟨z.re, -fP t ht z.re⟩ : ℂ) = α • v t (-((m : ℕ) + 1 : ℤ)) + β • v t (-(m : ℤ)) := by
      have hlin : ℓ t m z.re = α * ℓ t m p + β * ℓ t m q := by
        unfold ℓ
        have hqp : q - p ≠ 0 := by linarith
        have hs := (sin_ell_pos ht m).ne'
        dsimp only [α, β]
        field_simp [hqp, hs]; ring
      rw [hfeq, hlin, ell_eval_right ht m, ell_eval_left ht m]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, v_re]
        have hcast1 : θ t ((-((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) = -θ t ((m : ℕ) + 1) := by
          unfold θ; push_cast; ring
        have hcast2 : θ t ((-(m : ℤ) : ℤ) : ℝ) = -θ t m := by
          unfold θ; push_cast; ring
        rw [hcast1, hcast2, Real.cos_neg, Real.cos_neg]
        dsimp only [α, β, p, q]
        field_simp [show Real.cos (θ t m) - Real.cos (θ t ((m : ℕ) + 1)) ≠ 0 by linarith]
        ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, v_im]
        have hcast1 : θ t ((-((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) = -θ t ((m : ℕ) + 1) := by
          unfold θ; push_cast; ring
        have hcast2 : θ t ((-(m : ℤ) : ℤ) : ℝ) = -θ t m := by
          unfold θ; push_cast; ring
        rw [hcast1, hcast2, Real.sin_neg, Real.sin_neg]
        ring
    have htop_mem : (⟨z.re, fP t ht z.re⟩ : ℂ) ∈ regularPolygon (2 * t) := by
      rw [htop_eq]; exact hconv (hv_mem _) (hv_mem _) hα hβ hαβ
    have hbot_mem : (⟨z.re, -fP t ht z.re⟩ : ℂ) ∈ regularPolygon (2 * t) := by
      rw [hbot_eq]; exact hconv (hv_mem _) (hv_mem _) hα hβ hαβ
    by_cases hf0 : fP t ht z.re = 0
    · have him0 : z.im = 0 := by linarith
      have hzeq : z = ⟨z.re, fP t ht z.re⟩ := Complex.ext rfl (by linarith)
      exact hzeq ▸ htop_mem
    · have hfpos : 0 < fP t ht z.re := lt_of_le_of_ne hfnn (Ne.symm hf0)
      let a := (fP t ht z.re - z.im) / (2 * fP t ht z.re)
      let b := (fP t ht z.re + z.im) / (2 * fP t ht z.re)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hfpos.ne']; ring
      have hzeq : z = a • (⟨z.re, -fP t ht z.re⟩ : ℂ) + b • (⟨z.re, fP t ht z.re⟩ : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          dsimp only [a, b]; field_simp [hfpos.ne']; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          dsimp only [a, b]; field_simp [hfpos.ne']; ring
      rw [hzeq]
      exact hconv hbot_mem htop_mem ha hb hab

private lemma regularPolygon_mul_v {t : ℕ} (ht : 2 ≤ t) (r : ℤ) (z : ℂ) :
    v t r * z ∈ regularPolygon (2 * t) ↔ z ∈ regularPolygon (2 * t) := by
  have hmap : ∀ s : ℤ, (fun w => v t s * w) '' regularPolygon (2 * t) ⊆ regularPolygon (2 * t) := by
    intro s
    unfold regularPolygon
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => v t s * w
        map_add' := fun x y => mul_add _ _ _
        map_smul' := fun c x => by simp [Complex.real_smul]; ring }
    change L '' convexHull ℝ {w : ℂ | w ^ (2 * t) = 1} ⊆ convexHull ℝ {w : ℂ | w ^ (2 * t) = 1}
    rw [LinearMap.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨w, hw, rfl⟩
    change (v t s * w) ^ (2 * t) = 1
    rw [mul_pow, v_pow_two_mul t (by omega) s, hw, one_mul]
  constructor
  · intro h
    have h1 := hmap (-r) ⟨v t r * z, h, rfl⟩
    have hcancel : v t (-r) * (v t r * z) = z := by
      rw [← mul_assoc, ← v_add, neg_add_cancel]
      simp [v, θ]
    simpa [hcancel] using h1
  · intro h
    exact hmap r ⟨z, h, rfl⟩

-- ============================================================================
-- Section 3: The k = t / 2 crescent pieces S_j, P_j and polygon partition
-- ============================================================================

private noncomputable def xj (t j : ℕ) : ℝ := Real.cos (θ t (2 * j + 1))
private noncomputable def yj (t j : ℕ) : ℝ := Real.sin (θ t (2 * j + 1))
private noncomputable def aj (t j : ℕ) : ℝ := -1 - xj t j

private noncomputable def Uj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  min (fP t ht (x + c1 t) + s1 t) (fP t ht (x + xj t j) + yj t j)

private noncomputable def Dj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  max (max (fP t ht (x + c1 t) - s1 t) (-fP t ht (x + c1 t) + s1 t))
    (-fP t ht (x + xj t j) + yj t j)

private noncomputable def Sj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) : Set ℂ :=
  strip (aj t j) (cStep t) (Dj t ht j) (Uj t ht j)

private lemma continuous_Uj {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Uj t ht j) := by
  unfold Uj
  have hf := continuous_fP ht
  exact ((hf.comp (continuous_id.add continuous_const)).add continuous_const).min
    ((hf.comp (continuous_id.add continuous_const)).add continuous_const)

private lemma continuous_Dj {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Dj t ht j) := by
  unfold Dj
  have hf := continuous_fP ht
  exact (((hf.comp (continuous_id.add continuous_const)).sub continuous_const).max
    (((hf.comp (continuous_id.add continuous_const)).neg).add continuous_const)).max
    (((hf.comp (continuous_id.add continuous_const)).neg).add continuous_const)

private lemma yj_ge_s1 {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) : s1 t ≤ yj t j := by
  unfold s1 yj
  have h2j1 : 1 ≤ 2 * j + 1 ∧ 2 * j + 1 ≤ t - 1 := by omega
  by_cases hle : (2 * j + 1 : ℝ) ≤ (t : ℝ) / 2
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := θ_pos ht (show (0 : ℝ) < 1 by norm_num); linarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      have : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · push Not at hle
    have hflip : θ t (2 * j + 1) = Real.pi - θ t (t - (2 * j + 1)) := by
      unfold θ
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]; ring
    rw [hflip, Real.sin_pi_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have := θ_pos ht (show (0 : ℝ) < 1 by norm_num); linarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      rw [div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    · unfold θ
      have ht0 : (0 : ℝ) < t := by positivity
      have h1 : (1 : ℝ) ≤ (t : ℝ) - (2 * (j : ℝ) + 1) := by
        have : 2 * j + 2 ≤ t := by omega
        have : 2 * (j : ℝ) + 2 ≤ t := by exact_mod_cast this
        linarith
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma xj_bounds {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    -c1 t ≤ xj t j ∧ xj t j ≤ c1 t := by
  unfold xj c1
  have hle : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hup : 2 * (j : ℝ) + 1 ≤ (t : ℝ) - 1 := by
    have : 2 * j + 2 ≤ t := by omega
    have : 2 * (j : ℝ) + 2 ≤ t := by exact_mod_cast this
    linarith
  have ht0 : (0 : ℝ) < t := by positivity
  constructor
  · have hpi : -Real.cos (θ t 1) = Real.cos (θ t ((t : ℝ) - 1)) := by
      have : θ t ((t : ℝ) - 1) = Real.pi - θ t 1 := by
        unfold θ; field_simp [ht0.ne']
      rw [this, Real.cos_pi_sub]
    rw [hpi]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by positivity)).le
    · exact (θ_lt_pi ht (by linarith)).le
    · unfold θ; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le
  · apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact (θ_pos ht (by norm_num)).le
    · exact (θ_lt_pi ht (by linarith)).le
    · unfold θ; exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ht0.le

private lemma fP_neg_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    fP t ht (-xj t j) = yj t j := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hsub : θ t ((t - (2 * j + 1) : ℕ) : ℝ) = Real.pi - θ t (2 * j + 1) := by
    have hle : 2 * j + 1 ≤ t := by omega
    rw [Nat.cast_sub hle]
    unfold θ; push_cast; field_simp [ht0]
  have h1 := fP_cos ht (t - (2 * j + 1)) (by omega)
  rw [hsub, Real.cos_pi_sub, Real.sin_pi_sub] at h1
  exact h1

private lemma fP_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    fP t ht (xj t j) = yj t j := by
  have h := fP_cos ht (2 * j + 1) (by omega)
  simpa [xj, yj] using h

private lemma fP_c1 {t : ℕ} (ht : 2 ≤ t) : fP t ht (c1 t) = s1 t := by
  simpa [c1, s1] using fP_cos ht 1 (by omega)

private lemma fP_neg_c1 {t : ℕ} (ht : 2 ≤ t) : fP t ht (-c1 t) = s1 t := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
    have hle : 1 ≤ t := by omega
    rw [Nat.cast_sub hle]
    unfold θ; push_cast; field_simp [ht0]
  have h := fP_cos ht (t - 1) (by omega)
  rw [hsub, Real.cos_pi_sub, Real.sin_pi_sub] at h
  exact h

private lemma fP_on_right_edge {t : ℕ} (ht : 2 ≤ t) {u : ℝ} (h1 : c1 t ≤ u) (h2 : u ≤ 1) :
    fP t ht u = κ t * (1 - u) := by
  have hm := fP_eq_ell_on ht ⟨0, by omega⟩ (x := u)
  simp only [Nat.cast_zero, zero_add] at hm
  have hθ0 : Real.cos (θ t 0) = 1 := by simp [θ]
  rw [hθ0] at hm
  rw [hm h1 h2, ell_zero ht]

private lemma fP_on_left_edge {t : ℕ} (ht : 2 ≤ t) {u : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ -c1 t) :
    fP t ht u = κ t * (1 + u) := by
  have hm := fP_eq_ell_on ht ⟨t - 1, by omega⟩ (x := u)
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hcast1 : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    have : 1 ≤ t := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hθt : Real.cos (θ t (((t - 1 : ℕ) : ℝ) + 1)) = -1 := by
    rw [hcast1]; unfold θ; rw [mul_div_cancel_left₀ _ ht0, Real.cos_pi]
  have hθtm1 : Real.cos (θ t ((t - 1 : ℕ) : ℝ)) = -c1 t := by
    have : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
      have : 1 ≤ t := by omega
      rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
    rw [this, Real.cos_pi_sub]; rfl
  rw [hθt, hθtm1] at hm
  rw [hm h1 h2, ell_last ht]

private lemma Uj_Dj_on_left {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : aj t j ≤ x) (hx2 : x ≤ aj t j + cStep t) :
    Uj t ht j x = yj t j + κ t * (x - aj t j) ∧
    Dj t ht j x = yj t j - κ t * (x - aj t j) := by
  have hκc := κ_mul_cStep ht
  have hx0_eq : aj t j + cStep t = -c1 t - xj t j := by unfold aj cStep; ring
  have hfxj : fP t ht (x + xj t j) = κ t * (x - aj t j) := by
    have h1 : -1 ≤ x + xj t j := by unfold aj at hx1; linarith
    have h2 : x + xj t j ≤ -c1 t := by unfold aj cStep at hx2; linarith
    rw [fP_on_left_edge ht h1 h2]
    unfold aj; ring
  let x0 := aj t j + cStep t
  have hx0_val : fP t ht (x0 + c1 t) = yj t j := by
    have : x0 + c1 t = -xj t j := by dsimp only [x0]; unfold aj cStep; ring
    rw [this, fP_neg_xj ht hj]
  have hlip1 := fP_lipschitz ht (x0 + c1 t) (x + c1 t)
  have hlip2 := fP_lipschitz ht (x + c1 t) (x0 + c1 t)
  have habs1 : |(x0 + c1 t) - (x + c1 t)| = x0 - x := by
    rw [show (x0 + c1 t) - (x + c1 t) = x0 - x by ring, abs_of_nonneg (by linarith)]
  have habs2 : |(x + c1 t) - (x0 + c1 t)| = x0 - x := by
    rw [show (x + c1 t) - (x0 + c1 t) = -(x0 - x) by ring, abs_neg, abs_of_nonneg (by linarith)]
  rw [hx0_val, habs1] at hlip1
  rw [hx0_val, habs2] at hlip2
  have hdiff_eq : κ t * (x0 - x) = s1 t - κ t * (x - aj t j) := by
    dsimp only [x0]; linarith [hκc]
  have hy_ge := yj_ge_s1 ht hj
  constructor
  · unfold Uj
    rw [hfxj]
    rw [min_eq_right (by linarith)]
    ring
  · unfold Dj
    rw [hfxj]
    have h1 : fP t ht (x + c1 t) - s1 t ≤ - (κ t * (x - aj t j)) + yj t j := by linarith
    have h2 : -fP t ht (x + c1 t) + s1 t ≤ - (κ t * (x - aj t j)) + yj t j := by linarith
    rw [max_eq_right (max_le h1 h2)]
    ring

private lemma Uj_Dj_on_mid {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : aj t j + cStep t ≤ x) (hx2 : x ≤ 0) :
    Uj t ht j x = fP t ht (x + c1 t) + s1 t ∧
    Dj t ht j x = fP t ht (x + c1 t) - s1 t := by
  have hx0_eq : aj t j + cStep t = -c1 t - xj t j := by unfold aj cStep; ring
  have hxb := xj_bounds ht hj
  have hy_ge := yj_ge_s1 ht hj
  have hΔ : 0 ≤ c1 t - xj t j := by linarith [hxb.2]
  have hdiff : fP t ht (x + c1 t) - fP t ht (x + xj t j) ≤ yj t j - s1 t := by
    have h := fP_diff_antitone ht (u := -c1 t) (w := x + xj t j) (Δ := c1 t - xj t j)
      (by linarith) hΔ
    have h1 : x + xj t j + (c1 t - xj t j) = x + c1 t := by ring
    have h2 : -c1 t + (c1 t - xj t j) = -xj t j := by ring
    rw [h1, h2, fP_neg_xj ht hj, fP_neg_c1 ht] at h
    exact h
  have hmid_bounds :
      s1 t + yj t j ≤ fP t ht (x + c1 t) + fP t ht (x + xj t j) ∧
      s1 t ≤ fP t ht (x + c1 t) := by
    by_cases hdeg : aj t j + cStep t = 0
    · have hx0 : x = 0 := by linarith
      rw [hx0, zero_add, zero_add, fP_c1 ht, fP_xj ht hj]
      exact ⟨le_rfl, le_rfl⟩
    · let L0 : ℝ := c1 t + xj t j
      have hL0_eq : -(aj t j + cStep t) = L0 := by dsimp only [L0]; linarith
      have hL0 : 0 < L0 := by
        have : aj t j + cStep t ≤ 0 := by linarith
        have : 0 ≤ L0 := by linarith
        exact lt_of_le_of_ne this (by intro h; apply hdeg; linarith)
      let a := (-x) / L0
      let b := (x + L0) / L0
      have ha : 0 ≤ a := div_nonneg (by linarith) hL0.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hL0.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hL0.ne']; ring
      have hc1 := fP_concave ht ha hb hab (u := -xj t j) (w := c1 t)
      have hc2 := fP_concave ht ha hb hab (u := -c1 t) (w := xj t j)
      have he1 : a * (-xj t j) + b * c1 t = x + c1 t := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL0.ne']
        dsimp only [L0]; ring
      have he2 : a * (-c1 t) + b * xj t j = x + xj t j := by
        dsimp only [a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL0.ne']
        dsimp only [L0]; ring
      rw [he1, fP_neg_xj ht hj, fP_c1 ht] at hc1
      rw [he2, fP_neg_c1 ht, fP_xj ht hj] at hc2
      constructor
      · have htot : (a + b) * (s1 t + yj t j) ≤ fP t ht (x + c1 t) + fP t ht (x + xj t j) := by
          linarith
        rw [hab, one_mul] at htot; exact htot
      · have hge : (a + b) * s1 t ≤ fP t ht (x + c1 t) := by nlinarith
        rw [hab, one_mul] at hge; exact hge
  have hsum_ge := hmid_bounds.1
  have hfP_ge_s1 := hmid_bounds.2
  constructor
  · unfold Uj; exact min_eq_left (by linarith)
  · unfold Dj
    have h1 : -fP t ht (x + c1 t) + s1 t ≤ fP t ht (x + c1 t) - s1 t := by linarith
    rw [max_eq_left h1, max_eq_left (by linarith)]

private lemma Uj_Dj_on_right {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx1 : 0 ≤ x) (hx2 : x ≤ cStep t) :
    Uj t ht j x = W t - κ t * x ∧ Dj t ht j x = κ t * x := by
  have hκc := κ_mul_cStep ht
  have hfc1 : fP t ht (x + c1 t) = s1 t - κ t * x := by
    have h1 : c1 t ≤ x + c1 t := by linarith
    have h2 : x + c1 t ≤ 1 := by unfold cStep at hx2; linarith
    rw [fP_on_right_edge ht h1 h2]
    unfold cStep at hκc
    linarith
  have hlip := fP_lipschitz ht (xj t j) (x + xj t j)
  have habs : |xj t j - (x + xj t j)| = x := by
    rw [show xj t j - (x + xj t j) = -x by ring, abs_neg, abs_of_nonneg hx1]
  rw [fP_xj ht hj, habs] at hlip
  have hy_ge := yj_ge_s1 ht hj
  have hκ := κ_pos ht
  constructor
  · unfold Uj W
    rw [hfc1]
    rw [min_eq_left (by linarith)]
    ring
  · unfold Dj
    rw [hfc1]
    have h1 : s1 t - κ t * x - s1 t ≤ -(s1 t - κ t * x) + s1 t := by nlinarith
    rw [max_eq_right h1, max_eq_left (by linarith)]
    ring

private lemma aj_add_cStep_le_zero {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    aj t j + cStep t ≤ 0 := by
  unfold aj cStep
  linarith [(xj_bounds ht hj).1]

private lemma aj_lt_cStep {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    aj t j < cStep t := by
  have hc := cStep_pos ht
  have hle := aj_add_cStep_le_zero ht hj
  linarith

private lemma Dj_lt_Uj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (aj t j) (cStep t)) :
    Dj t ht j x < Uj t ht j x := by
  have hκ := κ_pos ht
  have hW := W_pos ht
  have hκc := κ_mul_cStep ht
  by_cases h1 : x ≤ aj t j + cStep t
  · obtain ⟨hU, hD⟩ := Uj_Dj_on_left ht hj hx.1.le h1
    rw [hU, hD]; nlinarith [hx.1]
  · by_cases h2 : x ≤ 0
    · obtain ⟨hU, hD⟩ := Uj_Dj_on_mid ht hj (le_of_not_ge h1) h2
      rw [hU, hD]; linarith [s1_pos ht]
    · obtain ⟨hU, hD⟩ := Uj_Dj_on_right ht hj (le_of_not_ge h2) hx.2.le
      rw [hU, hD]; unfold W; nlinarith [hx.2, hκc]

private lemma Dj_eq_Uj_left {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Dj t ht j (aj t j) = Uj t ht j (aj t j) := by
  obtain ⟨hU, hD⟩ := Uj_Dj_on_left ht hj le_rfl (by linarith [cStep_pos ht])
  rw [hU, hD]; ring

private lemma Dj_eq_Uj_right {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Dj t ht j (cStep t) = Uj t ht j (cStep t) := by
  obtain ⟨hU, hD⟩ := Uj_Dj_on_right ht hj (cStep_pos ht).le le_rfl
  rw [hU, hD]; unfold W; linarith [κ_mul_cStep ht]

private lemma isPiece_Sj {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsPiece (Sj t ht j) :=
  isPiece_strip (aj_lt_cStep ht hj) (continuous_Dj ht j) (continuous_Uj ht j)
    (fun _ hx => Dj_lt_Uj ht hj hx) (Dj_eq_Uj_left ht hj) (Dj_eq_Uj_right ht hj)

private lemma mem_Sj_iff {t : ℕ} (ht : 2 ≤ t) (j : ℕ) (z : ℂ) :
    z ∈ Sj t ht j ↔
      z + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) ∧
      z + v t (-1) ∈ regularPolygon (2 * t) ∧
      fP t ht (z.re + c1 t) - s1 t ≤ z.im := by
  have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
    rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
  have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
    rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
  have hv1_re : (v t (-1)).re = c1 t := by
    rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.cos_neg]
  have hv1_im : (v t (-1)).im = -s1 t := by
    rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.sin_neg]
  rw [regularPolygon_eq ht]
  simp only [Sj, strip, Dj, Uj, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
    hvj_re, hvj_im, hv1_re, hv1_im, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨_, _, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h1⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    have hf1 : 0 ≤ fP t ht (z.re + xj t j) := by linarith
    have hf2 : 0 ≤ fP t ht (z.re + c1 t) := by linarith
    have hb1 := (fP_nonneg_iff ht).mp hf1
    have hb2 := (fP_nonneg_iff ht).mp hf2
    refine ⟨by unfold aj; linarith, by unfold cStep; linarith,
      ⟨⟨h5, by linarith⟩, by linarith⟩, by linarith, by linarith⟩

private noncomputable def hjIso (t j : ℕ) : ℂ ≃ᵢ ℂ :=
  rotTransIso (v t (-(2 * (j : ℤ)))) (norm_v t _) (-(v t (-(2 * (j : ℤ))) * v t (-1)))

private lemma hjIso_apply (t j : ℕ) (z : ℂ) :
    hjIso t j z = v t (-(2 * (j : ℤ))) * (z - v t (-1)) := by
  simp only [hjIso, rotTransIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
  ring

private noncomputable def Qset (t : ℕ) (j : ℕ) : Set ℂ :=
  regularPolygon (2 * t) ∩
    {z : ℂ | z - (v t (-1) - v t (2 * (j : ℤ) - 1)) ∈ regularPolygon (2 * t)}

private noncomputable def Pj (t : ℕ) (ht : 2 ≤ t) (j : Fin (t / 2)) : Set ℂ :=
  (hjIso t j.val).symm '' Sj t ht j.val

private lemma mem_Pj_iff {t : ℕ} (ht : 2 ≤ t) (j : Fin (t / 2)) (z : ℂ) :
    z ∈ Pj t ht j ↔ z ∈ Qset t j.val ∧
      fP t ht ((hjIso t j.val z).re + c1 t) - s1 t ≤ (hjIso t j.val z).im := by
  have him : z ∈ (hjIso t j.val).symm '' Sj t ht j.val ↔ hjIso t j.val z ∈ Sj t ht j.val := by
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro h; exact ⟨hjIso t j.val z, h, by simp⟩
  rw [Pj, him, mem_Sj_iff ht j.val]
  have h1 : hjIso t j.val z + v t (-(2 * (j.val : ℤ) + 1)) = v t (-(2 * (j.val : ℤ))) * z := by
    rw [hjIso_apply, mul_sub]
    have hv : v t (-(2 * (j.val : ℤ))) * v t (-1) = v t (-(2 * (j.val : ℤ) + 1)) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  have h2 : hjIso t j.val z + v t (-1) =
      v t (-(2 * (j.val : ℤ))) * (z - (v t (-1) - v t (2 * (j.val : ℤ) - 1))) := by
    rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j.val : ℤ))) * v t (2 * (j.val : ℤ) - 1) = v t (-1) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  rw [h1, h2, regularPolygon_mul_v ht, regularPolygon_mul_v ht]
  exact and_assoc.symm

private lemma mem_Qset_succ_iff {t : ℕ} (ht : 2 ≤ t) (j : ℕ) (z : ℂ) :
    z ∈ Qset t (j + 1) ↔
      z ∈ regularPolygon (2 * t) ∧ hjIso t j z + v t 1 ∈ regularPolygon (2 * t) := by
  have h : hjIso t j z + v t 1 =
      v t (-(2 * (j : ℤ))) * (z - (v t (-1) - v t (2 * ((j + 1 : ℕ) : ℤ) - 1))) := by
    rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j : ℤ))) * v t (2 * ((j + 1 : ℕ) : ℤ) - 1) = v t 1 := by
      rw [← v_add]; congr 1; push_cast; ring
    rw [hv]; ring
  rw [Qset, Set.mem_inter_iff, Set.mem_ofPred_eq, h, regularPolygon_mul_v ht]

private lemma fP_strict_right_of_xj {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) {u : ℝ}
    (hu : 0 < u) : fP t ht (u + xj t j) < yj t j + κ t * u := by
  have h2j1 : 2 * j + 1 < t := by omega
  let m : Fin t := ⟨2 * j + 1, h2j1⟩
  have hle : fP t ht (u + xj t j) ≤ ℓ t m (u + xj t j) := fP_le_ell ht m _
  have hval : ℓ t m (xj t j) = yj t j := by
    simpa [m, xj, yj] using ell_eval_left ht m
  have hdiff : ℓ t m (u + xj t j) - ℓ t m (xj t j) =
      -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) * u := by
    unfold ℓ; ring
  have hslope_lt : -(Real.cos (θ t ((m : ℝ) + 1 / 2)) / Real.sin (θ t ((m : ℝ) + 1 / 2))) < κ t := by
    unfold κ
    have hs1 : 0 < Real.sin (θ t (1 / 2)) := sin_θ_pos ht (by norm_num) (half_lt_t ht)
    have hsm : 0 < Real.sin (θ t ((m : ℝ) + 1 / 2)) := sin_ell_pos ht m
    rw [← neg_div, div_lt_div_iff₀ hsm hs1]
    have hadd : Real.sin (θ t ((2 * j + 2 : ℕ) : ℝ)) =
        Real.sin (θ t ((m : ℝ) + 1 / 2)) * Real.cos (θ t (1 / 2)) +
        Real.cos (θ t ((m : ℝ) + 1 / 2)) * Real.sin (θ t (1 / 2)) := by
      have : θ t ((2 * j + 2 : ℕ) : ℝ) = θ t ((m : ℝ) + 1 / 2) + θ t (1 / 2) := by
        dsimp only [m]; unfold θ; push_cast; ring
      rw [this, Real.sin_add]
    have hpos : 0 < Real.sin (θ t ((2 * j + 2 : ℕ) : ℝ)) := by
      apply sin_θ_pos ht (by positivity)
      have : 2 * j + 2 < t := by omega
      exact_mod_cast this
    linarith
  nlinarith

private lemma Qset_antitone_step {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) :
    Qset t (j + 1) ⊆ Qset t j := by
  intro z hz
  rw [mem_Qset_succ_iff ht j] at hz
  refine ⟨hz.1, ?_⟩
  let w := hjIso t j z
  have hwP : w + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) := by
    have h1 : w + v t (-(2 * (j : ℤ) + 1)) = v t (-(2 * (j : ℤ))) * z := by
      dsimp only [w]; rw [hjIso_apply, mul_sub]
      have hv : v t (-(2 * (j : ℤ))) * v t (-1) = v t (-(2 * (j : ℤ) + 1)) := by
        rw [← v_add]; congr 1; ring
      rw [hv]; ring
    rw [h1, regularPolygon_mul_v ht]
    exact hz.1
  have hw1 : w + v t 1 ∈ regularPolygon (2 * t) := hz.2
  have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
    rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
  have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
    rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
      -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
  have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
  have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
  have hv1m_re : (v t (-1)).re = c1 t := by
    rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.cos_neg]
  have hv1m_im : (v t (-1)).im = -s1 t := by
    rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
      push_cast; ring, Real.sin_neg]
  rw [regularPolygon_eq ht] at hwP hw1
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hvj_re, hvj_im,
    hv1p_re, hv1p_im] at hwP hw1
  have hw_le0 : w.re ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hfp1_nn : 0 ≤ fP t ht (w.re + c1 t) := by linarith [hw1.1, hw1.2]
    have hwc1_le1 : w.re + c1 t ≤ 1 := ((fP_nonneg_iff ht).mp hfp1_nn).2
    have hfc1 : fP t ht (w.re + c1 t) = s1 t - κ t * w.re := by
      rw [fP_on_right_edge ht (by linarith) hwc1_le1]
      have hκc := κ_mul_cStep ht
      unfold cStep at hκc; linarith
    have hstrict := fP_strict_right_of_xj ht hj hpos
    linarith [hwP.1, hw1.2]
  have hxb := xj_bounds ht (show j < t / 2 by omega)
  have hΔ : 0 ≤ c1 t - xj t j := by linarith [hxb.2]
  have hdiff := fP_diff_antitone ht (u := w.re + xj t j) (w := xj t j) (Δ := c1 t - xj t j)
    (by linarith) hΔ
  have hsimp1 : xj t j + (c1 t - xj t j) = c1 t := by ring
  have hsimp2 : w.re + xj t j + (c1 t - xj t j) = w.re + c1 t := by ring
  rw [hsimp1, hsimp2, fP_c1 ht, fP_xj ht (by omega)] at hdiff
  have hw_m1 : w + v t (-1) ∈ regularPolygon (2 * t) := by
    rw [regularPolygon_eq ht]
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1m_re, hv1m_im]
    exact ⟨by linarith [hwP.1], by linarith [hw1.2, s1_pos ht]⟩
  have hback : w + v t (-1) =
      v t (-(2 * (j : ℤ))) * (z - (v t (-1) - v t (2 * (j : ℤ) - 1))) := by
    dsimp only [w]; rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
    have hv : v t (-(2 * (j : ℤ))) * v t (2 * (j : ℤ) - 1) = v t (-1) := by
      rw [← v_add]; congr 1; ring
    rw [hv]; ring
  rw [hback, regularPolygon_mul_v ht] at hw_m1
  exact hw_m1

private lemma Qset_antitone {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i ≤ j) (hj : j < t / 2) :
    Qset t j ⊆ Qset t i := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m hm ih =>
    exact (Qset_antitone_step ht (by omega)).trans (ih (by omega))

private lemma fP_last_piece_sum_le {t : ℕ} (ht : 2 ≤ t) (u : ℝ) :
    fP t ht (u + c1 t) + fP t ht (u + xj t (t / 2 - 1)) ≤ s1 t + yj t (t / 2 - 1) := by
  have hkpos : 1 ≤ t / 2 := by omega
  by_cases heven : t % 2 = 0
  · have hidx : 2 * (t / 2 - 1) + 1 = t - 1 := by omega
    have hidxR : 2 * ((t / 2 - 1 : ℕ) : ℝ) + 1 = ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hidx
    have hxj : xj t (t / 2 - 1) = -c1 t := by
      unfold xj c1
      rw [hidxR]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
      rw [hsub, Real.cos_pi_sub]
    have hyj : yj t (t / 2 - 1) = s1 t := by
      unfold yj s1
      rw [hidxR]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hsub : θ t ((t - 1 : ℕ) : ℝ) = Real.pi - θ t 1 := by
        have : 1 ≤ t := by omega
        rw [Nat.cast_sub this]; unfold θ; push_cast; field_simp [ht0]
      rw [hsub, Real.sin_pi_sub]
    rw [hxj, hyj]
    have h1 := (fP_le_ell ht ⟨0, by omega⟩ (u + c1 t)).trans (le_of_eq (ell_zero ht _))
    have h2 := (fP_le_ell ht ⟨t - 1, by omega⟩ (u + -c1 t)).trans (le_of_eq (ell_last ht _))
    have hκc := κ_mul_cStep ht
    unfold cStep at hκc
    linarith
  · have ht3 : 3 ≤ t := by omega
    have hidx : 2 * (t / 2 - 1) + 1 = t - 2 := by omega
    have hidxR : 2 * ((t / 2 - 1 : ℕ) : ℝ) + 1 = ((t - 2 : ℕ) : ℝ) := by exact_mod_cast hidx
    let m1 : Fin t := ⟨1, by omega⟩
    let m2 : Fin t := ⟨t - 2, by omega⟩
    have h1 := fP_le_ell ht m1 (u + c1 t)
    have h2 := fP_le_ell ht m2 (u + xj t (t / 2 - 1))
    have hval1 : ℓ t m1 (c1 t) = s1 t := by simpa [m1, c1, s1] using ell_eval_left ht m1
    have hval2 : ℓ t m2 (xj t (t / 2 - 1)) = yj t (t / 2 - 1) := by
      have := ell_eval_left ht m2
      simpa [m2, xj, yj, hidxR] using this
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hang : θ t ((m2 : ℝ) + 1 / 2) = Real.pi - θ t ((m1 : ℝ) + 1 / 2) := by
      dsimp only [m1, m2]
      have hle : 2 ≤ t := by omega
      rw [Nat.cast_sub hle]
      unfold θ; push_cast; field_simp [ht0]; ring
    have hdiff1 : ℓ t m1 (u + c1 t) - ℓ t m1 (c1 t) =
        -(Real.cos (θ t ((m1 : ℝ) + 1 / 2)) / Real.sin (θ t ((m1 : ℝ) + 1 / 2))) * u := by
      unfold ℓ; ring
    have hdiff2 : ℓ t m2 (u + xj t (t / 2 - 1)) - ℓ t m2 (xj t (t / 2 - 1)) =
        (Real.cos (θ t ((m1 : ℝ) + 1 / 2)) / Real.sin (θ t ((m1 : ℝ) + 1 / 2))) * u := by
      unfold ℓ
      rw [hang, Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    linarith

private lemma Pj_last_eq_Qset {t : ℕ} (ht : 2 ≤ t) :
    Pj t ht ⟨t / 2 - 1, by omega⟩ = Qset t (t / 2 - 1) := by
  ext z
  rw [mem_Pj_iff ht]
  constructor
  · exact fun h => h.1
  · intro hz
    refine ⟨hz, ?_⟩
    let j := t / 2 - 1
    let w := hjIso t j z
    have hwP : w + v t (-(2 * (j : ℤ) + 1)) ∈ regularPolygon (2 * t) := by
      have h1 : w + v t (-(2 * (j : ℤ) + 1)) = v t (-(2 * (j : ℤ))) * z := by
        dsimp only [w]; rw [hjIso_apply, mul_sub]
        have hv : v t (-(2 * (j : ℤ))) * v t (-1) = v t (-(2 * (j : ℤ) + 1)) := by
          rw [← v_add]; congr 1; ring
        rw [hv]; ring
      rw [h1, regularPolygon_mul_v ht]
      exact hz.1
    have hvj_re : (v t (-(2 * (j : ℤ) + 1))).re = xj t j := by
      rw [v_re]; unfold xj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
        -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.cos_neg]
    have hvj_im : (v t (-(2 * (j : ℤ) + 1))).im = -yj t j := by
      rw [v_im]; unfold yj θ; rw [show (-(2 * (j : ℤ) + 1) : ℤ) * Real.pi / t =
        -((2 * (j : ℝ) + 1) * Real.pi / t) by push_cast; ring, Real.sin_neg]
    rw [regularPolygon_eq ht] at hwP
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hvj_re, hvj_im] at hwP
    have hsum := fP_last_piece_sum_le ht w.re
    linarith [hwP.1]

private lemma partitions_Pj {t : ℕ} (ht : 2 ≤ t) :
    Partitions (Pj t ht) (regularPolygon (2 * t)) := by
  have hkpos : 0 < t / 2 := by omega
  constructor
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun j z hz => ?_
      exact ((mem_Pj_iff ht j z).mp hz).1.1
    · intro z hz
      have hQ0 : z ∈ Qset t 0 := by
        refine ⟨hz, ?_⟩
        simpa [sub_self] using hz
      have hdesc : ∀ d n : ℕ, n + d = t / 2 - 1 → z ∈ Qset t n →
          ∃ j : Fin (t / 2), z ∈ Pj t ht j := by
        intro d
        induction d with
        | zero =>
          intro n hn hQn
          have hne : n = t / 2 - 1 := by omega
          refine ⟨⟨t / 2 - 1, by omega⟩, ?_⟩
          rw [Pj_last_eq_Qset ht]
          exact hne ▸ hQn
        | succ d ih =>
          intro n hn hQn
          by_cases hnext : z ∈ Qset t (n + 1)
          · exact ih (n + 1) (by omega) hnext
          · refine ⟨⟨n, by omega⟩, ?_⟩
            rw [mem_Pj_iff ht]
            refine ⟨hQn, ?_⟩
            rw [mem_Qset_succ_iff ht] at hnext
            have hnot1 : hjIso t n z + v t 1 ∉ regularPolygon (2 * t) := fun h => hnext ⟨hz, h⟩
            rw [regularPolygon_eq ht] at hnot1
            have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
            have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
            simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1p_re, hv1p_im,
              not_and_or, not_le] at hnot1
            rcases hnot1 with hlo | hhi
            · exfalso
              have hQ : hjIso t n z + v t (-1) ∈ regularPolygon (2 * t) := by
                have h2 : hjIso t n z + v t (-1) =
                    v t (-(2 * (n : ℤ))) * (z - (v t (-1) - v t (2 * (n : ℤ) - 1))) := by
                  rw [hjIso_apply, mul_sub, mul_sub, mul_sub]
                  have hv : v t (-(2 * (n : ℤ))) * v t (2 * (n : ℤ) - 1) = v t (-1) := by
                    rw [← v_add]; congr 1; ring
                  rw [hv]; ring
                rw [h2, regularPolygon_mul_v ht]
                exact hQn.2
              rw [regularPolygon_eq ht] at hQ
              have hv1m_re : (v t (-1)).re = c1 t := by
                rw [v_re]; unfold c1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
                  push_cast; ring, Real.cos_neg]
              have hv1m_im : (v t (-1)).im = -s1 t := by
                rw [v_im]; unfold s1 θ; rw [show ((-1 : ℤ) : ℝ) * Real.pi / t = -(1 * Real.pi / t) by
                  push_cast; ring, Real.sin_neg]
              simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1m_re, hv1m_im] at hQ
              linarith [hQ.1, s1_pos ht]
            · linarith
      obtain ⟨j, hj⟩ := hdesc (t / 2 - 1) 0 (by omega) hQ0
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have haux : ∀ (a b : Fin (t / 2)), a.val < b.val →
        z ∈ interior (Pj t ht a) → z ∈ interior (Pj t ht b) → False := by
      intro a b hlt hza hzb
      have hzb_mem : z ∈ Qset t b.val := ((mem_Pj_iff ht b z).mp (interior_subset hzb)).1
      have hza_succ : z ∈ Qset t (a.val + 1) := Qset_antitone ht (by omega) b.isLt hzb_mem
      rw [mem_Qset_succ_iff ht] at hza_succ
      have hw1 : hjIso t a.val z + v t 1 ∈ regularPolygon (2 * t) := hza_succ.2
      rw [regularPolygon_eq ht] at hw1
      have hv1p_re : (v t 1).re = c1 t := by rw [v_re]; simp [c1]
      have hv1p_im : (v t 1).im = s1 t := by rw [v_im]; simp [s1]
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, hv1p_re, hv1p_im] at hw1
      have hopen : hjIso t a.val z ∈ stripOpen (aj t a.val) (cStep t) (Dj t ht a.val) (Uj t ht a.val) := by
        rw [← interior_strip (continuous_Dj ht a.val) (continuous_Uj ht a.val)]
        change hjIso t a.val z ∈ interior (Sj t ht a.val)
        have hgh : (hjIso t a.val : ℂ → ℂ) = (hjIso t a.val).toHomeomorph := rfl
        have him_eq : hjIso t a.val '' Pj t ht a = Sj t ht a.val := by
          ext w
          simp only [Pj, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
          · intro hw; exact ⟨(hjIso t a.val).symm w, ⟨w, hw, rfl⟩, by simp⟩
        rw [← him_eq, hgh, ← (hjIso t a.val).toHomeomorph.image_interior]
        exact Set.mem_image_of_mem _ hza
      have hgt : fP t ht ((hjIso t a.val z).re + c1 t) - s1 t < (hjIso t a.val z).im := by
        have hD : fP t ht ((hjIso t a.val z).re + c1 t) - s1 t ≤ Dj t ht a.val (hjIso t a.val z).re := by
          unfold Dj
          exact (le_max_left _ _).trans (le_max_left _ _)
        linarith [hopen.2.2.1]
      linarith [hw1.2]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact haux i j hlt hzi hzj
    · exact haux j i hgt hzj hzi

-- ============================================================================
-- Section 4: Assembled monotile T, piece partition, and IsPolygon T
-- ============================================================================

private noncomputable def sh (t : ℕ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => sh t j + ⟨aj t j, yj t j - W t⟩

private noncomputable def Xgrid (t j : ℕ) : ℝ := (sh t j).re
private noncomputable def Ygrid (t j : ℕ) : ℝ := (sh t j).im

private lemma Xgrid_zero (t : ℕ) : Xgrid t 0 = 0 := rfl
private lemma Ygrid_zero (t : ℕ) : Ygrid t 0 = 0 := rfl

private lemma Xgrid_succ (t j : ℕ) : Xgrid t (j + 1) = Xgrid t j + aj t j := by
  simp [Xgrid, sh]

private lemma Ygrid_succ (t j : ℕ) : Ygrid t (j + 1) = Ygrid t j + yj t j - W t := by
  simp [Ygrid, sh]; ring

private lemma Xgrid_step_le {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    Xgrid t (j + 1) + cStep t ≤ Xgrid t j := by
  rw [Xgrid_succ]
  linarith [aj_add_cStep_le_zero ht hj]

private lemma Xgrid_antitone {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t / 2) :
    Xgrid t j ≤ Xgrid t i := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := Xgrid_step_le ht (by omega : m < t / 2)
    have hc := cStep_pos ht
    linarith [ih (by omega)]

private lemma Xgrid_strictAnti {t : ℕ} (ht : 2 ≤ t) {i j : ℕ} (hij : i < j) (hj : j ≤ t / 2) :
    Xgrid t j < Xgrid t i := by
  have h1 := Xgrid_step_le ht (by omega : i < t / 2)
  have h2 := Xgrid_antitone ht (show i + 1 ≤ j by omega) hj
  have hc := cStep_pos ht
  linarith

private noncomputable def Ush (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  Uj t ht j (x - Xgrid t j) + Ygrid t j

private noncomputable def Dsh (t : ℕ) (ht : 2 ≤ t) (j : ℕ) (x : ℝ) : ℝ :=
  Dj t ht j (x - Xgrid t j) + Ygrid t j

private noncomputable def Tj (t : ℕ) (ht : 2 ≤ t) (j : ℕ) : Set ℂ :=
  strip (Xgrid t (j + 1)) (Xgrid t j + cStep t) (Dsh t ht j) (Ush t ht j)

private lemma continuous_Ush {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Ush t ht j) :=
  ((continuous_Uj ht j).comp (continuous_id.sub continuous_const)).add continuous_const

private lemma continuous_Dsh {t : ℕ} (ht : 2 ≤ t) (j : ℕ) : Continuous (Dsh t ht j) :=
  ((continuous_Dj ht j).comp (continuous_id.sub continuous_const)).add continuous_const

private noncomputable def gIso (t : ℕ) (j : Fin (t / 2)) : ℂ ≃ᵢ ℂ :=
  (hjIso t j.val).trans (transIso (sh t j.val))

private lemma gIso_image_Pj {t : ℕ} (ht : 2 ≤ t) (j : Fin (t / 2)) :
    gIso t j '' Pj t ht j = Tj t ht j.val := by
  have h1 : gIso t j '' Pj t ht j = transIso (sh t j.val) '' Sj t ht j.val := by
    ext z
    simp only [gIso, Pj, IsometryEquiv.trans_apply, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hjIso t j.val).symm u, ⟨u, hu, rfl⟩, by simp⟩
  rw [h1]
  ext z
  simp only [transIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_image, Tj, Sj,
    strip, Dsh, Ush, Set.mem_ofPred_eq, Xgrid_succ]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Xgrid, Ygrid]
    have hsub : u.re + (sh t j.val).re - (sh t j.val).re = u.re := by ring
    rw [hsub]
    exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨z - sh t j.val, ?_, by ring⟩
    simp only [Complex.sub_re, Complex.sub_im]
    exact ⟨by unfold Xgrid at h1; linarith, by unfold Xgrid at h2; linarith,
      by unfold Xgrid Ygrid at h3; linarith, by unfold Xgrid Ygrid at h4; linarith⟩

private lemma Ush_Dsh_overlap {t j : ℕ} (ht : 2 ≤ t) (hj : j + 1 < t / 2) {x : ℝ}
    (hx1 : Xgrid t (j + 1) ≤ x) (hx2 : x ≤ Xgrid t (j + 1) + cStep t) :
    Ush t ht (j + 1) x = Dsh t ht j x ∧
    Ush t ht j x - Dsh t ht (j + 1) x = W t := by
  have hL := Uj_Dj_on_left ht (by omega : j < t / 2) (x := x - Xgrid t j)
    (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
  have hR := Uj_Dj_on_right ht hj (x := x - Xgrid t (j + 1)) (by linarith) (by linarith)
  unfold Ush Dsh
  rw [hL.1, hL.2, hR.1, hR.2, Ygrid_succ, Xgrid_succ]
  have hsub : x - Xgrid t j - aj t j = x - (Xgrid t j + aj t j) := by ring
  rw [hsub]
  constructor <;> ring

private noncomputable def Upart (t : ℕ) (ht : 2 ≤ t) : ℕ → ℝ → ℝ
  | 0, x => Ush t ht 0 x
  | m + 1, x => if x ≤ Xgrid t (m + 1) then Ush t ht (m + 1) x else Upart t ht m x

private noncomputable def Dpart (t : ℕ) (ht : 2 ≤ t) : ℕ → ℝ → ℝ
  | 0, x => Dsh t ht 0 x
  | m + 1, x => if x ≤ Xgrid t (m + 1) + cStep t then Dsh t ht (m + 1) x else Dpart t ht m x

private lemma Upart_eq_Ush_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ≤ Xgrid t m) : Upart t ht m x = Ush t ht m x := by
  cases m with
  | zero => rfl
  | succ m => simp [Upart, hx]

private lemma Dpart_eq_Dsh_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ≤ Xgrid t m + cStep t) : Dpart t ht m x = Dsh t ht m x := by
  cases m with
  | zero => rfl
  | succ m => simp [Dpart, hx]

private lemma Upart_eq_Ush_at_join {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m + 1 < t / 2) :
    Upart t ht m (Xgrid t (m + 1)) = Ush t ht (m + 1) (Xgrid t (m + 1)) := by
  have hle : Xgrid t (m + 1) ≤ Xgrid t m := Xgrid_antitone ht (Nat.le_succ m) (by omega)
  rw [Upart_eq_Ush_on_left ht m (by omega) hle]
  have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := aj t m) le_rfl (by linarith [cStep_pos ht])
  have hR := Uj_Dj_on_right ht hm (x := 0) le_rfl (cStep_pos ht).le
  unfold Ush
  rw [Xgrid_succ, Ygrid_succ]
  have h1 : Xgrid t m + aj t m - Xgrid t m = aj t m := by ring
  have h2 : Xgrid t m + aj t m - (Xgrid t m + aj t m) = 0 := by ring
  rw [h1, h2, hL.1, hR.1]
  ring

private lemma Dpart_eq_Dsh_at_join {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m + 1 < t / 2) :
    Dpart t ht m (Xgrid t (m + 1) + cStep t) = Dsh t ht (m + 1) (Xgrid t (m + 1) + cStep t) := by
  have hle : Xgrid t (m + 1) + cStep t ≤ Xgrid t m + cStep t := by
    have := Xgrid_antitone ht (Nat.le_succ m) (by omega); linarith
  rw [Dpart_eq_Dsh_on_left ht m (by omega) hle]
  have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := aj t m + cStep t)
    (by linarith [cStep_pos ht]) le_rfl
  have hR := Uj_Dj_on_right ht hm (x := cStep t) (cStep_pos ht).le le_rfl
  unfold Dsh
  rw [Xgrid_succ, Ygrid_succ]
  have h1 : Xgrid t m + aj t m + cStep t - Xgrid t m = aj t m + cStep t := by ring
  have h2 : Xgrid t m + aj t m + cStep t - (Xgrid t m + aj t m) = cStep t := by ring
  rw [h1, h2, hL.2, hR.2]
  have hκc := κ_mul_cStep ht
  unfold W
  linarith

private lemma continuous_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Continuous (Upart t ht m) := by
  induction m with
  | zero => exact continuous_Ush ht 0
  | succ m ih =>
    change Continuous (fun x => if x ≤ Xgrid t (m + 1) then Ush t ht (m + 1) x else Upart t ht m x)
    refine continuous_if_le continuous_id continuous_const (continuous_Ush ht (m + 1)).continuousOn
      (ih (by omega)).continuousOn ?_
    intro x hx
    rw [hx]
    exact (Upart_eq_Ush_at_join ht m hm).symm

private lemma continuous_Dpart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Continuous (Dpart t ht m) := by
  induction m with
  | zero => exact continuous_Dsh ht 0
  | succ m ih =>
    change Continuous (fun x =>
      if x ≤ Xgrid t (m + 1) + cStep t then Dsh t ht (m + 1) x else Dpart t ht m x)
    refine continuous_if_le continuous_id continuous_const (continuous_Dsh ht (m + 1)).continuousOn
      (ih (by omega)).continuousOn ?_
    intro x hx
    rw [hx]
    exact (Dpart_eq_Dsh_at_join ht m hm).symm

private lemma strip_part_eq_union {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    strip (Xgrid t (m + 1)) (cStep t) (Dpart t ht m) (Upart t ht m) =
      ⋃ j ∈ Finset.range (m + 1), Tj t ht j := by
  induction m with
  | zero =>
    simp [Upart, Dpart, Tj, Xgrid_zero]
  | succ m ih =>
    have hprev := ih (by omega)
    have hsplit : (⋃ j ∈ Finset.range (m + 2), Tj t ht j) =
        (⋃ j ∈ Finset.range (m + 1), Tj t ht j) ∪ Tj t ht (m + 1) := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨j, hj, hz⟩
        by_cases hlt : j < m + 1
        · exact Or.inl ⟨j, hlt, hz⟩
        · exact Or.inr ((show j = m + 1 by omega) ▸ hz)
      · rintro (⟨j, hj, hz⟩ | hz)
        · exact ⟨j, by omega, hz⟩
        · exact ⟨m + 1, by omega, hz⟩
    rw [hsplit, ← hprev]
    have hXm_le : Xgrid t (m + 1) ≤ Xgrid t m := Xgrid_antitone ht (Nat.le_succ m) (by omega)
    have hXm1_le : Xgrid t (m + 2) + cStep t ≤ Xgrid t (m + 1) := Xgrid_step_le ht hm
    have hstep_m : Xgrid t (m + 1) + cStep t ≤ Xgrid t m := Xgrid_step_le ht (by omega)
    have hc := cStep_pos ht
    ext z
    simp only [strip, Tj, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx1 : z.re < Xgrid t (m + 1)
    · have hU : Upart t ht (m + 1) z.re = Ush t ht (m + 1) z.re := by simp [Upart, hx1.le]
      have hD : Dpart t ht (m + 1) z.re = Dsh t ht (m + 1) z.re := by
        simp [Dpart, show z.re ≤ Xgrid t (m + 1) + cStep t by linarith]
      rw [hU, hD]
      constructor
      · rintro ⟨ha, _, hDz, hUz⟩
        exact Or.inr ⟨ha, by linarith, hDz, hUz⟩
      · rintro (⟨hbad, _⟩ | ⟨ha, hb, hDz, hUz⟩)
        · linarith
        · have hle0 : Xgrid t (m + 1) ≤ 0 := by
            rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
          exact ⟨ha, by linarith, hDz, hUz⟩
    · push Not at hx1
      by_cases hx2 : z.re ≤ Xgrid t (m + 1) + cStep t
      · have hU_eq : Upart t ht m z.re = Ush t ht m z.re :=
          Upart_eq_Ush_on_left ht m (by omega) (by linarith)
        have hD_eq : Dpart t ht m z.re = Dsh t ht m z.re :=
          Dpart_eq_Dsh_on_left ht m (by omega) (by linarith)
        have hov := Ush_Dsh_overlap ht hm hx1 hx2
        have hU : Upart t ht (m + 1) z.re = Ush t ht m z.re := by
          by_cases heq : z.re = Xgrid t (m + 1)
          · rw [heq]
            change (if Xgrid t (m + 1) ≤ Xgrid t (m + 1) then Ush t ht (m + 1) (Xgrid t (m + 1))
              else Upart t ht m (Xgrid t (m + 1))) = Ush t ht m (Xgrid t (m + 1))
            simp only [le_refl, ↓reduceIte]
            rw [← heq, ← hU_eq, heq, Upart_eq_Ush_at_join ht m hm]
          · have hgt : ¬ (z.re ≤ Xgrid t (m + 1)) := not_le.mpr (lt_of_le_of_ne hx1 (Ne.symm heq))
            simp only [Upart, hgt, ↓reduceIte, hU_eq]
        have hD : Dpart t ht (m + 1) z.re = Dsh t ht (m + 1) z.re := by simp [Dpart, hx2]
        rw [hU, hD, hU_eq, hD_eq]
        have hle0 : Xgrid t (m + 1) ≤ 0 := by
          rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
        constructor
        · rintro ⟨_, _, hDz, hUz⟩
          by_cases hmid : Dsh t ht m z.re ≤ z.im
          · exact Or.inl ⟨hx1, by linarith, hmid, hUz⟩
          · exact Or.inr ⟨by linarith, hx2, hDz, by linarith [hov.1]⟩
        · rintro (⟨_, hb, hDz, hUz⟩ | ⟨ha, _, hDz, hUz⟩)
          · have hDle : Dsh t ht (m + 1) z.re ≤ Dsh t ht m z.re := by
              have hle := Dj_lt_Uj ht hm (x := z.re - Xgrid t (m + 1))
              have hR := Uj_Dj_on_right ht hm (x := z.re - Xgrid t (m + 1)) (by linarith) (by linarith)
              have hκc := κ_mul_cStep ht
              have hDsh_le : Dsh t ht (m + 1) z.re ≤ Ush t ht (m + 1) z.re := by
                unfold Dsh Ush; rw [hR.1, hR.2]; unfold W; nlinarith [κ_pos ht]
              linarith [hov.1]
            exact ⟨by linarith, hb, by linarith, hUz⟩
          · have hUle : Ush t ht (m + 1) z.re ≤ Ush t ht m z.re := by
              have hL := Uj_Dj_on_left ht (by omega : m < t / 2) (x := z.re - Xgrid t m)
                (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
              have hDleU : Dsh t ht m z.re ≤ Ush t ht m z.re := by
                unfold Dsh Ush; rw [hL.1, hL.2]; rw [Xgrid_succ] at hx1; nlinarith [κ_pos ht]
              linarith [hov.1]
            exact ⟨ha, by linarith, hDz, by linarith⟩
      · push Not at hx2
        have hU : Upart t ht (m + 1) z.re = Upart t ht m z.re := by
          simp [Upart, show ¬ (z.re ≤ Xgrid t (m + 1)) by linarith]
        have hD : Dpart t ht (m + 1) z.re = Dpart t ht m z.re := by
          simp [Dpart, show ¬ (z.re ≤ Xgrid t (m + 1) + cStep t) by linarith]
        rw [hU, hD]
        constructor
        · rintro ⟨_, hb, hDz, hUz⟩
          exact Or.inl ⟨hx1, hb, hDz, hUz⟩
        · rintro (⟨_, hb, hDz, hUz⟩ | ⟨_, hbad, _⟩)
          · exact ⟨by linarith, hb, hDz, hUz⟩
          · linarith

private lemma Upart_Dpart_on_right {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : 0 ≤ x) (hx2 : x ≤ cStep t) :
    Upart t ht m x = W t - κ t * x ∧ Dpart t ht m x = κ t * x := by
  induction m with
  | zero =>
    have hR := Uj_Dj_on_right ht (by omega : 0 < t / 2) hx1 hx2
    simp only [Upart, Dpart, Ush, Dsh, Xgrid_zero, Ygrid_zero, sub_zero, add_zero]
    exact hR
  | succ m ih =>
    have hstep := Xgrid_step_le ht (by omega : 0 < t / 2)
    have hXm1 : Xgrid t (m + 1) + cStep t ≤ 0 := by
      have h1 := Xgrid_antitone ht (show 1 ≤ m + 1 by omega) (by omega)
      rw [Xgrid_zero] at hstep
      linarith
    have hc := cStep_pos ht
    have hU : Upart t ht (m + 1) x = Upart t ht m x := by
      simp [Upart, show ¬ (x ≤ Xgrid t (m + 1)) by linarith]
    have hD : Dpart t ht (m + 1) x = Dpart t ht m x := by
      by_cases heq : x = Xgrid t (m + 1) + cStep t
      · rw [heq]
        change (if Xgrid t (m + 1) + cStep t ≤ Xgrid t (m + 1) + cStep t then
          Dsh t ht (m + 1) (Xgrid t (m + 1) + cStep t) else Dpart t ht m (Xgrid t (m + 1) + cStep t)) =
          Dpart t ht m (Xgrid t (m + 1) + cStep t)
        simp only [le_refl, ↓reduceIte]
        exact (Dpart_eq_Dsh_at_join ht m hm).symm
      · simp [Dpart, show ¬ (x ≤ Xgrid t (m + 1) + cStep t) by
          exact not_le.mpr (lt_of_le_of_ne (by linarith) (Ne.symm heq))]
    rw [hU, hD]
    exact ih (by omega)

private lemma Upart_Dpart_on_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : Xgrid t (m + 1) ≤ x) (hx2 : x ≤ Xgrid t (m + 1) + cStep t) :
    Upart t ht m x = Ygrid t (m + 1) + W t + κ t * (x - Xgrid t (m + 1)) ∧
    Dpart t ht m x = Ygrid t (m + 1) + W t - κ t * (x - Xgrid t (m + 1)) := by
  have hstep := Xgrid_step_le ht hm
  have hU := Upart_eq_Ush_on_left ht m hm (x := x) (by linarith)
  have hD := Dpart_eq_Dsh_on_left ht m hm (x := x) (by linarith [cStep_pos ht])
  rw [hU, hD]
  have hL := Uj_Dj_on_left ht hm (x := x - Xgrid t m)
    (by rw [Xgrid_succ] at hx1; linarith) (by rw [Xgrid_succ] at hx2; linarith)
  unfold Ush Dsh
  rw [hL.1, hL.2, Xgrid_succ, Ygrid_succ]
  have hsub : x - Xgrid t m - aj t m = x - (Xgrid t m + aj t m) := by ring
  rw [hsub]
  constructor <;> ring

private lemma Upart_sub_Dpart_mid {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx1 : Xgrid t (m + 1) + cStep t ≤ x) (hx2 : x ≤ 0) :
    Upart t ht m x - Dpart t ht m x = W t := by
  induction m with
  | zero =>
    have hM := Uj_Dj_on_mid ht (by omega : 0 < t / 2) (x := x)
      (by rw [Xgrid_succ, Xgrid_zero, zero_add] at hx1; exact hx1) hx2
    simp only [Upart, Dpart, Ush, Dsh, Xgrid_zero, Ygrid_zero, sub_zero, add_zero]
    rw [hM.1, hM.2]; unfold W; ring
  | succ m ih =>
    by_cases h1 : x ≤ Xgrid t (m + 1)
    · have hU : Upart t ht (m + 1) x = Ush t ht (m + 1) x := by simp [Upart, h1]
      have hD : Dpart t ht (m + 1) x = Dsh t ht (m + 1) x := by
        simp [Dpart, show x ≤ Xgrid t (m + 1) + cStep t by linarith [cStep_pos ht]]
      rw [hU, hD]
      have hM := Uj_Dj_on_mid ht hm (x := x - Xgrid t (m + 1))
        (by rw [Xgrid_succ] at hx1; linarith) (by linarith)
      unfold Ush Dsh
      rw [hM.1, hM.2]; unfold W; ring
    · push Not at h1
      by_cases h2 : x ≤ Xgrid t (m + 1) + cStep t
      · have hU : Upart t ht (m + 1) x = Upart t ht m x := by
          simp [Upart, not_le.mpr h1]
        have hD : Dpart t ht (m + 1) x = Dsh t ht (m + 1) x := by simp [Dpart, h2]
        have hUm : Upart t ht m x = Ush t ht m x :=
          Upart_eq_Ush_on_left ht m (by omega) (by linarith [Xgrid_step_le ht (by omega : m < t / 2)])
        rw [hU, hD, hUm]
        exact (Ush_Dsh_overlap ht hm h1.le h2).2
      · push Not at h2
        have hU : Upart t ht (m + 1) x = Upart t ht m x := by
          simp [Upart, not_le.mpr h1]
        have hD : Dpart t ht (m + 1) x = Dpart t ht m x := by
          simp [Dpart, not_le.mpr h2]
        rw [hU, hD]
        exact ih (by omega) h2.le

private lemma Dpart_lt_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) {x : ℝ}
    (hx : x ∈ Set.Ioo (Xgrid t (m + 1)) (cStep t)) :
    Dpart t ht m x < Upart t ht m x := by
  have hκ := κ_pos ht
  have hκc := κ_mul_cStep ht
  by_cases h1 : x ≤ Xgrid t (m + 1) + cStep t
  · obtain ⟨hU, hD⟩ := Upart_Dpart_on_left ht m hm hx.1.le h1
    rw [hU, hD]; nlinarith [hx.1]
  · by_cases h2 : x ≤ 0
    · have hW := Upart_sub_Dpart_mid ht m hm (le_of_not_ge h1) h2
      linarith [W_pos ht]
    · obtain ⟨hU, hD⟩ := Upart_Dpart_on_right ht m hm (le_of_not_ge h2) hx.2.le
      rw [hU, hD]; unfold W; nlinarith [hx.2, hκc]

private lemma Dpart_eq_Upart_left {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Dpart t ht m (Xgrid t (m + 1)) = Upart t ht m (Xgrid t (m + 1)) := by
  obtain ⟨hU, hD⟩ := Upart_Dpart_on_left ht m hm le_rfl (by linarith [cStep_pos ht])
  rw [hU, hD]; ring

private lemma Dpart_eq_Upart_right {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    Dpart t ht m (cStep t) = Upart t ht m (cStep t) := by
  obtain ⟨hU, hD⟩ := Upart_Dpart_on_right ht m hm (cStep_pos ht).le le_rfl
  rw [hU, hD]; unfold W; linarith [κ_mul_cStep ht]

private lemma isSegUnion_fP_shift {t : ℕ} (ht : 2 ≤ t) (a b dx dy : ℝ)
    (ha : -1 ≤ a + dx) (hb : b + dx ≤ 1) (_hab : a ≤ b) :
    IsSegUnion {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = fP t ht (z.re + dx) + dy} := by
  let S : ℕ → Set ℂ := fun m =>
    if hm : m < t then
      let lo := max a (Real.cos (θ t ((m : ℕ) + 1)) - dx)
      let hi := min b (Real.cos (θ t m) - dx)
      if lo ≤ hi then
        {z : ℂ | lo ≤ z.re ∧ z.re ≤ hi ∧ z.im = fP t ht (z.re + dx) + dy}
      else ∅
    else ∅
  have heq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im = fP t ht (z.re + dx) + dy} =
      ⋃ m ∈ Finset.range t, S m := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hza, hzb, him⟩
      obtain ⟨m, hm1, hm2⟩ := exists_interval_cos ht (x := z.re + dx) (by linarith) (by linarith)
      refine ⟨m.val, m.isLt, ?_⟩
      dsimp only [S]
      rw [dif_pos m.isLt]
      have hlo : max a (Real.cos (θ t ((m.val : ℕ) + 1)) - dx) ≤ z.re :=
        max_le hza (by linarith)
      have hhi : z.re ≤ min b (Real.cos (θ t m.val) - dx) :=
        le_min hzb (by linarith)
      rw [if_pos (hlo.trans hhi)]
      exact ⟨hlo, hhi, him⟩
    · rintro ⟨m, hm, hz⟩
      dsimp only [S] at hz
      rw [dif_pos hm] at hz
      split_ifs at hz with hle
      · exact ⟨(le_max_left _ _).trans hz.1, hz.2.1.trans (min_le_left _ _), hz.2.2⟩
      · exact False.elim hz
  rw [heq]
  refine isSegUnion_biUnion_range fun m hm => ?_
  dsimp only [S]
  rw [dif_pos hm]
  split_ifs with hle
  · let mf : Fin t := ⟨m, hm⟩
    let α := -(Real.cos (θ t ((mf : ℝ) + 1 / 2)) / Real.sin (θ t ((mf : ℝ) + 1 / 2)))
    let β := (Real.cos (θ t (1 / 2)) - dx * Real.cos (θ t ((mf : ℝ) + 1 / 2))) /
      Real.sin (θ t ((mf : ℝ) + 1 / 2)) + dy
    refine isSegUnion_graph_affine hle (fun x => fP t ht (x + dx) + dy) (α := α) (β := β) ?_
    intro x hx
    have h1 : Real.cos (θ t ((mf : ℕ) + 1)) ≤ x + dx := by
      have := (le_max_right a (Real.cos (θ t ((m : ℕ) + 1)) - dx)).trans hx.1
      linarith
    have h2 : x + dx ≤ Real.cos (θ t mf) := by
      have := hx.2.trans (min_le_right b (Real.cos (θ t m) - dx))
      linarith
    rw [fP_eq_ell_on ht mf h1 h2]
    dsimp only [α, β, ℓ]
    ring
  · exact isSegUnion_empty

private lemma isSegUnion_Ush_on {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t j ∧
      z.im = Ush t ht j z.re} := by
  have hstep := Xgrid_step_le ht hj
  have hc := cStep_pos ht
  have hsplit : {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Ush t ht j z.re} =
      {z : ℂ | Xgrid t (j + 1) ≤ z.re ∧ z.re ≤ Xgrid t (j + 1) + cStep t ∧ z.im = Ush t ht j z.re} ∪
      {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Ush t ht j z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t (j + 1) + cStep t) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit]
  apply isSegUnion_union
  · refine isSegUnion_graph_affine (by linarith) (Ush t ht j)
      (α := κ t) (β := Ygrid t j + yj t j - κ t * Xgrid t (j + 1)) ?_
    intro x hx
    have hL := Uj_Dj_on_left ht hj (x := x - Xgrid t j)
      (by rw [Xgrid_succ] at hx; linarith [hx.1]) (by rw [Xgrid_succ] at hx; linarith [hx.2])
    unfold Ush; rw [hL.1, Xgrid_succ]; ring
  · have heq : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
        z.im = Ush t ht j z.re} =
        {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
          z.im = fP t ht (z.re + (c1 t - Xgrid t j)) + (s1 t + Ygrid t j)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Ush; rw [hM.1]; ring_nf
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Ush; rw [hM.1]; ring_nf
    rw [heq]
    have hxb := xj_bounds ht hj
    refine isSegUnion_fP_shift ht _ _ (c1 t - Xgrid t j) (s1 t + Ygrid t j) ?_ ?_ hstep
    · rw [Xgrid_succ]; unfold aj cStep; linarith [hxb.2, c1_lt_one ht]
    · linarith [c1_lt_one ht]

private lemma isSegUnion_Dsh_on {t j : ℕ} (ht : 2 ≤ t) (hj : j < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧
      z.im = Dsh t ht j z.re} := by
  have hstep := Xgrid_step_le ht hj
  have hc := cStep_pos ht
  have hsplit : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧
      z.im = Dsh t ht j z.re} =
      {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧ z.im = Dsh t ht j z.re} ∪
      {z : ℂ | Xgrid t j ≤ z.re ∧ z.re ≤ Xgrid t j + cStep t ∧ z.im = Dsh t ht j z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t j) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit]
  apply isSegUnion_union
  · have heq : {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
        z.im = Dsh t ht j z.re} =
        {z : ℂ | Xgrid t (j + 1) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t j ∧
          z.im = fP t ht (z.re + (c1 t - Xgrid t j)) + (Ygrid t j - s1 t)} := by
      ext z; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Dsh; rw [hM.2]; ring_nf
      · have hM := Uj_Dj_on_mid ht hj (x := z.re - Xgrid t j)
          (by rw [Xgrid_succ] at h1; linarith) (by linarith)
        rw [h3]; unfold Dsh; rw [hM.2]; ring_nf
    rw [heq]
    have hxb := xj_bounds ht hj
    refine isSegUnion_fP_shift ht _ _ (c1 t - Xgrid t j) (Ygrid t j - s1 t) ?_ ?_ hstep
    · rw [Xgrid_succ]; unfold aj cStep; linarith [hxb.2, c1_lt_one ht]
    · linarith [c1_lt_one ht]
  · refine isSegUnion_graph_affine (by linarith) (Dsh t ht j)
      (α := κ t) (β := Ygrid t j - κ t * Xgrid t j) ?_
    intro x hx
    have hR := Uj_Dj_on_right ht hj (x := x - Xgrid t j) (by linarith [hx.1]) (by linarith [hx.2])
    unfold Dsh; rw [hR.2]; ring

private lemma isSegUnion_Upart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧
      z.im = Upart t ht m z.re} := by
  induction m with
  | zero =>
    have hsplit : {z : ℂ | Xgrid t 1 ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht 0 z.re} =
        {z : ℂ | Xgrid t 1 ≤ z.re ∧ z.re ≤ Xgrid t 0 ∧ z.im = Ush t ht 0 z.re} ∪
        {z : ℂ | 0 ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht 0 z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Xgrid_zero, Upart]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases le_total z.re 0 with h | h
        · exact Or.inl ⟨h1, h, h3⟩
        · exact Or.inr ⟨h, h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by linarith [cStep_pos ht], h3⟩
        · have := Xgrid_step_le ht (by omega : 0 < t / 2)
          rw [Xgrid_zero] at this
          exact ⟨by linarith [cStep_pos ht], h2, h3⟩
    rw [hsplit]
    apply isSegUnion_union (isSegUnion_Ush_on ht (by omega))
    refine isSegUnion_graph_affine (cStep_pos ht).le (Upart t ht 0) (α := -κ t) (β := W t) ?_
    intro x hx
    have := (Upart_Dpart_on_right ht 0 (by omega) hx.1 hx.2).1
    linarith
  | succ m ih =>
    have hle := Xgrid_antitone ht (Nat.le_succ (m + 1)) (by omega)
    have hle0 : Xgrid t (m + 1) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
    have hc := cStep_pos ht
    have hsplit : {z : ℂ | Xgrid t (m + 2) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht (m + 1) z.re} =
        {z : ℂ | Xgrid t (m + 2) ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) ∧ z.im = Ush t ht (m + 1) z.re} ∪
        {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Upart t ht m z.re} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hle' : z.re ≤ Xgrid t (m + 1)
        · simp only [Upart, hle', ↓reduceIte] at h3
          exact Or.inl ⟨h1, hle', h3⟩
        · simp only [Upart, hle', ↓reduceIte] at h3
          exact Or.inr ⟨le_of_not_ge hle', h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · refine ⟨h1, by linarith, ?_⟩
          simp only [Upart, h2, ↓reduceIte, h3]
        · refine ⟨by linarith, h2, ?_⟩
          by_cases heq : z.re = Xgrid t (m + 1)
          · rw [heq]; simp only [Upart, le_refl, ↓reduceIte]
            rw [← Upart_eq_Ush_at_join ht m hm, ← heq, h3]
          · have hgt : ¬ (z.re ≤ Xgrid t (m + 1)) := not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))
            simp only [Upart, hgt, ↓reduceIte, h3]
    rw [hsplit]
    exact isSegUnion_union (isSegUnion_Ush_on ht hm) (ih (by omega))

private lemma isSegUnion_Dpart {t : ℕ} (ht : 2 ≤ t) (m : ℕ) (hm : m < t / 2) :
    IsSegUnion {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧
      z.im = Dpart t ht m z.re} := by
  have hc := cStep_pos ht
  have hstep := Xgrid_step_le ht hm
  have hle0 : Xgrid t (m + 1) + cStep t ≤ cStep t := by
    have : Xgrid t (m + 1) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
    linarith
  have hsplit_left : {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht m z.re} =
      {z : ℂ | Xgrid t (m + 1) ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) + cStep t ∧ z.im = Dpart t ht m z.re} ∪
      {z : ℂ | Xgrid t (m + 1) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht m z.re} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total z.re (Xgrid t (m + 1) + cStep t) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
  rw [hsplit_left]
  apply isSegUnion_union
  · refine isSegUnion_graph_affine (by linarith) (Dpart t ht m)
      (α := -κ t) (β := Ygrid t (m + 1) + W t + κ t * Xgrid t (m + 1)) ?_
    intro x hx
    have := (Upart_Dpart_on_left ht m hm hx.1 hx.2).2
    linarith
  · clear hsplit_left hstep hle0
    induction m with
    | zero =>
      have heq : {z : ℂ | Xgrid t 1 + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧ z.im = Dpart t ht 0 z.re} =
          {z : ℂ | Xgrid t 1 + cStep t ≤ z.re ∧ z.re ≤ Xgrid t 0 + cStep t ∧ z.im = Dsh t ht 0 z.re} := by
        simp [Xgrid_zero, Dpart]
      rw [heq]
      exact isSegUnion_Dsh_on ht (by omega)
    | succ m ih =>
      have hstep_m1 := Xgrid_step_le ht hm
      have hle_c : Xgrid t (m + 1) + cStep t ≤ cStep t := by
        have : Xgrid t (m + 1) ≤ 0 := by
          rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) (by omega)
        linarith
      have hsplit : {z : ℂ | Xgrid t (m + 2) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧
          z.im = Dpart t ht (m + 1) z.re} =
          {z : ℂ | Xgrid t (m + 2) + cStep t ≤ z.re ∧ z.re ≤ Xgrid t (m + 1) + cStep t ∧
            z.im = Dsh t ht (m + 1) z.re} ∪
          {z : ℂ | Xgrid t (m + 1) + cStep t ≤ z.re ∧ z.re ≤ cStep t ∧
            z.im = Dpart t ht m z.re} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hle' : z.re ≤ Xgrid t (m + 1) + cStep t
          · simp only [Dpart, hle', ↓reduceIte] at h3
            exact Or.inl ⟨h1, hle', h3⟩
          · simp only [Dpart, hle', ↓reduceIte] at h3
            exact Or.inr ⟨le_of_not_ge hle', h2, h3⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · refine ⟨h1, by linarith, ?_⟩
            simp only [Dpart, h2, ↓reduceIte, h3]
          · refine ⟨by linarith, h2, ?_⟩
            by_cases heq : z.re = Xgrid t (m + 1) + cStep t
            · rw [heq]; simp only [Dpart, le_refl, ↓reduceIte]
              rw [← Dpart_eq_Dsh_at_join ht m hm, ← heq, h3]
            · have hgt : ¬ (z.re ≤ Xgrid t (m + 1) + cStep t) :=
                not_le.mpr (lt_of_le_of_ne h1 (Ne.symm heq))
              simp only [Dpart, hgt, ↓reduceIte, h3]
      rw [hsplit]
      exact isSegUnion_union (isSegUnion_Dsh_on ht hm) (ih (by omega))

private noncomputable def monotile (t : ℕ) (ht : 2 ≤ t) : Set ℂ :=
  strip (Xgrid t (t / 2)) (cStep t) (Dpart t ht (t / 2 - 1)) (Upart t ht (t / 2 - 1))

private lemma isPolygon_monotile {t : ℕ} (ht : 2 ≤ t) : IsPolygon (monotile t ht) := by
  have hk : t / 2 - 1 + 1 = t / 2 := by omega
  have hm : t / 2 - 1 < t / 2 := by omega
  have hlt : Xgrid t (t / 2) < cStep t := by
    have h1 : Xgrid t (t / 2) ≤ 0 := by
      rw [← Xgrid_zero t]; exact Xgrid_antitone ht (Nat.zero_le _) le_rfl
    linarith [cStep_pos ht]
  unfold monotile
  rw [← hk]
  exact isPolygon_strip (by rwa [hk]) (continuous_Dpart ht _ hm) (continuous_Upart ht _ hm)
    (fun _ hx => Dpart_lt_Upart ht _ hm hx) (Dpart_eq_Upart_left ht _ hm)
    (Dpart_eq_Upart_right ht _ hm) (isSegUnion_Dpart ht _ hm) (isSegUnion_Upart ht _ hm)

private lemma partitions_Tj {t : ℕ} (ht : 2 ≤ t) :
    Partitions (fun j : Fin (t / 2) => gIso t j '' Pj t ht j) (monotile t ht) := by
  have hk : t / 2 - 1 + 1 = t / 2 := by omega
  have hm : t / 2 - 1 < t / 2 := by omega
  constructor
  · have hu : (⋃ j : Fin (t / 2), gIso t j '' Pj t ht j) =
        ⋃ j ∈ Finset.range (t / 2), Tj t ht j := by
      ext z
      simp only [Set.mem_iUnion, Finset.mem_range, gIso_image_Pj ht]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, hj⟩, fun ⟨j, hjl, hj⟩ => ⟨⟨j, hjl⟩, hj⟩⟩
    rw [hu, ← hk]
    unfold monotile
    rw [← hk]
    exact (strip_part_eq_union ht (t / 2 - 1) hm).symm
  · intro i j hij
    dsimp only
    rw [gIso_image_Pj ht, gIso_image_Pj ht, Set.disjoint_left]
    intro z hzi hzj
    have haux : ∀ (a b : Fin (t / 2)), a.val < b.val →
        z ∈ interior (Tj t ht a.val) → z ∈ interior (Tj t ht b.val) → False := by
      intro a b hlt hza hzb
      rw [Tj, interior_strip (continuous_Dsh ht a.val) (continuous_Ush ht a.val)] at hza
      rw [Tj, interior_strip (continuous_Dsh ht b.val) (continuous_Ush ht b.val)] at hzb
      by_cases hadj : b.val = a.val + 1
      · rw [hadj] at hzb
        have hov := Ush_Dsh_overlap ht (by omega : a.val + 1 < t / 2) hza.1.le hzb.2.1.le
        linarith [hza.2.2.1, hzb.2.2.2, hov.1]
      · have hsep : Xgrid t b.val + cStep t ≤ Xgrid t (a.val + 1) := by
          have h1 := Xgrid_step_le ht (by omega : a.val + 1 < t / 2)
          have h2 := Xgrid_antitone ht (show a.val + 2 ≤ b.val by omega) (by omega)
          linarith
        linarith [hza.1, hzb.2.1]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact haux i j hlt hzi hzj
    · exact haux j i hgt hzj hzi

-- ============================================================================
-- Section 5: Lattice plane tiling and main theorem
-- ============================================================================

private lemma tilesPlane_monotile {t : ℕ} (ht : 2 ≤ t) : TilesPlane (monotile t ht) := by
  let k := t / 2
  have hk : k - 1 + 1 = k := by omega
  have hm : k - 1 < k := by omega
  let D := Dpart t ht (k - 1)
  let U := Upart t ht (k - 1)
  let L := -Xgrid t k
  have hL_ge_c : cStep t ≤ L := by
    have h1 := Xgrid_step_le ht (by omega : 0 < k)
    have h2 := Xgrid_antitone ht (show 1 ≤ k by omega) le_rfl
    rw [Xgrid_zero] at h1
    dsimp only [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (cStep_pos ht) hL_ge_c
  have hW_pos := W_pos ht
  let w₁ : ℂ := ⟨0, W t⟩
  let w₂ : ℂ := -sh t k
  have hw₂_re : w₂.re = L := by simp [w₂, L, Xgrid]
  have hw₂_im : w₂.im = -Ygrid t k := by simp [w₂, Ygrid]
  let tr (p : ℤ × ℤ) : ℂ ≃ᵢ ℂ := transIso (p.1 • w₂ + p.2 • w₁)
  let tile (p : ℤ × ℤ) : Set ℂ := tr p '' monotile t ht
  have hmem_tile : ∀ (p : ℤ × ℤ) (z : ℂ), z ∈ tile p ↔
      -L ≤ z.re - p.1 * L ∧ z.re - p.1 * L ≤ cStep t ∧
      D (z.re - p.1 * L) ≤ z.im - p.1 * w₂.im - p.2 * W t ∧
      z.im - p.1 * w₂.im - p.2 * W t ≤ U (z.re - p.1 * L) := by
    intro p z
    simp only [tile, tr, transIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_image,
      monotile, strip, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : (u + (p.1 • w₂ + p.2 • w₁)).re - p.1 * L = u.re := by
        simp [w₁, hw₂_re]
      have him : (u + (p.1 • w₂ + p.2 • w₁)).im - p.1 * w₂.im - p.2 * W t = u.im := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L]; linarith [hu.1], hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z - (p.1 • w₂ + p.2 • w₁), ?_, by ring⟩
      have hre : (z - (p.1 • w₂ + p.2 • w₁)).re = z.re - p.1 * L := by
        simp [w₁, hw₂_re]
      have him : (z - (p.1 • w₂ + p.2 • w₁)).im = z.im - p.1 * w₂.im - p.2 * W t := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L] at h1; linarith, h2, h3, h4⟩
  have hmem_int : ∀ (p : ℤ × ℤ) (z : ℂ), z ∈ interior (tile p) ↔
      -L < z.re - p.1 * L ∧ z.re - p.1 * L < cStep t ∧
      D (z.re - p.1 * L) < z.im - p.1 * w₂.im - p.2 * W t ∧
      z.im - p.1 * w₂.im - p.2 * W t < U (z.re - p.1 * L) := by
    intro p z
    have htr_val : ∀ u : ℂ, (tr p).toHomeomorph u = u + (p.1 • w₂ + p.2 • w₁) := fun _ => rfl
    have hgh : (tr p : ℂ → ℂ) = (tr p).toHomeomorph := rfl
    change z ∈ interior (tr p '' monotile t ht) ↔ _
    rw [hgh, ← (tr p).toHomeomorph.image_interior]
    unfold monotile
    rw [interior_strip (continuous_Dpart ht _ hm) (continuous_Upart ht _ hm)]
    simp only [Set.mem_image, stripOpen, Set.mem_ofPred_eq, htr_val]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hre : (u + (p.1 • w₂ + p.2 • w₁)).re - p.1 * L = u.re := by
        simp [w₁, hw₂_re]
      have him : (u + (p.1 • w₂ + p.2 • w₁)).im - p.1 * w₂.im - p.2 * W t = u.im := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L]; linarith [hu.1], hu.2.1, hu.2.2.1, hu.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨z - (p.1 • w₂ + p.2 • w₁), ?_, by ring⟩
      have hre : (z - (p.1 • w₂ + p.2 • w₁)).re = z.re - p.1 * L := by
        simp [w₁, hw₂_re]
      have him : (z - (p.1 • w₂ + p.2 • w₁)).im = z.im - p.1 * w₂.im - p.2 * W t := by
        simp [w₁]; ring
      rw [hre, him]
      exact ⟨by dsimp only [L] at h1; linarith, h2, h3, h4⟩
  have hUD_right : ∀ {u : ℝ}, 0 ≤ u → u ≤ cStep t → U u = W t - κ t * u ∧ D u = κ t * u :=
    fun h1 h2 => Upart_Dpart_on_right ht (k - 1) hm h1 h2
  have hUD_left : ∀ {u : ℝ}, -L ≤ u → u ≤ -L + cStep t →
      U u = Ygrid t k + W t + κ t * (u + L) ∧ D u = Ygrid t k + W t - κ t * (u + L) := by
    intro u h1 h2
    have h := Upart_Dpart_on_left ht (k - 1) hm (x := u) (by rw [hk]; dsimp only [L] at h1; linarith)
      (by rw [hk]; dsimp only [L] at h2; linarith)
    rw [hk] at h
    have hsub : u - Xgrid t k = u + L := by dsimp only [L]; ring
    rw [hsub] at h
    exact h
  have hUD_mid : ∀ {u : ℝ}, -L + cStep t ≤ u → u ≤ 0 → U u - D u = W t := by
    intro u h1 h2
    have h := Upart_sub_Dpart_mid ht (k - 1) hm (x := u)
      (by rw [hk]; dsimp only [L] at h1; linarith) h2
    exact h
  have hUD_le_W : ∀ {u : ℝ}, -L ≤ u → u ≤ cStep t → U u - D u ≤ W t := by
    intro u h1 h2
    have hκ := κ_pos ht
    have hκc := κ_mul_cStep ht
    by_cases hA : u ≤ -L + cStep t
    · obtain ⟨hU, hD⟩ := hUD_left h1 hA
      rw [hU, hD]; unfold W; nlinarith
    · by_cases hB : u ≤ 0
      · exact (hUD_mid (le_of_not_ge hA) hB).le
      · obtain ⟨hU, hD⟩ := hUD_right (le_of_not_ge hB) h2
        rw [hU, hD]; nlinarith
  refine ⟨Set.range tile, ?_, ?_, ?_⟩
  · -- Covering Set.univ
    ext z
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    let m : ℤ := ⌊z.re / L⌋
    have hm_le : (m : ℝ) * L ≤ z.re := by
      have := Int.floor_le (z.re / L)
      exact (le_div_iff₀ hL_pos).mp this
    have hm_lt : z.re < ((m : ℝ) + 1) * L := by
      have := Int.lt_floor_add_one (z.re / L)
      exact (div_lt_iff₀ hL_pos).mp this
    let r : ℝ := z.re - m * L
    have hr0 : 0 ≤ r := by dsimp only [r]; linarith
    have hrL : r < L := by dsimp only [r]; linarith
    by_cases hrc : r ≤ cStep t
    · -- Two-interval interlock on [0, cStep]
      let y' : ℝ := z.im - m * w₂.im
      let n : ℤ := ⌊(y' - κ t * r) / W t⌋
      have hn_le : (n : ℝ) * W t ≤ y' - κ t * r :=
        (le_div_iff₀ hW_pos).mp (Int.floor_le _)
      have hn_lt : y' - κ t * r < ((n : ℝ) + 1) * W t :=
        (div_lt_iff₀ hW_pos).mp (Int.lt_floor_add_one _)
      by_cases hsplit : y' ≤ (n : ℝ) * W t + W t - κ t * r
      · refine ⟨(m, n), (hmem_tile (m, n) z).mpr ?_⟩
        obtain ⟨hU, hD⟩ := hUD_right hr0 hrc
        have hr_eq : z.re - m * L = r := rfl
        rw [hr_eq, hU, hD]
        exact ⟨by linarith, hrc, by dsimp only [y'] at hn_le; linarith,
          by dsimp only [y'] at hsplit; linarith⟩
      · refine ⟨(m + 1, n), (hmem_tile (m + 1, n) z).mpr ?_⟩
        have hr_eq : z.re - ((m + 1 : ℤ) : ℝ) * L = r - L := by
          push_cast; dsimp only [r]; ring
        obtain ⟨hU, hD⟩ := hUD_left (u := r - L) (by linarith) (by linarith)
        rw [hr_eq, hU, hD]
        have hsub : r - L + L = r := by ring
        rw [hsub]
        have him_eq : z.im - ((m + 1 : ℤ) : ℝ) * w₂.im - n * W t =
            y' + Ygrid t k - n * W t := by
          push_cast; dsimp only [y']; rw [hw₂_im]; ring
        rw [him_eq]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · -- Single middle interval of exact height W
      push Not at hrc
      have hu_eq : z.re - ((m + 1 : ℤ) : ℝ) * L = r - L := by
        push_cast; dsimp only [r]; ring
      have hW_eq : U (r - L) - D (r - L) = W t := hUD_mid (by linarith) (by linarith)
      let y' : ℝ := z.im - ((m + 1 : ℤ) : ℝ) * w₂.im
      let n : ℤ := ⌊(y' - D (r - L)) / W t⌋
      have hn_le : (n : ℝ) * W t ≤ y' - D (r - L) :=
        (le_div_iff₀ hW_pos).mp (Int.floor_le _)
      have hn_lt : y' - D (r - L) < ((n : ℝ) + 1) * W t :=
        (div_lt_iff₀ hW_pos).mp (Int.lt_floor_add_one _)
      refine ⟨(m + 1, n), (hmem_tile (m + 1, n) z).mpr ?_⟩
      rw [hu_eq]
      exact ⟨by linarith, by linarith [cStep_pos ht, hrL], by dsimp only [y'] at hn_le; linarith,
        by dsimp only [y'] at hn_lt; linarith⟩
  · -- Every copy is an isometric image of monotile
    rintro U ⟨p, rfl⟩
    exact ⟨tr p, rfl⟩
  · -- Pairwise disjoint interiors
    rintro U₁ ⟨p₁, rfl⟩ U₂ ⟨p₂, rfl⟩ hne
    have hpne : p₁ ≠ p₂ := fun h => hne (congrArg tile h)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hadj_contra : ∀ (q₁ q₂ : ℤ × ℤ), q₁.1 = q₂.1 + 1 →
        z ∈ interior (tile q₁) → z ∈ interior (tile q₂) → False := by
      intro q₁ q₂ hmq hq₁ hq₂
      rw [hmem_int] at hq₁ hq₂
      rw [hmq] at hq₁
      let r : ℝ := z.re - q₂.1 * L
      have hr0 : 0 < r := by
        have h := hq₁.1; push_cast at h; dsimp only [r]; linarith
      have hrc : r < cStep t := hq₂.2.1
      have hr1_eq : z.re - ((q₂.1 + 1 : ℤ) : ℝ) * L = r - L := by
        push_cast; dsimp only [r]; ring
      obtain ⟨hU2, hD2⟩ := hUD_right hr0.le hrc.le
      obtain ⟨hU1, hD1⟩ := hUD_left (u := r - L) (by linarith) (by linarith)
      rw [hr1_eq, hU1, hD1] at hq₁
      have hsub : r - L + L = r := by ring
      rw [hsub] at hq₁
      change _ ∧ _ ∧ D r < _ ∧ _ < U r at hq₂
      rw [hU2, hD2] at hq₂
      let y' : ℝ := z.im - q₂.1 * w₂.im
      have him1 : z.im - ((q₂.1 + 1 : ℤ) : ℝ) * w₂.im - q₁.2 * W t =
          y' + Ygrid t k - q₁.2 * W t := by
        push_cast; dsimp only [y']; rw [hw₂_im]; ring
      rw [him1] at hq₁
      have h1lo : ((q₁.2 : ℝ) + 1) * W t - κ t * r < y' := by linarith [hq₁.2.2.1]
      have h1hi : y' < ((q₁.2 : ℝ) + 1) * W t + κ t * r := by linarith [hq₁.2.2.2]
      have h2lo : (q₂.2 : ℝ) * W t + κ t * r < y' := by dsimp only [y']; linarith [hq₂.2.2.1]
      have h2hi : y' < ((q₂.2 : ℝ) + 1) * W t - κ t * r := by dsimp only [y']; linarith [hq₂.2.2.2]
      rcases le_or_gt q₂.2 q₁.2 with hle | hgt
      · have hleR : (q₂.2 : ℝ) ≤ q₁.2 := by exact_mod_cast hle
        have hmul : ((q₂.2 : ℝ) + 1) * W t ≤ ((q₁.2 : ℝ) + 1) * W t :=
          mul_le_mul_of_nonneg_right (by linarith) hW_pos.le
        linarith
      · have hleR : ((q₁.2 : ℝ) + 1) ≤ q₂.2 := by
          have : q₁.2 + 1 ≤ q₂.2 := by omega
          exact_mod_cast this
        have hmul : ((q₁.2 : ℝ) + 1) * W t ≤ (q₂.2 : ℝ) * W t :=
          mul_le_mul_of_nonneg_right hleR hW_pos.le
        linarith
    have hz₁' := (hmem_int p₁ z).mp hz₁
    have hz₂' := (hmem_int p₂ z).mp hz₂
    have hdiff_lt : ((p₁.1 : ℝ) - p₂.1) * L < 2 * L := by
      have : (p₁.1 : ℝ) * L - L < z.re := by linarith [hz₁'.1]
      have : z.re < (p₂.1 : ℝ) * L + cStep t := by linarith [hz₂'.2.1]
      linarith
    have hdiff_gt : -(2 * L) < ((p₁.1 : ℝ) - p₂.1) * L := by
      have : (p₂.1 : ℝ) * L - L < z.re := by linarith [hz₂'.1]
      have : z.re < (p₁.1 : ℝ) * L + cStep t := by linarith [hz₁'.2.1]
      linarith
    have hm_bound : p₁.1 - p₂.1 = 0 ∨ p₁.1 - p₂.1 = 1 ∨ p₁.1 - p₂.1 = -1 := by
      have h1 : (p₁.1 : ℝ) - p₂.1 < 2 := by nlinarith
      have h2 : -2 < (p₁.1 : ℝ) - p₂.1 := by nlinarith
      have hi1 : p₁.1 - p₂.1 < 2 := by exact_mod_cast h1
      have hi2 : -2 < p₁.1 - p₂.1 := by exact_mod_cast h2
      omega
    rcases hm_bound with hm0 | hm1 | hmm1
    · have hm_eq : p₁.1 = p₂.1 := by omega
      have hn_ne : p₁.2 ≠ p₂.2 := fun hn => hpne (Prod.ext hm_eq hn)
      rw [hm_eq] at hz₁'
      have hW_le := hUD_le_W hz₁'.1.le hz₁'.2.1.le
      have hlt : |(p₁.2 : ℝ) - p₂.2| * W t < W t := by
        have h1 : ((p₁.2 : ℝ) - p₂.2) * W t < U (z.re - p₂.1 * L) - D (z.re - p₂.1 * L) := by
          linarith [hz₁'.2.2.1, hz₂'.2.2.2]
        have h2 : ((p₂.2 : ℝ) - p₁.2) * W t < U (z.re - p₂.1 * L) - D (z.re - p₂.1 * L) := by
          linarith [hz₂'.2.2.1, hz₁'.2.2.2]
        rcases le_or_gt 0 ((p₁.2 : ℝ) - p₂.2) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_neg h]; linarith
      have hge1 : (1 : ℝ) ≤ |(p₁.2 : ℝ) - p₂.2| := by
        have hneZ : p₁.2 - p₂.2 ≠ 0 := sub_ne_zero.mpr hn_ne
        have h1Z : (1 : ℤ) ≤ |p₁.2 - p₂.2| := Int.one_le_abs hneZ
        exact_mod_cast h1Z
      have hmul : 1 * W t ≤ |(p₁.2 : ℝ) - p₂.2| * W t :=
        mul_le_mul_of_nonneg_right hge1 hW_pos.le
      linarith
    · exact hadj_contra p₁ p₂ (by omega) hz₁ hz₂
    · exact hadj_contra p₂ p₁ (by omega) hz₂ hz₁

end OeisA362938H2

private theorem crescent_upper : ∀ t : ℕ, 2 ≤ t → OMA.S_oeis_a362938.Feasible (2*t) (t/2) := by
  intro t ht
  refine ⟨OeisA362938H2.monotile t ht, OeisA362938H2.Pj t ht, OeisA362938H2.gIso t,
    OeisA362938H2.isPolygon_monotile ht, OeisA362938H2.tilesPlane_monotile ht, ?_,
    OeisA362938H2.partitions_Pj ht, OeisA362938H2.partitions_Tj ht⟩
  intro j
  exact OeisA362938H2.isPiece_of_isometryEquiv (OeisA362938H2.isPiece_Sj ht j.isLt) _

/- The only possible active points of the original polygon are roots of unity. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938 OeisA362938H2 Real

variable {t : ℕ}

lemma half_angle (ht : 2 ≤ t) : θ t (1/2) < π/2 := by
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  unfold θ
  rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < t) (by norm_num : (0:ℝ) < 2)]
  nlinarith [Real.pi_pos]

lemma fP_pos (ht : 2 ≤ t) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < fP t ht x := by
  have hp : 0 < fP t ht 0 := by
    rw [fP,Finset.lt_inf'_iff]
    intro i _
    unfold ℓ
    rw [zero_mul,sub_zero]
    apply div_pos _ (sin_ell_pos ht i)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [θ_pos ht (show (0:ℝ) < 1/2 by norm_num),
      Real.pi_pos],half_angle ht⟩
  rcases le_total 0 x with h|h
  · have h0 := sub_pos.mpr hx.2
    have hc := fP_concave ht (u := 0) (w := 1) h0.le h (by ring)
    rw [mul_zero,mul_one,zero_add] at hc
    exact (add_pos_of_pos_of_nonneg (mul_pos h0 hp) (mul_nonneg h
      ((fP_nonneg_iff ht).mpr ⟨by norm_num,le_rfl⟩))).trans_le hc
  · have h0 : 0 < 1+x := by linarith [hx.1]
    have hn := neg_nonneg.mpr h
    have hc := fP_concave ht (u := 0) (w := -1) h0.le hn (by ring)
    rw [mul_zero,mul_neg_one,neg_neg,zero_add] at hc
    exact (add_pos_of_pos_of_nonneg (mul_pos h0 hp) (mul_nonneg hn
      ((fP_nonneg_iff ht).mpr ⟨le_rfl,by norm_num⟩))).trans_le hc

lemma fP_ends (ht : 2 ≤ t) : fP t ht (-1) = 0 ∧ fP t ht 1 = 0 := by
  have l := fP_le_ell ht ⟨t-1,by omega⟩ (-1)
  have r := fP_le_ell ht ⟨0,by omega⟩ 1
  rw [ell_last ht] at l
  rw [ell_zero ht] at r
  constructor
  · exact le_antisymm (by simpa using l) ((fP_nonneg_iff ht).mpr ⟨le_rfl,by norm_num⟩)
  · exact le_antisymm (by simpa using r) ((fP_nonneg_iff ht).mpr ⟨by norm_num,le_rfl⟩)

lemma poly_strip (ht : 2 ≤ t) :
    regularPolygon (2*t) = strip (-1) 1 (fun x => -fP t ht x) (fP t ht) := by
  rw [regularPolygon_eq ht]
  ext z
  change (-fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re) ↔
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ -fP t ht z.re ≤ z.im ∧ z.im ≤ fP t ht z.re
  refine ⟨fun h => ?_,fun h => h.2.2⟩
  have e := (fP_nonneg_iff ht (x := z.re)).mp (by linarith [h.1,h.2])
  exact ⟨e.1,e.2,h⟩

lemma poly_piece (ht : 2 ≤ t) : IsPiece (regularPolygon (2*t)) := by
  rw [poly_strip ht]
  exact isPiece_strip (by norm_num) (continuous_fP ht).neg (continuous_fP ht)
    (fun x hx => neg_lt_self (fP_pos ht hx)) (by simp [(fP_ends ht).1]) (by simp [(fP_ends ht).2])

lemma poly_fr (ht : 2 ≤ t) {z : ℂ} :
    z ∈ frontier (regularPolygon (2*t)) ↔
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ (z.im = -fP t ht z.re ∨ z.im = fP t ht z.re) := by
  rw [poly_strip ht,frontier_strip (D := fun x => -fP t ht x) (continuous_fP ht).neg (continuous_fP ht)
    (fun x hx => neg_lt_self (fP_pos ht hx)) (by simp [(fP_ends ht).1]) (by simp [(fP_ends ht).2])]
  rfl

lemma poly_zero (ht : 2 ≤ t) : 0 ∈ regularPolygon (2*t) := by
  rw [regularPolygon_eq ht]
  have h := (fP_nonneg_iff ht (x := 0)).mpr ⟨by norm_num,by norm_num⟩
  exact ⟨neg_nonpos.mpr h,h⟩

lemma poly_turn (ht : 2 ≤ t) (m : ℤ) :
    ∃ f : ℂ ≃ᵢ ℂ, f 1 = v t m ∧ f '' regularPolygon (2*t) = regularPolygon (2*t) := by
  let f := rotTransIso (v t m) (norm_v t m) 0
  have he (x : ℂ) : f x = v t m * x := by
    change v t m * x + 0 = _
    rw [add_zero]
  refine ⟨f,by rw [he,mul_one],?_⟩
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [f.injective.mem_set_image,he,regularPolygon_mul_v ht]

lemma corner_forbidden {A : Set ℂ} {z u w : ℂ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ y in 𝓝 z, y ∈ frontier A → y ∈ carrier u w) (act : Active A z a) : False := by
  obtain ⟨r,hr,hc⟩ := arm_cut h ha
  obtain ⟨v,v',hv,hv',ne,n,av,av'⟩ := act
  have eq (d : ℂ) (hd : ‖d‖ = 1) (ad : arm (frontier A) z d a) :
      carrier z d = carrier u w :=
    carrier_eq hr.ne' hd (hc d hd ad 0 ⟨le_rfl,hr.le⟩) (hc d hd ad r ⟨hr.le,le_rfl⟩)
  exact carrier_ne hv hv' ne n ((eq _ hv av).trans (eq _ hv' av').symm)

lemma on_graph (t : ℕ) (m : Fin t) (σ : ℝ) :
    ∃ u w : ℂ, ∀ z : ℂ, z.im = σ * ℓ t m z.re → z ∈ carrier u w := by
  refine ⟨⟨0,σ * ℓ t m 0⟩,⟨1,σ * (ℓ t m 1 - ℓ t m 0)⟩,?_⟩
  intro z hz
  refine ⟨z.re,?_⟩
  apply Complex.ext
  · simp [straight]
  · simp only [straight,Complex.add_im,Complex.smul_im,smul_eq_mul,hz]
    unfold ℓ
    ring

lemma vertex_if_end (ht : 2 ≤ t) {z : ℂ} (hz : z ∈ frontier (regularPolygon (2*t)))
    {j : ℕ} (hj : j ≤ t) (hx : z.re = Real.cos (θ t j)) : z ^ (2*t) = 1 := by
  have hy := ((poly_fr ht).mp hz).2.2
  rw [hx,fP_cos ht j hj] at hy
  rcases hy with h|h
  · have eq : z = v t (-(j : ℤ)) := by
      have e : θ t ((-(j : ℤ) : ℤ) : ℝ) = -θ t j := by unfold θ; push_cast; ring
      apply Complex.ext
      · rw [v_re,e,cos_neg,hx]
      · rw [v_im,e,sin_neg,h]
    rw [eq,v_pow_two_mul t (by omega)]
  · have eq : z = v t (j : ℤ) := by
      apply Complex.ext
      · rw [v_re,Int.cast_natCast,hx]
      · rw [v_im,Int.cast_natCast,h]
    rw [eq,v_pow_two_mul t (by omega)]

lemma active_vertex (ht : 2 ≤ t) {z : ℂ} {a : ℝ} (ha : 0 < a)
    (act : Active (regularPolygon (2*t)) z a) : z ^ (2*t) = 1 := by
  have hz := act.at_frontier ha
  obtain ⟨hx,hx',hy⟩ := (poly_fr ht).mp hz
  obtain ⟨m,hl,hr⟩ := exists_interval_cos ht hx hx'
  rcases hl.eq_or_lt with eq|hl
  · exact vertex_if_end ht hz (j := m.val+1) m.isLt (by push_cast; exact eq.symm)
  rcases hr.eq_or_lt with eq|hr
  · exact vertex_if_end ht hz (j := m.val) (by omega) eq
  have hpos := fP_pos ht (show z.re ∈ Ioo (-1:ℝ) 1 from
    ⟨(neg_one_le_cos _).trans_lt hl,hr.trans_le (cos_le_one _)⟩)
  have ev : ∀ᶠ y in 𝓝 z, fP t ht y.re = ℓ t m y.re := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show z.re ∈ Ioo _ _ from ⟨hl,hr⟩))] with y hy'
    exact fP_eq_ell_on ht m hy'.1.le hy'.2.le
  rcases hy with h|h
  · obtain ⟨u,w,hw⟩ := on_graph t m (-1)
    apply False.elim
    refine corner_forbidden (u := u) (w := w) ha ?_ act
    filter_upwards [ev,Complex.continuous_im.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show z.im < 0 by linarith))] with y he hn
    intro yf
    have hy' := ((poly_fr ht).mp yf)
    have hp := (fP_nonneg_iff ht).mpr ⟨hy'.1,hy'.2.1⟩
    change y.im < 0 at hn
    exact hw y (by rcases hy'.2.2 with h|h <;> linarith)
  · obtain ⟨u,w,hw⟩ := on_graph t m 1
    apply False.elim
    refine corner_forbidden (u := u) (w := w) ha ?_ act
    filter_upwards [ev,Complex.continuous_im.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 0 < z.im by linarith))] with y he hn
    intro yf
    have hy' := (poly_fr ht).mp yf
    have hp := (fP_nonneg_iff ht).mpr ⟨hy'.1,hy'.2.1⟩
    change 0 < y.im at hn
    exact hw y (by rcases hy'.2.2 with h|h <;> linarith)

end Tile
end

/- Compute the contribution at one vertex and use rotation symmetry. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938 OeisA362938H2 Real
variable {t : ℕ}

def aim := (IsometryEquiv.neg ℂ).trans (IsometryEquiv.addLeft (1:ℂ))

lemma aim_apply (x : ℂ) : aim x = 1-x := by rfl

lemma aim_zero : aim 0 = 1 := by rw [aim_apply,sub_zero]

lemma at_one (ht : 2 ≤ t) :
    ∀ᶠ x in 𝓝 (1:ℂ), x ∈ aim '' wedge (θ t (1/2)) ↔ x ∈ regularPolygon (2*t) := by
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
    (lt_mem_nhds (show c1 t < (1:ℂ).re from c1_lt_one ht))] with x hx
  change c1 t < x.re at hx
  have rev : x ∈ aim '' wedge (θ t (1/2)) ↔ |x.im| ≤ κ t * (1-x.re) := by
    have e : x ∈ aim '' wedge (θ t (1/2)) ↔ aim x ∈ wedge (θ t (1/2)) := by
      rw [← aim.injective.mem_set_image (s := wedge (θ t (1/2))) (a := aim x)]
      rw [show aim (aim x) = x by rw [aim_apply,aim_apply,sub_sub_cancel]]
    rw [e,aim_apply]
    simp [wedge,κ]
  rw [rev,regularPolygon_eq ht,mem_ofPred_eq,← abs_le]
  by_cases he : x.re ≤ 1
  · rw [fP_on_right_edge ht hx.le he]
  · have hu := fP_le_ell ht ⟨0,by omega⟩ x.re
    rw [ell_zero ht] at hu
    have hl := mul_neg_of_pos_of_neg (κ_pos ht) (sub_neg.mpr (not_le.mp he))
    exact iff_of_false (not_le.mpr (hl.trans_le (abs_nonneg _)))
      (not_le.mpr (hu.trans_lt (hl.trans_le (abs_nonneg _))))

lemma wedge_cone (d : ℝ) : Cone (wedge d) 0 := by
  refine Eventually.of_forall fun x s hs => ?_
  simp only [shrink,zero_add,sub_zero,wedge,mem_ofPred_eq,Complex.smul_im,Complex.smul_re,
    smul_eq_mul,abs_mul,abs_of_pos hs.1]
  rw [mul_left_comm (cos d / sin d),mul_le_mul_iff_right₀ hs.1]

lemma vertex_cone (ht : 2 ≤ t) : Cone (regularPolygon (2*t)) 1 := by
  have h := (wedge_cone (θ t (1/2))).move aim
  rw [aim_zero] at h
  exact h.congr (at_one ht)

lemma vertex_area (ht : 2 ≤ t) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), frac (regularPolygon (2*t)) 1 b =
      1/2 - 1/(2*(t:ℝ)) := by
  filter_upwards [tiny_disks (at_one ht),self_mem_nhdsWithin] with b he hb
  change 0 < b at hb
  have eq : regularPolygon (2*t) ∩ ball 1 b = aim '' wedge (θ t (1/2)) ∩ ball 1 b := by
    ext y
    exact ⟨fun h => ⟨(he y h.2).mpr h.1,h.2⟩,fun h => ⟨(he y h.2).mp h.1,h.2⟩⟩
  have e := frac_move aim (wedge (θ t (1/2))) 0 b
  rw [aim_zero] at e
  rw [frac,eq,← frac,e,frac,wedge_area (θ_pos ht (by norm_num)) (half_angle ht) hb,
    disk_area _ hb.le,θ]
  have hp := Real.pi_pos
  have ht' : (0:ℝ) < t := by positivity
  field_simp

lemma arm_one (ht : 2 ≤ t) (v : ℂ) (hu : v.re = -sin (θ t (1/2)))
    (hw : |v.im| = cos (θ t (1/2))) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), arm (frontier (regularPolygon (2*t))) 1 v a := by
  let d := θ t (1/2)
  have hs : 0 < sin d := sin_θ_pos ht (by norm_num) (by
    have : (2:ℝ) ≤ t := by exact_mod_cast ht
    linarith)
  have hl : -1 ≤ c1 t := neg_one_le_cos _
  have he : ∀ᶠ a in 𝓝 (0:ℝ), c1 t < 1-a*sin d := by
    have co : Continuous (fun a : ℝ => 1-a*sin d) := by fun_prop
    exact co.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simpa using c1_lt_one ht))
  filter_upwards [mem_nhdsWithin_of_mem_nhds he] with a ha
  intro s hsa
  have hr : (1 + s • v).re = 1-s*sin d := by simp [hu,d,sub_eq_add_neg]
  have hi : |(1 + s • v).im| = s*cos d := by
    rw [Complex.add_im,Complex.one_im,zero_add,Complex.smul_im,smul_eq_mul,abs_mul,
      abs_of_nonneg hsa.1,hw]
  have h1 : c1 t ≤ 1-s*sin d := le_trans (le_of_lt ha)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hsa.2 hs.le) _)
  have h2 : 1-s*sin d ≤ 1 := sub_le_self _ (mul_nonneg hsa.1 hs.le)
  rw [poly_fr ht,hr]
  refine ⟨hl.trans h1,h2,?_⟩
  rw [fP_on_right_edge ht h1 h2,sub_sub_cancel]
  have e : |(1 + s • v).im| = κ t * (s*sin d) := by
    rw [hi]
    change s*cos d = cos d / sin d * (s*sin d)
    field_simp
  rcases le_total 0 (1 + s • v).im with h|h
  · exact Or.inr ((abs_of_nonneg h).symm.trans e)
  · exact Or.inl (by rw [abs_of_nonpos h] at e; exact neg_eq_iff_eq_neg.mp e)

lemma vertex_act (ht : 2 ≤ t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Active (regularPolygon (2*t)) 1 a := by
  let d := θ t (1/2)
  let u : ℂ := ⟨-sin d,cos d⟩
  let w : ℂ := ⟨-sin d,-cos d⟩
  have hd : 0 < d := θ_pos ht (by norm_num)
  have hd' : d < π/2 := half_angle ht
  have hc : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith,hd'⟩
  have hs : 0 < sin d := Real.sin_pos_of_pos_of_lt_pi hd (by linarith)
  have norm1 (z : ℂ) (h : z.re = -sin d) (k : |z.im| = cos d) : ‖z‖ = 1 := by
    have H := sin_sq_add_cos_sq d
    rw [← k,sq_abs] at H
    have he : ‖z‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,h]
      nlinarith
    nlinarith [norm_nonneg z]
  have hu : |u.im| = cos d := abs_of_pos hc
  have hw : |w.im| = cos d := (abs_neg _).trans (abs_of_pos hc)
  filter_upwards [arm_one ht u rfl hu,arm_one ht w rfl hw] with a ha hb
  refine ⟨u,w,norm1 u rfl hu,norm1 w rfl hw,?_,?_,ha,hb⟩
  · intro e
    have E := congrArg Complex.im e
    change -cos d = cos d at E
    linarith
  · intro e
    have E := congrArg Complex.re e
    rw [Complex.neg_re] at E
    change -sin d = -(-sin d) at E
    linarith

lemma polygon_total (ht : 2 ≤ t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
      total (regularPolygon (2*t)) a b = 2*t - 4 := by
  let D := Polynomial.nthRootsFinset (2*t) (1:ℂ)
  have hpos : 0 < 2*t := by omega
  have hd : D.card = 2*t := (Complex.isPrimitiveRoot_exp (2*t) hpos.ne').card_nthRootsFinset
  have mem (z : ℂ) : z ∈ D ↔ z ^ (2*t) = 1 := Polynomial.mem_nthRootsFinset hpos 1
  filter_upwards [vertex_act ht,self_mem_nhdsWithin] with a act ha
  filter_upwards [vertex_area ht] with b hb
  have hp : (0:ℝ) < t := by positivity
  have H : (1:ℝ)/2 - 1/(2*(t:ℝ)) < 1/2 := sub_lt_self _ (by positivity)
  have eq (z : ℂ) (hz : z ∈ D) :
      weight (regularPolygon (2*t)) z a b = 4*(1/2 - 1/(2*(t:ℝ))) - 1 := by
    obtain ⟨m,rfl⟩ := root_eq_v ht ((mem z).mp hz)
    obtain ⟨f,hf,he⟩ := poly_turn ht m
    have e := weight_move f (regularPolygon (2*t)) 1 a b
    rw [hf,he] at e
    rw [e,weight,if_pos ⟨act,vertex_cone ht⟩,hb,score,if_pos H]
  rw [total_eq D (fun z h => (mem z).mpr (active_vertex ht ha h)),
    Finset.sum_congr rfl eq,Finset.sum_const,hd,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

end Tile
end

/- Combine the two bounds. -/
noncomputable section
namespace Tile
open Set Filter Topology Metric MeasureTheory
open scoped Classical

open OMA.S_oeis_a362938

lemma lower {t k : ℕ} (ht : 2 ≤ t) (h : Feasible (2*t) k) : t/2 ≤ k := by
  obtain ⟨T,P,g,poly,tile,hp,part,reassembled⟩ := h
  have h0 := poly_zero ht
  have hk : 1 ≤ k := by
    have hm : 0 ∈ ⋃ i, P i := by rw [part.1]; exact h0
    obtain ⟨i,_⟩ := mem_iUnion.mp hm
    have := i.isLt
    omega
  have q : Layout P (regularPolygon (2*t)) := ⟨hp,part.1,part.2⟩
  have piece := poly_piece ht
  have convex : Convex ℝ (regularPolygon (2*t)) := convex_convexHull _ _
  have bound := q.with_outer piece convex h0 (by simpa using hk)
  have tiling := tiling_upper hp poly tile reassembled
  have cancel := cancel_outer piece convex h0
  obtain ⟨a,aB,aT,aC,aP⟩ := (bound.and (tiling.and (cancel.and (polygon_total ht)))).exists
  obtain ⟨b,bB,bT,bC,bP⟩ := (aB.and (aT.and (aC.and aP))).exists
  rw [Fintype.card_fin] at bB
  have hlt : (2:ℝ)*t < 4*k + 3 := by linarith [(abs_le.mp bB).1]
  have hnat : 2*t < 4*k + 3 := by exact_mod_cast hlt
  omega

private lemma main_result : ∀ t : ℕ, 2 ≤ t → IsLeast {k : ℕ | Feasible (2*t) k} (t/2) :=
  fun t ht => ⟨crescent_upper t ht,fun _ h => lower ht h⟩

end Tile
end

theorem OMA.solution : type_of% @OMA.S_oeis_a362938.main := by
  exact Tile.main_result
