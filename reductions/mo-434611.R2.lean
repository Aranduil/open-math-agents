import OMAStatements.S_mo_434611

/-!
MathOverflow 434611. Reduction R2. Credit @JohnnyHBomb.

Mathematics and Lean by Astra (OpenAI Codex). The account owner provided
computing resources. This builds on the December discussion at
https://lefttosolve.com/p/mo-434611, especially the color argument of
@mariebks and the finite anchored fiber construction of @alinamuliak.

Write ρ for the infimum over chains of the largest step. It is the
greatest ultrapseudometric below the original metric. This reduction proves
the assertion for every complete ultrametric Y, for connected spaces and
spaces with finitely many components, and for several further classes.

* For positive critical scale s, complete the coordinates (ρ - s)₊.
  A test with repeated blocks forces countably many coordinates and an
  infinite packing in one fiber. A second test, at half scale, precludes
  the packing. Finite equilateral tests handle a possible jump at s.
  The compact comparator attains by choosing the test coordinates after
  optimizing a list over compact spaces. No nearest points are assumed.
* When the chain coordinates are totally bounded, finite resolutions of
  those coordinates act by permutations. Extra markers detect sequences
  escaping through isolated coordinates even at critical scale zero.
* A separate test with synchronized layers forces an infinite clopen
  partition. In the unbounded case the pieces can be arbitrarily small.

The three remaining problems ask for witnesses under the necessary
conditions below. All parameters live in the same universe as the target.
The proof of the special case is GapProbe.ultrametricCase.
-/

namespace OMA.R_mo_434611_R2

open OMA.S_mo_434611 Set Metric Filter
open scoped Topology ENNReal

/-- Unbounded spaces admitting arbitrarily fine clopen partitions.
At every positive realized chain distance there is a long chain.
Only a complete unbounded witness for Y is needed. -/
def H1 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y],
    ¬ Bornology.IsBounded (univ : Set Y) →
    (∀ ε : ℝ, 0 < ε → ∃ (A : Type) (_ : Infinite A) (l : Y → A),
      Function.Surjective l ∧ IsLocallyConstant l ∧ ∀ x y, l x = l y → dist x y < ε) →
    (let ρ := fun x y : Y => sInf {r : ℝ | 0 < r ∧
      Relation.ReflTransGen (fun u v : Y => dist u v < r) x y}
     ∀ x y : Y, 0 < ρ x y → ∃ u v, ρ x y < dist u v ∧
      (ρ u v ≤ ρ x y ∨ ρ u v + ρ x y < dist u v)) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : Nonempty Z),
      ¬ Bornology.IsBounded (univ : Set Z) ∧ ¬ AchievesDistance Y Z

/-- Bounded spaces with totally bounded chain coordinates. There must
be infinitely many clopen pieces. Noncompactness must persist inside a
single chain fiber or over the nonisolated coordinates. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [CompleteSpace Y], ¬ IsUltrametricDist Y → ¬ CompactSpace Y →
    Bornology.IsBounded (univ : Set Y) →
    (∃ (A : Type) (_ : Infinite A) (l : Y → A), Function.Surjective l ∧ IsLocallyConstant l) →
    (let ρ := fun x y : Y => sInf {r : ℝ | 0 < r ∧
      Relation.ReflTransGen (fun u v : Y => dist u v < r) x y}
     (∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) ∧
     ((∃ x : Y, ¬ TotallyBounded {y | ρ y x = 0}) ∨
      ¬ TotallyBounded {x : Y | ∀ ε : ℝ, 0 < ε → ∃ y, 0 < ρ y x ∧ ρ y x < ε})) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : Nonempty Z),
      AchievesDistance X Z ∧ ¬ AchievesDistance Y Z

/-- Bounded spaces with a positive critical chain scale and a pair
violating at least one of the two bounds used by the block test. -/
def H3 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [CompleteSpace Y], ¬ IsUltrametricDist Y → ¬ CompactSpace Y →
    Bornology.IsBounded (univ : Set Y) →
    (let ρ := fun x y : Y => sInf {r : ℝ | 0 < r ∧
      Relation.ReflTransGen (fun u v : Y => dist u v < r) x y}
     ∃ s : ℝ, 0 < s ∧
      (∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε) ∧
      (∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) ∧
      (∃ u v, s < dist u v ∧ (ρ u v ≤ s ∨ ρ u v + s < dist u v))) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : Nonempty Z),
      AchievesDistance X Z ∧ ¬ AchievesDistance Y Z

namespace GapProbe

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- A correspondence can have a dense first projection. -/
lemma upperDense {P : Type} [Nonempty P] (f : P → X) (g : P → Z)
    (sf : DenseRange f) (sg : Function.Surjective g)
    (r : ℝ) (rp : 0 < r)
    (dis : ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ 2*r) :
    ∃ e : CommonEmbedding X Z, separation e ≤ ENNReal.ofReal r := by
  let _ : MetricSpace (X ⊕ Z) := glueMetricApprox f g r rp dis
  let e : CommonEmbedding X Z :=
    ⟨X ⊕ Z, inferInstance, Sum.inl, Sum.inr, Isometry.of_dist_eq (fun _ _ => rfl),
      Isometry.of_dist_eq (fun _ _ => rfl)⟩
  have point (p : P) : edist (e.left (f p)) (e.right (g p)) = ENNReal.ofReal r := by
    rw [edist_dist]
    exact congrArg ENNReal.ofReal (glueDist_glued_points f g r p)
  have inc : range e.left ⊆ closure (range (e.left ∘ f)) := by
    rintro _ ⟨x,rfl⟩
    exact sf.induction_on (p := fun x => e.left x ∈ closure (range (e.left ∘ f)))
      x (isClosed_closure.preimage e.left_isometry.continuous)
      (fun i => subset_closure (mem_range_self i))
  have eq : closure (range e.left) = closure (range (e.left ∘ f)) :=
    le_antisymm (closure_minimal inc isClosed_closure) (closure_mono (range_comp_subset_range _ _))
  refine ⟨e,?_⟩
  change hausdorffEDist (range e.left) (range e.right) ≤ _
  rw [← hausdorffEDist_closure_left, eq, hausdorffEDist_closure_left]
  apply hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨p,rfl⟩
    exact ⟨_,mem_range_self (g p),(point p).le⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := sg z
    exact ⟨_,mem_range_self p, by rw [edist_comm]; exact (point p).le⟩

lemma near (e : CommonEmbedding X Z) (t : ℝ) (h : separation e < ENNReal.ofReal t) :
    letI := e.metric
    (∀ x, ∃ z, dist (e.left x) (e.right z) < t) ∧
    (∀ z, ∃ x, dist (e.left x) (e.right z) < t) := by
  let _ := e.metric
  have hh : hausdorffEDist (range e.left) (range e.right) < ENNReal.ofReal t := h
  constructor
  · intro x
    obtain ⟨_,⟨z,rfl⟩,hz⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hh
    exact ⟨z, by simpa [edist_dist] using ENNReal.toReal_lt_of_lt_ofReal hz⟩
  · intro z
    rw [hausdorffEDist_comm] at hh
    obtain ⟨_,⟨x,rfl⟩,hx⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (mem_range_self z) hh
    exact ⟨x, by rw [edist_comm] at hx
                 simpa [edist_dist] using ENNReal.toReal_lt_of_lt_ofReal hx⟩

lemma cross (e : CommonEmbedding X Z) (r : ℝ) (x y : X) (z w : Z) :
    letI := e.metric
    dist (e.left x) (e.right z) < r → dist (e.left y) (e.right w) < r →
      dist x y < dist z w + 2*r ∧ dist z w < dist x y + 2*r := by
  let _ := e.metric
  intro hx hy
  have a := dist_triangle4 (e.left x) (e.right z) (e.right w) (e.left y)
  have b := dist_triangle4 (e.right z) (e.left x) (e.left y) (e.right w)
  rw [e.left_isometry.dist_eq, e.right_isometry.dist_eq, dist_comm (e.right w)] at a
  rw [e.left_isometry.dist_eq, e.right_isometry.dist_eq, dist_comm (e.right z)] at b
  constructor <;> linarith

lemma optimalLimit [Nonempty Y] [Nonempty Z] (t : ℝ) (ht : 0 < t)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (P : Type) (_ : Nonempty P) (f : P → Y) (g : P → Z),
      Function.Surjective f ∧ Function.Surjective g ∧
      ∀ p q, |dist (f p) (f q) - dist (g p) (g q)| ≤ t + δ)
    (att : AchievesDistance Y Z) :
    ∃ e : CommonEmbedding Y Z, ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  obtain ⟨e,best⟩ := att
  refine ⟨e,fun r hr => ?_⟩
  obtain ⟨s,ls,sr⟩ := exists_between (show t/2 < r by linarith)
  have sp : 0 < s := by linarith
  obtain ⟨P,np,f,g,sf,sg,bound⟩ := approx (2*s-t) (by linarith)
  obtain ⟨u,hu⟩ := upperDense f g sf.denseRange sg s sp (by
    intro p q
    simpa only [add_sub_cancel] using (bound p q).trans (show t + (2*s-t) ≤ 2*s by linarith))
  exact (best u).trans_lt (hu.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg sp.le).mpr sr))

lemma colors (X : Type) [MetricSpace X] [CompactSpace X] (t : ℝ) (ht : 0 < t) :
    ∃ (m : ℕ) (_ : 0 < m) (c : X → ℕ), (∀ x, c x < m) ∧
      ∀ x y, c x = c y → dist x y < t := by
  classical
  obtain ⟨A,_,fa,cover⟩ := isCompact_univ.finite_cover_balls
    (X := X) (show 0 < t/2 by positivity)
  have hit (x : X) : ∃ a : A, dist x a.val < t/2 := by
    obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨u,hu⟩, hx⟩
  choose q hq using hit
  let _ : Fintype A := fa.fintype
  let c := Fintype.equivFin A
  refine ⟨Fintype.card A + 1, by omega, fun x => (c (q x)).val,
    fun x => (c (q x)).isLt.trans (Nat.lt_succ_self _), ?_⟩
  intro x y he
  have eq : q x = q y := c.injective (Fin.ext he)
  have h := hq x
  rw [eq] at h
  linarith [hq y, dist_triangle_right x y (q y).val]

lemma packing [CompactSpace X] (e : CommonEmbedding X Z) (r b : ℝ)
    (he : separation e < ENNReal.ofReal r)
    (spread : ∀ d < b, ∃ z : ℕ → Z, ∀ i j, i ≠ j → d ≤ dist (z i) (z j)) :
    b ≤ 2*r := by
  classical
  let _ := e.metric
  by_contra! small
  obtain ⟨d,rd,db⟩ := exists_between small
  obtain ⟨z,hz⟩ := spread d db
  obtain ⟨m,_,c,hc,close⟩ := colors X (d-2*r) (by linarith)
  choose x hx using (near e r he).2
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨c (x (z i)),hc _⟩ : Fin m))
  have q := close (x (z i)) (x (z j)) (congrArg Fin.val eq)
  linarith [(cross e r _ _ _ _ (hx (z i)) (hx (z j))).2, hz i j ne]

lemma emptyAttains (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] [Nonempty Z] :
    AchievesDistance X Z := by
  let e : CommonEmbedding X Z :=
    ⟨Z, inferInstance, isEmptyElim, id, Isometry.of_dist_eq (fun x _ => isEmptyElim x), isometry_id⟩
  refine ⟨e, fun b => ?_⟩
  let _ := b.metric
  have ht : separation b = ⊤ := by
    change hausdorffEDist (range b.left) (range b.right) = ⊤
    rw [hausdorffEDist_comm, Set.range_eq_empty b.left, hausdorffEDist_empty (range_nonempty _)]
  rw [ht]
  exact le_top

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- Use a positive lower bound off the diagonal to obtain completeness. -/
lemma uniformlyDiscrete {A : Type} [MetricSpace A] {s : ℝ} (hs : 0 < s)
    (sep : ∀ x y : A, x ≠ y → s ≤ dist x y) : CompleteSpace A := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro w hw
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hw s hs
  refine ⟨w N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with i hi
  exact Classical.byContradiction fun h => (hn N le_rfl i hi).not_ge (sep (w N) (w i) h)

/-- A block has m colors. Within a color distances approach t strictly from
below. Different colors have distance t. An entire copy of Y can be placed
at nearly maximal distance from every other point. -/
lemma makeBlock (Y : Type) [Nonempty Y] (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : 0 < t) :
    ∃ (W : Type) (_ : Nonempty W) (_ : MetricSpace W) (c : W → ℕ),
      (∀ w, c w < m) ∧ (∀ j < m, ∃ w, c w = j) ∧
      (∀ u v : W, dist u v ≤ t) ∧
      (∀ u v : W, u ≠ v → t/2 ≤ dist u v) ∧
      (∀ u v : W, dist u v < t ↔ c u = c v) ∧
      ∀ δ : ℝ, 0 < δ → ∃ f : Y → W, Function.Injective f ∧
        ∀ y w, w ≠ f y → t-δ ≤ dist (f y) w := by
  classical
  let W := Fin m × ℕ × Y
  let color (w : W) := w.1.val
  let h (w : W) := t - t/2 * (1/((w.2.1 : ℝ)+1))
  have hb (w : W) : t/2 ≤ h w ∧ h w < t := by
    have pos : 0 < 1/((w.2.1 : ℝ)+1) := by positivity
    have ub : 1/((w.2.1 : ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    unfold h
    constructor <;> nlinarith
  let d (x y : W) : ℝ := if x = y then 0 else if color x = color y then max (h x) (h y) else t
  have b (x y) (xy : x ≠ y) : t/2 ≤ d x y ∧ d x y ≤ t := by
    unfold d
    rw [if_neg xy]
    split
    · exact ⟨(hb x).1.trans (le_max_left _ _), max_le (hb x).2.le (hb y).2.le⟩
    · exact ⟨by linarith, le_rfl⟩
  have cap (x y) : d x y ≤ t := by
    by_cases e : x = y
    · simp [e,d,ht.le]
    exact (b x y e).2
  have tri (x y z) : d x z ≤ d x y + d y z := by
    by_cases e : x = y
    · simp [e,d]
    by_cases f : y = z
    · simp [f,d]
    linarith [(b x y e).1,(b y z f).1, cap x z]
  let mW : MetricSpace W := {
    dist := d
    dist_self := fun x => by simp [d]
    dist_comm := fun x y => by simp only [d, @eq_comm _ x y, @eq_comm _ (color x) (color y),max_comm (h x)]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {x y} e => by
      by_contra ne
      linarith [(b x y ne).1] }
  let z : Fin m := ⟨0,hm⟩
  let y₀ := Classical.choice ‹Nonempty Y›
  refine ⟨W,⟨(z,0,y₀)⟩,mW,color,fun w => w.1.isLt,fun j hj => ⟨(⟨j,hj⟩,0,y₀),rfl⟩,
    cap,fun u v ne => (b _ _ ne).1,?_,?_⟩
  · intro x y
    change d x y < t ↔ _
    by_cases e : x = y
    · simp [d,e,ht]
    unfold d
    rw [if_neg e]
    split
    · rename_i hxy
      exact iff_of_true (max_lt (hb x).2 (hb y).2) hxy
    · rename_i hxy
      exact iff_of_false (lt_irrefl t) hxy
  · intro δ hp
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/(t/2) by positivity)
    rw [lt_div_iff₀ (by positivity)] at hn
    let f (y : Y) : W := (z,n,y)
    refine ⟨f,fun _ _ h => congrArg (fun w : W => w.2.2) h,?_⟩
    intro y w ne
    change t-δ ≤ d (f y) w
    have hf : t-δ ≤ h (f y) := by
      change t-δ ≤ t - t/2 * (1/((n : ℝ)+1))
      linarith
    unfold d
    rw [if_neg (Ne.symm ne)]
    split
    · exact hf.trans (le_max_left _ _)
    · linarith

/-- Separate the blocks by a plus the distance of their base coordinates.
Different blocks may share a coordinate. -/
lemma blocks {I W : Type} [MetricSpace W] (b : I → K) (t a : ℝ)
    (ht : 0 < t) (ha : t ≤ a)
    (cap : ∀ u v : W, dist u v ≤ t) (sep : ∀ u v : W, u ≠ v → t/2 ≤ dist u v) :
    ∃ _ : MetricSpace (I × W), CompleteSpace (I × W) ∧
      (∀ i : I, ∀ u v : W, dist (i,u) (i,v) = dist u v) ∧
      (∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j)) := by
  classical
  let d (x y : I × W) := if x.1 = y.1 then dist x.2 y.2 else a + dist (b x.1) (b y.1)
  have ds (x y) (hne : x ≠ y) : t/2 ≤ d x y := by
    unfold d
    split
    · rename_i he
      exact sep _ _ fun h => hne (Prod.ext he h)
    · linarith [dist_nonneg (x := b x.1) (y := b y.1)]
  have tri (x y z) : d x z ≤ d x y + d y z := by
    have dxy := dist_nonneg (x := x.2) (y := y.2)
    have dyz := dist_nonneg (x := y.2) (y := z.2)
    have bxy := dist_nonneg (x := b x.1) (y := b y.1)
    have byz := dist_nonneg (x := b y.1) (y := b z.1)
    unfold d
    by_cases h : x.1 = y.1
    · by_cases g : y.1 = z.1
      · simpa only [h,g,if_true] using dist_triangle x.2 y.2 z.2
      · simp only [h,if_true,if_neg g]; linarith
    by_cases g : y.1 = z.1
    · simp only [← g,if_true,if_neg h]; linarith
    rw [if_neg h, if_neg g]
    split
    · linarith [cap x.2 z.2]
    · linarith [dist_triangle (b x.1) (b y.1) (b z.1)]
  let mZ : MetricSpace (I × W) := {
    dist := d
    dist_self := fun x => by simp [d]
    dist_comm := fun x y => by
      simp only [d,@eq_comm _ x.1 y.1, dist_comm x.2 y.2, dist_comm (b x.1) (b y.1)]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {x y} e => by
      by_contra ne
      linarith [ds x y ne] }
  refine ⟨mZ,uniformlyDiscrete (s := t/2) (by positivity) ds,?_,?_⟩
  · exact fun _ _ _ => if_pos rfl
  · exact fun _ _ _ _ ne => if_neg ne

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 900000 in
/-- Optimize at the level of coordinates before deciding how many blocks
are needed. Equality of coordinates is an open condition at an isolated
point. This is the reason for the last, stronger bound only there. -/
lemma bestList [CompactSpace X] [CompactSpace K] (x : ℕ → X) (k : ℕ → K)
    (t a : ℝ) (ht : 0 < t) (ha : t ≤ a) :
    ∃ (e : ℝ) (f : ℕ ⊕ ℕ → X) (g : ℕ ⊕ ℕ → K),
    (∀ n, f (.inl n) = x n) ∧ (∀ n, g (.inr n) = k n) ∧
    t ≤ e ∧ (Infinite K → a ≤ e) ∧
    (∀ i j, dist (f i) (f j) ≤ e + a + dist (g i) (g j)) ∧
    (∀ i j, g i ≠ g j → a + dist (g i) (g j) ≤ e + dist (f i) (f j)) ∧
    (∀ i j, g i = g j → IsOpen {g i} → dist (f i) (f j) ≤ e + t) ∧
    ∀ (d : ℝ) (u : ℕ ⊕ ℕ → X) (v : ℕ ⊕ ℕ → K),
      (∀ n, u (.inl n) = x n) → (∀ n, v (.inr n) = k n) →
      t ≤ d → (Infinite K → a ≤ d) →
      (∀ i j, dist (u i) (u j) ≤ d + a + dist (v i) (v j)) →
      (∀ i j, v i ≠ v j → a + dist (v i) (v j) ≤ d + dist (u i) (u j)) →
      (∀ i j, v i = v j → IsOpen {v i} → dist (u i) (u j) ≤ d + t) →
      e ≤ d := by
  classical
  let I := ℕ ⊕ ℕ
  let A := ℝ × (I → X) × (I → K)
  let b (p : A) := p.1
  let F (p : A) := p.2.1
  let G (p : A) := p.2.2
  have cb : Continuous b := continuous_fst
  have cf (i : I) : Continuous (fun p => F p i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have cg (i : I) : Continuous (fun p => G p i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  let S : Set A := {p |
    (∀ n, F p (.inl n) = x n) ∧ (∀ n, G p (.inr n) = k n) ∧
    (Infinite K → a ≤ b p) ∧
    (∀ i j, dist (F p i) (F p j) ≤ b p + a + dist (G p i) (G p j)) ∧
    (∀ i j, G p i ≠ G p j → a + dist (G p i) (G p j) ≤ b p + dist (F p i) (F p j)) ∧
    ∀ i j l, IsOpen {l} → G p i = l → G p j = l →
      dist (F p i) (F p j) ≤ b p + t}
  have closed : IsClosed S := by
    unfold S
    simp only [ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
    · rw [ofPred_forall]
      exact isClosed_iInter fun n => isClosed_eq (cf _) continuous_const
    · rw [ofPred_forall]
      exact isClosed_iInter fun n => isClosed_eq (cg _) continuous_const
    · exact isClosed_imp isOpen_const (isClosed_le continuous_const cb)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((cf i).dist (cf j)) ((cb.add continuous_const).add ((cg i).dist (cg j)))
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_imp (isOpen_ne_fun (cg i) (cg j))
        (isClosed_le (continuous_const.add ((cg i).dist (cg j))) (cb.add ((cf i).dist (cf j))))
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro i
      rw [ofPred_forall]
      apply isClosed_iInter
      intro j
      rw [ofPred_forall]
      apply isClosed_iInter
      intro l
      by_cases hl : IsOpen ({l} : Set K)
      · simp only [hl, true_implies]
        exact isClosed_imp (hl.preimage (cg i)) (isClosed_imp (hl.preimage (cg j))
          (isClosed_le ((cf i).dist (cf j)) (cb.add continuous_const)))
      · simp [hl]
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp
    (isBounded_of_compactSpace : Bornology.IsBounded (univ : Set X))
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp
    (isBounded_of_compactSpace : Bornology.IsBounded (univ : Set K))
  have bx (u v : X) : dist u v ≤ B := hB (mem_univ u) (mem_univ v)
  have bk (u v : K) : dist u v ≤ C := hC (mem_univ u) (mem_univ v)
  let L := max B (a+C)
  have bl : B ≤ L := le_max_left _ _
  have cl : a + C ≤ L := le_max_right _ _
  have al : a ≤ L := by linarith [bk (k 0) (k 0),dist_self (k 0)]
  let U : Set A := Icc t L ×ˢ univ
  have hU : IsCompact U := isCompact_Icc.prod isCompact_univ
  have ne : (U ∩ S).Nonempty := by
    let u : I → X := Sum.elim x (fun _ => x 0)
    let v : I → K := Sum.elim (fun _ => k 0) k
    refine ⟨(L,u,v),⟨⟨ha.trans al, le_rfl⟩,mem_univ _⟩,fun _ => rfl,fun _ => rfl,
      fun _ => al,?_,?_,?_⟩
    · intro i j
      change dist (u i) (u j) ≤ L + a + dist (v i) (v j)
      linarith [bx (u i) (u j), dist_nonneg (x := v i) (y := v j)]
    · intro i j _
      change a + dist (v i) (v j) ≤ L + dist (u i) (u j)
      linarith [bk (v i) (v j), dist_nonneg (x := u i) (y := u j)]
    · intro i j l _ _ _
      change dist (u i) (u j) ≤ L + t
      linarith [bx (u i) (u j)]
  obtain ⟨p,⟨hp,hx,hk,hi,h1,h2,h3⟩,mini⟩ :=
    (hU.inter_right closed).exists_isMinOn ne cb.continuousOn
  refine ⟨b p,F p,G p,hx,hk,hp.1.1,hi,h1,h2,
    fun i j e h => h3 i j _ h rfl e.symm,?_⟩
  intro d u v ux vk hd di d1 d2 d3
  by_cases dl : d ≤ L
  · have mem : (d,u,v) ∈ U ∩ S := by
      refine ⟨⟨⟨hd,dl⟩,mem_univ _⟩,ux,vk,di,d1,d2,?_⟩
      intro i j l hl hi hj
      change v i = l at hi
      exact d3 i j (hi.trans hj.symm) (by rw [hi]; exact hl)
    exact mini mem
  · exact hp.1.2.trans (le_of_not_ge dl)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]

set_option maxHeartbeats 800000 in
/-- Realize the optimum. On each block use the internal colors at an isolated
coordinate. At a limit coordinate use a whole block for each color. -/
lemma realizeList {A : Type} [Nonempty A] [Nonempty (I × W)]
    (t a e : ℝ) (ht : 0 < t) (te : t ≤ e) (ae : Infinite K → a ≤ e)
    (f : A → X) (g : A → K) (df : DenseRange f)
    (h1 : ∀ i j, dist (f i) (f j) ≤ e + a + dist (g i) (g j))
    (h2 : ∀ i j, g i ≠ g j → a + dist (g i) (g j) ≤ e + dist (f i) (f j))
    (h3 : ∀ i j, g i = g j → IsOpen {g i} → dist (f i) (f j) ≤ e + t)
    (b : I → K) (slots : I × W → ℕ) (c : X → ℕ)
    (close : ∀ x y, c x = c y → dist x y < t)
    (covers : ∀ i, ∃ z : I × W, b z.1 = g i ∧ slots z = c (f i))
    (inh : ∀ i, ∃ p, g p = b i)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j))
    (unique : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (spread : ∀ i u v, slots (i,u) ≠ slots (i,v) →
      IsOpen {b i} ∧ dist (i,u) (i,v) = t) :
    ∃ E : CommonEmbedding X (I × W), separation E ≤ ENNReal.ofReal (e/2) := by
  classical
  let sel (k : K) : A := if h : ∃ i, g i = k then h.choose else Classical.choice ‹Nonempty A›
  let R (z : I × W) (p : A) := g p = b z.1 ∧
    (if ∃ i, g i = b z.1 ∧ c (f i) = slots z then c (f p) = slots z else p = sel (b z.1))
  have allX (p : A) : ∃ z, R z p := by
    obtain ⟨z,hz,hs⟩ := covers p
    have w : ∃ i, g i = b z.1 ∧ c (f i) = slots z := ⟨p,hz.symm,hs.symm⟩
    exact ⟨z,hz.symm,by rw [if_pos w]; exact hs.symm⟩
  have allZ (z : I × W) : ∃ p, R z p := by
    by_cases h : ∃ i, g i = b z.1 ∧ c (f i) = slots z
    · obtain ⟨p,hp,hc⟩ := h
      exact ⟨p,hp,by rw [if_pos (show ∃ i, g i = b z.1 ∧ c (f i) = slots z from ⟨p,hp,hc⟩)]; exact hc⟩
    · refine ⟨sel (b z.1),?_,by rw [if_neg h]⟩
      unfold sel
      rw [dif_pos (inh z.1)]
      exact (inh z.1).choose_spec
  have lower (i j : I) (u v : W) (p q : A)
      (hp : R (i,u) p) (hq : R (j,v) q) : dist (i,u) (j,v) ≤ dist (f p) (f q) + e := by
    by_cases hij : i = j
    · subst j
      linarith [cap i u v, dist_nonneg (x := f p) (y := f q)]
    rw [out i j u v hij]
    have a1 : g p = b i := hp.1
    have a2 : g q = b j := hq.1
    by_cases h : b i = b j
    · have inf : Infinite K := by
        by_contra! fin
        exact hij (unique i j h (isOpen_discrete _))
      rw [h,dist_self]
      linarith [ae inf,dist_nonneg (x := f p) (y := f q)]
    rw [← a1, ← a2, add_comm (dist (f p) (f q))]
    exact h2 p q (by rwa [a1,a2])
  have high (i j : I) (u v : W) (p q : A)
      (hp : R (i,u) p) (hq : R (j,v) q) : dist (f p) (f q) ≤ dist (i,u) (j,v) + e := by
    have a1 : g p = b i := hp.1
    have a2 : g q = b j := hq.1
    by_cases hij : i = j
    · subst j
      by_cases h : slots (i,u) = slots (i,v)
      · have hc : c (f p) = c (f q) := by
          have hp' := hp.2
          have hq' := hq.2
          rw [h] at hp'
          simp only at hp' hq'
          split at hp' <;> rename_i hex
          · rw [if_pos hex] at hq'
            exact hp'.trans hq'.symm
          · rw [if_neg hex] at hq'
            rw [hp',hq']
        linarith [close _ _ hc, dist_nonneg (x := (i,u)) (y := (i,v))]
      obtain ⟨op,eq⟩ := spread i u v h
      rw [eq,add_comm t]
      exact h3 p q (a1.trans a2.symm) (by rwa [a1])
    rw [out i j u v hij,← a1,← a2]
    linarith [h1 p q]
  let P := {s : (I × W) × A // R s.1 s.2}
  let l (s : P) := f s.val.2
  let r (s : P) := s.val.1
  have onto : Function.Surjective r := by
    intro z
    obtain ⟨p,hp⟩ := allZ z
    exact ⟨⟨(z,p),hp⟩,rfl⟩
  have dense : DenseRange l := by
    intro x
    apply closure_mono _ (df x)
    rintro _ ⟨p,rfl⟩
    obtain ⟨z,hz⟩ := allX p
    exact ⟨⟨(z,p),hz⟩,rfl⟩
  have np : Nonempty P := onto.nonempty
  apply upperDense l r dense onto (e/2) (by linarith)
  rintro ⟨⟨⟨i,u⟩,p⟩,hp⟩ ⟨⟨⟨j,v⟩,q⟩,hq⟩
  change |dist (f p) (f q) - dist (i,u) (j,v)| ≤ _
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [high i j u v p q hp hq, lower i j u v p q hp hq]

/-- Any smaller ambient separation would give a cheaper assignment on the
original dense lists, even if the distances to the images have no minima. -/
lemma certifyList [CompactSpace X] [Nonempty I] [Nonempty W]
    (x : ℕ → X) (k : ℕ → K) (t a e : ℝ)
    (best : ∀ (d : ℝ) (u : ℕ ⊕ ℕ → X) (v : ℕ ⊕ ℕ → K),
      (∀ n, u (.inl n) = x n) → (∀ n, v (.inr n) = k n) →
      t ≤ d → (Infinite K → a ≤ d) →
      (∀ i j, dist (u i) (u j) ≤ d + a + dist (v i) (v j)) →
      (∀ i j, v i ≠ v j → a + dist (v i) (v j) ≤ d + dist (u i) (u j)) →
      (∀ i j, v i = v j → IsOpen {v i} → dist (u i) (u j) ≤ d + t) →
      e ≤ d)
    (ta : t ≤ a) (b : I → K) (db : DenseRange b) (hit : ∀ n, ∃ i, b i = k n)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j))
    (unique : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (spread : ∀ d < t, ∃ z : ℕ → I × W, ∀ i j, i ≠ j → d ≤ dist (z i) (z j))
    (realized : ∃ E : CommonEmbedding X (I × W), separation E ≤ ENNReal.ofReal (e/2)) :
    AchievesDistance X (I × W) := by
  classical
  obtain ⟨E,hE⟩ := realized
  refine ⟨E,fun U => hE.trans ?_⟩
  let _ := U.metric
  by_contra! h
  have hu : (separation U).toReal < e/2 := ENNReal.toReal_lt_of_lt_ofReal h
  obtain ⟨r,ur,re⟩ := exists_between hu
  have hr : separation U < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (ne_of_lt (h.trans_le le_top))]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ur
  have wt : t ≤ 2*r := packing U r t hr spread
  let w := Classical.choice ‹Nonempty W›
  have wa : Infinite K → a ≤ 2*r := by
    intro hk
    have hi : Infinite I := by
      by_contra! hfin
      have hfull : range b = univ :=
        (finite_range b).isClosed.closure_eq.symm.trans db.closure_range
      exact infinite_univ (α := K) (hfull ▸ finite_range b)
    let q := Infinite.natEmbedding I
    apply packing U r a hr
    intro d hd
    refine ⟨fun n => (q n,w),fun i j ne => ?_⟩
    rw [out _ _ _ _ (q.injective.ne ne)]
    linarith [dist_nonneg (x := b (q i)) (y := b (q j))]
  obtain ⟨L,R⟩ := near U r hr
  choose z hz using L
  choose y hy using R
  choose l hl using hit
  let u : ℕ ⊕ ℕ → X := Sum.elim x (fun n => y (l n,w))
  let p : ℕ ⊕ ℕ → I × W := Sum.elim (fun n => z (x n)) (fun n => (l n,w))
  let v (i) := b (p i).1
  have good (i) : dist (U.left (u i)) (U.right (p i)) < r := by
    cases i with
    | inl n => exact hz _
    | inr n => exact hy _
  have small (i j) (q : (p i).1 = (p j).1) : dist (p i) (p j) ≤ t := by
    change dist ((p i).1,(p i).2) ((p j).1,(p j).2) ≤ t
    rw [q]
    exact cap _ _ _
  have big (i j) (q : (p i).1 ≠ (p j).1) :
      dist (p i) (p j) = a + dist (v i) (v j) := out _ _ _ _ q
  have lower : e ≤ 2*r := by
    refine best (2*r) u v (fun _ => rfl) hl wt wa ?_ ?_ ?_
    · intro i j
      have c := (cross U r _ _ _ _ (good i) (good j)).1
      by_cases q : (p i).1 = (p j).1
      · linarith [small i j q,dist_nonneg (x := v i) (y := v j)]
      linarith [big i j q]
    · intro i j ne
      have q : (p i).1 ≠ (p j).1 := fun q => ne (congrArg b q)
      linarith [(cross U r _ _ _ _ (good i) (good j)).2,big i j q]
    · intro i j eq op
      linarith [(cross U r _ _ _ _ (good i) (good j)).1,small i j (unique _ _ eq op)]
  linarith

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 1500000 in
/-- Coordinates can be repeated infinitely often at a prescribed limit
point, or kept at finite multiplicity everywhere. Both spaces have an
optimal embedding with the given compact comparator. -/
lemma compactProbe (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type) [Infinite Y] [CompactSpace K] (k₀ : K) (many : Prop)
    (t a : ℝ) (ht : 0 < t) (ha : t ≤ a) :
    ∃ (I W : Type) (_ : Countable I) (_ : Nonempty I) (_ : Nonempty W)
      (b : I → K) (c : W → ℕ) (_ : MetricSpace (I × W)),
      CompleteSpace (I × W) ∧ AchievesDistance X (I × W) ∧ DenseRange b ∧
      (∀ i j, b i = b j → IsOpen {b i} → i = j) ∧
      (many → ¬ IsOpen {k₀} → {i | b i = k₀}.Infinite) ∧
      (¬ many → ∀ k, {i | b i = k}.Finite) ∧
      (range c).Finite ∧
      (∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t) ∧
      (∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t) ∧
      (∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = a + dist (b i) (b j)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
  classical
  have : Nonempty K := ⟨k₀⟩
  let x := TopologicalSpace.denseSeq X
  let k : ℕ → K := fun n => Nat.casesOn n k₀ (TopologicalSpace.denseSeq K)
  have dk : DenseRange k := by
    refine Dense.mono ?_ (TopologicalSpace.denseRange_denseSeq K)
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩
  obtain ⟨e,f,g,fx,gk,te,ae,h1,h2,h3,mini⟩ := bestList x k t a ht ha
  have df : DenseRange f := by
    refine Dense.mono ?_ (TopologicalSpace.denseRange_denseSeq X)
    rintro _ ⟨n,rfl⟩
    exact ⟨.inl n,fx n⟩
  obtain ⟨m,mp,col,hcol,close⟩ := colors X t ht
  obtain ⟨W,nw,mw,c,hc,sc,cap,sep,gap,layer⟩ := makeBlock Y m mp t ht
  let I := {z : (range g) × ℕ // z.2 = 0 ∨
    (¬ IsOpen {z.1.val} ∧ (many ∨ z.2 < m))}
  let base (p : ℕ ⊕ ℕ) : I := ⟨(⟨g p,mem_range_self p⟩,0),Or.inl rfl⟩
  let b (i : I) := i.val.1.val
  let ix (i : I) := i.val.2
  have nb : Nonempty I := ⟨base (.inr 0)⟩
  have : Countable (range g) := (countable_range _).to_subtype
  have ci : Countable I := by unfold I; infer_instance
  have extI (i j : I) (h : b i = b j) (eq : ix i = ix j) : i = j :=
    Subtype.ext (Prod.ext (Subtype.ext h) eq)
  have iso (i : I) (op : IsOpen {b i}) : ix i = 0 :=
    i.property.resolve_right fun bad => bad.1 op
  have unique (i j) (h : b i = b j) (op : IsOpen {b i}) : i = j :=
    extI i j h ((iso i op).trans (iso j (by rwa [← h])).symm)
  have hit (n) : ∃ i, b i = k n := ⟨base (.inr n),gk n⟩
  have db : DenseRange b := by
    refine Dense.mono ?_ dk
    rintro _ ⟨n,rfl⟩
    exact hit n
  obtain ⟨mz,cz,inside,out⟩ := blocks b t a ht ha cap sep
  let _ : PseudoMetricSpace (I × W) := mz.toPseudoMetricSpace
  have icap (i : I) (u v : W) : dist (i,u) (i,v) ≤ t :=
    (inside i u v).trans_le (cap u v)
  have thick (δ : ℝ) (dp : 0 < δ) :
      ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
    obtain ⟨ν,inj,hν⟩ := layer δ dp
    exact ⟨ν,inj,fun i y w ne => by rw [inside]; exact hν y w ne⟩
  refine ⟨I,W,ci,nb,nw,b,c,mz,cz,?_,db,unique,?_,?_,
    (finite_Iio m).subset (range_subset_iff.mpr hc),icap,?_,out,thick⟩
  · let slot (z : I × W) := if IsOpen {b z.1} then c z.2 else ix z.1
    have covers (p) : ∃ z : I × W, b z.1 = g p ∧ slot z = col (f p) := by
      by_cases op : IsOpen {g p}
      · obtain ⟨w,hw⟩ := sc _ (hcol (f p))
        refine ⟨(base p,w),rfl,?_⟩
        change (if IsOpen {g p} then c w else _) = _
        rwa [if_pos op]
      · let j : I := ⟨(⟨g p,mem_range_self p⟩,col (f p)),Or.inr ⟨op,Or.inr (hcol _)⟩⟩
        refine ⟨(j,Classical.choice nw),rfl,?_⟩
        change (if IsOpen {g p} then _ else col (f p)) = _
        rw [if_neg op]
    have different (i : I) (u v : W) (h : slot (i,u) ≠ slot (i,v)) :
        IsOpen {b i} ∧ dist (i,u) (i,v) = t := by
      by_cases op : IsOpen {b i}
      · have ne : c u ≠ c v := by simpa [slot,op] using h
        rw [inside]
        exact ⟨op,le_antisymm (cap u v) (not_lt.mp (mt (gap u v).mp ne))⟩
      simp [slot,op] at h
    have upper := realizeList t a e ht te ae f g df h1 h2 h3 b slot col close covers
      (fun i => i.val.1.property) icap out unique different
    apply certifyList x k t a e mini ha b db hit icap out unique _ upper
    intro d hd
    obtain ⟨ν,inj,hν⟩ := thick (t-d) (by linarith)
    let s := Infinite.natEmbedding Y
    let i := base (.inr 0)
    refine ⟨fun n => (i,ν (s n)), fun l r ne => ?_⟩
    have h := hν i (s l) (ν (s r)) (inj.ne (s.injective.ne ne.symm))
    rwa [sub_sub_cancel] at h
  · intro yes lim
    let j (n : ℕ) : I := ⟨(⟨k₀,⟨.inr 0,gk 0⟩⟩,n),Or.inr ⟨lim, Or.inl yes⟩⟩
    exact infinite_of_injective_forall_mem (f := j) (fun _ _ h => congrArg ix h) (fun _ => rfl)
  · intro no u
    refine Set.Finite.of_injOn (f := ix) ?_ ?_ (finite_Iio m)
    · intro i hi
      rcases i.property with z | ⟨_,h⟩
      · change i.val.2 < m
        rwa [z]
      exact h.resolve_left no
    · exact fun i hi j hj => extI i j ((show b i = u from hi).trans (show b j = u from hj).symm)
  · intro i u v eq
    rw [inside]
    exact (gap u v).mpr eq

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [Nonempty W] [MetricSpace (I × W)]

/-- A fixed positive gap between the distortion and the cost of crossing
blocks makes the coarse labels persistent at every finer precision. -/
lemma blockLabels (b : I → K) (s t r₀ : ℝ)
    (small : t < 2*r₀) (gap : 2*r₀ < s+t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (E : CommonEmbedding Y (I × W)) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r) :
    letI := E.metric
    ∃ (l : Y → I) (w : Y → W), Function.Surjective l ∧
      (∀ x, dist (E.left x) (E.right (l x,w x)) < r₀) ∧
      (∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) := by
  let _ := E.metric
  choose z hz using (near E r₀ (best r₀ small)).1
  let l := fun y => (z y).1
  let w := fun y => (z y).2
  have fixed (x : Y) (v : I × W) (hv : dist (E.left x) (E.right v) < r₀) : l x = v.1 := by
    by_contra ne
    have h := (cross E _ _ _ _ _ (hz x) hv).2
    rw [dist_self, out _ _ _ _ ne] at h
    linarith [dist_nonneg (x := b (l x)) (y := b v.1)]
  refine ⟨l,w,?_,hz,?_⟩
  · intro i
    obtain ⟨u⟩ := ‹Nonempty W›
    obtain ⟨x,hx⟩ := (near E _ (best _ small)).2 (i,u)
    exact ⟨x,fixed x (i,u) hx⟩
  intro x y ne
  by_contra! fail
  obtain ⟨r,lo,hi⟩ := exists_between
    (show t/2 < min r₀ ((s+t + dist (b (l x)) (b (l y)) - dist x y)/2) by
      apply lt_min <;> linarith)
  obtain ⟨lr,rr⟩ := lt_min_iff.mp hi
  have n := (near E r (best r (by linarith))).1
  obtain ⟨⟨i,u⟩,hu⟩ := n x
  obtain ⟨⟨j,v⟩,hv⟩ := n y
  have ei : l x = i := fixed x (i,u) (hu.trans lr)
  have ej : l y = j := fixed y (j,v) (hv.trans lr)
  subst i; subst j
  have h := (cross E _ _ _ _ _ hu hv).2
  rw [out _ _ _ _ ne] at h
  linarith

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]

/-- A lower bound into the block space automatically holds for the
greatest ultrapseudometric dominated by the original metric. -/
lemma sharpen [IsUltrametricDist K] (ρ : Y → Y → ℝ) (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s : ℝ) (hs : 0 < s) (l : Y → I) (b : I → K)
    (low : ∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) :
    ∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ ρ x y := by
  classical
  let f (x y : Y) := if l x = l y then 0 else s + dist (b (l x)) (b (l y))
  have small (x y) : f x y ≤ dist x y := by
    dsimp only [f]
    split
    · exact dist_nonneg
    exact low _ _ (by assumption)
  have tri (x y z) : f x z ≤ max (f x y) (f y z) := by
    by_cases e : l x = l y
    · apply le_max_of_le_right
      simp [f,e]
    by_cases h : l y = l z
    · apply le_max_of_le_left
      simp [f,h]
    dsimp only [f]
    rw [if_neg e,if_neg h]
    by_cases k : l x = l z
    · rw [if_pos k]
      exact le_max_of_le_left (add_nonneg hs.le dist_nonneg)
    rw [if_neg k,max_add_add_left]
    exact add_le_add_right (IsUltrametricDist.dist_triangle_max _ _ _) _
  intro x y h
  simpa only [f,if_neg h] using dom f small tri x y

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [Nonempty W] [MetricSpace (I × W)]

/-- Every color within a block can serve only one open s-ball. For each
pair in that color we may refine the precision by a different amount. -/
lemma cloudLabels (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (b : I → K) (c : W → ℕ) (s t : ℝ)
    (ht : 0 < t) (hs : s = 2*t)
    (inside : ∀ i : I, ∀ u v : W, c u = c v → dist (i,u) (i,v) < t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (E : CommonEmbedding Y (I × W)) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r) :
    ∃ (l : Y → I) (w : Y → W),
      (∀ x y, l x ≠ l y → s + dist (b (l x)) (b (l y)) ≤ dist x y) ∧
      ∀ x y, l x = l y → c (w x) = c (w y) → ρ x y < s := by
  let _ := E.metric
  let r₀ := (s+t)/4
  have small : t < 2*r₀ := by dsimp [r₀]; linarith
  have tiny : 2*r₀ < s := by dsimp [r₀]; linarith
  obtain ⟨l,w,_,hw,low⟩ := blockLabels b s t r₀ small (by linarith) out E best
  refine ⟨l,w,low,?_⟩
  intro x y same color
  let z (u : Y) := (l u,w u)
  have close : dist (z x) (z y) < t := by
    dsimp only [z]; rw [same]
    exact inside _ _ _ color
  obtain ⟨r,lo,hi⟩ := exists_between (show t/2 < min r₀ ((s-dist (z x) (z y))/2) by
    apply lt_min <;> linarith)
  obtain ⟨lr,rr⟩ := lt_min_iff.mp hi
  choose u hu using (near E r (best r (by linarith))).2
  have link (a : Y) : dist a (u (z a)) < s := by
    have h := (cross E r₀ _ _ (z a) (z a) (hw a) ((hu _).trans lr)).1
    rw [dist_self] at h
    linarith
  have mid : dist (u (z x)) (u (z y)) < s := by
    linarith [(cross E r _ _ _ _ (hu (z x)) (hu (z y))).1]
  apply (tri x (u (z x)) y).trans_lt
  refine max_lt ((weak _ _).trans_lt (link x)) ((tri _ (u (z y)) _).trans_lt ?_)
  exact max_lt ((weak _ _).trans_lt mid) ((weak _ _).trans_lt (by rw [dist_comm]; exact link y))

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {A B : Type}

/-- Finite quotients at strictly positive resolution. -/
lemma partitionAt [CompactSpace K] [IsUltrametricDist K] (ε : ℝ) (hp : 0 < ε) :
    ∃ (J : Type) (_ : Finite J) (π : K → J), Function.Surjective π ∧
      (∀ j, IsOpen {x | π x = j}) ∧
      ∀ x y, π x = π y ↔ dist x y < ε := by
  let p (x : K) := ball x ε
  obtain ⟨s,_,fs,cover⟩ := isCompact_univ.finite_cover_balls (X := K) hp
  have fin : (range p).Finite := by
    apply (fs.image p).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨y,hy,IsUltrametricDist.ball_eq_of_mem hxy⟩
  let π (x : K) : range p := ⟨p x, mem_range_self x⟩
  have sur : Function.Surjective π := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have eq (x y : K) : π x = π y ↔ dist x y < ε := by
    constructor
    · intro h
      have q : ball x ε = ball y ε := congrArg Subtype.val h
      exact mem_ball.mp (q ▸ mem_ball_self (x := x) hp : x ∈ ball y ε)
    · intro h
      exact Subtype.ext (IsUltrametricDist.ball_eq_of_mem (mem_ball.mpr h)).symm
  refine ⟨range p,fin.to_subtype,π,sur,?_,eq⟩
  intro j
  obtain ⟨y,rfl⟩ := sur j
  simp_rw [eq]
  exact isOpen_ball

lemma denseHits {p : A → K} (dp : DenseRange p) {J : Type} (π : K → J)
    (sπ : Function.Surjective π) (op : ∀ j, IsOpen {x | π x = j}) :
    Function.Surjective (π ∘ p) := by
  intro j
  obtain ⟨u,hu⟩ := sπ j
  exact dp.exists_mem_open (op j) ⟨u,hu⟩

/-- Dense input and output give a permutation at every finite resolution.
In particular no distinct input coordinates can coalesce. -/
lemma noMerge [CompactSpace K] [IsUltrametricDist K] {p q : A → K}
    (dp : DenseRange p) (dq : DenseRange q)
    (short : ∀ x y, dist (q x) (q y) ≤ dist (p x) (p y)) (x y : A)
    (same : q x = q y) : p x = p y := by
  classical
  by_contra ne
  let ε := dist (p x) (p y)
  have pos : 0 < ε := dist_pos.mpr ne
  obtain ⟨J,fj,π,sπ,op,eq⟩ := partitionAt (K := K) ε pos
  choose u hu using denseHits dp π sπ op
  let r (j : J) := π (q (u j))
  have hr (z) : r (π (p z)) = π (q z) :=
    (eq _ _).mpr ((short _ _).trans_lt ((eq _ _).mp (hu (π (p z)))))
  have onto : Function.Surjective r := by
    intro j
    obtain ⟨z,hz⟩ := denseHits dq π sπ op j
    exact ⟨_,(hr z).trans hz⟩
  have h := Finite.injective_iff_surjective.mpr onto
  have ee := h ((hr x).trans ((congrArg π same).trans (hr y).symm))
  exact lt_irrefl ε ((eq _ _).mp ee)

lemma isolatedOnFinite {s : Set K} (op : IsOpen s) (fin : s.Finite) {x : K} (hx : x ∈ s) :
    IsOpen {x} := by
  have eq : s \ (s \ {x}) = {x} := by
    ext y
    simp only [Set.mem_sdiff,mem_singleton_iff]
    by_cases e : y = x
    · simp [e,hx]
    tauto
  rw [← eq]
  exact op.sdiff (fin.sdiff.isClosed)

lemma infinitelyMany {s : Set K} (op : IsOpen s) (inf : s.Infinite)
    {p : A → K} (dp : DenseRange p) : Infinite {x | p x ∈ s} := by
  by_contra! fin
  have fs : (p ⁻¹' s).Finite := Set.finite_coe_iff.mp fin
  apply inf
  apply (fs.image p).subset
  intro z hz
  have h : z ∈ closure (s ∩ range p) := op.inter_closure ⟨hz,dp z⟩
  have h' : s ∩ range p ⊆ p '' (p ⁻¹' s) := by
    rintro _ ⟨hx,a,rfl⟩
    exact ⟨a,hx,rfl⟩
  exact closure_minimal h' (fs.image p).isClosed h

/-- Match indices over a nonempty open piece. On a finite piece every point
is isolated, so both labelings have multiplicity one. -/
lemma matchPiece [Countable B] {p : A → K} {q : B → K}
    (dp : DenseRange p) (dq : DenseRange q)
    (ip : ∀ i j, p i = p j → IsOpen {p i} → i = j)
    (iq : ∀ i j, q i = q j → IsOpen {q i} → i = j)
    (s : Set K) (op : IsOpen s) (_ne : s.Nonempty) :
    ∃ f : {x // p x ∈ s} → {y // q y ∈ s}, Function.Surjective f ∧
       (Countable A → Function.Injective f) := by
  classical
  let U := {x // p x ∈ s}
  let V := {y // q y ∈ s}
  rcases s.finite_or_infinite with small | big
  · have iso (k : s) : IsOpen {k.val} := isolatedOnFinite op small k.property
    have bij {C : Type} (r : C → K) (dr : DenseRange r)
        (ir : ∀ i j, r i = r j → IsOpen {r i} → i = j) :
        Function.Bijective (fun x : {z // r z ∈ s} => (⟨r x.val,x.property⟩ : s)) := by
      constructor
      · intro x y h
        exact Subtype.ext (ir _ _ (congrArg Subtype.val h) (iso ⟨_,x.property⟩))
      · intro k
        obtain ⟨z,hz⟩ := dr.exists_mem_open (iso k) (singleton_nonempty _)
        have he : r z = k.val := hz
        exact ⟨⟨z,by rw [he]; exact k.property⟩,Subtype.ext he⟩
    let e := (Equiv.ofBijective _ (bij p dp ip)).trans (Equiv.ofBijective _ (bij q dq iq)).symm
    exact ⟨e,e.surjective,fun _ => e.injective⟩
  have ua : Infinite U := infinitelyMany op big dp
  have vb : Infinite V := infinitelyMany op big dq
  by_cases ca : Countable A
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := U) (β := V)
    exact ⟨e,e.surjective,fun _ => e.injective⟩
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat V
  let embed := Infinite.natEmbedding U
  have h := embed.injective.comp hg
  exact ⟨Function.invFun (embed ∘ g), (Function.leftInverse_invFun h).surjective,
    fun hh => (ca hh).elim⟩

lemma matchDense [CompactSpace K] [IsUltrametricDist K] [Countable B]
    {p : A → K} {q : B → K} (dp : DenseRange p) (dq : DenseRange q)
    (ip : ∀ i j, p i = p j → IsOpen {p i} → i = j)
    (iq : ∀ i j, q i = q j → IsOpen {q i} → i = j)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ f : A → B, Function.Surjective f ∧ (Countable A → Function.Injective f) ∧
      ∀ x, dist (p x) (q (f x)) < ε := by
  classical
  obtain ⟨J,_,π,sπ,op,eq⟩ := partitionAt (K := K) ε hp
  have hit (j) : {x | π x = j}.Nonempty := sπ j
  choose h sh ih using fun j => matchPiece dp dq ip iq _ (op j) (hit j)
  let f (x : A) : B := (h (π (p x)) ⟨x,rfl⟩).val
  have direct (x : A) (j : J) (e : π (p x) = j) : f x = (h j ⟨x,e⟩).val := by
    subst j; rfl
  have preserves (x : A) : π (q (f x)) = π (p x) := (h _ ⟨x,rfl⟩).property
  refine ⟨f,?_,?_,fun x => (eq _ _).mp (preserves x).symm⟩
  · intro y
    obtain ⟨⟨x,hx⟩,e⟩ := sh (π (q y)) ⟨y,rfl⟩
    exact ⟨x,(direct x _ hx).trans (congrArg Subtype.val e)⟩
  · intro ca x y e
    have d : π (p x) = π (p y) := by rw [← preserves x, ← preserves y,e]
    have u := (direct x _ d).symm.trans e
    have v := ih (π (p y)) ca (Subtype.ext (show (h _ ⟨x,d⟩).val = (h _ ⟨y,rfl⟩).val from u))
    exact congrArg Subtype.val v

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]

lemma coordinateError (p : Y → K) (b : I → K) (s t δ : ℝ) (st : s ≤ 2*t)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (x y : Y) (i j : I) (u v : W) (ne : i ≠ j) (diff : p x ≠ p y)
    (dx : dist (p x) (b i) < δ/2) (dy : dist (p y) (b j) < δ/2) :
    |dist x y - dist (i,u) (j,v)| ≤ t+δ := by
  have pos := dist_pos.mpr diff
  have h := eq x y
  have e : dist (p x) (p y) = ρ x y - s := by
    rw [h] at pos
    exact h.trans (max_eq_left (by grind))
  have sxy : s < dist x y := by linarith [weak x y]
  have hi := (bdry x y sxy).2
  have lo := weak x y
  have l := dist_triangle4 (p x) (b i) (b j) (p y)
  have r := dist_triangle4 (b i) (p x) (p y) (b j)
  rw [dist_comm (b j) (p y)] at l
  rw [dist_comm (b i) (p x)] at r
  rw [out _ _ _ _ ne, abs_le]
  constructor <;> linarith

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]

lemma ontoBlocks [CompactSpace K] [IsUltrametricDist K] [Countable I] (p : Y → K) (b : I → K)
    (dp : DenseRange p) (db : DenseRange b)
    (iso : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (δ : ℝ) (dpos : 0 < δ) :
    ∃ l : Y → I, Function.Surjective l ∧ (∀ x y, p x = p y → l x = l y) ∧
      (Countable (range p) → ∀ x y, l x = l y → p x = p y) ∧
      ∀ x, dist (p x) (b (l x)) < δ/2 := by
  have dr : DenseRange (Subtype.val : range p → K) := by
    refine Dense.mono ?_ dp
    rintro _ ⟨x,rfl⟩
    exact ⟨rangeFactorization p x,rfl⟩
  obtain ⟨f,sf,hf,df⟩ := matchDense dr db (fun _ _ e _ => Subtype.ext e) iso
    (δ/2) (by positivity)
  exact ⟨f ∘ rangeFactorization p,sf.comp rangeFactorization_surjective,
    fun _ _ e => congrArg f (Subtype.ext e),
    fun co _ _ e => congrArg Subtype.val (hf co e), fun x => df (rangeFactorization p x)⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]
variable [Nonempty I] [Nonempty W]

/-- The large-distortion test uses entire blocks. -/
lemma wide [Nonempty Y] [CompactSpace K] [IsUltrametricDist K] [Countable I]
    (p : Y → K) (b : I → K) (s t : ℝ) (ht : 0 < t) (st : s ≤ 2*t)
    (dp : DenseRange p) (db : DenseRange b)
    (iso : ∀ i j, b i = b j → IsOpen {b i} → i = j)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (bd : ∀ x y : Y, dist x y ≤ t)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (att : AchievesDistance Y (I × W)) :
    ∃ e : CommonEmbedding Y (I × W), ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  apply optimalLimit t ht _ att
  intro δ hd
  obtain ⟨l,sl,hl,_,dl⟩ := ontoBlocks p b dp db iso δ hd
  let g := fun z : Y × W => (l z.1,z.2)
  refine ⟨Y × W,inferInstance,Prod.fst,g,?_,?_,?_⟩
  · intro y
    exact ⟨(y,Classical.arbitrary W),rfl⟩
  · rintro ⟨i,w⟩
    obtain ⟨x,rfl⟩ := sl i
    exact ⟨(x,w),rfl⟩
  rintro ⟨x,u⟩ ⟨y,v⟩
  dsimp only [g]
  by_cases h : l x = l y
  · rw [h, abs_le]
    constructor <;> linarith [bd x y, cap (l y) u v, dist_nonneg (x := x) (y := y),
      dist_nonneg (x := (l y,u)) (y := (l y,v))]
  exact coordinateError p b s t δ st ρ weak eq bdry out x y _ _ u v h (mt (hl x y) h) (dl x) (dl y)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]

/-- Reserve a high layer in each block. The rest of that block is sent
to a fixed representative. Different images force a high-layer endpoint. -/
lemma highLayer (l : Y → I) (sl : Function.Surjective l) (ν : Y → W)
    (inj : Function.Injective ν) (a : ℝ)
    (high : ∀ i : I, ∀ y w, w ≠ ν y → a ≤ dist (i,ν y) (i,w)) :
    ∃ f : I × W → Y, Function.Surjective f ∧ (∀ i w, l (f (i,w)) = i) ∧
      ∀ i u v, f (i,u) ≠ f (i,v) → a ≤ dist (i,u) (i,v) := by
  classical
  choose rep hrep using sl
  let q (x : Y) := (l x,ν x)
  have hq : Function.Injective q := fun _ _ e => inj (congrArg Prod.snd e)
  let f := Function.extend q id (fun z => rep z.1)
  have fq (x : Y) : f (q x) = x := hq.extend_apply _ _ _
  have alt (i : I) (w : W) : (l (f (i,w)) = i ∧ w = ν (f (i,w))) ∨ f (i,w) = rep i := by
    by_cases h : ∃ x, q x = (i,w)
    · obtain ⟨x,hx⟩ := h
      have h' : f (i,w) = x := hx ▸ fq x
      rw [h']
      exact Or.inl ⟨congrArg Prod.fst hx,(congrArg Prod.snd hx).symm⟩
    exact Or.inr (Function.extend_apply' _ _ _ h)
  refine ⟨f,fun x => ⟨q x,fq x⟩,?_,?_⟩
  · intro i w
    rcases alt i w with h|h
    · exact h.1
    rw [h,hrep]
  intro i u v ne
  have d : u ≠ v := fun e => ne (e ▸ rfl)
  rcases alt i u with ⟨_,eq⟩|e
  · have a' := high i (f (i,u)) v (by rwa [← eq,ne_comm])
    rwa [← eq] at a'
  rcases alt i v with ⟨_,eq⟩|e'
  · have a' := high i (f (i,v)) u (by rwa [← eq])
    rwa [← eq,dist_comm] at a'
  exact (ne (e.trans e'.symm)).elim

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable {I W : Type} [MetricSpace (I × W)]
variable [Nonempty I] [Nonempty W]

set_option maxHeartbeats 500000 in
lemma narrow [Nonempty Y] (p : Y → K) (b : I → K) (s t : ℝ) (ht : 0 < t) (hs : s = 2*t)
    (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (matchings : ∀ δ : ℝ, 0 < δ → ∃ l : Y → I, Function.Surjective l ∧
      (∀ x y, l x = l y ↔ p x = p y) ∧ ∀ x, dist (p x) (b (l x)) < δ/2)
    (cap : ∀ i : I, ∀ u v : W, dist (i,u) (i,v) ≤ t)
    (out : ∀ i j : I, ∀ u v : W, i ≠ j → dist (i,u) (j,v) = s+t + dist (b i) (b j))
    (thick : ∀ δ : ℝ, 0 < δ → ∃ ν : Y → W, Function.Injective ν ∧
        ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w))
    (att : AchievesDistance Y (I × W)) :
    ∃ e : CommonEmbedding Y (I × W), ∀ r : ℝ, t < 2*r → separation e < ENNReal.ofReal r := by
  apply optimalLimit t ht _ att
  intro δ hd
  obtain ⟨l,sl,hl,dl⟩ := matchings δ hd
  obtain ⟨ν,inj,high⟩ := thick δ hd
  obtain ⟨f,sf,lf,apart⟩ := highLayer l sl ν inj _ high
  refine ⟨I × W,inferInstance,f,id,sf,Function.surjective_id,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩
  dsimp only [id]
  by_cases h : i = j
  · subst j
    have same := (hl _ _).mp ((lf i u).trans (lf i v).symm)
    have e := eq (f (i,u)) (f (i,v))
    rw [same,dist_self] at e
    have bd : dist (f (i,u)) (f (i,v)) ≤ s := by
      by_contra! h
      linarith [(max_le_iff.mp e.ge).1,(bdry _ _ h).1]
    rw [abs_le]
    constructor
    · linarith [dist_nonneg (x := f (i,u)) (y := f (i,v)),cap i u v]
    by_cases w : f (i,u) = f (i,v)
    · rw [w,dist_self]
      linarith [dist_nonneg (x := (i,u)) (y := (i,v))]
    linarith [apart i u v w]
  apply coordinateError p b s t δ hs.le ρ weak eq bdry out _ _ _ _ _ _ h
  · rw [Ne, ← hl,lf,lf]; exact h
  · simpa only [lf] using dl (f (i,u))
  simpa only [lf] using dl (f (j,v))

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable [CompactSpace X] [Nonempty X] [Infinite Y] [CompactSpace K] [IsUltrametricDist K]

set_option maxHeartbeats 600000 in
/-- When the compact coordinate space is infinite, infinitely many
repeated blocks at one limit coordinate demand an infinite packing
in a single fiber. The same test forces countability. -/
lemma manyBlocks [Infinite K] (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s ≤ 2*t) (bd : ∀ x y : Y, dist x y ≤ t)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s) :
    Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  classical
  have noniso : ∃ k₀ : K, ¬ IsOpen {k₀} := by
    by_contra! e
    have : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.mpr e
    exact Infinite.not_finite (finite_of_compact_of_discrete (X := K))
  obtain ⟨k₀,hk⟩ := noniso
  obtain ⟨I,W,ci,ni,nw,b,c,mz,cz,ax,db,iso,big,_,_,cap,_,out,_⟩ :=
    compactProbe X Y k₀ True t (s+t) ht (by linarith)
  obtain ⟨E,best⟩ := wide p b s t ht st dp db iso ρ weak eq bdry bd cap out (transfer _ ax)
  obtain ⟨l,_,sl,_,low⟩ := blockLabels b s t ((t+s/2)/2)
    (by linarith) (by linarith) out E best
  have low' := sharpen ρ dom s hs l b low
  have dl : DenseRange (b ∘ l) := by
    change Dense (range (b ∘ l))
    rw [sl.range_comp]
    exact db
  have short (x y) : dist ((b ∘ l) x) ((b ∘ l) y) ≤ dist (p x) (p y) := by
    dsimp only [Function.comp]
    by_cases e : l x = l y
    · rw [e,dist_self]; exact dist_nonneg
    rw [eq]
    exact le_max_of_le_left (by linarith [low' x y e])
  have rigid := noMerge dp dl short
  choose v hv using sl
  constructor
  · have sur : Function.Surjective (fun i => rangeFactorization p (v i)) := by
      rintro ⟨_,x,rfl⟩
      exact ⟨l x,Subtype.ext (rigid _ _ (congrArg b (hv _)))⟩
    exact sur.countable
  let j := (big trivial hk).natEmbedding _
  let u (n : ℕ) := v (j n).val
  have ju (n : ℕ) : l (u n) = (j n).val := hv _
  have bu (n : ℕ) : (b ∘ l) (u n) = k₀ := by
    rw [Function.comp_apply,ju]
    exact (j n).property
  refine ⟨u,fun i => rigid _ _ ((bu i).trans (bu 0).symm),?_⟩
  intro i j' ne
  have e : l (u i) ≠ l (u j') := by
    rw [ju,ju]
    exact fun h => ne (j.injective (Subtype.ext h))
  exact le_trans (le_add_of_nonneg_right dist_nonneg) (low' _ _ e)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z]
variable [CompactSpace X] [Nonempty X]

/-- If there are only finitely many coordinates then every infinite
packing has an infinite subpacking in a single fiber. -/
lemma finiteCoords [Finite K] (ρ : Y → Y → ℝ) (p : Y → K) (s : ℝ)
    (pack : ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) :
    Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  obtain ⟨v,hv⟩ := pack
  obtain ⟨k,hk⟩ := Finite.exists_infinite_fiber (p ∘ v)
  let j := Infinite.natEmbedding ((p ∘ v) ⁻¹' {k})
  have eq (n : ℕ) : p (v (j n).val) = k := (j n).property
  exact ⟨inferInstance,fun n => v (j n).val,fun i => (eq i).trans (eq 0).symm,
    fun i l ne => hv _ _ (fun e => ne (j.injective (Subtype.ext e)))⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable [CompactSpace X] [Nonempty X] [Infinite Y] [CompactSpace K] [IsUltrametricDist K]

set_option maxHeartbeats 600000 in
/-- Test again at half the critical scale, with finite multiplicity at
each coordinate. This rules out the infinite packing just obtained. -/
lemma fewBlocks (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s : ℝ) (hs : 0 < s)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (co : Countable (range p)) (u : ℕ → Y) (same : ∀ i, p (u i) = p (u 0))
    (sep : ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) : False := by
  classical
  let t := s/2
  have ht : 0 < t := half_pos hs
  have st : s = 2*t := by dsimp [t]; ring
  obtain ⟨I,W,ci,ni,nw,b,c,mz,cz,ax,db,iso,_,few,fc,cap,inside,out,thick⟩ :=
    compactProbe X Y (p (u 0)) False t (s+t) ht (by linarith)
  have matchings (δ : ℝ) (hd : 0 < δ) : ∃ l : Y → I, Function.Surjective l ∧
      (∀ x y, l x = l y ↔ p x = p y) ∧ ∀ x, dist (p x) (b (l x)) < δ/2 := by
    obtain ⟨l,sl,hl,il,dl⟩ := ontoBlocks p b dp db iso δ hd
    exact ⟨l,sl,fun x y => ⟨il co x y,hl x y⟩,dl⟩
  obtain ⟨E,best⟩ := narrow p b s t ht st ρ weak eq bdry matchings cap out thick (transfer _ ax)
  obtain ⟨l,w,low,close⟩ := cloudLabels ρ weak tri b c s t ht st inside out E best
  have low' := sharpen ρ dom s hs l b low
  let k := b (l (u 0))
  have fixb (n : ℕ) : b (l (u n)) = k := by
    by_contra h
    have ne : l (u n) ≠ l (u 0) := fun e => h (congrArg b e)
    have e := eq (u n) (u 0)
    rw [same n,dist_self] at e
    have pos : 0 < dist (b (l (u n))) (b (l (u 0))) := dist_pos.mpr h
    linarith [(max_le_iff.mp e.ge).1,low' _ _ ne]
  have fi : Finite {i // b i = k} := (few id k).to_subtype
  have fj : Finite (range c) := fc.to_subtype
  let label (n : ℕ) : {i // b i = k} × range c :=
    (⟨l (u n),fixb n⟩,rangeFactorization c (w (u n)))
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite label
  exact (sep i j ne).not_gt (close _ _ (congrArg (fun z => z.1.val) e)
    (congrArg (fun z => z.2.val) e))

lemma boundedContradiction (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (p : Y → K) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s ≤ 2*t) (bd : ∀ x y : Y, dist x y ≤ t)
    (dp : DenseRange p) (ρ : Y → Y → ℝ) (weak : ∀ x y, ρ x y ≤ dist x y)
    (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (bdry : ∀ x y, s < dist x y → s < ρ x y ∧ dist x y ≤ ρ x y + s)
    (pack : ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j)) : False := by
  have h : Countable (range p) ∧
      ∃ u : ℕ → Y, (∀ i, p (u i) = p (u 0)) ∧ ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
    rcases finite_or_infinite K with fin | inf
    · exact finiteCoords ρ p s pack
    exact manyBlocks transfer p s t hs ht st bd dp ρ weak dom eq bdry
  obtain ⟨co,u,same,sep⟩ := h
  exact fewBlocks transfer p s hs dp ρ weak tri dom eq bdry co u same sep

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

open GromovHausdorff in
lemma compactAttains [CompactSpace X] [Nonempty X] [CompactSpace Z] [Nonempty Z] :
    AchievesDistance X Z := by
  let E : CommonEmbedding X Z := ⟨OptimalGHCoupling X Z,inferInstance,optimalGHInjl X Z,
    optimalGHInjr X Z,isometry_optimalGHInjl X Z,isometry_optimalGHInjr X Z⟩
  have ne (e : CommonEmbedding X Z) : separation e ≠ ⊤ := by
    let _ := e.metric
    exact hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range e.left_isometry.continuous).isBounded
      (isCompact_range e.right_isometry.continuous).isBounded
  refine ⟨E,fun e => (ENNReal.toReal_le_toReal (ne E) (ne e)).mp ?_⟩
  let _ := e.metric
  exact hausdorffDist_optimal.trans_le (ghDist_le_hausdorffDist e.left_isometry e.right_isometry)

set_option maxHeartbeats 500000 in
/-- Attainment against finite equilateral spaces forces all limiting
finite partitions by a positive gap to exist at the gap. -/
lemma limitingPartition [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (bd : ∀ x y : Y, dist x y ≤ t)
    (n : ℕ) [NeZero n]
    (approx : ∀ r : ℝ, 0 < r → r < s → ∃ l : Y → Fin n, Function.Surjective l ∧
      ∀ x y, l x ≠ l y → r ≤ dist x y) :
    ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → s ≤ dist x y := by
  let b : Fin n → Unit := fun _ => ()
  obtain ⟨mz,cz,inside,out⟩ := blocks (W := Unit) b t (s+t) ht (by linarith)
    (by intro u v; rw [Subsingleton.elim u v,dist_self]; exact ht.le)
    (fun u v ne => (ne (Subsingleton.elim u v)).elim)
  let _ : PseudoMetricSpace (Fin n × Unit) := mz.toPseudoMetricSpace
  have att : AchievesDistance Y (Fin n × Unit) := transfer _ compactAttains
  have opt : ∃ E : CommonEmbedding Y (Fin n × Unit),
      ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r := by
    apply optimalLimit t ht _ att
    intro δ hd
    obtain ⟨r,lo,hi⟩ := exists_between (show max 0 (s-δ) < s by
      exact max_lt hs (by linarith))
    obtain ⟨l,sl,low⟩ := approx r ((le_max_left _ _).trans_lt lo) hi
    refine ⟨Y,inferInstance,id,fun x => (l x,()),Function.surjective_id,?_,?_⟩
    · rintro ⟨i,⟨⟩⟩
      obtain ⟨x,rfl⟩ := sl i
      exact ⟨x,rfl⟩
    intro x y
    dsimp only [id]
    by_cases e : l x = l y
    · rw [e,dist_self,sub_zero,abs_of_nonneg dist_nonneg]
      linarith [bd x y]
    rw [out _ _ _ _ e,show b (l x) = b (l y) from rfl,dist_self,abs_le]
    constructor <;> linarith [bd x y,low x y e,(max_lt_iff.mp lo).2]
  obtain ⟨E,best⟩ := opt
  obtain ⟨l,w,sl,_,low⟩ := blockLabels b s t ((t+s/2)/2)
    (by linarith) (by linarith) out E best
  exact ⟨l,sl,fun x y e => le_trans (le_add_of_nonneg_right dist_nonneg) (low _ _ e)⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma ballNames (ρ : Y → Y → ℝ) (_pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (r : ℝ) (hr : 0 < r) :
    ∃ (A : Type) (q : Y → A), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ ρ x y < r := by
  let b (x : Y) := {z : Y | ρ x z < r}
  refine ⟨range b,rangeFactorization b,rangeFactorization_surjective,?_⟩
  intro x y
  constructor
  · intro e
    have h : b x = b y := congrArg Subtype.val e
    have hy : y ∈ b y := (self y).trans_lt hr
    exact show y ∈ b x by rwa [h]
  intro h
  apply Subtype.ext
  change b x = b y
  ext z
  exact ⟨fun e => (tri y x z).trans_lt (max_lt (by rwa [symm y x]) e),
    fun e => (tri x y z).trans_lt (max_lt h e)⟩

lemma approxLabels (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (r : ℝ) (hr : 0 < r)
    (no : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) (n : ℕ) [NeZero n] :
    ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → r ≤ ρ x y := by
  obtain ⟨A,q,sq,eq⟩ := ballNames ρ pos self symm tri r hr
  have : Infinite A := by
    by_contra! fin
    choose v hv using sq
    exact no ⟨range v,Set.finite_range v,fun x => ⟨v (q x),mem_range_self _,
      (eq _ _).mp (hv _).symm⟩⟩
  let e := Infinite.natEmbedding A
  have inj : Function.Injective (e ∘ (Fin.val : Fin n → ℕ)) := e.injective.comp Fin.val_injective
  let g := Function.invFun (e ∘ (Fin.val : Fin n → ℕ))
  have sg : Function.Surjective g := (Function.leftInverse_invFun inj).surjective
  refine ⟨g ∘ q,sg.comp sq,?_⟩
  intro x y ne
  by_contra! close
  exact ne (congrArg g ((eq _ _).mpr close))

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

lemma criticalPacking [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (bd : ∀ x y : Y, dist x y ≤ t)
    (no : ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) :
    ∃ u : ℕ → Y, ∀ i j, i ≠ j → s ≤ ρ (u i) (u j) := by
  classical
  obtain ⟨A,q,sq,eq⟩ := ballNames ρ pos self symm tri s hs
  have inf : Infinite A := by
    by_contra! fin
    let _ := Fintype.ofFinite A
    let n := Fintype.card A + 1
    have nz : NeZero n := ⟨Nat.succ_ne_zero _⟩
    have approx (r : ℝ) (hr : 0 < r) (rs : r < s) :
        ∃ l : Y → Fin n, Function.Surjective l ∧ ∀ x y, l x ≠ l y → r ≤ dist x y := by
      obtain ⟨l,sl,hl⟩ := approxLabels ρ pos self symm tri r hr (no r hr rs) n
      exact ⟨l,sl,fun x y e => (hl x y e).trans (weak _ _)⟩
    obtain ⟨l,sl,low⟩ := limitingPartition transfer s t hs ht bd n approx
    have : IsUltrametricDist Unit := ⟨fun a b c => by cases a; cases b; cases c; simp⟩
    have h := sharpen ρ dom s hs l (fun _ => ()) (fun x y e => by
      simpa only [dist_self,add_zero] using low x y e)
    choose v hv using sl
    have inj : Function.Injective (q ∘ v) := by
      intro i j he
      by_contra ne
      have d : l (v i) ≠ l (v j) := by rwa [hv,hv]
      have le := h _ _ d
      rw [dist_self,add_zero] at le
      exact le.not_gt ((eq _ _).mp he)
    have wrong := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at wrong
    exact (Nat.not_succ_le_self _) wrong
  choose a ha using sq
  let e := Infinite.natEmbedding A
  refine ⟨a ∘ e,?_⟩
  intro i j ne
  by_contra! close
  have e' : q (a (e i)) = q (a (e j)) := (eq _ _).mpr close
  rw [ha,ha] at e'
  exact ne (e.injective e')

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- Allow the coordinate set to be incomplete and to identify points. -/
lemma completeCoordinates {A : Type} (d : A → A → ℝ) (pos : ∀ x y, 0 ≤ d x y)
    (self : ∀ x, d x x = 0) (symm : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ max (d x y) (d y z)) :
    ∃ (B : Type) (_ : MetricSpace B) (_ : CompleteSpace B) (_ : IsUltrametricDist B)
      (p : A → B), DenseRange p ∧ ∀ x y, dist (p x) (p y) = d x y := by
  let _ : PseudoMetricSpace A := {
    dist := d
    dist_self := self
    dist_comm := symm
    dist_triangle := fun x y z => (tri x y z).trans (max_le (le_add_of_nonneg_right (pos _ _))
      (le_add_of_nonneg_left (pos _ _))) }
  let B := UniformSpace.Completion A
  have ub : IsUltrametricDist B := by
    constructor
    intro x y z
    apply UniformSpace.Completion.induction_on₃
      (p := fun x y z : B => dist x z ≤ max (dist x y) (dist y z)) x y z
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro a b c
    change dist (↑a : UniformSpace.Completion A) ↑c ≤ max (dist (↑a : UniformSpace.Completion A) ↑b) (dist (↑b : UniformSpace.Completion A) ↑c)
    rw [UniformSpace.Completion.dist_eq,UniformSpace.Completion.dist_eq,UniformSpace.Completion.dist_eq]
    exact tri a b c
  exact ⟨B,inferInstance,inferInstance,ub,_,UniformSpace.Completion.denseRange_coe,
    UniformSpace.Completion.dist_eq⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma compactCoordinates [CompleteSpace K] (p : Y → K) (s : ℝ)
    (dp : DenseRange p) (ρ : Y → Y → ℝ)
    (eq : ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0)
    (above : ∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε) :
    CompactSpace K := by
  have tb : TotallyBounded (range p) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε he
    obtain ⟨f,hf,h⟩ := above ε he
    refine ⟨p '' f,hf.image _,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,d⟩ := h x
    exact Set.mem_iUnion₂.mpr ⟨p y,mem_image_of_mem _ hy,mem_ball.mpr
      (by rw [eq]; exact max_lt (by linarith) he)⟩
  have c := tb.closure.isCompact_of_isClosed isClosed_closure
  rw [dp.closure_range] at c
  exact isCompact_univ_iff.mp c

lemma criticalScale [Nonempty Y] (ρ : Y → Y → ℝ)
    (nc : ¬ ∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)
    (t : ℝ) (ht : 0 < t) (bd : ∀ x y : Y, ρ x y ≤ t) :
    ∃ s : ℝ, 0 < s ∧
      (∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε) ∧
      ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r := by
  let U := {r : ℝ | 0 < r ∧ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r}
  let y := Classical.arbitrary Y
  have ne : U.Nonempty :=
    ⟨t+1,by positivity,{y},finite_singleton y,
      fun x => ⟨y,rfl,by linarith [bd x y]⟩⟩
  have bdd : BddBelow U := ⟨0,fun _ hr => hr.1.le⟩
  have up (r : ℝ) (hr : sInf U < r) : ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r := by
    obtain ⟨u,⟨_,f,hf,h⟩,hu⟩ := exists_lt_of_csInf_lt ne hr
    exact ⟨f,hf,fun x => by
      obtain ⟨z,hz,hx⟩ := h x
      exact ⟨z,hz,hx.trans hu⟩⟩
  refine ⟨sInf U,?_,fun ε h => up _ (by linarith),
    fun r hr e h => e.not_ge (csInf_le bdd (show r ∈ U from ⟨hr,h⟩))⟩
  by_contra! h
  exact nc (fun r hr => up r (by linarith))

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- The largest ultrapseudometric below a metric is obtained by asking
how small the largest step of a finite chain can be. -/
lemma chainDistance :
    let ρ := fun x y : Y => sInf {r : ℝ | 0 < r ∧
      Relation.ReflTransGen (fun u v : Y => dist u v < r) x y}
    (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧
    (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) ∧
    (∀ x y, ρ x y ≤ dist x y) ∧
    (∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y) := by
  intro ρ
  let R (r : ℝ) (u v : Y) := dist u v < r
  let S (x y : Y) := {r : ℝ | 0 < r ∧ Relation.ReflTransGen (R r) x y}
  have bd (x y : Y) : BddBelow (S x y) := ⟨0,fun _ h => h.1.le⟩
  have one (x y : Y) {r : ℝ} (lt : dist x y < r) : r ∈ S x y :=
    ⟨dist_nonneg.trans_lt lt,.single lt⟩
  have ne (x y : Y) : (S x y).Nonempty := ⟨_,one x y (lt_add_one _)⟩
  have pos (x y : Y) : 0 ≤ ρ x y := le_csInf (ne x y) (fun _ h => h.1.le)
  have weak (x y : Y) : ρ x y ≤ dist x y :=
    le_of_forall_gt_imp_ge_of_dense fun _ hr => csInf_le (bd x y) (one _ _ hr)
  have self (x : Y) : ρ x x = 0 := le_antisymm ((weak x x).trans_eq (dist_self x)) (pos _ _)
  have path (x y : Y) (r : ℝ) (hr : ρ x y < r) : Relation.ReflTransGen (R r) x y := by
    obtain ⟨t,ht,e⟩ := exists_lt_of_csInf_lt (ne x y) hr
    exact Relation.ReflTransGen.mono (r := R t) (p := R r) (fun _ _ h => lt_trans h e) x y ht.2
  have sym (x y : Y) : ρ x y ≤ ρ y x := by
    apply le_csInf (ne y x)
    intro r hr
    apply csInf_le (bd x y)
    refine ⟨hr.1,?_⟩
    have h := hr.2
    clear hr
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.head (show dist b a < r by rwa [dist_comm])
  have tri (x y z : Y) : ρ x z ≤ max (ρ x y) (ρ y z) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
    exact csInf_le (bd x z) ⟨(pos _ _).trans_lt h1,(path x y r h1).trans (path y z r h2)⟩
  refine ⟨pos,self,fun x y => le_antisymm (sym _ _) (sym _ _),tri,weak,?_⟩
  intro f small u x y
  apply le_csInf (ne x y)
  intro r hr
  obtain ⟨rp,h⟩ := hr
  induction h with
  | refl => exact (small _ _).trans ((dist_self _).trans_le rp.le)
  | @tail a b _ hab ih => exact (u _ _ _).trans (max_le ih ((small a b).trans (le_of_lt hab)))

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace K]

lemma chainCoordinates (ρ : Y → Y → ℝ) (_pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z)) (s : ℝ) (hs : 0 < s) :
    ∃ (B : Type) (_ : MetricSpace B) (_ : CompleteSpace B) (_ : IsUltrametricDist B)
      (p : Y → B), DenseRange p ∧ ∀ x y, dist (p x) (p y) = max (ρ x y - s) 0 := by
  apply completeCoordinates (fun x y : Y => max (ρ x y - s) 0)
  · exact fun _ _ => le_max_right _ _
  · intro x
    simp [self,hs.le]
  · intro x y
    rw [symm x y]
  intro x y z
  rcases le_max_iff.mp (tri x y z) with e|e
  · exact le_max_of_le_left (max_le_max (sub_le_sub_right e _) le_rfl)
  exact le_max_of_le_right (max_le_max (sub_le_sub_right e _) le_rfl)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- The compact comparator automatically attains with every unbounded
test space, since every separation is infinite. -/
lemma atInfinity [CompactSpace X] [Nonempty X] [Nonempty Z]
    (hu : ¬ Bornology.IsBounded (univ : Set Z)) : AchievesDistance X Z := by
  let x₀ := Classical.arbitrary X
  let z₀ := Classical.arbitrary Z
  have il : Isometry (fun x : X => (x,z₀)) := Isometry.of_dist_eq (by
    intro x y
    simp [Prod.dist_eq,dist_nonneg])
  have ir : Isometry (fun z : Z => (x₀,z)) := Isometry.of_dist_eq (by
    intro x y
    simp [Prod.dist_eq,dist_nonneg])
  refine ⟨⟨X × Z,inferInstance,_,_,il,ir⟩,fun e => ?_⟩
  suffices separation e = ⊤ by rw [this]; exact le_top
  by_contra ne
  let r := (separation e).toReal + 1
  have hr : separation e < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt ne).mpr (lt_add_one _)
  let _ := e.metric
  choose f hf using (near e r hr).2
  obtain ⟨t,bd⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  apply hu
  refine Metric.isBounded_iff.mpr ⟨t + 2*r,fun x _ y _ => ?_⟩
  exact (cross e r _ _ _ _ (hf x) (hf y)).2.le.trans
    (add_le_add_left (bd (mem_univ _) (mem_univ _)) _)

set_option maxHeartbeats 800000 in
lemma unboundedCut [CompactSpace X] [Nonempty X]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (hu : ¬ Bornology.IsBounded (univ : Set Y))
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (x y : Y) (s : ℝ) (hs : 0 < s) (cut : ρ x y = s)
    (bdry : ∀ u v, s < dist u v → s < ρ u v ∧ dist u v ≤ ρ u v + s) : False := by
  classical
  have : Nonempty Y := ⟨x⟩
  let t := s/2
  have ht : 0 < t := half_pos hs
  have st : s = 2*t := by dsimp [t]; ring
  obtain ⟨B,mb,_,_,p,_,eq⟩ := chainCoordinates ρ pos self symm tri s hs
  let I := range p
  let b : I → B := Subtype.val
  let q : Y → I := rangeFactorization p
  have ni : Nonempty I := ⟨q x⟩
  obtain ⟨W,nw,mw,c,hc,_,cap,sep,gap,layer⟩ := makeBlock Y 1 one_pos t ht
  obtain ⟨mz,cz,inside,out⟩ := blocks b t (s+t) ht (by linarith) cap sep
  let _ : PseudoMetricSpace (I × W) := mz.toPseudoMetricSpace
  let _ : Bornology (I × W) := mz.toPseudoMetricSpace.toBornology
  have unbd : ¬ Bornology.IsBounded (univ : Set (I × W)) := by
    intro bd
    obtain ⟨u,hu'⟩ := Metric.isBounded_iff.mp bd
    let w := Classical.arbitrary W
    apply hu
    refine Metric.isBounded_iff.mpr ⟨max s (u+s),fun a _ d _ => ?_⟩
    by_cases small : dist a d ≤ s
    · exact le_max_of_le_left small
    obtain ⟨l,hb⟩ := bdry _ _ (not_le.mp small)
    have e := (le_max_left (ρ a d - s) 0).trans_eq (eq a d).symm
    by_cases h : q a = q d
    · have h' : p a = p d := congrArg b h
      rw [h',dist_self] at e
      exact le_max_of_le_left (by linarith)
    have h' := hu' (mem_univ (q a,w)) (mem_univ (q d,w))
    rw [out _ _ _ _ h] at h'
    change s + t + dist (p a) (p d) ≤ u at h'
    exact le_max_of_le_right (by linarith)
  have thick (δ : ℝ) (hd : 0 < δ) : ∃ ν : Y → W, Function.Injective ν ∧
      ∀ i : I, ∀ y w, w ≠ ν y → t-δ ≤ dist (i,ν y) (i,w) := by
    obtain ⟨ν,inj,h⟩ := layer δ hd
    exact ⟨ν,inj,fun i a v hv => by rw [inside]; exact h _ _ hv⟩
  have matchings (δ : ℝ) (hd : 0 < δ) : ∃ l : Y → I, Function.Surjective l ∧
      (∀ a d, l a = l d ↔ p a = p d) ∧ ∀ a, dist (p a) (b (l a)) < δ/2 :=
    ⟨q,rangeFactorization_surjective,fun _ _ => ⟨congrArg b,fun e => Subtype.ext e⟩,
      fun a => by change dist (p a) (p a) < δ/2; rw [dist_self]; positivity⟩
  obtain ⟨E,best⟩ := narrow p b s t ht st ρ weak eq bdry matchings
    (fun i u v => (inside i u v).trans_le (cap u v)) out thick (transfer _ (atInfinity unbd))
  obtain ⟨l,w,low,close⟩ := cloudLabels ρ weak tri b c s t ht st
    (fun i u v e => (inside i u v).trans_lt ((gap u v).mpr e)) out E best
  have h : l x = l y := by
    by_contra neq
    have diff : b (l x) ≠ b (l y) := fun e => neq (Subtype.ext e)
    have d := (sharpen ρ dom s hs l b low _ _ neq).trans_eq cut
    linarith [dist_pos.mpr diff]
  have same : c (w x) = c (w y) := by
    have := hc (w x)
    have := hc (w y)
    omega
  exact cut.ge.not_gt (close x y h same)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

lemma boundedCut [CompactSpace X] [Nonempty X] [Infinite Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (bd : Bornology.IsBounded (univ : Set Y))
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (s : ℝ) (hs : 0 < s) (above : ∀ ε : ℝ, 0 < ε → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < s+ε)
    (no : ∀ r : ℝ, 0 < r → r < s → ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)
    (bdry : ∀ u v, s < dist u v → s < ρ u v ∧ dist u v ≤ ρ u v + s) : False := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp bd
  let t := max D s
  have ht : 0 < t := lt_of_lt_of_le hs (le_max_right _ _)
  have st : s ≤ 2*t := by linarith [show s ≤ t from le_max_right _ _]
  have cap (x y : Y) : dist x y ≤ t :=
    (hD (mem_univ x) (mem_univ y)).trans (le_max_left _ _)
  obtain ⟨B,mb,cb,ub,p,dp,eq⟩ := chainCoordinates ρ pos self symm tri s hs
  have : CompactSpace B := compactCoordinates p s dp ρ eq above
  exact boundedContradiction transfer p s t hs ht st cap dp ρ weak tri dom eq bdry
    (criticalPacking transfer ρ pos self symm tri weak dom s t hs ht cap no)

lemma compactIfUltra [CompactSpace X] [Nonempty X] [CompleteSpace Y] [IsUltrametricDist Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y := by
  classical
  by_contra nc
  have inf : Infinite Y := by
    by_contra! fin
    exact nc (by infer_instance)
  let ρ := fun x y : Y => dist x y
  have pos (x y : Y) : 0 ≤ ρ x y := dist_nonneg
  have self (x : Y) : ρ x x = 0 := dist_self x
  have symm (x y : Y) : ρ x y = ρ y x := dist_comm x y
  have tri (x y z : Y) : ρ x z ≤ max (ρ x y) (ρ y z) :=
    IsUltrametricDist.dist_triangle_max x y z
  have weak (x y : Y) : ρ x y ≤ dist x y := le_rfl
  have dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y :=
    fun _ h _ => h
  by_cases h : Bornology.IsBounded (univ : Set Y)
  · obtain ⟨D,bd⟩ := Metric.isBounded_iff.mp h
    let t := max D 1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have cap (x y : Y) : ρ x y ≤ t :=
      (bd (mem_univ x) (mem_univ y)).trans (le_max_left _ _)
    have no : ¬ (∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r) := by
      intro cover
      apply nc
      apply isCompact_univ_iff.mp
      apply TotallyBounded.isCompact_of_isClosed _ isClosed_univ
      apply Metric.totallyBounded_iff.mpr
      intro r hr
      obtain ⟨f,hf,hf'⟩ := cover r hr
      refine ⟨f,hf,fun x _ => Set.mem_iUnion₂.mpr ?_⟩
      obtain ⟨y,hy,hxy⟩ := hf' x
      exact ⟨y,hy,mem_ball.mpr hxy⟩
    obtain ⟨s,hs,above,below⟩ := criticalScale ρ no t ht cap
    exact boundedCut transfer h ρ pos self symm tri weak dom s hs above below
      (fun _ _ e => ⟨e,le_add_of_nonneg_right hs.le⟩)
  obtain ⟨x,y,ne⟩ := exists_pair_ne Y
  have hs : 0 < ρ x y := dist_pos.mpr ne
  exact unboundedCut transfer h ρ pos self symm tri weak dom x y _ hs rfl
    (fun _ _ e => ⟨e,le_add_of_nonneg_right hs.le⟩)

/-- MO 434611 holds for every complete ultrametric Y and every compact X,
including the empty comparator. -/
lemma ultrametricCase [CompactSpace X] [CompleteSpace Y] [IsUltrametricDist Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
      AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y := by
  rcases isEmpty_or_nonempty X with emp | ne
  · apply compactIfUltra (X := Unit)
    intro Z _ _ _ _
    exact transfer Z (emptyAttains X Z)
  exact compactIfUltra (X := X) (fun Z _ _ _ => transfer Z)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- Choose a separated net, giving priority to points within h of
a center. A point then stays at least h away from all other centers. -/
lemma palette (h : ℝ) (hp : 0 < h)
    (no : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, dist x y < 3*h) :
    ∃ (A : Type) (_ : Infinite A) (c : Y → A) (v : A → Y), (∀ a, c (v a) = a) ∧
      (∀ x, dist x (v (c x)) < 3*h) ∧ ∀ x a, c x ≠ a → h ≤ dist x (v a) := by
  classical
  let R := fun x y : Y => 3*h ≤ dist x y
  obtain ⟨s,ms⟩ := zorn_subset {s : Set Y | s.Pairwise R} (by
    intro C sub ch
    exact ⟨⋃₀ C,(Set.pairwise_sUnion ch.directedOn).mpr (fun _ a => sub a),
      fun _ a => Set.subset_sUnion_of_mem a⟩)
  have sep : s.Pairwise R := ms.prop
  have cover (x : Y) : ∃ y ∈ s, dist x y < 3*h := by
    by_contra! hn
    have m : (insert x s).Pairwise R := Set.pairwise_insert.mpr ⟨sep,fun y hy _ =>
      ⟨hn y hy,by unfold R; rw [dist_comm]; exact hn y hy⟩⟩
    have e := ms.eq_of_ge m (subset_insert _ _)
    have hx : x ∈ s := e ▸ mem_insert x s
    have g := hn x hx
    rw [dist_self] at g
    linarith
  have inf : Infinite s := Set.infinite_coe_iff.mpr (fun fin => no ⟨s,fin,cover⟩)
  have hit (x : Y) : ∃ i : s, dist x i.val < 3*h ∧ ∀ j : s, dist x j.val < h → i = j := by
    by_cases ex : ∃ j : s, dist x j.val < h
    · obtain ⟨i,hi⟩ := ex
      refine ⟨i,by linarith,?_⟩
      intro j hj
      by_contra ne
      have a : 3*h ≤ dist i.val j.val := sep i.property j.property (fun e => ne (Subtype.ext e))
      linarith [dist_triangle_left i.val j.val x]
    obtain ⟨y,hy,d⟩ := cover x
    exact ⟨⟨y,hy⟩,d,fun j hj => (ex ⟨j,hj⟩).elim⟩
  choose c hc closest using hit
  exact ⟨s,inf,c,Subtype.val,fun a => closest _ _ (by rwa [dist_self]),
    hc,fun x a ne => not_lt.mp (fun e => ne (closest x a e))⟩

set_option maxHeartbeats 700000 in
/-- A pair of distinct colors near one point forces all sufficiently
close partners to have the same index. This makes the remaining positive
gap uniform at that point, even for an infinite palette. -/
lemma sync {A : Type} (q : Z → A) (sq : Function.Surjective q) (idx : Z → ℕ) (t h : ℝ)
    (hp : 0 < h) (δ : ℕ → ℝ) (small : ∀ n, 0 < δ n)
    (same : ∀ z w, q z = q w → dist z w ≤ t)
    (apart : ∀ z w, q z ≠ q w → t + δ (idx z) ≤ dist z w)
    (diff : ∀ z w, q z ≠ q w → idx z ≠ idx w → t+h ≤ dist z w)
    (E : CommonEmbedding Y Z) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r) :
    ∃ l : Y → A, Function.Surjective l ∧ IsLocallyConstant l ∧
      ∀ x y, l x = l y → dist x y ≤ 2*t := by
  classical
  let _ := E.metric
  let atZ (x : Y) (z : Z) := dist (E.left x) (E.right z)
  have pair (x : Y) (z w : Z) : dist z w ≤ atZ x z + atZ x w := by
    rw [← E.right_isometry.dist_eq]
    exact dist_triangle_left _ _ _
  have neighborhood (x : Y) : ∃ a : A, ∃ r : ℝ, t < 2*r ∧ ∀ z, atZ x z < r → q z = a := by
    let R := (t+h)/2
    have lp : t < 2*R := by dsimp [R]; linarith
    obtain ⟨z,hz⟩ := (near E _ (best _ lp)).1 x
    change atZ x z < R at hz
    by_cases all : ∀ w, atZ x w < R → q w = q z
    · exact ⟨q z,R,lp,all⟩
    push Not at all
    obtain ⟨w,hw,ne⟩ := all
    have step (u v : Z) (hu : atZ x u < R) (hv : atZ x v < R) (neq : q u ≠ q v) :
        idx u = idx v := by
      by_contra no
      have g := diff _ _ neq no
      dsimp [R] at hu hv
      linarith [pair x u v]
    have fix (u : Z) (hu : atZ x u < R) : idx u = idx z := by
      by_cases e : q u = q z
      · exact (step u w hu hw (by rwa [e,ne_comm])).trans (step w z hw hz ne)
      exact step u z hu hz e
    let r := min R ((t + δ (idx z))/2)
    have lp' : t < 2*r := by
      have : t/2 < r := lt_min (by linarith) (by linarith [small (idx z)])
      linarith
    obtain ⟨u,hu⟩ := (near E _ (best _ lp')).1 x
    change atZ x u < r at hu
    refine ⟨q u,r,lp',?_⟩
    intro v hv
    by_contra bad
    have b := apart _ _ bad
    rw [fix v (hv.trans_le (min_le_left _ _))] at b
    linarith [pair x v u,show r ≤ (t + δ (idx z))/2 from min_le_right _ _]
  choose l r hr good using neighborhood
  have partners (x : Y) (R : ℝ) (hR : t < 2*R) : ∃ z, atZ x z < R ∧ q z = l x := by
    have hh : t/2 < min R (r x) := lt_min (by linarith) (by linarith [hr x])
    obtain ⟨z,hz⟩ := (near E (min R (r x)) (best _ (by linarith))).1 x
    exact ⟨z,(lt_min_iff.mp hz).1,good _ _ (lt_min_iff.mp hz).2⟩
  refine ⟨l,?_,?_,?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := sq a
    let R := (t + δ (idx z))/2
    have hR : t < 2*R := by dsimp [R]; linarith [small (idx z)]
    obtain ⟨x,hx⟩ := (near E _ (best _ hR)).2 z
    obtain ⟨w,hw,e⟩ := partners x R hR
    refine ⟨x,?_⟩
    rw [← e]
    by_contra ne
    change atZ x z < R at hx
    dsimp [R] at hx hw
    linarith [pair x z w,apart z w (Ne.symm ne)]
  · apply (IsLocallyConstant.iff_eventually_eq l).mpr
    intro x
    let R := (r x+t/2)/2
    have hR : t < 2*R := by dsimp [R]; linarith [hr x]
    have hR' : 0 < r x-R := by dsimp [R]; linarith [hr x]
    filter_upwards [Metric.ball_mem_nhds x hR'] with y hy
    obtain ⟨z,hz,e⟩ := partners y R hR
    rw [← e]
    apply good
    have g := dist_triangle (E.left x) (E.left y) (E.right z)
    rw [E.left_isometry.dist_eq,dist_comm x y] at g
    dsimp only [atZ] at hz ⊢
    linarith [mem_ball.mp hy]
  intro x y eq
  by_contra! fail
  let R := dist x y/4
  have hR : t < 2*R := by dsimp [R]; linarith
  obtain ⟨z,hz,ez⟩ := partners x R hR
  obtain ⟨w,hw,ew⟩ := partners y R hR
  have g := (cross E R x y z w hz hw).1
  dsimp [R] at g
  linarith [same z w (by rw [ez,ew,eq])]

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 2200000 in
/-- Use a different height for every layer. The palette may be infinite,
so an infinite separated family can use distinct indices in place of
additional marker points. -/
lemma colorTest [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (h t : ℝ) (hp : 0 < h) (ht : 6*h ≤ t)
    (no : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, dist x y < 3*h)
    (cases : ¬ Bornology.IsBounded (univ : Set Y) ∨
      ((∀ x y : X, dist x y ≤ t) ∧ ∀ x y : Y, dist x y ≤ t)) :
    ∃ (A : Type) (_ : Infinite A) (l : Y → A), Function.Surjective l ∧
      IsLocallyConstant l ∧ ∀ x y, l x = l y → dist x y ≤ 2*t := by
  classical
  have tp : 0 < t := by linarith
  obtain ⟨A,inf,c,v,hv,nearby,off⟩ := palette h hp no
  let δ (n : ℕ) := 1/((n : ℝ)+1)*h
  have dp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have du (n : ℕ) : δ n ≤ h := by
    have hh : 1/((n : ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    exact mul_le_of_le_one_left hp.le hh
  let Z := Y × ℕ
  let q (z : Z) := c z.1
  let idx (z : Z) := z.2
  let D (z w : Z) := if q z = q w then t else
    if idx z = idx w then t + δ (idx z) else t+h
  let d (z w : Z) := if z = w then 0 else max (dist z.1 w.1) (D z w)
  have sym (z w : Z) : D z w = D w z := by
    by_cases hq : q z = q w
    · simp [D,hq]
    by_cases hi : idx z = idx w
    · simp [D,hq,Ne.symm hq,hi]
    simp [D,hq,Ne.symm hq,hi,Ne.symm hi]
  have upper (z w : Z) : D z w ≤ t+h := by
    unfold D
    split_ifs <;> linarith [du (idx z)]
  have lower (z w : Z) (ne : z ≠ w) : t ≤ d z w := by
    unfold d
    rw [if_neg ne]
    apply le_max_of_le_right
    unfold D
    split_ifs <;> linarith [dp (idx z)]
  have orig (z w : Z) : dist z.1 w.1 ≤ d z w := by
    unfold d
    by_cases e : z = w
    · simp [e]
    rw [if_neg e]
    exact le_max_left _ _
  have tri (x y z : Z) : d x z ≤ d x y + d y z := by
    by_cases e : x = z
    · have g := (dist_nonneg.trans (orig x y)).trans (le_add_of_nonneg_right
        (dist_nonneg.trans (orig y z)))
      simpa only [show d x z = 0 from if_pos e] using g
    by_cases a : x = y
    · simp [a,d]
    by_cases b : y = z
    · simp [b,d]
    change (if x = z then (0 : ℝ) else max (dist x.1 z.1) (D x z)) ≤ d x y + d y z
    rw [if_neg e]
    apply max_le
    · exact (dist_triangle _ y.1 _).trans (add_le_add (orig x y) (orig y z))
    exact (upper _ _).trans (by linarith [lower _ _ a,lower _ _ b])
  let mz : MetricSpace Z := {
    dist := d
    dist_self := fun z => if_pos rfl
    dist_comm := fun z w => by simp only [d,@eq_comm _ z w,dist_comm z.1 w.1,sym z w]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {z w} e => by
      by_contra ne
      linarith [lower _ _ ne] }
  let _ : PseudoMetricSpace Z := mz.toPseudoMetricSpace
  let _ : Bornology Z := mz.toPseudoMetricSpace.toBornology
  let _ : UniformSpace Z := mz.toPseudoMetricSpace.toUniformSpace
  have cz : CompleteSpace Z := uniformlyDiscrete tp lower
  have ax : AchievesDistance X Z := by
    rcases cases with unbd | ⟨bx,by'⟩
    · apply atInfinity
      intro b
      obtain ⟨M,bd⟩ := Metric.isBounded_iff.mp b
      apply unbd
      exact Metric.isBounded_iff.mpr ⟨M,fun x _ y _ =>
        (orig (x,0) (y,0)).trans (bd (mem_univ _) (mem_univ _))⟩
    have cap (z w : Z) : d z w ≤ t+h := by
      unfold d
      split
      · linarith
      exact max_le (by linarith [by' z.1 w.1]) (upper z w)
    let f := Infinite.natEmbedding A
    let u (n : ℕ) : Z := (v (f n),n)
    have pack (i j : ℕ) (ne : i ≠ j) : t+h ≤ d (u i) (u j) := by
      have qne : q (u i) ≠ q (u j) := by
        change c (v (f i)) ≠ c (v (f j))
        rw [hv,hv]
        exact fun e => ne (f.injective e)
      have ine : idx (u i) ≠ idx (u j) := ne
      unfold d D
      rw [if_neg (mt (congrArg idx) ine),if_neg qne,if_neg ine]
      exact le_max_right _ _
    obtain ⟨E,hE⟩ := upperDense (P := X × Z) Prod.fst Prod.snd
      (Function.Surjective.denseRange (fun x => ⟨(x,Classical.arbitrary Z),rfl⟩))
      (fun z => ⟨(Classical.arbitrary X,z),rfl⟩) ((t+h)/2) (by linarith) (by
        intro x y
        have g : dist x.2 y.2 ≤ t+h := cap x.2 y.2
        have k : 0 ≤ dist x.2 y.2 := dist_nonneg
        rw [abs_le]
        constructor <;> linarith [bx x.1 y.1,dist_nonneg (x := x.1) (y := y.1)])
    refine ⟨E,fun F => hE.trans ?_⟩
    by_contra! fail
    obtain ⟨r,hr1,hr2⟩ := exists_between fail
    have fin : r ≠ ⊤ := ne_top_of_lt hr2
    have le := packing F r.toReal (t+h) (by rwa [ENNReal.ofReal_toReal fin])
      (fun s hs => ⟨u,fun i j e => hs.le.trans (pack _ _ e)⟩)
    linarith [ENNReal.toReal_lt_of_lt_ofReal hr2]
  have oy : ∃ E : CommonEmbedding Y Z, ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r := by
    apply optimalLimit t tp _ (transfer _ ax)
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < ε/h by positivity)
    have small : δ n < ε := (lt_div_iff₀ hp).mp hn
    let f (z : Z) := if idx z = n then z.1 else v (q z)
    have sf : Function.Surjective f := fun y => ⟨(y,n),if_pos rfl⟩
    have close (z : Z) : dist (f z) z.1 < 3*h := by
      unfold f
      split
      · rw [dist_self]; linarith
      rw [dist_comm]
      exact nearby _
    have col (z : Z) : c (f z) = q z := by
      unfold f
      split
      · rfl
      exact hv _
    have tab (z w : Z) : D z w ≤ dist (f z) (f w) + t + ε := by
      by_cases e : q z = q w
      · rw [show D z w = t from if_pos e]; linarith [dist_nonneg (x := f z) (y := f w)]
      by_cases a : idx z = n
      · by_cases b : idx w = n
        · unfold D
          rw [if_neg e,if_pos (a.trans b.symm),a]
          linarith [dist_nonneg (x := f z) (y := f w)]
        have g := off (f z) (q w) (by rwa [col])
        have u : f w = v (q w) := if_neg b
        rw [← u] at g
        linarith [upper z w]
      have g := off (f w) (q z) (by rw [col]; exact Ne.symm e)
      have u : f z = v (q z) := if_neg a
      rw [← u,dist_comm] at g
      linarith [upper z w]
    refine ⟨Z,inferInstance,f,id,sf,Function.surjective_id,?_⟩
    intro z w
    change |dist (f z) (f w) - d z w| ≤ t+ε
    rw [abs_le]
    constructor
    · have g := dist_triangle4 z.1 (f z) (f w) w.1
      rw [dist_comm z.1 (f z)] at g
      have ub : d z w ≤ dist (f z) (f w) + t + ε := by
        unfold d
        split
        · linarith [dist_nonneg (x := f z) (y := f w)]
        exact max_le (by linarith [close z,close w]) (tab z w)
      linarith
    have g := dist_triangle4 (f z) z.1 w.1 (f w)
    rw [dist_comm w.1 (f w)] at g
    linarith [close z,close w,orig z w]
  obtain ⟨E,best⟩ := oy
  have sq : Function.Surjective q := fun a => ⟨(v a,0),hv _⟩
  refine ⟨A,inf,sync q sq idx t h hp δ dp ?_ ?_ ?_ E best⟩
  · intro z w e
    change d z w ≤ t
    unfold d
    split
    · exact tp.le
    unfold D
    rw [if_pos e]
    apply max_le _ le_rfl
    have hz : dist z.1 (v (q z)) < 3*h := nearby _
    have hw : dist w.1 (v (q w)) < 3*h := nearby _
    rw [e] at hz
    linarith [dist_triangle_right z.1 w.1 (v (q w))]
  · intro z w e
    change _ ≤ d z w
    unfold d D
    rw [if_neg (mt (congrArg q) e),if_neg e]
    apply le_max_of_le_right
    split
    · exact le_rfl
    linarith [du (idx z)]
  intro z w e ne
  change _ ≤ d z w
  unfold d D
  rw [if_neg (mt (congrArg q) e),if_neg e,if_neg ne]
  exact le_max_right _ _

/-- An unbounded counterexample would admit partitions into open
sets of arbitrarily small diameter. -/
lemma finePartitions [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (unbd : ¬ Bornology.IsBounded (univ : Set Y)) :
    ∀ ε : ℝ, 0 < ε → ∃ (A : Type) (_ : Infinite A) (l : Y → A),
      Function.Surjective l ∧ IsLocallyConstant l ∧ ∀ x y, l x = l y → dist x y < ε := by
  intro ε ep
  let h := ε/24
  have hp : 0 < h := by unfold h; positivity
  have no : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, dist x y < 3*h := by
    rintro ⟨f,hf,hit⟩
    obtain ⟨D,hd⟩ := Metric.isBounded_iff.mp hf.isBounded
    apply unbd
    refine Metric.isBounded_iff.mpr ⟨D+6*h,fun x _ y _ => ?_⟩
    obtain ⟨a,ha,xa⟩ := hit x
    obtain ⟨b,hb,yb⟩ := hit y
    rw [dist_comm] at yb
    linarith [hd ha hb,dist_triangle4 x a b y]
  obtain ⟨A,inf,l,sl,loc,b⟩ := colorTest transfer h (6*h) hp le_rfl no (.inl unbd)
  exact ⟨A,inf,l,sl,loc,fun x y e => (b _ _ e).trans_lt (by dsimp [h]; linarith)⟩

lemma infinitePartition [CompactSpace X] [Nonempty X] [CompleteSpace Y] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (bd : Bornology.IsBounded (univ : Set Y)) (nc : ¬ CompactSpace Y) :
    ∃ (A : Type) (_ : Infinite A) (l : Y → A), Function.Surjective l ∧ IsLocallyConstant l := by
  have fail : ¬ TotallyBounded (univ : Set Y) :=
    fun tb => nc (isCompact_univ_iff.mp (tb.isCompact_of_isClosed isClosed_univ))
  rw [Metric.totallyBounded_iff] at fail
  push Not at fail
  obtain ⟨r,rp,no⟩ := fail
  let h := r/3
  have hp : 0 < h := by unfold h; positivity
  have miss : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, dist x y < 3*h := by
    rintro ⟨f,hf,hit⟩
    apply no f hf
    intro x _
    obtain ⟨y,hy,hxy⟩ := hit x
    dsimp [h] at hxy
    exact mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr (by linarith)⟩
  obtain ⟨Dx,bx⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  obtain ⟨Dy,by'⟩ := Metric.isBounded_iff.mp bd
  let t := max (6*h) (max Dx Dy)
  have caps : (∀ x y : X, dist x y ≤ t) ∧ ∀ x y : Y, dist x y ≤ t :=
    ⟨fun x y => (bx (mem_univ x) (mem_univ y)).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
     fun x y => (by' (mem_univ x) (mem_univ y)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨A,inf,l,sl,loc,_⟩ := colorTest transfer h t hp (le_max_left _ _) miss (.inr caps)
  exact ⟨A,inf,l,sl,loc⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 600000 in
/-- With a sufficiently large additive constant, arbitrary symmetric
lower bounds on the partner distances can be imposed simultaneously.
An infinite family at the maximum certifies the compact side. -/
lemma tableTest [CompactSpace X] [Nonempty X] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    {A : Type} [Nonempty A] (C : A → A → ℝ) (t h : ℝ) (hp : 0 < h) (ht : h ≤ t)
    (sym : ∀ z w, C z w = C w z) (hb : ∀ z w, 0 ≤ C z w ∧ C z w ≤ h)
    (big : ∃ f : ℕ → A, Function.Injective f ∧ ∀ i j, i ≠ j → C (f i) (f j) = h)
    (bx : ∀ x y : X, dist x y ≤ t) (by' : ∀ x y : Y, dist x y ≤ t)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ R : Y → A → Prop,
      (∀ y, ∃ z, R y z) ∧ (∀ z, ∃ y, R y z) ∧
      ∀ x y z w, R x z → R y w → z ≠ w → C z w ≤ dist x y + ε) :
    ∃ _ : MetricSpace A, (∀ z w, z ≠ w → dist z w = t + C z w) ∧
      ∃ E : CommonEmbedding Y A, ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r := by
  classical
  have tp := hp.trans_le ht
  let d (z w : A) := if z = w then 0 else t + C z w
  have low (z w) (ne : z ≠ w) : t ≤ d z w := by
    unfold d
    rw [if_neg ne]
    linarith [(hb z w).1]
  have cap (z w) : d z w ≤ t+h := by
    unfold d
    split <;> linarith [(hb z w).2]
  have tri (x y z) : d x z ≤ d x y + d y z := by
    by_cases a : x = y
    · simp [a,d]
    by_cases b : y = z
    · simp [b,d]
    linarith [cap x z,low _ _ a,low _ _ b]
  let mz : MetricSpace A := {
    dist := d
    dist_self := fun _ => if_pos rfl
    dist_comm := fun z w => by simp only [d,@eq_comm _ z w,sym z w]
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {z w} e => by
      by_contra ne
      linarith [low _ _ ne] }
  have cz : CompleteSpace A := uniformlyDiscrete tp low
  have form (z w : A) (ne : z ≠ w) : dist z w = t + C z w := if_neg ne
  have ax : AchievesDistance X A := by
    obtain ⟨f,inj,hh⟩ := big
    have pack (i j : ℕ) (ne : i ≠ j) : t+h ≤ dist (f i) (f j) := by
      rw [form _ _ (fun e => ne (inj e)),hh i j ne]
    obtain ⟨E,hE⟩ := upperDense (P := X × A) Prod.fst Prod.snd
      (Function.Surjective.denseRange (fun x => ⟨(x,Classical.arbitrary A),rfl⟩))
      (fun z => ⟨(Classical.arbitrary X,z),rfl⟩) ((t+h)/2) (by linarith) (by
        intro x y
        have g : dist x.2 y.2 ≤ t+h := cap x.2 y.2
        have k : 0 ≤ dist x.2 y.2 := dist_nonneg
        rw [abs_le]
        constructor <;> linarith [bx x.1 y.1,dist_nonneg (x := x.1) (y := y.1)])
    refine ⟨E,fun F => hE.trans ?_⟩
    by_contra! fail
    obtain ⟨r,hr1,hr2⟩ := exists_between fail
    have fin : r ≠ ⊤ := ne_top_of_lt hr2
    have le := packing F r.toReal (t+h) (by rwa [ENNReal.ofReal_toReal fin])
      (fun s hs => ⟨f,fun i j e => hs.le.trans (pack _ _ e)⟩)
    linarith [ENNReal.toReal_lt_of_lt_ofReal hr2]
  refine ⟨mz,form,optimalLimit t tp ?_ (transfer _ ax)⟩
  intro ε ep
  obtain ⟨R,sx,sz,sl⟩ := approx ε ep
  let B := {p : Y × A // R p.1 p.2}
  have sb (x : Y) : ∃ i : B, i.val.1 = x := by
    obtain ⟨z,hz⟩ := sx x
    exact ⟨⟨(x,z),hz⟩,rfl⟩
  obtain ⟨u,hu⟩ := sb (Classical.arbitrary Y)
  refine ⟨B,⟨u⟩,fun b => b.val.1,fun b => b.val.2,sb,?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := sz z
    exact ⟨⟨(x,z),hx⟩,rfl⟩
  rintro ⟨⟨x,z⟩,hz⟩ ⟨⟨y,w⟩,hw⟩
  dsimp only
  rw [abs_le]
  constructor
  · by_cases ne : z = w
    · rw [ne,dist_self]
      linarith [dist_nonneg (x := x) (y := y)]
    rw [form _ _ ne]
    linarith [sl x y z w hz hw ne]
  linarith [dist_nonneg (x := z) (y := w),by' x y]

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable [CompactSpace K] [IsUltrametricDist K]

set_option maxHeartbeats 600000 in
/-- Even without a positive block gap, each finite resolution of
the compact coordinates gives a persistent permutation. -/
lemma reflectScale (p : Y → K) (b : Z → K) (dp : DenseRange p)
    (sb : Function.Surjective b)
    (ρ : Y → Y → ℝ) (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = ρ x y)
    (t h : ℝ) (low : ∀ z w, z ≠ w → t + min (dist (b z) (b w)) h ≤ dist z w)
    (E : CommonEmbedding Y Z) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r)
    (a : ℝ) (ha : 0 < a) (ah : a ≤ h) :
    letI := E.metric
    ∀ (x y : Y) (z w : Z), dist (E.left x) (E.right z) < (t+a)/2 →
      dist (E.left y) (E.right w) < (t+a)/2 →
      (dist (p x) (p y) < a ↔ dist (b z) (b w) < a) := by
  classical
  let _ := E.metric
  obtain ⟨J,fj,π,sπ,op,res⟩ := partitionAt (K := K) a ha
  let R := (t+a)/2
  have small : t < 2*R := by dsimp [R]; linarith
  choose v hv using (near E R (best R small)).1
  let l (x : Y) := π (b (v x))
  have far (z w : Z) (d : π (b z) ≠ π (b w)) : t+a ≤ dist z w := by
    have ne : z ≠ w := fun e => d (by rw [e])
    have aw : a ≤ dist (b z) (b w) := not_lt.mp (mt (res _ _).mpr d)
    exact le_trans (add_le_add_right (le_min aw ah) _) (low _ _ ne)
  have fix (x z) (e : dist (E.left x) (E.right z) < R) : l x = π (b z) := by
    by_contra n
    have h' := (cross E R _ _ _ _ (hv x) e).2
    rw [dist_self] at h'
    dsimp only [R] at h'
    linarith [far _ _ n]
  have sl : Function.Surjective l := by
    intro j
    obtain ⟨z,rfl⟩ := (sπ.comp sb) j
    obtain ⟨x,hx⟩ := (near E _ (best _ small)).2 z
    exact ⟨x,fix x z hx⟩
  have gap (x y) (ne : l x ≠ l y) : a ≤ dist x y := by
    by_contra! e
    obtain ⟨r,lo,hi⟩ := exists_between
      (show t/2 < min R ((t+a-dist x y)/2) by apply lt_min <;> linarith)
    obtain ⟨rR,rd⟩ := lt_min_iff.mp hi
    have arr := (near E r (best r (by linarith))).1
    obtain ⟨z,hz⟩ := arr x
    obtain ⟨w,hw⟩ := arr y
    rw [fix _ _ (hz.trans rR),fix _ _ (hw.trans rR)] at ne
    linarith [far z w ne,(cross E r x y z w hz hw).2]
  have u : IsUltrametricDist Unit := ⟨fun x y z => by cases x; cases y; cases z; simp⟩
  have gap' := sharpen ρ dom a ha l (fun _ => ()) (fun x y ne => by
    simpa only [dist_self,add_zero] using gap _ _ ne)
  have fwd (x y : Y) (same : π (p x) = π (p y)) : l x = l y := by
    by_contra ne
    have g := gap' _ _ ne
    simp only [dist_self,add_zero] at g
    have ht := (res _ _).mp same
    rw [eq] at ht
    exact ht.not_ge g
  choose r hr using denseHits dp π sπ op
  let F := fun j => l (r j)
  have through (x) : F (π (p x)) = l x := fwd _ _ (hr _)
  have onto : Function.Surjective F := by
    intro j
    obtain ⟨x,rfl⟩ := sl j
    exact ⟨_,through x⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  intro x y z w hx hy
  rw [← res,← res,← fix _ _ hx,← fix _ _ hy,← through x,← through y]
  exact inj.eq_iff.symm

lemma isolatedPartners (p : Y → K) (b : Z → K) (dp : DenseRange p)
    (sb : Function.Surjective b)
    (ρ : Y → Y → ℝ) (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = ρ x y)
    (t h : ℝ) (hp : 0 < h) (low : ∀ z w, z ≠ w → t + min (dist (b z) (b w)) h ≤ dist z w)
    (E : CommonEmbedding Y Z) (best : ∀ r : ℝ, t < 2*r → separation E < ENNReal.ofReal r)
    (x : Y) (iso : IsOpen {p x}) :
    letI := E.metric
    ∃ z : Z, IsOpen {b z} ∧ dist (E.left x) (E.right z) < (t+h)/2 := by
  let _ := E.metric
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_singleton_iff.mp iso
  let a := min r h
  have ap : 0 < a := lt_min rp hp
  have ar : a ≤ r := min_le_left _ _
  have ah : a ≤ h := min_le_right _ _
  obtain ⟨z,hz⟩ := (near E ((t+a)/2) (best _ (by linarith))).1 x
  have atA := reflectScale p b dp sb ρ dom eq t h low E best a ap ah
  refine ⟨z,Metric.isOpen_singleton_iff.mpr ⟨a,ap,?_⟩,by linarith⟩
  intro k hk
  by_contra ne
  let d := dist k (b z)
  have dj : 0 < d := dist_pos.mpr ne
  have da : d < a := hk
  have n := (near E ((t+d)/2) (best _ (by linarith))).2
  obtain ⟨w,hw⟩ := sb k
  obtain ⟨u,hu⟩ := n w
  obtain ⟨v,hv⟩ := n z
  have dv : dist (p v) (p x) < a := (atA _ _ _ _ (by linarith : dist (E.left v) (E.right z) < (t+a)/2) hz).mpr
    (by rw [dist_self]; exact ap)
  have du : dist (p u) (p x) < a := (atA _ _ _ _ (by linarith : dist (E.left u) (E.right w) < (t+a)/2) hz).mpr
    (by rwa [hw])
  have q := (reflectScale p b dp sb ρ dom eq t h low E best d dj (da.le.trans ah) u v w z hu hv).mp
    (by rw [hr _ (du.trans_le ar),hr _ (dv.trans_le ar),dist_self]; exact dj)
  rw [hw] at q
  exact lt_irrefl d q

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

/-- A uniformly separated sequence eventually avoids a smaller
neighborhood of any totally bounded set. -/
lemma avoids (u : ℕ → Y) (h : ℝ) (hp : 0 < h)
    (sep : ∀ i j, i ≠ j → 4*h ≤ dist (u i) (u j)) {S : Set Y} (tb : TotallyBounded S) :
    ∀ᶠ i in atTop, ∀ x ∈ S, h ≤ dist x (u i) := by
  obtain ⟨f,hf,cover⟩ := Metric.totallyBounded_iff.mp tb h hp
  have escape : ∀ᶠ i in atTop, ∀ y ∈ f, 2*h ≤ dist y (u i) := by
    apply (Filter.eventually_all_finite hf).mpr
    intro y _
    by_cases e : ∃ j, dist y (u j) < 2*h
    · obtain ⟨j,hj⟩ := e
      filter_upwards [Filter.eventually_gt_atTop j] with i hi
      linarith [dist_triangle_left (u i) (u j) y,sep i j hi.ne']
    exact Eventually.of_forall (fun i => not_lt.mp (fun g => e ⟨i,g⟩))
  filter_upwards [escape] with i hi
  intro x hx
  obtain ⟨y,hy,xy⟩ := mem_iUnion₂.mp (cover hx)
  linarith [dist_triangle_left y (u i) x,hi y hy,mem_ball.mp xy]

lemma separatedAtInfinity [CompleteSpace Y] (nc : ¬ CompactSpace Y) :
    ∃ h : ℝ, 0 < h ∧ ∃ u : ℕ → Y, ∀ i j, i ≠ j → 4*h ≤ dist (u i) (u j) := by
  have fail : ¬ TotallyBounded (univ : Set Y) :=
    fun tb => nc (isCompact_univ_iff.mp (tb.isCompact_of_isClosed isClosed_univ))
  rw [Metric.totallyBounded_iff] at fail
  push Not at fail
  obtain ⟨r,rp,no⟩ := fail
  let a := r/3
  have ap : 0 < a := by unfold a; positivity
  have miss : ¬ ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, dist x y < 3*a := by
    rintro ⟨f,hf,hit⟩
    apply no f hf
    intro x _
    obtain ⟨y,hy,hxy⟩ := hit x
    dsimp [a] at hxy
    exact mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr (by linarith)⟩
  obtain ⟨A,inf,c,v,hv,_,off⟩ := palette a ap miss
  let f := Infinite.natEmbedding A
  refine ⟨a/4,by positivity,v ∘ f,?_⟩
  intro i j ne
  have e : c (v (f i)) ≠ f j := by
    rw [hv]
    exact fun z => ne (f.injective z)
  exact le_trans (by linarith : 4*(a/4) ≤ a) (off _ _ e)

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable [CompactSpace K]

lemma awayFromLimits (p : Y → K)
    (fib : ∀ k, IsOpen {k} → TotallyBounded {x | p x = k})
    (ε : ℝ) (ep : 0 < ε) :
    TotallyBounded {x | ∀ k : K, dist (p x) k < ε → IsOpen {k}} := by
  classical
  let S := {l : K | ∀ k : K, dist l k < ε → IsOpen {k}}
  have c : IsClosed S := by
    rw [← isOpen_compl_iff]
    apply Metric.isOpen_iff.mpr
    intro l hl
    change ¬ ∀ k : K, dist l k < ε → IsOpen {k} at hl
    push Not at hl
    obtain ⟨k,d,bad⟩ := hl
    refine ⟨ε-dist l k,by linarith,?_⟩
    intro u hu
    exact fun h => bad (h k (by linarith [dist_triangle u l k,mem_ball.mp hu]))
  have iso (k) (hk : k ∈ S) : IsOpen {k} := hk k (by rwa [dist_self])
  have fs : S.Finite := c.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun k hk => ⟨{k},iso k hk,Set.singleton_inter_of_mem hk⟩)
  have tb : TotallyBounded (⋃ k ∈ S, {x | p x = k}) :=
    (totallyBounded_biUnion fs).mpr (fun k hk => fib k (iso k hk))
  exact tb.subset fun x hx => mem_iUnion₂.mpr ⟨p x,hx,rfl⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]
variable [CompactSpace K] [IsUltrametricDist K]

lemma markerRelations (p : Y → K) (dp : DenseRange p) (k₀ : K)
    (fib : ∀ k, IsOpen {k} → TotallyBounded {x | p x = k})
    (u : ℕ → Y) (h : ℝ) (hp : 0 < h)
    (sep : ∀ i j, i ≠ j → 4*h ≤ dist (u i) (u j))
    (lim : Tendsto (p ∘ u) atTop (𝓝 k₀)) (ε : ℝ) (ep : 0 < ε) :
    ∃ (v : ℕ → Y) (R : Y → K → Prop),
      (∀ i j, i ≠ j → h ≤ dist (v i) (v j)) ∧ (∀ i, dist (p (v i)) k₀ < ε) ∧
      (∀ y, ∃ k, R y k) ∧ (∀ k, ∃ y, R y k) ∧
      ∀ y k, R y k → dist (p y) k < ε ∧ (IsOpen {k} → ∀ i, h ≤ dist y (v i)) := by
  classical
  obtain ⟨J,fj,π,sπ,op,res⟩ := partitionAt (K := K) ε ep
  choose x hx using denseHits dp π sπ op
  let T := {y | ∀ k, dist (p y) k < ε → IsOpen {k}}
  have tb : TotallyBounded (T ∪ range x) :=
    (awayFromLimits p fib ε ep).union (Set.finite_range x).totallyBounded
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((avoids u h hp sep tb).and (Metric.tendsto_nhds.mp lim ε ep))
  let v := fun i => u (N+i)
  have far (y) (hy : y ∈ T ∪ range x) (i) : h ≤ dist y (v i) :=
    (hN _ (Nat.le_add_right N i)).1 y hy
  let R (y : Y) (k : K) := dist (p y) k < ε ∧ (IsOpen {k} → ∀ i, h ≤ dist y (v i))
  refine ⟨v,R,fun i j ne => le_trans (by linarith : h ≤ 4*h)
    (sep (N+i) (N+j) (by omega)),fun i => (hN _ (Nat.le_add_right N i)).2,?_,?_,fun _ _ e => e⟩
  · intro y
    by_cases ht : y ∈ T
    · exact ⟨p y,by rwa [dist_self],fun _ => far y (.inl ht)⟩
    change ¬ ∀ k, dist (p y) k < ε → IsOpen {k} at ht
    push Not at ht
    obtain ⟨k,d,bad⟩ := ht
    exact ⟨k,d,fun e => (bad e).elim⟩
  intro k
  exact ⟨x (π k),(res _ _).mp (hx _),fun _ => far _ (.inr (mem_range_self _))⟩

end

section

variable {X Y Z K : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [MetricSpace K]

set_option maxHeartbeats 1200000 in
/-- If the chain coordinates are precompact, a noncompact space cannot
hide all its escaping sequences among compact isolated fibers. -/
lemma markerTest [CompactSpace X] [Nonempty X] [CompleteSpace Y] [Nonempty Y]
    [CompactSpace K] [IsUltrametricDist K]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (nc : ¬ CompactSpace Y) (bd : Bornology.IsBounded (univ : Set Y))
    (p : Y → K) (dp : DenseRange p) (ρ : Y → Y → ℝ)
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (eq : ∀ x y, dist (p x) (p y) = ρ x y)
    (fib : ∀ k, IsOpen {k} → TotallyBounded {x | p x = k})
    (rest : TotallyBounded {x | ¬ IsOpen {p x}}) : False := by
  classical
  obtain ⟨h,hp,w,hw⟩ := separatedAtInfinity nc
  obtain ⟨k₀,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq
    (x := p ∘ w) (fun _ => mem_univ _)
  let u := w ∘ φ
  have sep (i j : ℕ) (ne : i ≠ j) : 4*h ≤ dist (u i) (u j) :=
    hw _ _ (fun e => ne (hφ.injective e))
  have n0 : ¬ IsOpen {k₀} := by
    intro op
    have e : ∀ᶠ n in atTop, p (u n) = k₀ := lim (op.mem_nhds (mem_singleton k₀))
    obtain ⟨i,hi,g⟩ := (e.and (avoids u h hp sep (fib _ op))).exists
    have f := g _ hi
    rw [dist_self] at f
    linarith
  let A := K ⊕ ℕ
  let b : A → K := Sum.elim id (fun _ => k₀)
  let m : ℕ → A := Sum.inr
  let heavy (z w : A) := (∃ i, z = m i) ∧ (IsOpen {b w} ∨ ∃ j, w = m j)
  let C (z w : A) := if heavy z w ∨ heavy w z then h else min (dist (b z) (b w)) h
  have sym (z w : A) : C z w = C w z := by
    unfold C
    by_cases e : heavy z w ∨ heavy w z
    · rw [if_pos e,if_pos (or_comm.mp e)]
    rw [if_neg e,if_neg (mt or_comm.mp e),dist_comm]
  have cap (z w : A) : 0 ≤ C z w ∧ C z w ≤ h := by
    unfold C
    split
    · exact ⟨hp.le,le_rfl⟩
    exact ⟨le_min dist_nonneg hp.le,min_le_right _ _⟩
  have clique (i j : ℕ) : C (m i) (m j) = h :=
    if_pos (Or.inl ⟨⟨i,rfl⟩,Or.inr ⟨j,rfl⟩⟩)
  have inj : Function.Injective m := fun _ _ e => Sum.inr.inj e
  have approx (ε : ℝ) (ep : 0 < ε) : ∃ R : Y → A → Prop,
      (∀ y, ∃ z, R y z) ∧ (∀ z, ∃ y, R y z) ∧
      ∀ x y z w, R x z → R y w → z ≠ w → C z w ≤ dist x y + ε := by
    obtain ⟨v,R,pack,close,ys,ks,good⟩ :=
      markerRelations p dp k₀ fib u h hp sep lim (ε/2) (by positivity)
    let U (x : Y) (z : A) := dist (p x) (b z) < ε/2 ∧
      (∀ i, z = m i → x = v i) ∧ (IsOpen {b z} → ∀ i, h ≤ dist x (v i))
    have ordinary (x k) (r : R x k) : U x (.inl k) :=
      ⟨(good x k r).1,(fun _ e => by cases e),(good x k r).2⟩
    have far (x y z w) (hx : U x z) (hy : U y w) (ne : z ≠ w) (a : heavy z w) :
        h ≤ dist x y := by
      obtain ⟨⟨i,rfl⟩,ha⟩ := a
      rw [hx.2.1 i rfl]
      rcases ha with iso | ⟨j,rfl⟩
      · rw [dist_comm]
        exact hy.2.2 iso i
      rw [hy.2.1 j rfl]
      exact pack i j (fun e => ne (congrArg m e))
    refine ⟨U,?_,?_,?_⟩
    · intro y
      obtain ⟨k,r⟩ := ys y
      exact ⟨_,ordinary _ _ r⟩
    · rintro (k|i)
      · obtain ⟨x,r⟩ := ks k
        exact ⟨x,ordinary _ _ r⟩
      exact ⟨v i,close i,fun _ e => congrArg v (inj e),fun op => (n0 op).elim⟩
    intro x y z w hx hy ne
    unfold C
    split
    · rename_i e
      rcases e with e|e
      · linarith [far _ _ _ _ hx hy ne e]
      rw [dist_comm]
      linarith [far _ _ _ _ hy hx (Ne.symm ne) e]
    apply le_trans (min_le_left _ _)
    have g := dist_triangle4 (b z) (p x) (p y) (b w)
    rw [eq,dist_comm (b z) (p x)] at g
    linarith [hx.1,hy.1,weak x y]
  obtain ⟨D,d⟩ := Metric.isBounded_iff.mp bd
  obtain ⟨D',d'⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  let t := max h (max D D')
  have bx (x y : X) : dist x y ≤ t :=
    (d' (mem_univ x) (mem_univ y)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have by' (x y : Y) : dist x y ≤ t :=
    (d (mem_univ x) (mem_univ y)).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨mz,form,E,best⟩ := tableTest transfer C t h hp (le_max_left _ _) sym cap
    ⟨m,inj,fun i j _ => clique i j⟩ bx by' approx
  let _ : PseudoMetricSpace A := mz.toPseudoMetricSpace
  let _ := E.metric
  have low (z w : A) (ne : z ≠ w) : t + min (dist (b z) (b w)) h ≤ dist z w := by
    rw [form _ _ ne]
    unfold C
    split
    · exact add_le_add_right (min_le_right _ _) _
    exact le_rfl
  have sb : Function.Surjective b := fun k => ⟨.inl k,rfl⟩
  let R := (t+h/2)/2
  have small : t < 2*R := by dsimp [R]; linarith
  choose f hf using fun i => (near E R (best _ small)).2 (m i)
  have late (i : ℕ) : ¬ IsOpen {p (f i)} := by
    intro iso
    obtain ⟨z,oz,hz⟩ := isolatedPartners p b dp sb ρ dom eq t h hp low E best (f i) iso
    have ne : m i ≠ z := by rintro rfl; exact n0 oz
    have g := (cross E ((t+h)/2) _ _ _ _ ((hf i).trans (by dsimp [R]; linarith)) hz).2
    have cost : C (m i) z = h := if_pos (Or.inl ⟨⟨i,rfl⟩,Or.inl oz⟩)
    rw [form _ _ ne,cost,dist_self] at g
    linarith
  have far (i j : ℕ) (ne : i ≠ j) : 4*(h/8) ≤ dist (f i) (f j) := by
    have g := (cross E R _ _ _ _ (hf i) (hf j)).2
    rw [form _ _ (fun e => ne (inj e)),clique] at g
    dsimp [R] at g
    linarith
  obtain ⟨i,hi⟩ := (avoids f (h/8) (by positivity) far rest).exists
  have g := hi _ (late i)
  rw [dist_self] at g
  linarith

lemma residual [CompactSpace X] [Nonempty X] [CompleteSpace Y] [Nonempty Y]
    (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z)
    (nc : ¬ CompactSpace Y) (bd : Bornology.IsBounded (univ : Set Y))
    (ρ : Y → Y → ℝ) (pos : ∀ x y, 0 ≤ ρ x y) (self : ∀ x, ρ x x = 0)
    (symm : ∀ x y, ρ x y = ρ y x) (tri : ∀ x y z, ρ x z ≤ max (ρ x y) (ρ y z))
    (weak : ∀ x y, ρ x y ≤ dist x y)
    (dom : ∀ f : Y → Y → ℝ, (∀ x y, f x y ≤ dist x y) →
      (∀ x y z, f x z ≤ max (f x y) (f y z)) → ∀ x y, f x y ≤ ρ x y)
    (pre : (∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)) :
    (∃ x : Y, ¬ TotallyBounded {y | ρ y x = 0}) ∨
      ¬ TotallyBounded {x : Y | ∀ ε : ℝ, 0 < ε → ∃ y, 0 < ρ y x ∧ ρ y x < ε} := by
  by_contra! good
  obtain ⟨B,mb,cb,ub,p,dp,eq⟩ := completeCoordinates ρ pos self symm tri
  have cp : CompactSpace B := compactCoordinates p 0 dp ρ
    (by intro x y; rw [eq,sub_zero,max_eq_left (pos x y)])
    (fun ε e => by rw [zero_add]; exact pre ε e)
  apply markerTest transfer nc bd p dp ρ weak dom eq
  · intro k op
    obtain ⟨a,ha⟩ := dp.exists_mem_open op (singleton_nonempty _)
    have h : p a = k := ha
    apply (good.1 a).subset
    intro y hy
    change p y = k at hy
    change ρ y a = 0
    rw [← eq,hy,h,dist_self]
  apply good.2.subset
  intro x hx ε ep
  have nonempty : (ball (p x) ε \ {p x}).Nonempty := by
    by_contra h
    apply hx
    have same : ball (p x) ε = {p x} :=
      Set.Subset.antisymm (fun z hz => Classical.byContradiction (fun he => h ⟨z,hz,he⟩))
        (singleton_subset_iff.mpr (mem_ball_self ep))
    rw [← same]
    exact isOpen_ball
  obtain ⟨y,hy,ne⟩ := dp.exists_mem_open (isOpen_ball.sdiff isClosed_singleton) nonempty
  refine ⟨y,?_⟩
  rw [← eq]
  exact ⟨dist_pos.mpr ne,mem_ball.mp hy⟩

end

end GapProbe

open GapProbe

lemma finish (h1 : H1) (h2 : H2) (h3 : H3)
    {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [CompleteSpace Y] (transfer : ∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z] [Nonempty Z],
      AchievesDistance X Z → AchievesDistance Y Z) : CompactSpace Y := by
  classical
  by_contra nc
  have inf : Infinite Y := by
    by_contra! fin
    exact nc (by infer_instance)
  have nu : ¬ IsUltrametricDist Y := fun u => nc (compactIfUltra transfer)
  let ρ := fun x y : Y => sInf {r : ℝ | 0 < r ∧
      Relation.ReflTransGen (fun u v : Y => dist u v < r) x y}
  obtain ⟨pos,self,sym,tri,weak,dom⟩ := chainDistance (Y := Y)
  by_cases bd : Bornology.IsBounded (univ : Set Y)
  · by_cases pre : (∀ r : ℝ, 0 < r → ∃ f : Set Y, f.Finite ∧ ∀ x, ∃ y ∈ f, ρ x y < r)
    · have res := residual transfer nc bd ρ pos self sym tri weak dom pre
      obtain ⟨Z,mz,cz,nz,ax,ay⟩ :=
        h2 X Y nu nc bd (infinitePartition transfer bd nc) ⟨pre,res⟩
      exact ay (transfer Z ax)
    obtain ⟨D,cap⟩ := Metric.isBounded_iff.mp bd
    let t := max D 1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have bound (x y : Y) : ρ x y ≤ t :=
      (weak x y).trans ((cap (mem_univ x) (mem_univ y)).trans (le_max_left _ _))
    obtain ⟨s,hs,above,below⟩ := criticalScale ρ pre t ht bound
    have bad : ∃ u v, s < dist u v ∧ (ρ u v ≤ s ∨ ρ u v + s < dist u v) := by
      by_contra! close
      exact boundedCut transfer bd ρ pos self sym tri weak dom s hs above below close
    obtain ⟨Z,mz,cz,nz,ax,ay⟩ := h3 X Y nu nc bd ⟨s,hs,above,below,bad⟩
    exact ay (transfer Z ax)
  have bad : ∀ x y : Y, 0 < ρ x y → ∃ u v, ρ x y < dist u v ∧
      (ρ u v ≤ ρ x y ∨ ρ u v + ρ x y < dist u v) := by
    intro x y hp
    by_contra! close
    exact unboundedCut transfer bd ρ pos self sym tri weak dom x y _ hp rfl close
  obtain ⟨Z,mz,cz,nz,uz,ay⟩ := h1 Y bd (finePartitions transfer bd) bad
  exact ay (transfer Z (atInfinity uz))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_434611.main := by
  intro h1 h2 h3 X Y mx my cx cy compact transfer
  rcases isEmpty_or_nonempty X with emp | ne
  · apply finish h1 h2 h3 (X := Unit)
    intro Z _ _ _ _
    exact transfer Z (emptyAttains X Z)
  exact finish h1 h2 h3 (X := X) (fun Z _ _ _ => transfer Z)

end OMA.R_mo_434611_R2
