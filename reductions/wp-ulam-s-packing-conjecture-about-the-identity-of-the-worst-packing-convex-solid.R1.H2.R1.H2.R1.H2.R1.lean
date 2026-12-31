import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1

-- Reduction wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1.H2.R1.H2.R1 of step wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# A sharp finite counting criterion for Ulam's packing problem

Source: https://en.wikipedia.org/wiki/Ulam%27s_packing_conjecture

For a compact convex body containing the origin in its interior, the
following facts use neither of the two reduction hypotheses.

* A positive lower bound d on the optimal upper density is equivalent
  to a finite configuration at every radius r > 0 with centers in the
  closed r-ball and count at least d times the ball-to-body volume
  ratio. Only centers are constrained. The configurations may vary.
* Necessity follows by integrating a moving count over observations.
  Sufficiency glues finite configurations on recursively chosen shells.
  In particular one sequence of motions attains the optimum.
* Maximal patches of translations give the positive difference-body
  bound. The optimal density divided by the volume is antitone under
  containment. These statements allow contact along boundaries.

The separate inputs are finite perturbation into rational general
position and a finite packing problem on such point clouds. The latter
asks for rational frames, centers and separating planes at each
positive integer scale. The existence of those certificates at the
Kepler threshold is open. This is a reduction of the asymmetric
branch, and does not settle Ulam's conjecture.
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid
open MeasureTheory Filter Set Metric Topology
open scoped Pointwise ENNReal

lemma motion_preserves (f : E ≃ᵢ E) : MeasurePreserving f volume volume := by
  have eq : ⇑f = (fun x : E => x + f 0) ∘ f.toRealLinearIsometryEquiv := by
    funext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [eq]
  exact (measurePreserving_add_right volume (f 0)).comp
    f.toRealLinearIsometryEquiv.measurePreserving

lemma motion_volume (f : E ≃ᵢ E) {K : Set E} (hK : IsCompact K) :
    volume.real (f '' K) = volume.real K := by
  have v := (motion_preserves f).measure_preimage
    (hK.image f.continuous).measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ f.injective] at v
  exact congrArg ENNReal.toReal v.symm

lemma motion_interior_volume (f : E ≃ᵢ E) {K : Set E} (hc : Convex ℝ K) :
    volume (interior (f '' K)) = volume K := by
  rw [← (motion_preserves f).measure_preimage isOpen_interior.measurableSet.nullMeasurableSet]
  have eq : f '' interior K = interior (f '' K) := f.toHomeomorph.image_interior _
  rw [← eq,Set.preimage_image_eq _ f.injective]
  exact measure_interior_of_null_frontier (hc.addHaar_frontier volume)

lemma ball_pos {R : ℝ} (h : 0 < R) : 0 < volume.real (ball (0 : E) R) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) h).ne' measure_ball_lt_top.ne

lemma ball_cube {R : ℝ} (h : 0 ≤ R) :
    volume.real (ball (0 : E) R) = R ^ 3 * volume.real (ball (0 : E) 1) := by
  rw [Measure.real,Measure.addHaar_ball volume (0 : E) h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [E,Measure.real]

/-- Count copies with their full volumes even when boundaries touch. -/
theorem patch_volume {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (F : Finset (E ≃ᵢ E))
    (hd : (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K))) :
    volume.real (⋃ f ∈ F, interior (f '' K)) = (F.card : ℝ) * volume.real K := by
  classical
  have fi (f : E ≃ᵢ E) : volume (interior (f '' K)) ≠ ∞ := by
    rw [motion_interior_volume _ hc]
    exact hK.measure_lt_top.ne
  rw [measureReal_biUnion_finset hd
    (fun _ _ => isOpen_interior.measurableSet) (fun f _ => fi f)]
  simp [Measure.real,motion_interior_volume _ hc]

/-- Retain just the motions whose centers have distance at least
S+D from the origin. All discarded interiors lie in the one ball
of radius S+2D, irrespective of the original number of copies. -/
theorem trim_patch {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    {D : ℝ} (hD : K ⊆ ball (0 : E) D) (S R : ℝ)
    (F : Finset (E ≃ᵢ E))
    (hd : (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)))
    (hr : ∀ f ∈ F, dist (f 0) 0 ≤ R) :
    ∃ G : Finset (E ≃ᵢ E),
      (G : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
      (∀ f ∈ G, f '' K ⊆ ball 0 (R+D) \ ball 0 S) ∧
      (F.card : ℝ) * volume.real K ≤ volume.real (ball (0 : E) (S+2*D)) +
        volume.real (⋃ f ∈ G, interior (f '' K)) := by
  classical
  let G := F.filter fun f => S+D ≤ dist (f 0) 0
  have range (f : E ≃ᵢ E) {x : E} (hx : x ∈ f '' K) : dist x (f 0) < D := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [f.dist_eq]
    exact hD ha
  have bound (f : E ≃ᵢ E) (hf : f ∈ G) : f '' K ⊆ ball 0 (R+D) \ ball 0 S := by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hf
    intro x hx
    have h := range f hx
    constructor
    · rw [mem_ball]
      linarith [dist_triangle x (f 0) 0,hr f hm]
    · rw [mem_ball]
      linarith [dist_triangle (f 0) x 0,dist_comm (f 0) x]
  have subG : (G : Set (E ≃ᵢ E)) ⊆ F := Finset.filter_subset _ _
  refine ⟨G,fun _ hf _ hg => hd (subG hf) (subG hg),bound,?_⟩
  let U := ⋃ f ∈ G, interior (f '' K)
  have hu : U ⊆ ball (0 : E) (R+D) := by
    refine iUnion₂_subset fun f hf => ?_
    exact interior_subset.trans ((bound f hf).trans sdiff_subset)
  have sub : (⋃ f ∈ F, interior (f '' K)) ⊆ ball (0 : E) (S+2*D) ∪ U := by
    refine iUnion₂_subset fun f hf x hx => ?_
    by_cases hh : S+D ≤ dist (f 0) 0
    · exact Or.inr (mem_iUnion₂.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hh⟩,hx⟩)
    · left
      rw [mem_ball]
      linarith [range f (interior_subset hx),dist_triangle x (f 0) 0]
  have hfin : volume (ball (0 : E) (S+2*D) ∪ U) ≠ ∞ := by
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨measure_ball_lt_top,(measure_mono hu).trans_lt measure_ball_lt_top⟩) |>.ne
  rw [← patch_volume hK hc F hd]
  exact (measureReal_mono sub hfin).trans (measureReal_union_le _ _)

/-- The fixed discarded ball and the fixed outer thickness make
vanishing relative errors, even when S is chosen first. -/
theorem room {S D b c : ℝ} (hS : 0 ≤ S) (hD : 0 < D) (h : b < c) :
    ∀ᶠ n : ℕ in atTop,
      S + 1 < (n : ℝ) + D ∧
      volume.real (ball (0 : E) (S+2*D)) + b * volume.real (ball (0 : E) (n+D)) <
        c * volume.real (ball (0 : E) n) := by
  have big : Tendsto (fun n : ℕ => (n : ℝ)+D) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right hD.le)
      tendsto_natCast_atTop_atTop
  have inner : Tendsto (fun n : ℕ => (S+2*D)^3 / ((n : ℝ)+D)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp big)
  have lim : Tendsto (fun n : ℕ =>
      c * ((n : ℝ) / (n+D))^3 - (S+2*D)^3 / ((n : ℝ)+D)^3) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := c)).mul
      ((tendsto_natCast_div_add_atTop D).pow 3)).sub inner
  filter_upwards [big.eventually (eventually_gt_atTop (S+1)),
    lim.eventually (lt_mem_nhds h)] with n hn hq
  refine ⟨hn,?_⟩
  have hp : 0 < (n : ℝ)+D := by positivity
  change b < c * ((n : ℝ) / (n+D))^3 - (S+2*D)^3 / ((n : ℝ)+D)^3 at hq
  rw [div_pow,← mul_div_assoc,← sub_div,lt_div_iff₀ (by positivity)] at hq
  have hu := ball_pos (show (0 : ℝ) < 1 by norm_num)
  rw [ball_cube (by positivity : 0 ≤ S+2*D),ball_cube hp.le,ball_cube (Nat.cast_nonneg n)]
  have ht := mul_lt_mul_of_pos_right hq hu
  linarith only [ht]

/-- Turn arbitrarily large finite configurations counted by their
centers into configurations lying entirely in a fresh annulus. -/
theorem fresh_annulus {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {d : ℝ}
    (counts : ∀ c : ℝ, 0 < c → c < d →
      ∃ᶠ n : ℕ in atTop, ∃ F : Finset (E ≃ᵢ E),
        (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
        (∀ f ∈ F, dist (f 0) 0 ≤ n) ∧
        c * volume.real (ball (0 : E) n) ≤ (F.card : ℝ) * volume.real K) :
    ∀ b : ℝ, 0 ≤ b → b < d → ∀ S : ℝ, 0 ≤ S →
      ∃ R : ℝ, S + 1 < R ∧ ∃ F : Finset (E ≃ᵢ E),
        (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
        (∀ f ∈ F, f '' K ⊆ ball 0 R \ ball 0 S) ∧
        b * volume.real (ball (0 : E) R) < volume.real (⋃ f ∈ F, interior (f '' K)) := by
  obtain ⟨D,hD⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hK.isBounded
  have dp : 0 < D := by simpa [mem_ball] using hD (interior_subset hi)
  intro b hb hbd S hS
  obtain ⟨c,bc,cd⟩ := exists_between hbd
  obtain ⟨n,⟨F,hd,hr,hn⟩,hs,cost⟩ :=
    ((counts c (hb.trans_lt bc) cd).and_eventually (room hS dp bc)).exists
  obtain ⟨G,hg,hbnd,ht⟩ := trim_patch hK hc hD S n F hd hr
  exact ⟨n+D,hs,G,hg,hbnd,by linarith only [cost,hn,ht]⟩

/-- Enumerate the finite nonempty shells without repeating any
member. The dependent sum handles varying shell sizes. -/
theorem enumerate_shells {K : Set E} (R : ℕ → ℝ) (mono : Monotone R)
    (F : ℕ → Finset (E ≃ᵢ E)) (hne : ∀ n, (F n).Nonempty)
    (hd : ∀ n, (F n : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)))
    (inside : ∀ n, ∀ f ∈ F n, f '' K ⊆ ball 0 (R (n+1)) \ ball 0 (R n)) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ ∀ n, ∀ f ∈ F n, ∃ i, φ i = f := by
  classical
  let J := Σ n : ℕ, ↥(F n)
  let seed : ℕ → J := fun n => ⟨n,(hne n).choose,(hne n).choose_spec⟩
  let _ : Infinite J := Infinite.of_injective seed
    (fun _ _ h => congrArg (fun x : J => x.1) h)
  let _ : Encodable J := Encodable.ofCountable J
  let _ : Denumerable J := Denumerable.ofEncodableOfInfinite _
  let e := (Denumerable.eqv J).symm
  let a (j : J) : E ≃ᵢ E := j.2.val
  have separate {i j : J} (hij : i.1 < j.1) :
      Disjoint (interior (a i '' K)) (interior (a j '' K)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := (inside i.1 _ i.2.property (interior_subset hx)).1
    exact (inside j.1 _ j.2.property (interior_subset hy)).2
      (ball_subset_ball (mono hij) h)
  have pair (i j : J) (h : i ≠ j) :
      Disjoint (interior (a i '' K)) (interior (a j '' K)) := by
    obtain ⟨n,f⟩ := i
    obtain ⟨m,g⟩ := j
    rcases lt_trichotomy n m with hn|he|hm
    · exact separate hn
    · subst m
      exact hd n f.property g.property fun hfg =>
        h (congrArg (fun v : ↥(F n) => (⟨n,v⟩ : J)) (Subtype.ext hfg))
    · exact (separate (i := ⟨m,g⟩) (j := ⟨n,f⟩) hm).symm
  refine ⟨a ∘ e,fun i j h => pair _ _ (e.injective.ne h),?_⟩
  intro n f hf
  exact ⟨e.symm ⟨n,f,hf⟩,by rw [Function.comp_apply,e.apply_symm_apply]⟩

lemma lower_density_of_samples (A : Set E) (R b : ℕ → ℝ) {d : ℝ}
    (large : Tendsto R atTop atTop) (lim : Tendsto b atTop (𝓝 d))
    (pos : ∀ n, 0 < R n)
    (good : ∀ n, b n * volume.real (ball (0 : E) (R n)) ≤
      volume.real (A ∩ ball 0 (R n))) :
    d ≤ upperDensity A := by
  unfold upperDensity
  apply le_limsup_of_le
  · refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply (div_le_one (ball_pos hr)).mpr
    exact measureReal_mono inter_subset_right measure_ball_lt_top.ne
  intro c hc
  apply le_of_tendsto lim
  filter_upwards [large.eventually hc] with n hn
  exact ((le_div_iff₀ (ball_pos (pos n))).mpr (good n)).trans hn

/-- Glue finite patches into one packing at the limiting density.
The radii are chosen recursively so that even the last shell alone
suffices at the corresponding sampling radius. -/
theorem glue_shells {K : Set E} {d : ℝ} (hd : 0 < d)
    (shell : ∀ b : ℝ, 0 ≤ b → b < d → ∀ S : ℝ, 0 ≤ S →
      ∃ R : ℝ, S + 1 < R ∧ ∃ F : Finset (E ≃ᵢ E),
        (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
        (∀ f ∈ F, f '' K ⊆ ball 0 R \ ball 0 S) ∧
        b * volume.real (ball (0 : E) R) < volume.real (⋃ f ∈ F, interior (f '' K))) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d ≤ upperDensity (⋃ i, φ i '' K) := by
  classical
  obtain ⟨b,_,hb,lim⟩ := exists_seq_strictMono_tendsto d
  choose step grows fill using fun (n : ℕ) (s : ℝ) =>
    shell (max 0 (b n)) (le_max_left _ _) (max_lt hd (hb n)) (max 0 s) (le_max_left _ _)
  let R : ℕ → ℝ := Nat.rec 0 (fun n r => step n r)
  have inc (n : ℕ) : max 0 (R n) + 1 < R (n+1) := grows n (R n)
  have nn (n : ℕ) : 0 ≤ R n := by
    cases n with
    | zero => exact le_rfl
    | succ n => linarith [inc n,le_max_left (0 : ℝ) (R n)]
  have grow (n : ℕ) : R n + 1 < R (n+1) := by simpa [max_eq_right (nn n)] using inc n
  have mono : StrictMono R := strictMono_nat_of_lt_succ fun n => by linarith [grow n]
  have climbs (n : ℕ) : (n : ℝ) ≤ R n := by
    induction n with
    | zero => simpa using nn 0
    | succ n ih => push_cast; linarith [grow n]
  have pos (n : ℕ) : 0 < R (n+1) := by linarith [nn n,grow n]
  have large : Tendsto (fun n => R (n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => (climbs n).trans (mono.monotone (Nat.le_succ n)))
      tendsto_natCast_atTop_atTop
  choose F sep inside good using fun n => fill n (R n)
  have ne (n : ℕ) : (F n).Nonempty := by
    by_contra h
    have eq : F n = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hpos := mul_nonneg (le_max_left (0 : ℝ) (b n)) (ball_pos (pos n)).le
    have bad := good n
    rw [eq] at bad
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measureReal_empty] at bad
    exact (not_lt_of_ge hpos) bad
  have inShell (n : ℕ) (f : E ≃ᵢ E) (hf : f ∈ F n) :
      f '' K ⊆ ball 0 (R (n+1)) \ ball 0 (R n) := by
    rw [← max_eq_right (nn n)]
    exact inside n f hf
  obtain ⟨φ,hφ,all⟩ := enumerate_shells R mono.monotone F ne sep inShell
  refine ⟨φ,hφ,lower_density_of_samples _ _ _ large lim pos ?_⟩
  intro n
  have sub : (⋃ f ∈ F n, interior (f '' K)) ⊆ (⋃ i, φ i '' K) ∩ ball 0 (R (n+1)) := by
    refine iUnion₂_subset fun f hf x hx => ?_
    obtain ⟨i,rfl⟩ := all n f hf
    exact ⟨mem_iUnion.mpr ⟨i,interior_subset hx⟩,(inShell n _ hf (interior_subset hx)).1⟩
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 (b n)) (ball_pos (pos n)).le).trans
    ((good n).le.trans (measureReal_mono sub
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne))

theorem density_of_counts {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {d : ℝ} (hd : 0 < d)
    (counts : ∀ c : ℝ, 0 < c → c < d →
      ∃ᶠ n : ℕ in atTop, ∃ F : Finset (E ≃ᵢ E),
        (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
        (∀ f ∈ F, dist (f 0) 0 ≤ n) ∧
        c * volume.real (ball (0 : E) n) ≤ (F.card : ℝ) * volume.real K) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ d ≤ upperDensity (⋃ i, φ i '' K) :=
  glue_shells hd (fresh_annulus hK hc hi counts)

lemma body_pos {K : Set E} (hK : IsCompact K) (hi : (0 : E) ∈ interior K) :
    0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0,hi⟩).ne'
    hK.measure_lt_top.ne

/-- Every finite patch with centers in the specified ball has a
common cardinal bound. -/
theorem local_bound {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) (r : ℝ) :
    ∃ B : ℕ, ∀ F : Finset (E ≃ᵢ E),
      (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) →
      (∀ f ∈ F, dist (f 0) 0 ≤ r) → F.card ≤ B := by
  obtain ⟨D,hD⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hK.isBounded
  refine ⟨⌈volume.real (ball (0 : E) (r+D)) / volume.real K⌉₊,?_⟩
  intro F hd hr
  have sub : (⋃ f ∈ F, interior (f '' K)) ⊆ ball (0 : E) (r+D) := by
    refine iUnion₂_subset fun f hf x hx => ?_
    obtain ⟨y,hy,rfl⟩ := interior_subset hx
    have h : dist (f y) (f 0) < D := by rw [f.dist_eq]; exact hD hy
    rw [mem_ball]
    linarith [dist_triangle (f y) (f 0) 0,hr f hf]
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀ (body_pos hK hi),← patch_volume hK hc _ hd]
  exact measureReal_mono sub measure_ball_lt_top.ne

/-- For each fixed radius there is an actual finite maximizer.
Only boundedness of an integer count is used. -/
theorem largest_patch {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) (r : ℝ) (allowed : (E ≃ᵢ E) → Prop) :
    ∃ G : Finset (E ≃ᵢ E),
      (G : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
      (∀ f ∈ G, dist (f 0) 0 ≤ r) ∧
      (∀ f ∈ G, allowed f) ∧
      ∀ F : Finset (E ≃ᵢ E), (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) →
        (∀ f ∈ F, dist (f 0) 0 ≤ r) → (∀ f ∈ F, allowed f) → F.card ≤ G.card := by
  classical
  let S := {n : ℕ | ∃ F : Finset (E ≃ᵢ E),
    (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
    (∀ f ∈ F, dist (f 0) 0 ≤ r) ∧ (∀ f ∈ F, allowed f) ∧ F.card = n}
  have ne : S.Nonempty := ⟨0,∅,by simp,by simp,by simp,rfl⟩
  obtain ⟨B,hB⟩ := local_bound hK hc hi r
  have bd : BddAbove S := by
    refine ⟨B,?_⟩
    rintro _ ⟨F,hd,hr,_,rfl⟩
    exact hB F hd hr
  obtain ⟨G,hd,hr,ha,hg⟩ := Nat.sSup_mem ne bd
  exact ⟨G,hd,hr,ha,fun F h s e => hg ▸ le_csSup bd (show F.card ∈ S from ⟨F,h,s,e,rfl⟩)⟩

/-- A ball sees only finitely many copies of a body with interior.
Center truncation gives a volume upper bound for any packing. -/
theorem truncate_ball {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {D : ℝ} (hD : K ⊆ ball (0 : E) D)
    {φ : ℕ → E ≃ᵢ E} (pack : IsPacking K φ) (R : ℝ) :
    ∃ F : Finset (E ≃ᵢ E),
      (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
      (∀ f ∈ F, dist (f 0) 0 ≤ R + D) ∧
      volume.real ((⋃ i, φ i '' K) ∩ ball 0 R) ≤ (F.card : ℝ) * volume.real K := by
  classical
  let T := {f : E ≃ᵢ E | f ∈ Set.range φ ∧ dist (f 0) 0 ≤ R+D}
  have hd : T.PairwiseDisjoint (fun f => interior (f '' K)) := by
    rintro _ ⟨⟨i,rfl⟩,_⟩ _ ⟨⟨j,rfl⟩,_⟩ ne
    exact pack i j (fun e => ne (congrArg φ e))
  have fin : T.Finite := by
    by_contra inf
    obtain ⟨B,hB⟩ := local_bound hK hc hi (R+D)
    obtain ⟨F,hf,eq⟩ := Set.Infinite.exists_subset_card_eq inf (B+1)
    have := hB F (fun _ h _ k => hd (hf h) (hf k)) (fun _ h => (hf h).2)
    omega
  let F := fin.toFinset
  have mem (f : E ≃ᵢ E) : f ∈ F ↔ f ∈ T := fin.mem_toFinset
  refine ⟨F,fun f h g k => hd ((mem f).mp h) ((mem g).mp k),fun f h => ((mem f).mp h).2,?_⟩
  have sub : (⋃ i, φ i '' K) ∩ ball 0 R ⊆ ⋃ f ∈ F, f '' K := by
    rintro x ⟨h,hx⟩
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
    refine mem_iUnion₂.mpr ⟨φ i,(mem _).mpr ⟨⟨i,rfl⟩,?_⟩,y,hy,rfl⟩
    have hm : dist (φ i y) (φ i 0) < D := by rw [(φ i).dist_eq]; exact hD hy
    rw [mem_ball] at hx
    linarith [dist_triangle (φ i 0) (φ i y) 0,dist_comm (φ i 0) (φ i y)]
  have compact : IsCompact (⋃ f ∈ F, f '' K) :=
    F.finite_toSet.isCompact_biUnion (fun f _ => hK.image f.continuous)
  refine (measureReal_mono sub compact.measure_lt_top.ne).trans ?_
  exact (measureReal_biUnion_finset_le F (fun f => f '' K)).trans (by simp [motion_volume _ hK])

/-- A uniform bound for patches centered at zero also works when
the observer moves. Translate all the motions by one vector. -/
lemma moving_center {K : Set E} {r : ℝ} {M : ℕ}
    (cap : ∀ P : Finset (E ≃ᵢ E), (P : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) →
      (∀ f ∈ P, dist (f 0) 0 ≤ r) → P.card ≤ M)
    (F : Finset (E ≃ᵢ E)) (hd : (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)))
    (y : E) (near : ∀ f ∈ F, dist y (f 0) < r) : F.card ≤ M := by
  classical
  let T : E ≃ᵢ E := IsometryEquiv.vaddConst (-y)
  let shift : (E ≃ᵢ E) → (E ≃ᵢ E) := fun f => f.trans T
  have inj : Function.Injective shift := by
    intro f g h
    ext1 x
    have h' := congrArg (fun u : E ≃ᵢ E => u x) h
    exact T.injective h'
  have eq (f : E ≃ᵢ E) : interior (shift f '' K) = T '' interior (f '' K) := by
    rw [show T '' interior (f '' K) = interior (T '' (f '' K)) from
      T.toHomeomorph.image_interior _,image_image]
    rfl
  rw [← Finset.card_image_of_injective F inj]
  apply cap
  · intro f hf g hg ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hg
    change Disjoint (interior (shift u '' K)) (interior (shift v '' K))
    rw [eq,eq,Set.disjoint_image_iff T.injective]
    exact hd hu hv (fun e => ne (congrArg shift e))
  · intro f hf
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf
    have hz : T y = 0 := by simp [T,vadd_eq_add]
    change dist (T (u 0)) 0 ≤ r
    conv_lhs => rhs; rw [← hz]
    rw [T.dist_eq,dist_comm]
    exact (near u hu).le

/-- Integrate the number of centers visible in balls of radius r.
Each center contributes the volume of one ball, and observers
outside the expanded ball see none of the patch. -/
theorem average_centers {K : Set E} {r R : ℝ} {M : ℕ}
    (cap : ∀ P : Finset (E ≃ᵢ E), (P : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) →
      (∀ f ∈ P, dist (f 0) 0 ≤ r) → P.card ≤ M)
    (F : Finset (E ≃ᵢ E)) (hd : (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)))
    (inside : ∀ f ∈ F, dist (f 0) 0 ≤ R) :
    (F.card : ℝ) * volume.real (ball (0 : E) r) ≤
      volume.real (ball (0 : E) (R+r)) * M := by
  classical
  let a (f : E ≃ᵢ E) := (ball (f 0) r).indicator (fun _ => (1 : ℝ))
  let b := (ball (0 : E) (R+r)).indicator (fun _ => (M : ℝ))
  have ia (f : E ≃ᵢ E) (_ : f ∈ F) : Integrable (a f) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have ib : Integrable b volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have le (x : E) : ∑ f ∈ F, a f x ≤ b x := by
    by_cases hx : x ∈ ball (0 : E) (R+r)
    · have h : (F.filter fun f => x ∈ ball (f 0) r).card ≤ M := by
        refine moving_center cap _ ?_ x ?_
        · exact fun _ h _ k => hd (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp k).1
        · exact fun _ h => (Finset.mem_filter.mp h).2
      simp only [a,b,indicator_of_mem hx,Set.indicator,Finset.sum_boole]
      exact_mod_cast h
    · have no (f : E ≃ᵢ E) (hf : f ∈ F) : a f x = 0 := by
        apply indicator_of_notMem
        intro hy
        exact hx (mem_ball.mpr (by linarith [mem_ball.mp hy,dist_triangle x (f 0) 0,inside f hf]))
      rw [Finset.sum_eq_zero no]
      exact le_of_eq (indicator_of_notMem hx _).symm
  have integral := integral_mono (integrable_finsetSum F ia) ib le
  have eq (f : E ≃ᵢ E) : (∫ x, a f x ∂volume) = volume.real (ball (0 : E) r) := by
    dsimp only [a]
    rw [integral_indicator_const _ measurableSet_ball,
      Measure.addHaar_real_ball_center volume (f 0) r,smul_eq_mul,mul_one]
  dsimp only [b] at integral
  rw [integral_finsetSum _ ia,integral_indicator_const _ measurableSet_ball,smul_eq_mul] at integral
  simpa only [eq,Finset.sum_const,nsmul_eq_mul] using integral

/-- An additive boundary thickness disappears in the upper density. -/
lemma density_upper {A : Set E} {C L : ℝ} (hc : 0 ≤ C)
    (h : ∀ R : ℝ, 0 < R → volume.real (A ∩ ball 0 R) ≤
      L * volume.real (ball (0 : E) (R+C))) :
    upperDensity A ≤ L := by
  let u (R : ℝ) := volume.real (A ∩ ball 0 R) / volume.real (ball (0 : E) R)
  let v (R : ℝ) := (1+C/R)^3 * L
  have lim : Tendsto v atTop (𝓝 L) := by
    have thin : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [v] using (((tendsto_const_nhds (x := (1 : ℝ))).add thin).pow 3).mul_const L
  have le : u ≤ᶠ[atTop] v := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
    apply (div_le_iff₀ (ball_pos hr)).mpr
    apply (h R hr).trans_eq
    dsimp only [v]
    rw [ball_cube (add_nonneg hr.le hc),ball_cube hr.le]
    field_simp
  have co : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0)
      (Eventually.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
  exact (limsup_le_limsup le co lim.isBoundedUnder_le).trans_eq lim.limsup_eq

/-- Converse to the construction of shells. A local count bound at
*one* scale gives a global upper density bound for all packings. -/
theorem upper_of_cap {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {r : ℝ} (hr : 0 < r) {M : ℕ}
    (cap : ∀ P : Finset (E ≃ᵢ E), (P : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) →
      (∀ f ∈ P, dist (f 0) 0 ≤ r) → P.card ≤ M) {φ : ℕ → E ≃ᵢ E}
    (pack : IsPacking K φ) :
    upperDensity (⋃ i, φ i '' K) ≤ (M : ℝ) * volume.real K / volume.real (ball (0 : E) r) := by
  obtain ⟨D,hD⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hK.isBounded
  have dp : 0 < D := by simpa [mem_ball] using hD (interior_subset hi)
  apply density_upper (add_nonneg dp.le hr.le)
  intro R _
  obtain ⟨F,hd,inside,hv⟩ := truncate_ball hK hc hi hD pack R
  refine hv.trans ?_
  rw [← add_assoc,div_mul_eq_mul_div,le_div_iff₀ (ball_pos hr)]
  convert mul_le_mul_of_nonneg_right (average_centers cap F hd inside) (body_pos hK hi).le using 1
    <;> ring

/-- There is a finite packing at any positive radius whose center
count, scaled by body volume, matches or exceeds the *optimal*
packing density times ball volume. The count is an integer. -/
theorem optimal_local_count {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset (E ≃ᵢ E), (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
      (∀ f ∈ F, dist (f 0) 0 ≤ r) ∧
      packingDensity K * volume.real (ball (0 : E) r) ≤ (F.card : ℝ) * volume.real K := by
  obtain ⟨F,hd,inside,_,bound⟩ := largest_patch hK hc hi r (fun _ => True)
  refine ⟨F,hd,inside,(le_div_iff₀ (ball_pos hr)).mp ?_⟩
  apply Real.sSup_le
  · rintro _ ⟨φ,hφ,rfl⟩
    exact upper_of_cap hK hc hi hr (M := F.card)
      (fun P hp hr' => bound P hp hr' (fun _ _ => trivial)) hφ
  exact div_nonneg (mul_nonneg (by positivity) (body_pos hK hi).le) (ball_pos hr).le

open OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1 in
/-- Sharp local characterization. The finite count at any fixed
radius is necessary, while just arbitrarily large radii with
arbitrarily small losses suffice. -/
theorem density_iff_counts {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) {d : ℝ} (hd : 0 < d) :
    d ≤ packingDensity K ↔ (∀ r : ℝ, 0 < r → ∃ F : Finset (E ≃ᵢ E),
      (F : Set (E ≃ᵢ E)).PairwiseDisjoint (fun f => interior (f '' K)) ∧
      (∀ f ∈ F, dist (f 0) 0 ≤ r) ∧
      d * volume.real (ball (0 : E) r) ≤ (F.card : ℝ) * volume.real K) := by
  constructor
  · intro h r hr
    obtain ⟨F,hf,hm,hv⟩ := optimal_local_count hK hc hi hr
    exact ⟨F,hf,hm,(mul_le_mul_of_nonneg_right h (ball_pos hr).le).trans hv⟩
  · intro all
    obtain ⟨φ,hφ,good⟩ := density_of_counts hK hc hi hd (by
      intro c _ hcd
      apply Eventually.frequently
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have pos : (0 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨F,hf,hm,hv⟩ := all n pos
      exact ⟨F,hf,hm,(mul_le_mul_of_nonneg_right hcd.le (ball_pos pos).le).trans hv⟩)
    exact good.trans (upperDensity_le_packingDensity K φ hφ)

/-- The volume-normalized optimum is monotone in the reverse
direction under containment. -/
theorem transfer_counts {K P : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) (hp : IsCompact P) (hpc : Convex ℝ P) (sub : K ⊆ P)
    {d : ℝ} (hd : 0 < d) (good : d ≤ packingDensity P) :
    d * volume.real K / volume.real P ≤ packingDensity K := by
  have pi := interior_mono sub hi
  have pos := body_pos hp pi
  apply (density_iff_counts hK hc hi (div_pos (mul_pos hd (body_pos hK hi)) pos)).mpr
  intro r hr
  obtain ⟨F,hf,hm,hv⟩ := (density_iff_counts hp hpc pi hd).mp good r hr
  have incl (f : E ≃ᵢ E) : interior (f '' K) ⊆ interior (f '' P) :=
    interior_mono (image_mono sub)
  refine ⟨F,fun f a g b ne => (hf a b ne).mono (incl f) (incl g),hm,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  convert mul_le_mul_of_nonneg_right hv (body_pos hK hi).le using 1 <;> ring

/-- In particular there is a positive lower bound without any
polytope hypothesis. A maximal patch of translations forces the
corresponding translates of the difference body to cover the
center region. -/
theorem difference_bound {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) :
    0 < volume.real K / volume.real (K-K) ∧
      volume.real K / volume.real (K-K) ≤ packingDensity K := by
  classical
  have compact : IsCompact (K-K) := by
    have e : K-K = (fun z : E × E => z.1 - z.2) '' (K ×ˢ K) := by
      ext x
      rw [Set.mem_sub]
      constructor
      · rintro ⟨a,ha,b,hb,rfl⟩
        exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
        exact ⟨a,ha,b,hb,rfl⟩
    rw [e]
    exact (hK.prod hK).image (continuous_fst.sub continuous_snd)
  have sub : K ⊆ K-K := fun x hx => Set.mem_sub.mpr ⟨x,hx,0,interior_subset hi,sub_zero x⟩
  have pos := body_pos compact (interior_mono sub hi)
  have h := div_pos (body_pos hK hi) pos
  refine ⟨h,(density_iff_counts hK hc hi h).mpr ?_⟩
  intro r _
  let A (f : E ≃ᵢ E) := ∀ x : E, f x = x + f 0
  obtain ⟨F,hd,hr,ha,cap⟩ := largest_patch hK hc hi r A
  refine ⟨F,hd,hr,?_⟩
  have cover : ball (0 : E) r ⊆ ⋃ f ∈ F, f '' (K-K) := by
    intro x hx
    by_contra miss
    let g : E ≃ᵢ E := IsometryEquiv.vaddConst x
    have hg (a : E) : g a = a + x := rfl
    have gz : g 0 = x := by rw [hg,zero_add]
    have fresh : g ∉ F := by
      intro old
      exact miss (mem_iUnion₂.mpr ⟨g,old,0,sub (interior_subset hi),gz⟩)
    have more : ((insert g F : Finset (E ≃ᵢ E)) : Set (E ≃ᵢ E)).PairwiseDisjoint
        (fun f => interior (f '' K)) := by
      rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]
      refine ⟨hd,?_⟩
      intro f hf _
      apply Set.disjoint_left.mpr
      intro z h1 h2
      obtain ⟨a,hy,rfl⟩ := interior_subset h1
      obtain ⟨b,hb,eq⟩ := interior_subset h2
      rw [ha f hf b,hg] at eq
      apply miss
      refine mem_iUnion₂.mpr ⟨f,hf,b-a,Set.sub_mem_sub hb hy,?_⟩
      rw [ha f hf (b-a),sub_add_eq_add_sub,eq]
      abel
    have bad := cap (insert g F) more (by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · rw [gz]; exact (mem_ball.mp hx).le
      exact hr f hf) (by
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · intro y; rw [gz,hg]
      exact ha f hf)
    rw [Finset.card_insert_of_notMem fresh] at bad
    omega
  have u : IsCompact (⋃ f ∈ F, f '' (K-K)) :=
    F.finite_toSet.isCompact_biUnion fun f _ => compact.image f.continuous
  have bound : volume.real (ball (0 : E) r) ≤ (F.card : ℝ) * volume.real (K-K) := by
    refine (measureReal_mono cover u.measure_lt_top.ne).trans ?_
    simpa [motion_volume _ compact] using measureReal_biUnion_finset_le (μ := volume) F (fun f => f '' (K-K))
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  convert mul_le_mul_of_nonneg_left bound (body_pos hK hi).le using 1
  ring

open OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1 in
/-- The supremum for the specified upper density is attained for
every compact convex body containing the origin in its interior. -/
theorem optimal_attained {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧ upperDensity (⋃ i, φ i '' K) = packingDensity K := by
  obtain ⟨pos,good⟩ := difference_bound hK hc hi
  obtain ⟨φ,hφ,h⟩ := density_of_counts hK hc hi (pos.trans_le good) (by
    intro c _ hcd
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨F,hf,hm,hv⟩ := optimal_local_count hK hc hi hp
    exact ⟨F,hf,hm,(mul_le_mul_of_nonneg_right hcd.le (ball_pos hp).le).trans hv⟩)
  exact ⟨φ,hφ,le_antisymm (upperDensity_le_packingDensity K φ hφ) h⟩

/-- An asymmetric compact set containing zero has a finite set
of witnesses obstructing all possible reflections, uniformly in a
neighborhood. The prospective image of zero bounds the search. -/
theorem asymmetry_witness {K : Set E} (hK : IsCompact K)
    (hi : (0 : E) ∈ K) (ha : ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K)) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∃ X : Finset E, (X : Set E) ⊆ K ∧
      ∀ y : E, ∃ x ∈ X, y - x ∉ U := by
  classical
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hK.isBounded
  have notall (y : E) : ∃ x ∈ K, y - x ∉ K := by
    by_contra! h
    apply ha
    refine ⟨(1/2 : ℝ) • y,?_⟩
    rw [smul_smul,show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul]
    exact h
  choose x hx outside using notall
  choose U V ou ov cover within disj using fun y => hK.separation_of_notMem (outside y)
  let W (y : E) := (fun z => z - x y) ⁻¹' V y
  have opens (y : E) : IsOpen (W y) := (ov y).preimage (continuous_id.sub continuous_const)
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover W opens
    (fun y _ => mem_iUnion.mpr ⟨y,within y⟩)
  let B := ball (0 : E) R ∩ ⋂ y ∈ s, U y
  refine ⟨B,isOpen_ball.inter (s.finite_toSet.isOpen_biInter (fun y _ => ou y)),
    fun z hz => ⟨hR hz,mem_iInter₂.mpr fun y _ => cover y hz⟩,insert 0 (s.image x),?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact hx y
  intro z
  by_cases hz : z ∈ ball (0 : E) R
  · obtain ⟨y,hy,hyz⟩ := mem_iUnion₂.mp (hs (ball_subset_closedBall hz))
    exact ⟨x y,Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hy),fun h =>
      Set.disjoint_left.mp (disj y) (mem_iInter₂.mp h.2 y hy) hyz⟩
  · exact ⟨0,Finset.mem_insert_self _ _,fun h => hz (by simpa using h.1)⟩

theorem asymmetric_outer {K : Set E} (hK : IsCompact K)
    (hi : (0 : E) ∈ K) (ha : ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K)) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∀ P : Set E, K ⊆ P → P ⊆ U → ¬ (∃ c : E, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) := by
  obtain ⟨U,ho,hs,X,hX,obs⟩ := asymmetry_witness hK hi ha
  refine ⟨U,ho,hs,?_⟩
  rintro P hp hpu ⟨c,hc⟩
  obtain ⟨x,hx,miss⟩ := obs ((2 : ℝ) • c)
  exact miss (hpu (hc x (hp (hX hx))))

/-- If a compact convex set P comes within r of every point at
distance at most r from x, then x is in P. Otherwise take the
closest point y of P, extend the segment yx by r and approximate
that endpoint. Interpolating gives a closer point of P. -/
lemma enclose {P : Set E} (hp : IsCompact P) (cp : Convex ℝ P) {x : E}
    {r : ℝ} (hr : 0 < r)
    (near : ∀ z : E, dist z x ≤ r → ∃ v ∈ P, dist v z < r) : x ∈ P := by
  obtain ⟨p,hp',_⟩ := near x (by simpa using hr.le)
  obtain ⟨y,hy,minimal⟩ := hp.exists_isMinOn ⟨p,hp'⟩ (f := fun u => dist u x)
    (continuous_id.dist continuous_const).continuousOn
  by_contra out
  let t := dist y x
  have ht : 0 < t := dist_pos.mpr (fun e => out (e ▸ hy))
  let a := r/t
  have ha : 0 < a := div_pos hr ht
  have ha' : 0 < 1+a := by linarith
  let z := y + (1+a) • (x-y)
  have hz : dist z x = r := by
    have e : z - x = a • (x-y) := by
      dsimp only [z]
      rw [add_smul,one_smul]
      abel
    rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm,dist_comm]
    exact div_mul_cancel₀ r ht.ne'
  obtain ⟨v,hv,close⟩ := near z hz.le
  have hs : (1+a)⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨(inv_pos.mpr ha').le,inv_le_one_of_one_le₀ (by linarith)⟩
  let w := y + (1+a)⁻¹ • (v-y)
  have hw : w ∈ P := cp.add_smul_sub_mem hy hv hs
  have ew : w - x = (1+a)⁻¹ • (v-z) := by
    have ez : v-z = (v-y) - (1+a) • (x-y) := by dsimp [z]; abel
    rw [ez,smul_sub,inv_smul_smul₀ ha'.ne']
    dsimp [w]
    abel
  have small : dist w x < t := by
    rw [dist_eq_norm,ew,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
      ← dist_eq_norm,inv_mul_lt_iff₀ ha',add_mul,one_mul]
    dsimp only [a]
    rw [div_mul_cancel₀ _ ht.ne']
    linarith
  exact (not_lt_of_ge (show t ≤ dist w x from minimal hw)) small

/-- Finite perturbation in Euclidean space. Approximate a finite
point cloud by rational points in general position. This step
involves neither packing nor a limit of convex bodies. -/
def H1 : Prop :=
  ∀ X : Finset E, ∀ r : ℝ, 0 < r → ∃ V : Finset E,
      (∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ)) ∧
      (∀ f : Fin 4 → E, Function.Injective f → (∀ i, f i ∈ V) → AffineIndependent ℝ f) ∧
      (∀ x ∈ X, ∃ v ∈ V, dist v x < r) ∧
      (∀ v ∈ V, ∃ x ∈ X, dist v x < r)

/-- A finite net in a small closed thickening, followed by
perturbation and convexification, gives an outer approximation. -/
theorem generic_outer (perturb : H1) {K U : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) (ho : IsOpen U) (sub : K ⊆ U) :
    ∃ V : Finset E,
      (∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ)) ∧
      (∀ f : Fin 4 → E, Function.Injective f → (∀ i, f i ∈ V) → AffineIndependent ℝ f) ∧
      K ⊆ convexHull ℝ (V : Set E) ∧ convexHull ℝ (V : Set E) ⊆ U := by
  classical
  obtain ⟨R,hR,inc⟩ := hK.exists_thickening_subset_open ho sub
  let a := R / 2
  have ap : 0 < a := by unfold a; positivity
  let W := cthickening a K
  have hw : IsCompact W := hK.cthickening
  have sw : W ⊆ thickening R K :=
    cthickening_subset_thickening (δ₁ := ⟨a,ap.le⟩)
      (show a < R by unfold a; linarith) K
  obtain ⟨δ,hδ,clearance⟩ := hw.exists_thickening_subset_open isOpen_thickening sw
  let r := min δ (a/2)
  have rp : 0 < r := lt_min hδ (by positivity)
  obtain ⟨F,cover⟩ := hw.elim_finite_subcover (fun w : W => ball w.val r)
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self rp⟩)
  obtain ⟨V,hq,hg,inward,outward⟩ := perturb (F.image Subtype.val) r rp
  refine ⟨V,hq,hg,?_,?_⟩
  · intro x hx
    refine enclose (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
      ap (fun z hz => ?_)
    obtain ⟨w,hw',hzw⟩ := mem_iUnion₂.mp
      (cover (mem_cthickening_of_dist_le z x a K hx hz))
    obtain ⟨v,hv,hvw⟩ := inward w.val (Finset.mem_image_of_mem Subtype.val hw')
    refine ⟨v,subset_convexHull ℝ (V : Set E) hv,?_⟩
    have h1 : dist z w.val < r := hzw
    have h2 : r ≤ a/2 := min_le_right _ _
    linarith [dist_triangle v w.val z,dist_comm z w.val]
  · refine (convexHull_min ?_ (hc.thickening R)).trans inc
    intro v hv
    obtain ⟨x,hx,hvx⟩ := outward v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact clearance (mem_thickening_iff.mpr ⟨w.val,w.property,hvx.trans_le (min_le_left _ _)⟩)

/-- A finite orthonormal frame and a translation determine an
ambient motion, with either orientation allowed. -/
lemma frame_motion (c : E) (a : Fin 3 → E) (ha : Orthonormal ℝ a) :
    ∃ f : E ≃ᵢ E, ∀ x : E, f x = (∑ k, x k • a k) + c := by
  have span : Submodule.span ℝ (Set.range a) = ⊤ :=
    ha.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [E])
  let B := OrthonormalBasis.mk ha span.ge
  let L := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv B (Equiv.refl (Fin 3))
  refine ⟨L.toIsometryEquiv.trans (IsometryEquiv.vaddConst c),?_⟩
  intro x
  change L x + c = _
  rw [show L x = ∑ i, x i • a i from by
    simpa [B,OrthonormalBasis.coe_mk] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply B (Equiv.refl (Fin 3)) x]

/-- Separation only has to be tested on the generating vertices. -/
lemma separate_vertices {V : Finset E} {f g : E ≃ᵢ E}
    (l : E →ₗ[ℝ] ℝ) (b : ℝ) (h : ∀ x ∈ V, l (f x) < b ∧ b < l (g x)) :
    Disjoint (f '' convexHull ℝ (V : Set E)) (g '' convexHull ℝ (V : Set E)) := by
  have left : convexHull ℝ (V : Set E) ⊆ f ⁻¹' {x | l x < b} :=
    convexHull_min (fun x hx => (h x hx).1)
      ((convex_halfSpace_lt l.isLinear b).affine_preimage
        f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap)
  have right : convexHull ℝ (V : Set E) ⊆ g ⁻¹' {x | b < l x} :=
    convexHull_min (fun x hx => (h x hx).2)
      ((convex_halfSpace_gt l.isLinear b).affine_preimage
        g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap)
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact (not_lt_of_ge (le_of_lt (show l (f x) < b from left hx)))
    (e ▸ (show b < l (g y) from right hy))

/-- The finite packing question. For each generic rational hull
and each positive integer n, exhibit a finite list of rational
centers and orthonormal frames. For each pair, exhibit one rational
plane separating all their vertices. The count uses center radius n,
without requiring the bodies themselves to fit inside that ball. -/
def H2 : Prop :=
  ∀ V : Finset E,
    (∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ)) →
    (∀ f : Fin 4 → E, Function.Injective f → (∀ i, f i ∈ V) → AffineIndependent ℝ f) →
    let P := convexHull ℝ (V : Set E)
    (0 : E) ∈ interior P →
    (¬ (∃ c : E, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P)) →
    ∀ n : ℕ, 0 < n →
      ∃ (m : ℕ) (c : Fin m → Fin 3 → ℚ) (a : Fin m → Fin 3 → Fin 3 → ℚ),
        let Q := fun p : Fin 3 → ℚ => (WithLp.toLp 2 (fun k => (p k : ℝ)) : E)
        let move := fun i (x : E) => (∑ k, x k • Q (a i k)) + Q (c i)
        (∀ i, Orthonormal ℝ (fun j => Q (a i j))) ∧
        (∀ i, dist (Q (c i)) 0 ≤ n) ∧
        (∀ i j, i ≠ j → ∃ (z : Fin 3 → ℚ) (h : ℚ), ∀ v ∈ V,
          innerₗ E (Q z) (move i v) < (h : ℝ) ∧ (h : ℝ) < innerₗ E (Q z) (move j v)) ∧
        (Real.pi / Real.sqrt 18) * volume.real (ball (0 : E) n) ≤
          (m : ℝ) * volume.real P

open OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1 in
/-- Verify the finite witnesses and realize the density in the
original interpretation by sequences of ambient isometries. -/
theorem polytope_bound (cert : H2) (V : Finset E)
    (hq : ∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ))
    (hg : ∀ f : Fin 4 → E, Function.Injective f → (∀ i, f i ∈ V) → AffineIndependent ℝ f)
    (hi : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (ha : ¬ (∃ c : E, ∀ x ∈ convexHull ℝ (V : Set E), (2 : ℝ) • c - x ∈ convexHull ℝ (V : Set E))) :
    Real.pi / Real.sqrt 18 ≤ packingDensity (convexHull ℝ (V : Set E)) := by
  classical
  let P := convexHull ℝ (V : Set E)
  have hp := V.finite_toSet.isCompact_convexHull ℝ
  have pos := kepler_const_pos
  suffices ∃ φ : ℕ → E ≃ᵢ E, IsPacking P φ ∧
      Real.pi / Real.sqrt 18 ≤ upperDensity (⋃ i, φ i '' P) by
    obtain ⟨φ,hφ,h⟩ := this
    exact h.trans (upperDensity_le_packingDensity P φ hφ)
  apply density_of_counts hp (convex_convexHull ℝ _) hi pos
  intro d _ hd
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m,c,a,ortho,centers,sep,mass⟩ := cert V hq hg hi ha n hn
  let Q := fun p : Fin 3 → ℚ => (WithLp.toLp 2 (fun k => (p k : ℝ)) : E)
  choose f hf using fun i => frame_motion (Q (c i)) (fun j => Q (a i j)) (ortho i)
  have disj (i j : Fin m) (ne : i ≠ j) : Disjoint (f i '' P) (f j '' P) := by
    obtain ⟨z,b,hs⟩ := sep i j ne
    apply separate_vertices (innerₗ E (Q z)) b
    intro v hv
    rw [hf,hf]
    exact hs v hv
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have hm : f i 0 ∈ f i '' P := ⟨0,interior_subset hi,rfl⟩
    exact Set.disjoint_left.mp (disj i j ne) hm (by rw [← eq]; exact hm)
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (disj i j fun e => ne (congrArg f e)).mono interior_subset interior_subset
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    rw [hf]
    simpa using centers i
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right hd.le measureReal_nonneg).trans mass

open OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1 in
/-- An upper-density shortfall would survive enlargement to one
generic rational polytope. Thus the same single packing works for
all positive losses in the target. -/
theorem bound_of_certificates (perturb : H1) (cert : H2)
    {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (0 : E) ∈ interior K) (ha : ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K)) :
    ∃ φ : ℕ → E ≃ᵢ E, IsPacking K φ ∧
      Real.pi / Real.sqrt 18 ≤ upperDensity (⋃ i, φ i '' K) := by
  obtain ⟨φ,hφ,eq⟩ := optimal_attained hK hc hi
  refine ⟨φ,hφ,?_⟩
  rw [eq]
  by_contra! gap
  obtain ⟨a,low,high⟩ := exists_between gap
  obtain ⟨vp,vh⟩ := difference_bound hK hc hi
  have ap : 0 < a := (vp.trans_le vh).trans low
  let t := (Real.pi / Real.sqrt 18) * volume.real K / a
  have lt : volume K < ENNReal.ofReal t := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt hK.measure_lt_top.ne).mpr
    change volume.real K < t
    dsimp only [t]
    rw [lt_div_iff₀ ap,mul_comm (volume.real K)]
    exact mul_lt_mul_of_pos_right high (body_pos hK hi)
  obtain ⟨U,sub,ho,small⟩ := hK.exists_isOpen_lt_of_lt _ lt
  obtain ⟨W,wp,ws,stable⟩ := asymmetric_outer hK (interior_subset hi) ha
  obtain ⟨V,hq,hg,incl,bound⟩ := generic_outer perturb hK hc
    (ho.inter wp) (Set.subset_inter sub ws)
  let P := convexHull ℝ (V : Set E)
  have hp : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have pc : Convex ℝ P := convex_convexHull ℝ _
  have pi : (0 : E) ∈ interior P := interior_mono incl hi
  have pa := stable P incl (bound.trans inter_subset_right)
  have hgP := polytope_bound cert V hq hg pi pa
  have ht : volume.real P < t :=
    ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (bound.trans inter_subset_left)).trans_lt small)
  have down := transfer_counts hK hc hi hp pc incl kepler_const_pos hgP
  have big : a < (Real.pi / Real.sqrt 18) * volume.real K / volume.real P := by
    apply (lt_div_iff₀ (body_pos hp pi)).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ ap).mp ht
  exact (not_lt_of_ge down) (low.trans big)

theorem main : H1 → H2 → OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1.H2 := by
  intro perturb cert K hK hc hi ha _ ε hε
  obtain ⟨φ,hφ,good⟩ := bound_of_certificates perturb cert hK hc hi ha
  exact ⟨φ,hφ,(sub_le_self _ hε.le).trans good⟩

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1_H2_R1
