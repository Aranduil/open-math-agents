import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

/-!
# Periodic dynamics and embedded adding machines

At a limit of an open fixed region, saturate a small coordinate ball by all
translations. The translates share the center, so their union is connected.
A compactness argument keeps even its closure inside the coordinate chart.

On this bounded domain one generator suffices. Either every point is periodic,
or an orbit embeds the entire group and carries addition by one. In the latter
case all multiples of sufficiently high prime powers return uniformly close
to the identity on the whole domain. Only the two Euclidean dynamical
statements below remain as hypotheses.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H1_R2

open Set Metric Filter Topology


/-- Rigidity of pointwise periodic homeomorphisms with a fixed open patch. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ D : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ∀ T S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContinuousOn T D → ContinuousOn S D → MapsTo T D D → MapsTo S D D →
    LeftInvOn S T D → LeftInvOn T S D →
    (interior {x ∈ D | T x = x}).Nonempty →
    (∀ x ∈ D, ∃ m : ℕ, 0 < m ∧ T^[m] x = x) → ∀ x ∈ D, T x = x

/-- A uniformly recurrent homeomorphism with these prime-power returns and
a fixed open patch cannot carry the adding machine for the same prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (p : ℕ) [Fact p.Prime],
    ∀ D : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen D → IsConnected D → Bornology.IsBounded D →
    ∀ T S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContinuousOn T D → ContinuousOn S D → MapsTo T D D → MapsTo S D D →
    LeftInvOn S T D → LeftInvOn T S D →
    (interior {x ∈ D | T x = x}).Nonempty →
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ m : ℕ, ∀ x ∈ D, dist (T^[p ^ k * m] x) x < ε) →
    ¬ ∃ j : ℤ_[p] → EuclideanSpace ℝ (Fin n), IsClosedEmbedding j ∧
      range j ⊆ D ∧ ∀ a, T (j a) = j (a + 1)

variable {p n : ℕ} [Fact p.Prime]

/-- The stabilizer of a point contains all multiples of any one of its elements. -/
theorem multiples {X : Type} [TopologicalSpace X] [T2Space X]
    (f : ℤ_[p] → X) (hf : Continuous f) (g : ℤ_[p])
    (step : ∀ a, f (a + g) = f a) (b : ℤ_[p]) : f (b * g) = f 0 := by
  have hc : IsClosed {a : ℤ_[p] | f (a * g) = f 0} :=
    isClosed_eq (hf.comp (continuous_id.mul continuous_const)) continuous_const
  refine closure_minimal ?_ hc (PadicInt.denseRange_natCast b)
  rintro _ ⟨m, rfl⟩
  change f ((m : ℤ_[p]) * g) = f 0
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, step, ih]

/-- A collision in a continuous orbit forces a prime-power period. -/
theorem periodic_of_collision {X : Type} [TopologicalSpace X] [T2Space X]
    (f : ℤ_[p] → X) (hf : Continuous f)
    (shift : ∀ a b, f a = f b → ∀ c, f (c + a) = f (c + b))
    (h : ¬ Function.Injective f) : ∃ k : ℕ, f ((p : ℤ_[p]) ^ k) = f 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨a,b,he,hab⟩ := h
  let g := a - b
  have hg : g ≠ 0 := sub_ne_zero.mpr hab
  have hs (c : ℤ_[p]) : f (c + g) = f c := by
    have ht := shift a b he (c - b)
    rw [sub_add_cancel, ← show c + g = c - b + a by dsimp [g]; abel] at ht
    exact ht
  let u := PadicInt.unitCoeff hg
  refine ⟨g.valuation, ?_⟩
  have hu : (↑(u⁻¹) : ℤ_[p]) * g = (p : ℤ_[p]) ^ g.valuation := by
    calc
      _ = (↑(u⁻¹) : ℤ_[p]) * (u * (p : ℤ_[p]) ^ g.valuation) :=
        congrArg _ (PadicInt.unitCoeff_spec hg)
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← hu]
  exact multiples f hf g hs _

variable {Y : Type} [TopologicalSpace Y]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]

/-- Saturate a ball while keeping the closure of its coordinate image in the chart. -/
theorem domain (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    {y : Y} (hy : y ∈ e.source) (fix : ∀ a : ℤ_[p], a +ᵥ y = y) :
    ∃ W : Set Y, IsOpen W ∧ IsConnected W ∧ y ∈ W ∧ W ⊆ e.source ∧
      (∀ a : ℤ_[p], ∀ z ∈ W, a +ᵥ z ∈ W) ∧
      IsCompact (closure (e '' W)) ∧ closure (e '' W) ⊆ e.target := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hy))
  let A := e.source ∩ e ⁻¹' ball (e y) r
  have ho : IsOpen A := e.isOpen_inter_preimage isOpen_ball
  have hsub : (univ : Set ℤ_[p]) ×ˢ {y} ⊆
      (fun z : ℤ_[p] × Y => z.1 +ᵥ z.2) ⁻¹' A := by
    rintro ⟨a,z⟩ ⟨_,hz⟩
    change z = y at hz
    change a +ᵥ z ∈ A
    rw [hz, fix]
    exact ⟨hy, mem_ball_self hr⟩
  obtain ⟨G,V,_,hv,hg,hyv,hgv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (ho.preimage continuous_vadd) hsub
  obtain ⟨s,hs,hsb⟩ := Metric.isOpen_iff.mp (e.symm.isOpen_inter_preimage hv)
    (e y) ⟨e.map_source hy, by simpa only [mem_preimage,e.left_inv hy] using hyv (mem_singleton y)⟩
  let B := e.symm '' ball (e y) s
  have hbt : ball (e y) s ⊆ e.target := fun _ hz => (hsb hz).1
  have hbo : IsOpen B := e.symm.isOpen_image_of_subset_source isOpen_ball hbt
  have hby : y ∈ B := ⟨e y, mem_ball_self hs, e.left_inv hy⟩
  have hbc : IsPreconnected B :=
    (convex_ball (e y) s).isPreconnected.image e.symm (e.continuousOn_invFun.mono hbt)
  let W := ⋃ a : ℤ_[p], (fun z : Y => a +ᵥ z) '' B
  have hwa : W ⊆ A := by
    intro z hz
    obtain ⟨a,x,⟨w,hw,rfl⟩,rfl⟩ := mem_iUnion.mp hz
    exact hgv (show (a,e.symm w) ∈ G ×ˢ V from ⟨hg (mem_univ a),(hsb hw).2⟩)
  have hall (a : ℤ_[p]) : y ∈ (fun z : Y => a +ᵥ z) '' B := ⟨y,hby,fix a⟩
  have hyw : y ∈ W := mem_iUnion.mpr ⟨0,hall 0⟩
  have hwc : IsPreconnected W :=
    isPreconnected_iUnion ⟨y,mem_iInter.mpr hall⟩ fun _ =>
      hbc.image _ (continuous_const.vadd continuous_id).continuousOn
  have hcl : closure (e '' W) ⊆ closedBall (e y) r :=
    closure_minimal (image_subset_iff.mpr fun _ hz => ball_subset_closedBall (hwa hz).2)
      isClosed_closedBall
  refine ⟨W,isOpen_iUnion (fun a => isOpenMap_vadd a B hbo),⟨⟨y,hyw⟩,hwc⟩,hyw,
    fun _ hz => (hwa hz).1,?_,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
    hcl.trans hb⟩
  intro a z hz
  obtain ⟨b,w,hw,rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨a+b,w,hw,add_vadd a b w⟩

theorem iterate_one {X : Type} (g : ℤ_[p] → X → X) (x : X) (hz : g 0 x = x)
    (ha : ∀ a b, g a (g b x) = g (a + b) x)
    (l : ℕ) : (g 1)^[l] x = g (l : ℤ_[p]) x := by
  induction l with
  | zero => simpa using hz.symm
  | succ l ih => rw [Function.iterate_succ_apply', ih, ha, Nat.cast_succ, add_comm]

/-- Joint continuity on the compact closure gives one return scale for all
points, and for every multiple of the return time. -/
theorem returns {D : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact (closure D))
    (g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hc : ContinuousOn (Function.uncurry g) (univ ×ˢ closure D))
    (hz : ∀ x ∈ D, g 0 x = x)
    (ha : ∀ x ∈ D, ∀ a b, g a (g b x) = g (a + b) x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ m : ℕ, ∀ x ∈ D, dist ((g 1)^[p ^ k * m] x) x < ε := by
  have hu := (isCompact_univ.prod hK).uniformContinuousOn_of_continuous hc
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have ht : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (show ‖(p : ℤ_[p]) ^ 1‖ < 1 by
      rw [PadicInt.norm_p_pow, zpow_neg, zpow_natCast, pow_one]
      exact inv_lt_one_of_one_lt₀ hp)
  obtain ⟨k,hk⟩ := (ht.eventually (ball_mem_nhds _ hδ)).exists
  refine ⟨k,fun m x hx => ?_⟩
  have hs : ‖((p ^ k * m : ℕ) : ℤ_[p])‖ < δ := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ ‖(p : ℤ_[p]) ^ k‖ * ‖(m : ℤ_[p])‖ := norm_mul_le _ _
      _ ≤ ‖(p : ℤ_[p]) ^ k‖ := mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
      _ < δ := by simpa [mem_ball] using hk
  have hh := hclose (((p ^ k * m : ℕ) : ℤ_[p]),x) ⟨mem_univ _,subset_closure hx⟩
    (0,x) ⟨mem_univ _,subset_closure hx⟩
    (by simpa [Prod.dist_eq, max_lt_iff, hδ] using hs)
  rw [iterate_one g x (hz x hx) (ha x hx)]
  simpa only [Function.uncurry_apply_pair, hz x hx] using hh

/-- Apply the two dynamical statements in coordinates. -/
theorem rigidity (h1 : H1) (h2 : H2) (hn : 4 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} (ho : IsOpen D) (hd : IsConnected D)
    (hK : IsCompact (closure D))
    (g : ℤ_[p] → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hc : ContinuousOn (Function.uncurry g) (univ ×ˢ closure D))
    (hm : ∀ a, MapsTo (g a) D D)
    (hz : ∀ x ∈ D, g 0 x = x)
    (ha : ∀ x ∈ D, ∀ a b, g a (g b x) = g (a + b) x)
    (hf : (interior {x ∈ D | g 1 x = x}).Nonempty) :
    ∀ x ∈ D, g 1 x = x := by
  have hb : Bornology.IsBounded D := hK.isBounded.subset subset_closure
  have cont (a : ℤ_[p]) : ContinuousOn (g a) D :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_univ a,subset_closure hx⟩)
  have hL : LeftInvOn (g (-1)) (g 1) D := by
    intro x hx
    rw [ha x hx, neg_add_cancel, hz x hx]
  have hR : LeftInvOn (g 1) (g (-1)) D := by
    intro x hx
    rw [ha x hx, add_neg_cancel, hz x hx]
  have hno := h2 n hn p D ho hd hb (g 1) (g (-1)) (cont _) (cont _) (hm _) (hm _) hL hR hf
    (returns hK g hc hz ha)
  apply h1 n hn D ho hd hb (g 1) (g (-1)) (cont _) (cont _) (hm _) (hm _) hL hR hf
  intro x hx
  let j := fun a : ℤ_[p] => g a x
  have hj : Continuous j := hc.comp_continuous (continuous_id.prodMk continuous_const)
    (fun a => ⟨mem_univ a,subset_closure hx⟩)
  have hninj : ¬ Function.Injective j := by
    intro hi
    apply hno
    refine ⟨j,hj.isClosedEmbedding hi,?_,fun a => ?_⟩
    · rintro _ ⟨a,rfl⟩
      exact hm a hx
    · exact (ha x hx 1 a).trans (by rw [add_comm])
  have shift (a b : ℤ_[p]) (he : j a = j b) (c : ℤ_[p]) : j (c+a) = j (c+b) := by
    exact (ha x hx c a).symm.trans ((congrArg (g c) he).trans (ha x hx c b))
  obtain ⟨k,hk⟩ := periodic_of_collision j hj shift hninj
  refine ⟨p ^ k,pow_pos (Fact.out : p.Prime).pos _,?_⟩
  rw [iterate_one g x (hz x hx) (ha x hx), Nat.cast_pow]
  exact hk.trans (hz x hx)

variable [T2Space Y]

/-- Propagate the interior of the fixed set across its closure. -/
theorem propagate (h1 : H1) (h2 : H2) (hn : 4 ≤ n)
    (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    {y : Y} (hy : y ∈ e.source)
    (hlim : y ∈ closure (interior {z : Y | (1 : ℤ_[p]) +ᵥ z = z})) :
    y ∈ interior {z : Y | (1 : ℤ_[p]) +ᵥ z = z} := by
  let F := {z : Y | (1 : ℤ_[p]) +ᵥ z = z}
  have hfy : (1 : ℤ_[p]) +ᵥ y = y :=
    closure_minimal interior_subset
      (isClosed_eq (continuous_const.vadd continuous_id) continuous_id : IsClosed F) hlim
  have fix (a : ℤ_[p]) : a +ᵥ y = y := by
    have step (b : ℤ_[p]) : (b + 1) +ᵥ y = b +ᵥ y := by rw [add_vadd, hfy]
    simpa using multiples (fun b : ℤ_[p] => b +ᵥ y)
      (continuous_id.vadd continuous_const) 1 step a
  obtain ⟨W,ho,hw,hyw,hws,hinv,hK,hct⟩ := domain e hy fix
  let D := e '' W
  let g := fun (a : ℤ_[p]) (x : EuclideanSpace ℝ (Fin n)) => e (a +ᵥ e.symm x)
  have hd : IsOpen D := e.isOpen_image_of_subset_source ho hws
  have hdc : IsConnected D := hw.image e (e.continuousOn.mono hws)
  have he (a : ℤ_[p]) (z : Y) (hz : z ∈ W) : g a (e z) = e (a +ᵥ z) := by
    simp only [g,e.left_inv (hws hz)]
  have hm (a : ℤ_[p]) : MapsTo (g a) D D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hinv a z hz,(he a z hz).symm⟩
  have hz : ∀ x ∈ D, g 0 x = x := by
    rintro _ ⟨z,hz,rfl⟩
    rw [he 0 z hz,zero_vadd]
  have ha : ∀ x ∈ D, ∀ a b, g a (g b x) = g (a + b) x := by
    rintro _ ⟨z,hz,rfl⟩ a b
    rw [he b z hz, he a _ (hinv b z hz), he _ z hz, add_vadd]
  have hc : ContinuousOn (Function.uncurry g) (univ ×ˢ closure D) := by
    have hs : ContinuousOn (fun z : ℤ_[p] × EuclideanSpace ℝ (Fin n) =>
        z.1 +ᵥ e.symm z.2) (univ ×ˢ closure D) :=
      continuous_fst.continuousOn.vadd
        (e.continuousOn_invFun.comp continuous_snd.continuousOn (fun _ hx => hct hx.2))
    refine e.continuousOn.comp hs ?_
    rintro ⟨a,x⟩ ⟨_,hx⟩
    have hcont : ContinuousAt (fun w => a +ᵥ e.symm w) x :=
      continuousAt_const.vadd (e.symm.continuousAt (hct hx))
    have hmem : a +ᵥ e.symm x ∈ closure (e.symm '' D) := by
      apply mem_closure_iff_nhds.mpr
      intro U hU
      obtain ⟨_,hu,z,hz,rfl⟩ := mem_closure_iff_nhds.mp hx _ (hcont.preimage_mem_nhds hU)
      refine ⟨_,hu,g a (e z),hm a (mem_image_of_mem _ hz),?_⟩
      rw [he a z hz,e.left_inv (hws (hinv a z hz))]
      simp only [e.left_inv (hws hz)]
    have hcomp := hK.image_of_continuousOn (e.continuousOn_invFun.mono hct)
    obtain ⟨w,hw,hew⟩ := closure_minimal (image_mono subset_closure) hcomp.isClosed hmem
    change a +ᵥ e.symm x ∈ e.source
    rw [← hew]
    exact e.map_target (hct hw)
  have hf : (interior {x ∈ D | g 1 x = x}).Nonempty := by
    obtain ⟨z,hzw,hzf⟩ := (mem_closure_iff_nhds.mp hlim W (ho.mem_nhds hyw))
    have hsub : e '' (W ∩ interior F) ⊆ {x ∈ D | g 1 x = x} := by
      rintro _ ⟨w,⟨hw,hf⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hw,(he 1 w hw).trans (congrArg e (show w ∈ F from interior_subset hf))⟩
    have hop := e.isOpen_image_of_subset_source (ho.inter isOpen_interior)
      (inter_subset_left.trans hws : W ∩ interior F ⊆ e.source)
    exact ⟨e z,interior_maximal hsub hop ⟨z,⟨hzw,hzf⟩,rfl⟩⟩
  have hr := rigidity h1 h2 hn hd hdc hK g hc hm hz ha hf
  have hsub : W ⊆ F := fun z hzw => e.injOn (hws (hinv 1 z hzw)) (hws hzw)
    ((he 1 z hzw).symm.trans (hr (e z) (mem_image_of_mem _ hzw)))
  exact interior_maximal hsub ho hyw

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1.H1 := by
  rintro h1 h2 n hn Y _ _ _ _ _ p _ _ _ hfaith ⟨U,ho,hu,hfix⟩
  let F := {z : Y | (1 : ℤ_[p]) +ᵥ z = z}
  have hsub : U ⊆ F := fun z hz => hfix 1 z hz
  have hcl : IsClosed (interior F) := by
    apply closure_subset_iff_isClosed.mp
    intro y hy
    exact propagate h1 h2 hn (chartAt (EuclideanSpace ℝ (Fin n)) y)
      (mem_chart_source _ _) hy
  have hall := (show IsClopen (interior F) from ⟨hcl,isOpen_interior⟩).eq_univ
    (hu.mono (interior_maximal hsub ho))
  have h10 : (1 : ℤ_[p]) = 0 := by
    apply hfaith.eq_of_vadd_eq_vadd
    intro y
    rw [zero_vadd]
    change y ∈ F
    exact interior_subset (show y ∈ interior F by rw [hall]; trivial)
  exact one_ne_zero h10

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1_H1_R2
