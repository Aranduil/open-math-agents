import OMAReductions.R_segment_number_three_nontrivial_knots_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Every diagram can be changed into three simple arcs 0, 1, 2 with 1 over 2 and 2 over 0.

A knot is a piecewise linear loop `γ` cut into arcs. In the state `St m γ τ` the second coordinate is
injective on the first arc `B` and the first coordinate is injective on each of the other `m - 1` arcs.
An edge of a polygon is such an arc, so every diagram gives a state. One round removes one arc:
* `heights`: new heights over the same shadow; `B` lies at height 0, the next arc `T` crosses `B` at
  height 1 or -1, all other strands cross `B` at height 2 or -2;
* `round1`: one explicit homeomorphism (`fing`) pushes the crossings of `T` with `B` along `B` and
  off its start, so that the shadow of `B` and `T` together is a simple arc; the first coordinate of the
  other arcs does not change;
* `round2`: new heights which increase along `B` and `T`, then a quarter turn.
With two arcs left both arcs have a simple shadow. The third arc is a short end piece without crossings.
General position (`generic_poly`) follows the proof of the step H1 of the same reduction.
-/

namespace OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H2
open OMA.S_segment_number_three_nontrivial_knots

/-- Piecewise linear: one-sided affine germs at every point. -/
def PL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  ∀ t, ∃ ε : ℝ, 0 < ε ∧ ∃ u v : E, ∀ s, 0 ≤ s → s ≤ ε →
    f (t + s) = f t + s • u ∧ f (t - s) = f t - s • v

section PLbasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PL.congr {f g : ℝ → E} (hf : PL f) (h : ∀ t, f t = g t) : PL g := by
  have : f = g := funext h
  exact this ▸ hf

theorem PL.const (c : E) : PL (fun _ : ℝ => c) := fun t =>
  ⟨1, one_pos, 0, 0, fun s _ _ => by simp⟩

theorem PL.id' : PL (fun t : ℝ => t) := fun t =>
  ⟨1, one_pos, 1, 1, fun s _ _ => by simp⟩

theorem PL.add {f g : ℝ → E} (hf : PL f) (hg : PL g) : PL (fun t => f t + g t) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  obtain ⟨e', he', u', v', h'⟩ := hg t
  refine ⟨min e e', lt_min he he', u + u', v + v', fun s h0 h1 => ?_⟩
  obtain ⟨a, b⟩ := h s h0 (h1.trans (min_le_left _ _))
  obtain ⟨a', b'⟩ := h' s h0 (h1.trans (min_le_right _ _))
  simp only [a, b, a', b']
  constructor <;> module

theorem PL.smul (c : ℝ) {f : ℝ → E} (hf : PL f) : PL (fun t => c • f t) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  refine ⟨e, he, c • u, c • v, fun s h0 h1 => ?_⟩
  obtain ⟨a, b⟩ := h s h0 h1
  simp only [a, b]
  constructor <;> module

theorem PL.lin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) {f : ℝ → E}
    (hf : PL f) : PL (fun t => L (f t)) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  refine ⟨e, he, L u, L v, fun s h0 h1 => ?_⟩
  obtain ⟨a, b⟩ := h s h0 h1
  simp only [a, b, map_add, map_sub, map_smul]
  exact ⟨trivial, trivial⟩

theorem PL.mulc (c : ℝ) {f : ℝ → ℝ} (hf : PL f) : PL (fun t => c * f t) := hf.smul c
theorem PL.neg {f : ℝ → ℝ} (hf : PL f) : PL (fun t => - f t) := (hf.mulc (-1)).congr fun t => by ring
theorem PL.sub {f g : ℝ → ℝ} (hf : PL f) (hg : PL g) : PL (fun t => f t - g t) :=
  (hf.add hg.neg).congr fun t => by ring

theorem PL.comp {g : ℝ → E} {f : ℝ → ℝ} (hg : PL g) (hf : PL f) : PL (fun t => g (f t)) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  obtain ⟨e', he', U, V, h'⟩ := hg (f t)
  have hM : 0 < |u| + |v| + 1 := by positivity
  refine ⟨min e (e' / (|u| + |v| + 1)), lt_min he (div_pos he' hM),
    if 0 ≤ u then u • U else u • V, if 0 ≤ v then v • V else v • U, fun s h0 h1 => ?_⟩
  obtain ⟨a, b⟩ := h s h0 (h1.trans (min_le_left _ _))
  have h2 : s * (|u| + |v| + 1) ≤ e' := (le_div_iff₀ hM).mp (h1.trans (min_le_right _ _))
  have hu : s * |u| ≤ e' := by nlinarith [abs_nonneg u, abs_nonneg v]
  have hv : s * |v| ≤ e' := by nlinarith [abs_nonneg u, abs_nonneg v]
  simp only [a, b, smul_eq_mul]
  constructor
  · split_ifs with hc
    · rw [abs_of_nonneg hc] at hu
      rw [(h' (s * u) (by positivity) hu).1]; module
    · push Not at hc
      rw [abs_of_neg hc] at hu
      have := (h' (s * -u) (by nlinarith) hu).2
      rw [show f t + s * u = f t - s * -u by ring, this]; module
  · split_ifs with hc
    · rw [abs_of_nonneg hc] at hv
      rw [(h' (s * v) (by positivity) hv).2]; module
    · push Not at hc
      rw [abs_of_neg hc] at hv
      have := (h' (s * -v) (by nlinarith) hv).1
      rw [show f t - s * v = f t + s * -v by ring, this]; module

theorem PL.glue {f g : ℝ → E} (hf : PL f) (hg : PL g) (c : ℝ) (hc : f c = g c) :
    PL (fun t => if t ≤ c then f t else g t) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  obtain ⟨e', he', u', v', h'⟩ := hg t
  rcases lt_trichotomy t c with htc | htc | htc
  · refine ⟨min e (c - t), lt_min he (by linarith), u, v, fun s h0 h1 => ?_⟩
    have h2 := h1.trans (min_le_right _ _)
    simp only [show t + s ≤ c by linarith, show t - s ≤ c by linarith, htc.le, if_true]
    exact h s h0 (h1.trans (min_le_left _ _))
  · subst htc
    refine ⟨min e e', lt_min he he', u', v, fun s h0 h1 => ?_⟩
    simp only [show t - s ≤ t by linarith, le_refl, if_true]
    refine ⟨?_, (h s h0 (h1.trans (min_le_left _ _))).2⟩
    split_ifs with h3
    · have : s = 0 := by linarith
      subst this; simp
    · rw [hc]; exact (h' s h0 (h1.trans (min_le_right _ _))).1
  · refine ⟨min e' ((t - c) / 2), lt_min he' (by linarith), u', v', fun s h0 h1 => ?_⟩
    have h2 := h1.trans (min_le_right _ _)
    simp only [show ¬ t + s ≤ c by linarith, show ¬ t - s ≤ c by linarith, show ¬ t ≤ c by linarith, if_false]
    exact h' s h0 (h1.trans (min_le_left _ _))

theorem PL.abs' : PL (fun t : ℝ => |t|) :=
  (PL.glue (f := fun t => - t) (g := fun t => t) PL.id'.neg PL.id' 0 (by simp)).congr fun t => by
    split_ifs with h
    · exact (abs_of_nonpos h).symm
    · exact (abs_of_pos (not_le.mp h)).symm

theorem PL.absP {f : ℝ → ℝ} (hf : PL f) : PL (fun t => |f t|) := PL.abs'.comp hf

theorem PL.maxP {f g : ℝ → ℝ} (hf : PL f) (hg : PL g) : PL (fun t => max (f t) (g t)) :=
  (((hf.add hg).add (hf.sub hg).absP).mulc (1/2)).congr fun t => by
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem PL.minP {f g : ℝ → ℝ} (hf : PL f) (hg : PL g) : PL (fun t => min (f t) (g t)) :=
  (hf.neg.maxP hg.neg).neg.congr fun t => by rw [max_neg_neg, neg_neg]

theorem PL.continuous {f : ℝ → E} (hf : PL f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨e, he, u, v, h⟩ := hf t
  have hc : ContinuousAt (fun x => f t + (max (x - t) 0) • u - (max (t - x) 0) • v) t := by
    apply Continuous.continuousAt; fun_prop
  refine hc.congr ?_
  filter_upwards [Metric.ball_mem_nhds t he] with x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  rcases le_total t x with hx' | hx'
  · have := (h (x - t) (by linarith) (by linarith)).1
    rw [max_eq_left (by linarith : 0 ≤ x - t), max_eq_right (by linarith : t - x ≤ 0), ← this]; simp
  · have := (h (t - x) (by linarith) (by linarith)).2
    rw [max_eq_right (by linarith : x - t ≤ 0), max_eq_left (by linarith : 0 ≤ t - x)]
    rw [show t - (t - x) = x by ring] at this
    rw [this]; simp

theorem PL.interp (F : Finset ℝ) (v : ℝ → ℝ) : ∃ f : ℝ → ℝ, PL f ∧ ∀ t ∈ F, f t = v t := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, PL.const 0, by simp⟩
  | insert a F ha ih =>
    obtain ⟨f, hf, hv⟩ := ih
    obtain ⟨d, hd, hdF⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ F, d ≤ |t - a| := by
      rcases F.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨m, hm, hmin⟩ := F.exists_min_image (fun t => |t - a|) h
        exact ⟨|m - a|, abs_pos.mpr (sub_ne_zero.mpr fun h => ha (h ▸ hm)), hmin⟩
    refine ⟨fun t => f t + (v a - f a) * max 0 (1 - (1 / d) * |t - a|),
      hf.add (PL.mulc _ (PL.maxP (PL.const 0) ((PL.const 1).sub (PL.mulc _ (PL.absP (PL.id'.sub (PL.const a))))))), ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp
    · have h1 := hdF t ht
      have h2 : 1 ≤ (1 / d) * |t - a| := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]; linarith
      simp only [max_eq_left (by linarith : 1 - (1 / d) * |t - a| ≤ 0), mul_zero, add_zero]
      exact hv t ht
end PLbasic

section Iso
theorem ai_trans {A B C : Set Space} (h : AmbientIsotopic A B) (h' : AmbientIsotopic B C) :
    AmbientIsotopic A C := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := h'
  refine ⟨F.trans G, fun p => ?_, fun x => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hG, hF]
  · rw [Homeomorph.trans_apply, hF0, hG0]
  · rw [← hG1, ← hF1, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    have hx : F (1, x) = (1, (F (1, x)).2) := Prod.ext (hF (1, x)) rfl
    rw [Homeomorph.trans_apply, ← hx]

/-- A continuous family of maps with a continuous family of inverses is an ambient isotopy. -/
theorem ai_of_family {ι : Type*} (f g : ℝ → Space → Space)
    (hf : Continuous fun p : ℝ × Space => f p.1 p.2) (hg : Continuous fun p : ℝ × Space => g p.1 p.2)
    (h1 : ∀ t x, g t (f t x) = x) (h2 : ∀ t x, f t (g t x) = x) (h0 : ∀ x, f 0 x = x)
    (γ γ' : ι → Space) (hγ : ∀ i, f 1 (γ i) = γ' i) : AmbientIsotopic (Set.range γ) (Set.range γ') := by
  let H : (unitInterval × Space) ≃ₜ (unitInterval × Space) :=
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, g p.1 p.2)
      left_inv := fun p => Prod.ext rfl (h1 _ _)
      right_inv := fun p => Prod.ext rfl (h2 _ _)
      continuous_toFun := continuous_fst.prodMk
        (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (hg.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) }
  refine ⟨H, fun _ => rfl, fun x => Prod.ext rfl (h0 x), ?_⟩
  rw [← Set.range_comp]
  congr 1
  funext i
  exact hγ i

theorem continuous_mk3 {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => (!₂[a x, b x, c x] : Space) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

theorem continuous_co (i : Fin 3) : Continuous fun x : Space => x i := by fun_prop

/-- Expanding continuous families of maps of the line have continuous inverses. -/
theorem expand_inv {A : Type*} [TopologicalSpace A] (G : A → ℝ → ℝ)
    (hG : Continuous fun p : A × ℝ => G p.1 p.2)
    (hexp : ∀ a w₁ w₂, w₁ ≤ w₂ → w₂ - w₁ ≤ G a w₂ - G a w₁) :
    ∃ I : A → ℝ → ℝ, (Continuous fun p : A × ℝ => I p.1 p.2) ∧ (∀ a w, I a (G a w) = w) ∧
      ∀ a w, G a (I a w) = w := by
  have hc : ∀ a, Continuous (G a) := fun a => hG.comp (continuous_const.prodMk continuous_id)
  have habs : ∀ a w₁ w₂, |w₂ - w₁| ≤ |G a w₂ - G a w₁| := by
    intro a w₁ w₂
    rcases le_total w₁ w₂ with h | h
    · rw [abs_of_nonneg (by linarith)]; exact (hexp a _ _ h).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm]
      exact (hexp a _ _ h).trans (le_abs_self _)
  have hs : ∀ a v, ∃ w, G a w = v := by
    intro a v
    have h1 := hexp a 0 (|v - G a 0|) (abs_nonneg _)
    have h2 := hexp a (-|v - G a 0|) 0 (by simp)
    have h3 := le_abs_self (v - G a 0)
    have h4 := neg_abs_le (v - G a 0)
    have := intermediate_value_Icc (a := -|v - G a 0|) (b := |v - G a 0|)
      (by linarith [abs_nonneg (v - G a 0)]) (hc a).continuousOn
    obtain ⟨w, _, hw⟩ := this ⟨by linarith, by linarith⟩
    exact ⟨w, hw⟩
  choose I hI using hs
  refine ⟨I, ?_, fun a w => ?_, hI⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨a, v⟩
    have hlim : Filter.Tendsto (fun p : A × ℝ => p.2 - G p.1 (I a v)) (nhds (a, v)) (nhds 0) := by
      have hc2 : Continuous (fun p : A × ℝ => p.2 - G p.1 (I a v)) :=
        continuous_snd.sub (hG.comp (continuous_fst.prodMk continuous_const))
      have := hc2.tendsto (a, v)
      simpa [hI] using this
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using hlim.abs)
    rw [Real.dist_eq]
    have := habs p.1 (I a v) (I p.1 p.2)
    rwa [hI] at this
  · have := habs a w (I a (G a w))
    rw [hI, sub_self, abs_zero] at this
    linarith [abs_nonpos_iff.mp this]

/-- Fibre lemma: change of heights over the first two coordinates. `D` is the finite set of multiple
points of the shadow, and over each of them the new heights come from the old ones by an increasing
affine map. -/
theorem fibre {γ : ℝ → Space} {k : ℝ → ℝ} (hγ : Continuous γ) (hk : Continuous k)
    (hcl : γ 0 = γ 1) (hkcl : k 0 = k 1)
    (D : Set (ℝ × ℝ)) (hD : D.Finite) (α β : ℝ × ℝ → ℝ) (hα : ∀ c, 0 < α c)
    (hin : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t →
      γ s 0 = γ t 0 → γ s 1 = γ t 1 → (γ s 0, γ s 1) ∈ D)
    (hval : ∀ s ∈ Set.Ico (0:ℝ) 1, (γ s 0, γ s 1) ∈ D →
      k s = α (γ s 0, γ s 1) * γ s 2 + β (γ s 0, γ s 1)) :
    AmbientIsotopic (γ '' Set.Ico 0 1) ((fun t => (!₂[γ t 0, γ t 1, k t] : Space)) '' Set.Ico 0 1) := by
  classical
  -- extend log α
  have := hD.to_subtype
  have : DiscreteTopology D := hD.isDiscrete.to_subtype
  obtain ⟨l, hl⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ) hD.isClosed
    (⟨fun c : D => Real.log (α c), continuous_of_discreteTopology⟩ : C(D, ℝ))
  have hl' : ∀ c ∈ D, l c = Real.log (α c) := fun c hc => by
    have := DFunLike.congr_fun hl ⟨c, hc⟩; simpa using this
  let sh : ℝ → ℝ × ℝ := fun t => (γ t 0, γ t 1)
  have hsh : Continuous sh := by
    exact ((continuous_co 0).comp hγ).prodMk ((continuous_co 1).comp hγ)
  let b : ℝ → ℝ := fun t => k t - Real.exp (l (sh t)) * γ t 2
  have hb : Continuous b := hk.sub ((Real.continuous_exp.comp (l.continuous.comp hsh)).mul
    ((continuous_co 2).comp hγ))
  have hwell0 : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, sh s = sh t → b s = b t := by
    intro s hs t ht hst
    by_cases h : s = t
    · rw [h]
    · have hsD : sh s ∈ D := hin s hs t ht h (congrArg Prod.fst hst) (congrArg Prod.snd hst)
      have htD : sh t ∈ D := hst ▸ hsD
      have e1 := hval s hs hsD
      have e2 := hval t ht htD
      change k s = α (sh s) * γ s 2 + β (sh s) at e1
      change k t = α (sh t) * γ t 2 + β (sh t) at e2
      simp only [b]
      rw [hl' _ hsD, hl' _ htD, Real.exp_log (hα _), Real.exp_log (hα _), e1, e2, hst]; ring
  have hred : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ s' ∈ Set.Ico (0:ℝ) 1, sh s' = sh s ∧ b s' = b s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · refine ⟨0, by simp, ?_, ?_⟩ <;> simp [sh, b, h, hcl, hkcl]
    · exact ⟨s, ⟨hs.1, h⟩, rfl, rfl⟩
  have hwell : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, sh s = sh t → b s = b t := by
    intro s hs t ht hst
    obtain ⟨s', hs', e1, e2⟩ := hred s hs
    obtain ⟨t', ht', e3, e4⟩ := hred t ht
    rw [← e2, ← e4]; exact hwell0 s' hs' t' ht' (by rw [e1, e3, hst])
  let q : Set.Icc (0:ℝ) 1 → sh '' Set.Icc 0 1 := fun s => ⟨sh s, s, s.2, rfl⟩
  have hqc : Continuous q := Continuous.subtype_mk (hsh.comp continuous_subtype_val) _
  have hqs : Function.Surjective q := by rintro ⟨_, s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
  have hq : Topology.IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  let b' : sh '' Set.Icc 0 1 → ℝ := fun c => b ((Function.surjInv hqs c : Set.Icc (0:ℝ) 1) : ℝ)
  have hb' : ∀ s, b' (q s) = b s := fun s => by
    refine hwell _ (Function.surjInv hqs (q s)).2 _ s.2 ?_
    exact congrArg Subtype.val (Function.surjInv_eq hqs (q s))
  have hb'c : Continuous b' := by
    rw [hq.continuous_iff]
    exact (hb.comp continuous_subtype_val).congr fun s => (hb' s).symm
  obtain ⟨B, hB⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ)
    ((isCompact_Icc.image hsh).isClosed) (⟨b', hb'c⟩ : C(sh '' Set.Icc 0 1, ℝ))
  have hB' : ∀ s ∈ Set.Ico (0:ℝ) 1, B (sh s) = b s := fun s hs => by
    have := DFunLike.congr_fun hB (q ⟨s, hs.1, hs.2.le⟩)
    have h2 := hb' ⟨s, hs.1, hs.2.le⟩
    simpa [q] using this.trans h2
  rw [Set.image_eq_range, Set.image_eq_range]
  let P : Space → ℝ × ℝ := fun x => (x 0, x 1)
  have hP : Continuous P := (continuous_co 0).prodMk (continuous_co 1)
  refine ai_of_family (fun t x => !₂[x 0, x 1, Real.exp (t * l (P x)) * x 2 + t * B (P x)])
    (fun t x => !₂[x 0, x 1, Real.exp (-(t * l (P x))) * (x 2 - t * B (P x))]) ?_ ?_ ?_ ?_ ?_ _ _ ?_
  · have h1 := l.continuous.comp (hP.comp (continuous_snd (X := ℝ) (Y := Space)))
    have h2 := B.continuous.comp (hP.comp (continuous_snd (X := ℝ) (Y := Space)))
    exact continuous_mk3 ((continuous_co 0).comp continuous_snd) ((continuous_co 1).comp continuous_snd)
      (((Real.continuous_exp.comp (continuous_fst.mul h1)).mul ((continuous_co 2).comp continuous_snd)).add
        (continuous_fst.mul h2))
  · have h1 := l.continuous.comp (hP.comp (continuous_snd (X := ℝ) (Y := Space)))
    have h2 := B.continuous.comp (hP.comp (continuous_snd (X := ℝ) (Y := Space)))
    exact continuous_mk3 ((continuous_co 0).comp continuous_snd) ((continuous_co 1).comp continuous_snd)
      ((Real.continuous_exp.comp (continuous_fst.mul h1).neg).mul (((continuous_co 2).comp continuous_snd).sub
        (continuous_fst.mul h2)))
  · intro t x
    ext i; fin_cases i <;> simp [P]
    rw [← mul_assoc, ← Real.exp_add]; simp
  · intro t x
    ext i; fin_cases i <;> simp [P]
    rw [← mul_assoc, ← Real.exp_add]; simp
  · intro x
    ext i; fin_cases i <;> simp [P]
  · rintro ⟨s, hs⟩
    have := hB' s hs
    ext i; fin_cases i <;> simp [P]
    change Real.exp (l (sh s)) * γ s 2 + B (sh s) = k s
    rw [this]; simp [b]
end Iso

section Generic
private noncomputable def mk3 (x y z : ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] private lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] private lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] private lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma space_ext {u w : Space} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def dot3 (u w : Space) : ℝ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2

private noncomputable def cross (u w : Space) : Space :=
  mk3 (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0)

private lemma dot3_comm (u w : Space) : dot3 u w = dot3 w u := by
  simp only [dot3]; ring

private lemma dot3_add_left (u₁ u₂ w : Space) :
    dot3 (u₁ + u₂) w = dot3 u₁ w + dot3 u₂ w := by
  simp only [dot3, PiLp.add_apply]; ring

private lemma dot3_add_right (u w₁ w₂ : Space) :
    dot3 u (w₁ + w₂) = dot3 u w₁ + dot3 u w₂ := by
  simp only [dot3, PiLp.add_apply]; ring

private lemma dot3_sub_left (u₁ u₂ w : Space) :
    dot3 (u₁ - u₂) w = dot3 u₁ w - dot3 u₂ w := by
  simp only [dot3, PiLp.sub_apply]; ring

private lemma dot3_sub_right (u w₁ w₂ : Space) :
    dot3 u (w₁ - w₂) = dot3 u w₁ - dot3 u w₂ := by
  simp only [dot3, PiLp.sub_apply]; ring

private lemma dot3_smul_left (c : ℝ) (u w : Space) :
    dot3 (c • u) w = c * dot3 u w := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot3_smul_right (c : ℝ) (u w : Space) :
    dot3 u (c • w) = c * dot3 u w := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot3_self_pos {u : Space} (hu : u ≠ 0) : 0 < dot3 u u := by
  by_contra h
  push Not at h
  apply hu
  apply space_ext <;> simp only [PiLp.zero_apply]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma dot3_self_eq_zero {u : Space} (h : dot3 u u = 0) : u = 0 := by
  by_contra hu
  linarith [dot3_self_pos hu]

private lemma cross3_self (u : Space) : cross u u = 0 := by
  apply space_ext <;> simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.zero_apply] <;> ring

private lemma cross_add_left (u₁ u₂ w : Space) :
    cross (u₁ + u₂) w = cross u₁ w + cross u₂ w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.add_apply] <;> ring

private lemma cross_sub_left (u₁ u₂ w : Space) :
    cross (u₁ - u₂) w = cross u₁ w - cross u₂ w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply] <;> ring

private lemma cross_smul_left (c : ℝ) (u w : Space) :
    cross (c • u) w = c • cross u w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_smul_right (c : ℝ) (u w : Space) :
    cross u (c • w) = c • cross u w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma dot3_cross_self_left (u w : Space) : dot3 (cross u w) u = 0 := by
  simp only [dot3, cross, mk3_zero, mk3_one, mk3_two]; ring

private lemma dot3_cross_self_right (u w : Space) : dot3 (cross u w) w = 0 := by
  simp only [dot3, cross, mk3_zero, mk3_one, mk3_two]; ring

private lemma cross_cross_right (z x y : Space) :
    cross z (cross x y) = (dot3 z y) • x - (dot3 z x) • y := by
  apply space_ext <;>
    simp only [cross, dot3, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma exists_smul_of_cross_eq_zero {u w : Space} (hu : u ≠ 0) (h : cross u w = 0) :
    ∃ c : ℝ, w = c • u := by
  have h0 : u 1 * w 2 - u 2 * w 1 = 0 := by
    have := congrArg (fun x : Space => x 0) h
    simpa only [cross, mk3_zero, PiLp.zero_apply] using this
  have h1 : u 2 * w 0 - u 0 * w 2 = 0 := by
    have := congrArg (fun x : Space => x 1) h
    simpa only [cross, mk3_one, PiLp.zero_apply] using this
  have h2 : u 0 * w 1 - u 1 * w 0 = 0 := by
    have := congrArg (fun x : Space => x 2) h
    simpa only [cross, mk3_two, PiLp.zero_apply] using this
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨w 0 / u 0, space_ext ?_ ?_ ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu0] <;> linarith
  · by_cases hu1 : u 1 ≠ 0
    · refine ⟨w 1 / u 1, space_ext ?_ ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu1] <;> linarith
    · have hu2 : u 2 ≠ 0 := by
        intro h2z
        apply hu
        exact space_ext (not_not.mp hu0) (not_not.mp hu1) h2z
      refine ⟨w 2 / u 2, space_ext ?_ ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu2] <;> linarith

private lemma exists_ortho_one (x : Space) : ∃ n : Space, n ≠ 0 ∧ dot3 n x = 0 := by
  by_cases h0 : x 0 ≠ 0
  · refine ⟨mk3 (-x 1) (x 0) 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : Space => v 1) h
      simp only [mk3_one, PiLp.zero_apply] at this
      exact h0 this
    · simp only [dot3, mk3_zero, mk3_one, mk3_two]; ring
  · refine ⟨mk3 1 0 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : Space => v 0) h
      simp only [mk3_zero, PiLp.zero_apply] at this
      norm_num at this
    · have hx0 : x 0 = 0 := not_not.mp h0
      simp only [dot3, mk3_zero, mk3_one, mk3_two, hx0]; ring

private lemma exists_ortho_two (u w : Space) :
    ∃ n : Space, n ≠ 0 ∧ dot3 n u = 0 ∧ dot3 n w = 0 := by
  by_cases hc : cross u w ≠ 0
  · exact ⟨cross u w, hc, dot3_cross_self_left u w, dot3_cross_self_right u w⟩
  · push Not at hc
    by_cases hu : u = 0
    · obtain ⟨n, hn, hnw⟩ := exists_ortho_one w
      refine ⟨n, hn, ?_, hnw⟩
      simp only [hu, dot3, PiLp.zero_apply]; ring
    · obtain ⟨c, hw⟩ := exists_smul_of_cross_eq_zero hu hc
      obtain ⟨n, hn, hnu⟩ := exists_ortho_one u
      refine ⟨n, hn, hnu, ?_⟩
      rw [hw, dot3_smul_right, hnu, mul_zero]

private lemma eq_smul_of_ortho {x y : Space} (hy : y ≠ 0)
    (h : ∀ w, dot3 y w = 0 → dot3 x w = 0) : ∃ μ : ℝ, x = μ • y := by
  have hd : dot3 y y ≠ 0 := ne_of_gt (dot3_self_pos hy)
  refine ⟨dot3 x y / dot3 y y, ?_⟩
  set μ := dot3 x y / dot3 y y
  set w := x - μ • y
  have hyw : dot3 y w = 0 := by
    rw [show w = x - μ • y from rfl, dot3_sub_right, dot3_smul_right, dot3_comm y x]
    dsimp only [μ]
    field_simp [hd]
    ring
  have hxw : dot3 x w = 0 := h w hyw
  have hww : dot3 w w = 0 := by
    rw [show w = x - μ • y from rfl, dot3_sub_left, dot3_smul_left, hxw, hyw]
    ring
  exact sub_eq_zero.mp (dot3_self_eq_zero hww)

private lemma eq_zero_of_mul_dot3 {x y : Space} (hy : y ≠ 0)
    (h : ∀ w, dot3 x w * dot3 y w = 0) : x = 0 := by
  have hyy : dot3 y y ≠ 0 := ne_of_gt (dot3_self_pos hy)
  have hxy : dot3 x y = 0 := (mul_eq_zero.mp (h y)).resolve_right hyy
  have hall : ∀ w : Space, dot3 x w = 0 := by
    intro w
    by_cases hyw : dot3 y w = 0
    · have h1 := h (w + y)
      rw [dot3_add_right, dot3_add_right, hyw, zero_add] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_right hyy
      linarith
    · exact (mul_eq_zero.mp (h w)).resolve_right hyw
  exact dot3_self_eq_zero (hall x)

private lemma quad_eq_quad_imp {a b c e : Space} (hb : b ≠ 0) (he : e ≠ 0)
    (h : ∀ w, dot3 a w * dot3 b w = dot3 c w * dot3 e w) :
    (∃ μ : ℝ, a = μ • e ∧ c = μ • b) ∨ (∃ μ : ℝ, a = μ • c ∧ e = μ • b) := by
  by_cases hcase : ∃ w₀ : Space, dot3 e w₀ = 0 ∧ dot3 b w₀ ≠ 0
  · obtain ⟨w₀, he0, hb0⟩ := hcase
    have ha0 : dot3 a w₀ = 0 := by
      have h0 := h w₀
      rw [he0, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hb0
    have ha_ortho : ∀ w, dot3 e w = 0 → dot3 a w = 0 := by
      intro w hew
      by_cases hbw : dot3 b w = 0
      · have h1 := h (w + w₀)
        rw [dot3_add_right, dot3_add_right, dot3_add_right, dot3_add_right,
          hew, he0, zero_add, mul_zero, hbw, zero_add, ha0, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hb0
      · have h1 := h w
        rw [hew, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hbw
    obtain ⟨μ, ha⟩ := eq_smul_of_ortho he ha_ortho
    have hc : c = μ • b := by
      have hmul : ∀ w, dot3 (μ • b - c) w * dot3 e w = 0 := by
        intro w
        have hw := h w
        rw [ha, dot3_smul_left] at hw
        rw [dot3_sub_left, dot3_smul_left]
        linarith
      exact (sub_eq_zero.mp (eq_zero_of_mul_dot3 he hmul)).symm
    exact Or.inl ⟨μ, ha, hc⟩
  · push Not at hcase
    obtain ⟨ν, hbe⟩ := eq_smul_of_ortho he hcase
    have hν : ν ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hbe
      exact hb hbe
    refine Or.inr ⟨ν⁻¹, ?_, ?_⟩
    · have hmul : ∀ w, dot3 (a - ν⁻¹ • c) w * dot3 b w = 0 := by
        intro w
        have hw := h w
        rw [hbe, dot3_smul_left] at hw
        rw [dot3_sub_left, dot3_smul_left, hbe, dot3_smul_left]
        have : ν * dot3 e w * (dot3 a w - ν⁻¹ * dot3 c w) =
            dot3 a w * (ν * dot3 e w) - dot3 c w * dot3 e w := by
          field_simp [hν]
        linarith
      exact sub_eq_zero.mp (eq_zero_of_mul_dot3 hb hmul)
    · rw [hbe, smul_smul, inv_mul_cancel₀ hν, one_smul]

private def IsQuad (Q : Space → ℝ) : Prop :=
  ∀ u w : Space, ∃ α β γ : ℝ, ∀ t : ℝ, Q (u + t • w) = α + β * t + γ * t ^ 2

private lemma isQuad_dot3_sq (n : Space) : IsQuad (fun v => (dot3 n v) ^ 2) := by
  intro u w
  refine ⟨(dot3 n u) ^ 2, 2 * dot3 n u * dot3 n w, (dot3 n w) ^ 2, fun t => ?_⟩
  dsimp only
  rw [dot3_add_right, dot3_smul_right]
  ring

private lemma isQuad_det_quad (a b c e : Space) :
    IsQuad (fun v => dot3 a v * dot3 b v - dot3 c v * dot3 e v) := by
  intro u w
  refine ⟨dot3 a u * dot3 b u - dot3 c u * dot3 e u,
    dot3 a u * dot3 b w + dot3 a w * dot3 b u - dot3 c u * dot3 e w - dot3 c w * dot3 e u,
    dot3 a w * dot3 b w - dot3 c w * dot3 e w, fun t => ?_⟩
  dsimp only
  simp only [dot3_add_right, dot3_smul_right]
  ring

private lemma finite_quad_zeros {α β γ : ℝ} (h : ∃ t₀ : ℝ, α + β * t₀ + γ * t₀ ^ 2 ≠ 0) :
    {t : ℝ | α + β * t + γ * t ^ 2 = 0}.Finite := by
  by_cases hγ : γ = 0
  · by_cases hβ : β = 0
    · obtain ⟨t₀, ht₀⟩ := h
      have hα : α ≠ 0 := by simpa [hγ, hβ] using ht₀
      have hempty : {t : ℝ | α + β * t + γ * t ^ 2 = 0} = ∅ := by
        ext t; simp [hγ, hβ, hα]
      rw [hempty]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-α / β)).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq, hγ, zero_mul, add_zero] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [hβ]
      linarith
  · by_cases hne : ({t : ℝ | α + β * t + γ * t ^ 2 = 0}).Nonempty
    · obtain ⟨t₁, ht₁⟩ := hne
      simp only [Set.mem_ofPred_eq] at ht₁
      refine (Set.finite_singleton t₁ |>.union (Set.finite_singleton (-β / γ - t₁))).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      have hfac : (t - t₁) * (β + γ * (t + t₁)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; simp only [Set.mem_singleton_iff]; linarith
      · right; simp only [Set.mem_singleton_iff]; field_simp [hγ]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty

private lemma exists_forall_ne_zero_list (L : List (Space → ℝ))
    (hq : ∀ Q ∈ L, IsQuad Q) (hne : ∀ Q ∈ L, ∃ w : Space, Q w ≠ 0) :
    ∃ v : Space, ∀ Q ∈ L, Q v ≠ 0 := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons Q₀ L ih =>
    obtain ⟨u, hu⟩ := ih
      (fun Q hQ => hq Q (List.mem_cons_of_mem Q₀ hQ))
      (fun Q hQ => hne Q (List.mem_cons_of_mem Q₀ hQ))
    obtain ⟨w, hw⟩ := hne Q₀ (List.mem_cons_self)
    let Z : (Space → ℝ) → Set ℝ := fun Q => {t : ℝ | Q (u + t • (w - u)) = 0}
    have hfin : ∀ Q ∈ Q₀ :: L, (Z Q).Finite := by
      intro Q hQ
      obtain ⟨α, β, γ, hform⟩ := hq Q hQ u (w - u)
      have hnz : ∃ t₀ : ℝ, α + β * t₀ + γ * t₀ ^ 2 ≠ 0 := by
        rcases List.mem_cons.mp hQ with rfl | hQL
        · refine ⟨1, ?_⟩
          rw [← hform 1]
          simpa only [one_smul, add_sub_cancel] using hw
        · refine ⟨0, ?_⟩
          rw [← hform 0]
          simpa only [zero_smul, add_zero] using hu Q hQL
      have heq : Z Q = {t : ℝ | α + β * t + γ * t ^ 2 = 0} := by
        ext t; simp only [Z, Set.mem_ofPred_eq, hform]
      rw [heq]
      exact finite_quad_zeros hnz
    have hunion_fin : (⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q).Finite := by
      have hset : ({Q | Q ∈ Q₀ :: L} : Set (Space → ℝ)).Finite := (Q₀ :: L).finite_toSet
      simpa only [Set.mem_ofPred_eq] using hset.biUnion (fun Q hQ => hfin Q hQ)
    have hnot_univ : (⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q) ≠ Set.univ := by
      intro huniv
      exact Set.infinite_univ (huniv ▸ hunion_fin)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Set.eq_univ_of_forall hall)
    refine ⟨u + t • (w - u), fun Q hQ => ?_⟩
    intro hzero
    apply ht
    exact Set.mem_biUnion hQ hzero

private noncomputable def shear (a b t : ℝ) (x : Space) : Space :=
  mk3 (x 0 + t * a * x 2) (x 1 + t * b * x 2) (x 2)

private lemma shear_zero (a b : ℝ) (x : Space) : shear a b 0 x = x := by
  apply space_ext <;> simp [shear]

private lemma shear_inv (a b t : ℝ) (x : Space) :
    shear (-a) (-b) t (shear a b t x) = x := by
  apply space_ext <;> simp [shear]

private lemma shear_inv' (a b t : ℝ) (x : Space) :
    shear a b t (shear (-a) (-b) t x) = x := by
  apply space_ext <;> simp [shear]

private lemma shear_lineMap (a b t s : ℝ) (x y : Space) :
    shear a b t (AffineMap.lineMap x y s) =
      AffineMap.lineMap (shear a b t x) (shear a b t y) s := by
  apply space_ext <;>
    simp only [shear, mk3_zero, mk3_one, mk3_two, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma continuous_shear (a b : ℝ) :
    Continuous (fun p : unitInterval × Space => (p.1, shear a b (p.1 : ℝ) p.2)) := by
  refine Continuous.prodMk continuous_fst ?_
  have h0 : Continuous (fun p : unitInterval × Space => p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd
  have h1 : Continuous (fun p : unitInterval × Space => p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
  have h2 : Continuous (fun p : unitInterval × Space => p.2 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
  have ht : Continuous (fun p : unitInterval × Space => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hpi : Continuous (fun p : unitInterval × Space =>
      (![p.2 0 + (p.1 : ℝ) * a * p.2 2, p.2 1 + (p.1 : ℝ) * b * p.2 2, p.2 2] : Fin 3 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0.add ((ht.mul continuous_const).mul h2)
    · exact h1.add ((ht.mul continuous_const).mul h2)
    · exact h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private lemma polygon_point_eq (K : Polygon) (p : K.Position) :
    K.point p = K.vertex p.1 + (p.2 : ℝ) • K.edge p.1 := by
  apply space_ext <;>
    simp only [Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma polygon_edge_ne_zero (K : Polygon) (i : Fin K.n) : K.edge i ≠ 0 := by
  intro h
  have hv : K.vertex (finRotate K.n i) = K.vertex i := sub_eq_zero.mp h
  let p0 : K.Position := (i, ⟨0, by norm_num⟩)
  let p1 : K.Position := (i, ⟨(1 : ℝ) / 2, by norm_num⟩)
  have heq : K.point p0 = K.point p1 := by
    simp only [Polygon.point, p0, p1, hv, AffineMap.lineMap_same, AffineMap.const_apply]
  have hpos := K.embedded heq
  have hval := congrArg (fun p : K.Position => (p.2 : ℝ)) hpos
  simp only [p0, p1] at hval
  norm_num at hval

private lemma planarDet_shear (a b : ℝ) (u w : Space) :
    planarDet (shear a b 1 u) (shear a b 1 w) = dot3 (cross u w) (mk3 (-a) (-b) 1) := by
  simp only [planarDet, shear, dot3, cross, mk3_zero, mk3_one, mk3_two]
  ring


noncomputable def shearPoly (K : Polygon) (a b : ℝ) : Polygon := {
    n := K.n
    pos := K.pos
    vertex := fun i => shear a b 1 (K.vertex i)
    embedded := by
      intro p q hpq
      dsimp only at hpq
      rw [← shear_lineMap, ← shear_lineMap] at hpq
      have h1 := congrArg (shear (-a) (-b) 1) hpq
      rw [shear_inv, shear_inv] at h1
      exact K.embedded h1
  }

private lemma exists_near_list (L : List (Space → ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ Q ∈ L, IsQuad Q) (hne : ∀ Q ∈ L, ∃ w : Space, Q w ≠ 0) :
    ∃ v : Space, (∀ Q ∈ L, Q v ≠ 0) ∧ 1 / 2 < v 2 ∧ |v 0| < ε / 2 ∧ |v 1| < ε / 2 := by
  obtain ⟨w, hw⟩ := exists_forall_ne_zero_list L hq hne
  let e : Space := mk3 0 0 1
  have hfin : ∀ Q ∈ L, {t : ℝ | Q (e + t • (w - e)) = 0}.Finite := by
    intro Q hQ
    obtain ⟨α, β, γ, hform⟩ := hq Q hQ e (w - e)
    have hnz : ∃ t₀ : ℝ, α + β * t₀ + γ * t₀ ^ 2 ≠ 0 := by
      refine ⟨1, ?_⟩
      rw [← hform 1]
      simpa only [one_smul, add_sub_cancel] using hw Q hQ
    simpa only [hform] using finite_quad_zeros hnz
  have hU : (⋃ Q ∈ {Q | Q ∈ L}, {t : ℝ | Q (e + t • (w - e)) = 0}).Finite :=
    (L.finite_toSet).biUnion (fun Q hQ => hfin Q hQ)
  let N := |w 0| + |w 1| + |w 2 - 1| + 1
  have hN : 0 < N := by positivity
  have hd : 0 < min (1/2) (ε/2) / N := by positivity
  obtain ⟨t, ht, htU⟩ := (Set.Ioo_infinite hd).exists_notMem_finite hU
  have htN : t * N < min (1/2) (ε/2) := (lt_div_iff₀ hN).mp ht.2
  have h1 := htN.trans_le (min_le_left _ _)
  have h2 := htN.trans_le (min_le_right _ _)
  have ht0 := ht.1
  refine ⟨e + t • (w - e), fun Q hQ h => htU (Set.mem_biUnion (show Q ∈ {Q | Q ∈ L} from hQ) h), ?_, ?_, ?_⟩
  · have : (e + t • (w - e)) 2 = 1 + t * (w 2 - 1) := by simp [e]
    rw [this]
    have := neg_abs_le (w 2 - 1)
    simp only [N] at h1
    nlinarith [mul_nonneg ht0.le (abs_nonneg (w 0)), mul_nonneg ht0.le (abs_nonneg (w 1)), mul_le_mul_of_nonneg_left this ht0.le]
  · have : (e + t • (w - e)) 0 = t * w 0 := by simp [e]
    rw [this, abs_mul, abs_of_pos ht0]
    simp only [N] at h2
    nlinarith [mul_nonneg ht0.le (abs_nonneg (w 2 - 1)), mul_nonneg ht0.le (abs_nonneg (w 1))]
  · have : (e + t • (w - e)) 1 = t * w 1 := by simp [e]
    rw [this, abs_mul, abs_of_pos ht0]
    simp only [N] at h2
    nlinarith [mul_nonneg ht0.le (abs_nonneg (w 2 - 1)), mul_nonneg ht0.le (abs_nonneg (w 0))]

theorem generic_poly (K : Polygon) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, |a| < ε ∧ |b| < ε ∧ (shearPoly K a b).IsDiagram := by
  classical
  let n2 : Fin K.n → Fin K.n → Space := fun i j =>
    Classical.choose (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))
  have hn2_ne : ∀ i j, n2 i j ≠ 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).1
  have hn2_v : ∀ i j, dot3 (n2 i j) (K.vertex j - K.vertex i) = 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).2.1
  have hn2_e : ∀ i j, dot3 (n2 i j) (K.edge j) = 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).2.2
  let Qijk : Fin K.n → Fin K.n → Fin K.n → Space → ℝ := fun i j k v =>
    dot3 (cross (K.vertex j - K.vertex i) (K.edge j)) v *
      dot3 (cross (K.edge i) (K.edge k)) v -
    dot3 (cross (K.vertex k - K.vertex i) (K.edge k)) v *
      dot3 (cross (K.edge i) (K.edge j)) v
  let L0 : List (Space → ℝ) := [fun v => (dot3 (mk3 0 0 1) v) ^ 2]
  let L1 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).map fun j => fun v => (dot3 (n2 i j) v) ^ 2
  let L2 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).filterMap fun j =>
        if cross (K.edge i) (K.edge j) ≠ 0 then
          some (fun v => (dot3 (cross (K.edge i) (K.edge j)) v) ^ 2)
        else none
  let L3 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).flatMap fun j =>
        (List.finRange K.n).filterMap fun k =>
          if ∃ w : Space, Qijk i j k w ≠ 0 then some (Qijk i j k) else none
  let L : List (Space → ℝ) := L0 ++ L1 ++ L2 ++ L3
  have hL_quad : ∀ Q ∈ L, IsQuad Q := by
    intro Q hQ
    simp only [L, List.mem_append] at hQ
    rcases hQ with ((h0 | h1) | h2) | h3
    · simp only [L0, List.mem_singleton] at h0
      rw [h0]
      exact isQuad_dot3_sq (mk3 0 0 1)
    · simp only [L1, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨i, _, j, _, rfl⟩ := h1
      exact isQuad_dot3_sq (n2 i j)
    · simp only [L2, List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨i, _, j, _, hsome⟩ := h2
      split_ifs at hsome with hcr
      injection hsome with hQeq
      rw [← hQeq]
      exact isQuad_dot3_sq (cross (K.edge i) (K.edge j))
    · simp only [L3, List.mem_flatMap, List.mem_filterMap] at h3
      obtain ⟨i, _, j, _, k, _, hsome⟩ := h3
      split_ifs at hsome with hex
      injection hsome with hQeq
      rw [← hQeq]
      exact isQuad_det_quad _ _ _ _
  have hL_ne : ∀ Q ∈ L, ∃ w : Space, Q w ≠ 0 := by
    intro Q hQ
    simp only [L, List.mem_append] at hQ
    rcases hQ with ((h0 | h1) | h2) | h3
    · simp only [L0, List.mem_singleton] at h0
      rw [h0]
      refine ⟨mk3 0 0 1, ?_⟩
      simp only [dot3, mk3_zero, mk3_one, mk3_two]
      norm_num
    · simp only [L1, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨i, _, j, _, rfl⟩ := h1
      exact ⟨n2 i j, pow_ne_zero 2 (ne_of_gt (dot3_self_pos (hn2_ne i j)))⟩
    · simp only [L2, List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨i, _, j, _, hsome⟩ := h2
      split_ifs at hsome with hcr
      injection hsome with hQeq
      rw [← hQeq]
      exact ⟨cross (K.edge i) (K.edge j), pow_ne_zero 2 (ne_of_gt (dot3_self_pos hcr))⟩
    · simp only [L3, List.mem_flatMap, List.mem_filterMap] at h3
      obtain ⟨i, _, j, _, k, _, hsome⟩ := h3
      split_ifs at hsome with hex
      injection hsome with hQeq
      rw [← hQeq]
      exact hex
  obtain ⟨v0, hv0, hvh, hvs0, hvs1⟩ := exists_near_list L hε hL_quad hL_ne
  have hv0_2 : v0 2 ≠ 0 := by
    have hmem : (fun v => (dot3 (mk3 0 0 1) v) ^ 2) ∈ L := by
      simp [L, L0]
    have h := hv0 _ hmem
    simp only [dot3, mk3_zero, mk3_one, mk3_two, zero_mul, one_mul, zero_add] at h
    exact fun hz => h (by simp [hz])
  let v : Space := (v0 2)⁻¹ • v0
  have hv2 : v 2 = 1 := by
    simp only [v, PiLp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hv0_2
  have hv_n2 : ∀ i j, dot3 (n2 i j) v ≠ 0 := by
    intro i j
    have hmem : (fun x => (dot3 (n2 i j) x) ^ 2) ∈ L := by
      simp only [L, List.mem_append]
      left; left; right
      simp only [L1, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
    have h := hv0 _ hmem
    have h1 : dot3 (n2 i j) v0 ≠ 0 := fun hz => h (by simp [hz])
    rw [show v = (v0 2)⁻¹ • v0 from rfl, dot3_smul_right]
    exact mul_ne_zero (inv_ne_zero hv0_2) h1
  have hv_cr : ∀ i j, cross (K.edge i) (K.edge j) ≠ 0 →
      dot3 (cross (K.edge i) (K.edge j)) v ≠ 0 := by
    intro i j hcr
    have hmem : (fun x => (dot3 (cross (K.edge i) (K.edge j)) x) ^ 2) ∈ L := by
      simp only [L, List.mem_append]
      left; right
      simp only [L2, List.mem_flatMap, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, by simp [hcr]⟩
    have h := hv0 _ hmem
    have h1 : dot3 (cross (K.edge i) (K.edge j)) v0 ≠ 0 := fun hz => h (by simp [hz])
    rw [show v = (v0 2)⁻¹ • v0 from rfl, dot3_smul_right]
    exact mul_ne_zero (inv_ne_zero hv0_2) h1
  have hv_Q : ∀ i j k, (∃ w : Space, Qijk i j k w ≠ 0) → Qijk i j k v ≠ 0 := by
    intro i j k hex
    have hmem : Qijk i j k ∈ L := by
      simp only [L, List.mem_append]
      right
      simp only [L3, List.mem_flatMap, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, k, List.mem_finRange k, by simp [hex]⟩
    have h := hv0 _ hmem
    have hscale : Qijk i j k v = ((v0 2)⁻¹) ^ 2 * Qijk i j k v0 := by
      simp only [Qijk, v, dot3_smul_right]
      ring
    rw [hscale]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hv0_2)) h
  let a : ℝ := -(v 0)
  let b : ℝ := -(v 1)
  have hv_mk3 : mk3 (-a) (-b) 1 = v := by
    apply space_ext <;> simp [a, b, hv2]
  let P : Polygon := shearPoly K a b
  have hP_point : ∀ p : P.Position, P.point p = shear a b 1 (K.point p) := by
    intro p
    exact (shear_lineMap a b 1 (p.2 : ℝ) (K.vertex p.1) (K.vertex (finRotate K.n p.1))).symm
  have hP_edge : ∀ i : Fin P.n, P.edge i = shear a b 1 (K.edge i) := by
    intro i
    have h : P.edge i = shear a b 1 (K.vertex (finRotate K.n i)) - shear a b 1 (K.vertex i) := rfl
    rw [h]
    apply space_ext <;>
      simp only [Polygon.edge, shear, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply] <;> ring
  have hsm : ∀ c : ℝ, |c| < ε / 2 → |-((v0 2)⁻¹ * c)| < ε := by
    intro c hc
    have hp : 0 < v0 2 := by linarith
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div, div_lt_iff₀ hp]
    nlinarith
  refine ⟨a, b, by simpa [a, v] using hsm _ hvs0, by simpa [b, v] using hsm _ hvs1, ?_⟩
  · have hshadow_diff : ∀ p q : P.Position, P.SameShadow p q →
        K.point q - K.point p = ((K.point q - K.point p) 2) • v := by
      intro p q hsh
      rcases hsh with ⟨h0, h1⟩
      rw [hP_point p, hP_point q] at h0 h1
      simp only [shear, mk3_zero, mk3_one, one_mul] at h0 h1
      apply space_ext <;>
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv2, mul_one]
      · dsimp only [a] at h0; linarith
      · dsimp only [b] at h1; linarith
    have hdiff_ne : ∀ p q : P.Position, p ≠ q → P.SameShadow p q →
        (K.point q - K.point p) 2 ≠ 0 := by
      intro p q hpq hsh hz
      have hdiff := hshadow_diff p q hsh
      rw [hz, zero_smul] at hdiff
      exact hpq (K.embedded (sub_eq_zero.mp hdiff).symm)
    have hpos_of_shadow : ∀ p q : P.Position, p ≠ q → P.SameShadow p q → 0 < (p.2 : ℝ) := by
      intro p q hpq hsh
      have hle : 0 ≤ (p.2 : ℝ) := p.2.2.1
      rcases lt_or_eq_of_le hle with hlt | heq0
      · exact hlt
      · exfalso
        have hdiff := hshadow_diff p q hsh
        have hα := hdiff_ne p q hpq hsh
        have hexp : K.point q - K.point p =
            (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 := by
          rw [polygon_point_eq K q, polygon_point_eq K p, ← heq0, zero_smul, add_zero]
          abel
        have hdot0 : dot3 (n2 p.1 q.1) (K.point q - K.point p) = 0 := by
          rw [hexp, dot3_add_right, dot3_smul_right, hn2_v p.1 q.1, hn2_e p.1 q.1]
          ring
        rw [hdiff, dot3_smul_right] at hdot0
        exact mul_ne_zero hα (hv_n2 p.1 q.1) hdot0
    have hcross_of_shadow : ∀ p q : P.Position, p ≠ q → P.SameShadow p q →
        cross (K.edge p.1) (K.edge q.1) ≠ 0 := by
      intro p q hpq hsh hcr0
      have hdiff := hshadow_diff p q hsh
      have hα := hdiff_ne p q hpq hsh
      have hcr0' : cross (K.edge q.1) (K.edge p.1) = 0 := by
        apply space_ext
        · have := congrArg (fun x : Space => x 0) hcr0
          simp only [cross, mk3_zero, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 1) hcr0
          simp only [cross, mk3_one, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 2) hcr0
          simp only [cross, mk3_two, PiLp.zero_apply] at this ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (polygon_edge_ne_zero K q.1) hcr0'
      have hexp : K.point q - K.point p =
          (K.vertex q.1 - K.vertex p.1) + ((q.2 : ℝ) - (p.2 : ℝ) * c) • K.edge q.1 := by
        rw [polygon_point_eq K q, polygon_point_eq K p, hc]
        apply space_ext <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hdot0 : dot3 (n2 p.1 q.1) (K.point q - K.point p) = 0 := by
        rw [hexp, dot3_add_right, dot3_smul_right, hn2_v p.1 q.1, hn2_e p.1 q.1]
        ring
      rw [hdiff, dot3_smul_right] at hdot0
      exact mul_ne_zero hα (hv_n2 p.1 q.1) hdot0
    intro p q hpq hsh
    have hsh_symm : P.SameShadow q p := ⟨hsh.1.symm, hsh.2.symm⟩
    have hp_pos : 0 < (p.2 : ℝ) := hpos_of_shadow p q hpq hsh
    have hq_pos : 0 < (q.2 : ℝ) := hpos_of_shadow q p hpq.symm hsh_symm
    have hcr_pq : cross (K.edge p.1) (K.edge q.1) ≠ 0 := hcross_of_shadow p q hpq hsh
    have hdet : planarDet (P.edge p.1) (P.edge q.1) ≠ 0 := by
      rw [hP_edge p.1, hP_edge q.1, planarDet_shear, hv_mk3]
      exact hv_cr p.1 q.1 hcr_pq
    refine ⟨hp_pos, hq_pos, hdet, ?_⟩
    intro r hrp
    by_contra hne
    push Not at hne
    obtain ⟨hrp_ne, hrq_ne⟩ := hne
    have hpr : P.SameShadow p r := ⟨hrp.1.symm, hrp.2.symm⟩
    have hqr : P.SameShadow q r := ⟨hsh.1.symm.trans hpr.1, hsh.2.symm.trans hpr.2⟩
    have hcr_pr : cross (K.edge p.1) (K.edge r.1) ≠ 0 := hcross_of_shadow p r hrp_ne.symm hpr
    have hcr_qr : cross (K.edge q.1) (K.edge r.1) ≠ 0 := hcross_of_shadow q r hrq_ne.symm hqr
    let va := cross (K.vertex q.1 - K.vertex p.1) (K.edge q.1)
    let vb := cross (K.edge p.1) (K.edge r.1)
    let vc := cross (K.vertex r.1 - K.vertex p.1) (K.edge r.1)
    let ve := cross (K.edge p.1) (K.edge q.1)
    have hdot_ev : dot3 ve v ≠ 0 := hv_cr p.1 q.1 hcr_pq
    have hdot_bv : dot3 vb v ≠ 0 := hv_cr p.1 r.1 hcr_pr
    have hα_pq := hdiff_ne p q hpq hsh
    have hdiff_pq := hshadow_diff p q hsh
    have hdiff_pr := hshadow_diff p r hpr
    have hcross_pq_eq : cross (K.point q - K.point p) (K.edge q.1) =
        va - (p.2 : ℝ) • ve := by
      have hexp : K.point q - K.point p =
          (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 - (p.2 : ℝ) • K.edge p.1 := by
        rw [polygon_point_eq K q, polygon_point_eq K p]
        abel
      rw [hexp, cross_sub_left, cross_add_left, cross_smul_left, cross3_self, smul_zero,
        add_zero, cross_smul_left]
    have hdot_av : dot3 va v = (p.2 : ℝ) * dot3 ve v := by
      have h0 : dot3 (cross (K.point q - K.point p) (K.edge q.1)) v = 0 := by
        rw [hdiff_pq, cross_smul_left, dot3_smul_left, dot3_cross_self_left, mul_zero]
      rw [hcross_pq_eq, dot3_sub_left, dot3_smul_left] at h0
      linarith
    have hcross_pr_eq : cross (K.point r - K.point p) (K.edge r.1) =
        vc - (p.2 : ℝ) • vb := by
      have hexp : K.point r - K.point p =
          (K.vertex r.1 - K.vertex p.1) + (r.2 : ℝ) • K.edge r.1 - (p.2 : ℝ) • K.edge p.1 := by
        rw [polygon_point_eq K r, polygon_point_eq K p]
        abel
      rw [hexp, cross_sub_left, cross_add_left, cross_smul_left, cross3_self, smul_zero,
        add_zero, cross_smul_left]
    have hdot_cv : dot3 vc v = (p.2 : ℝ) * dot3 vb v := by
      have h0 : dot3 (cross (K.point r - K.point p) (K.edge r.1)) v = 0 := by
        rw [hdiff_pr, cross_smul_left, dot3_smul_left, dot3_cross_self_left, mul_zero]
      rw [hcross_pr_eq, dot3_sub_left, dot3_smul_left] at h0
      linarith
    have hQv : Qijk p.1 q.1 r.1 v = 0 := by
      change dot3 va v * dot3 vb v - dot3 vc v * dot3 ve v = 0
      rw [hdot_av, hdot_cv]
      ring
    have hQall : ∀ w : Space, dot3 va w * dot3 vb w = dot3 vc w * dot3 ve w := by
      intro w
      by_contra hne_w
      have hex : ∃ w' : Space, Qijk p.1 q.1 r.1 w' ≠ 0 :=
        ⟨w, sub_ne_zero.mpr hne_w⟩
      exact hv_Q p.1 q.1 r.1 hex hQv
    rcases quad_eq_quad_imp hcr_pr hcr_pq hQall with ⟨μ, ha_eq, _⟩ | ⟨μ, ha_eq, he_eq⟩
    · have hμ : μ = (p.2 : ℝ) := by
        have h1 : dot3 va v = μ * dot3 ve v := by rw [ha_eq, dot3_smul_left]
        have h2 : (μ - (p.2 : ℝ)) * dot3 ve v = 0 := by linarith
        linarith [(mul_eq_zero.mp h2).resolve_right hdot_ev]
      have hcr0 : cross (K.point q - K.point p) (K.edge q.1) = 0 := by
        rw [hcross_pq_eq, ha_eq, hμ, sub_self]
      rw [hdiff_pq, cross_smul_left] at hcr0
      have hcr_vq : cross v (K.edge q.1) = 0 := (smul_eq_zero.mp hcr0).resolve_left hα_pq
      have hcr_qv : cross (K.edge q.1) v = 0 := by
        apply space_ext
        · have := congrArg (fun x : Space => x 0) hcr_vq
          simp only [cross, mk3_zero, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 1) hcr_vq
          simp only [cross, mk3_one, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 2) hcr_vq
          simp only [cross, mk3_two, PiLp.zero_apply] at this ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (polygon_edge_ne_zero K q.1) hcr_qv
      have h0 : dot3 (n2 q.1 q.1) v = 0 := by
        rw [hc, dot3_smul_right, hn2_e q.1 q.1, mul_zero]
      exact hv_n2 q.1 q.1 h0
    · have h1 : cross ve va = -(dot3 ve (K.vertex q.1 - K.vertex p.1)) • K.edge q.1 := by
        dsimp only [va]
        rw [cross_cross_right, dot3_cross_self_right, zero_smul, zero_sub, neg_smul]
      have hdot_ek : dot3 ve (K.edge r.1) = 0 := by
        dsimp only [ve]
        rw [he_eq, dot3_smul_left, dot3_cross_self_right, mul_zero]
      have h2 : cross ve (μ • vc) =
          -(μ * dot3 ve (K.vertex r.1 - K.vertex p.1)) • K.edge r.1 := by
        rw [cross_smul_right]
        dsimp only [vc]
        rw [cross_cross_right, hdot_ek, zero_smul, zero_sub, smul_neg, neg_smul, smul_smul]
      have h3 : (dot3 ve (K.vertex q.1 - K.vertex p.1)) • K.edge q.1 =
          (μ * dot3 ve (K.vertex r.1 - K.vertex p.1)) • K.edge r.1 := by
        have h12 : cross ve va = cross ve (μ • vc) := congrArg (cross ve) ha_eq
        rw [h1, h2] at h12
        exact neg_inj.mp (by simpa only [neg_smul] using h12)
      have h4 : (dot3 ve (K.vertex q.1 - K.vertex p.1)) • cross (K.edge q.1) (K.edge r.1) = 0 := by
        have := congrArg (fun x => cross x (K.edge r.1)) h3
        rw [cross_smul_left, cross_smul_left, cross3_self, smul_zero] at this
        exact this
      have hdot_evj : dot3 ve (K.vertex q.1 - K.vertex p.1) = 0 :=
        (smul_eq_zero.mp h4).resolve_right hcr_qr
      have hdot_diff : dot3 ve (K.point q - K.point p) = 0 := by
        have hexp : K.point q - K.point p =
            (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 - (p.2 : ℝ) • K.edge p.1 := by
          rw [polygon_point_eq K q, polygon_point_eq K p]
          abel
        rw [hexp, dot3_sub_right, dot3_add_right, dot3_smul_right, dot3_smul_right,
          hdot_evj, dot3_cross_self_right, dot3_cross_self_left]
        ring
      rw [hdiff_pq, dot3_smul_right] at hdot_diff
      exact mul_ne_zero hα_pq hdot_ev hdot_diff

end Generic

section Extract
def Aff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ u : E, ∀ h, |h| ≤ r → f (t + h) = f t + h • u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PL.finite_breaks {f : ℝ → E} (hf : PL f) :
    ∃ F : Finset ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ F → Aff f t := by
  have h : ∀ x : ℝ, ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Metric.ball x e, t ≠ x → Aff f t := by
    intro x
    obtain ⟨e, he, u, v, h⟩ := hf x
    refine ⟨e, he, fun t ht hne => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨min (x - t) (e - (x - t)), lt_min (by linarith) (by linarith), v, fun s hs => ?_⟩
      have h1 := abs_le.mp (hs.trans (min_le_left _ _))
      have h2 := abs_le.mp (hs.trans (min_le_right _ _))
      have a1 := (h (x - (t + s)) (by linarith) (by linarith)).2
      have a2 := (h (x - t) (by linarith) (by linarith)).2
      rw [sub_sub_cancel] at a1 a2
      rw [a1, a2]; module
    · refine ⟨min (t - x) (e - (t - x)), lt_min (by linarith) (by linarith), u, fun s hs => ?_⟩
      have h1 := abs_le.mp (hs.trans (min_le_left _ _))
      have h2 := abs_le.mp (hs.trans (min_le_right _ _))
      have a1 := (h (t + s - x) (by linarith) (by linarith)).1
      have a2 := (h (t - x) (by linarith) (by linarith)).1
      rw [add_sub_cancel] at a1 a2
      rw [a1, a2]; module
  choose e he h using h
  obtain ⟨F, _, hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Metric.ball x (e x)) (fun x _ => Metric.ball_mem_nhds x (he x))
  refine ⟨F, fun t ht htF => ?_⟩
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp (hF ht)
  exact h x t htx fun h => htF (h ▸ hx)

theorem Aff.hasDerivAt {f : ℝ → E} {t : ℝ} (h : Aff f t) :
    ∃ u, ∀ᶠ s in nhds t, HasDerivAt f u s := by
  obtain ⟨r, hr, u, h⟩ := h
  refine ⟨u, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have h1 : HasDerivAt (fun y => f t + (y - t) • u) u s := by
    simpa using (((hasDerivAt_id s).sub_const t).smul_const u).const_add (f t)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have := h (y - t) hy.le
  rwa [add_sub_cancel] at this

theorem affine_between {f : ℝ → E} (hc : Continuous f) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, Aff f t) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    f (a + θ * (b - a)) = f a + θ • (f b - f a) := by
  have hder : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, deriv f x = deriv f y := by
    have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt (deriv f) 0 x := by
      intro x hx
      obtain ⟨u, hu⟩ := (h x hx).hasDerivAt
      refine (hasDerivAt_const x u).congr_of_eventuallyEq ?_
      filter_upwards [hu] with s hs using hs.deriv
    intro x hx y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hx hy
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  let c := deriv f m
  have hg : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => f t - t • c) 0 x := by
    intro x hx
    obtain ⟨u, hu⟩ := (h x hx).hasDerivAt
    have h2 := hu.self_of_nhds
    have h3 : u = c := by rw [← h2.deriv]; exact hder x hx m hm
    have := h2.fun_sub ((hasDerivAt_id x).smul_const c)
    simpa [h3] using this
  have hE : Set.EqOn f (fun t => (f m - m • c) + t • c) (Set.Ioo a b) := by
    intro x hx
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hg x hx).deriv) hx hm
    simp only at this ⊢
    rw [← this]; module
  have hE2 := hE.closure hc (by fun_prop)
  rw [closure_Ioo hab.ne] at hE2
  have e1 := hE2 (Set.left_mem_Icc.mpr hab.le)
  have e2 := hE2 (Set.right_mem_Icc.mpr hab.le)
  have e3 := hE2 (show a + θ * (b - a) ∈ Set.Icc a b from ⟨by nlinarith, by nlinarith⟩)
  simp only at e1 e2 e3
  rw [e1, e2, e3]; module

/-- Loops: closed, piecewise linear, simple. -/
def Lp (γ : ℝ → Space) : Prop := PL γ ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1)

theorem extract {γ : ℝ → Space} (h : Lp γ) (V : Finset ℝ) (hV : ∀ x ∈ V, x ∈ Set.Ico (0:ℝ) 1)
    (h0 : (0:ℝ) ∈ V) (hA : ∀ t ∈ Set.Ico (0:ℝ) 1, t ∉ V → Aff γ t) :
    ∃ (Q : Polygon) (v w : Fin Q.n → ℝ), (∀ i, v i < w i) ∧ (∀ i, v i ∈ V) ∧ (∀ x ∈ V, ∃ i, v i = x) ∧
      (∀ i, w i ≤ 1) ∧ (∀ i j, i < j → w i ≤ v j) ∧
      (∀ s ∈ Set.Ico (0:ℝ) 1, ∃ i, v i ≤ s ∧ s < w i) ∧
      (∀ i θ, 0 ≤ θ → θ ≤ 1 → γ (v i + θ * (w i - v i)) = Q.vertex i + θ • Q.edge i) := by
  classical
  obtain ⟨hpl, hcl, hinj⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, V.card = n + 1 := ⟨V.card - 1, by have := Finset.card_pos.mpr ⟨0, h0⟩; omega⟩
  let v : Fin (n + 1) ↪o ℝ := V.orderEmbOfFin hn
  have hvV : ∀ i, v i ∈ V := fun i => V.orderEmbOfFin_mem hn i
  have hVv : ∀ x ∈ V, ∃ i, v i = x := fun x hx => by
    have : x ∈ Set.range v := by rw [V.range_orderEmbOfFin hn]; exact hx
    exact this
  have hv0 : v 0 = 0 := by
    obtain ⟨i, hi⟩ := hVv 0 h0
    exact le_antisymm (hi ▸ v.monotone (Fin.zero_le i)) (hV _ (hvV 0)).1
  let w : Fin (n + 1) → ℝ := fun i => if hi : i = Fin.last n then 1 else v (i + 1)
  have hsucc : ∀ i : Fin (n + 1), i ≠ Fin.last n → ((i + 1 : Fin (n+1)) : ℕ) = i + 1 := fun i hi =>
    Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hi)
  have hvw : ∀ i, v i < w i := by
    intro i
    simp only [w]
    split_ifs with hi
    · exact (hV _ (hvV i)).2
    · refine v.strictMono ?_
      rw [Fin.lt_def, hsucc i hi]; omega
  have hw1 : ∀ i, w i ≤ 1 := by
    intro i; simp only [w]; split_ifs
    · exact le_rfl
    · exact (hV _ (hvV _)).2.le
  have hwv : ∀ i j, i < j → w i ≤ v j := by
    intro i j hij
    have hi : i ≠ Fin.last n := fun h => by subst h; exact absurd (Fin.le_last j) (not_le.mpr hij)
    simp only [w, dif_neg hi]
    refine v.monotone ?_
    rw [Fin.le_def, hsucc i hi]; exact hij
  have hcov : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ i, v i ≤ s ∧ s < w i := by
    intro s hs
    obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => v i ≤ s).exists_max_image id
      ⟨0, by simp [hv0, hs.1]⟩
    refine ⟨i, by simpa using hi, ?_⟩
    simp only [w]
    split_ifs with hl
    · exact hs.2
    · by_contra hc
      have := hmax (i + 1) (by simpa using hc)
      rw [id, id, Fin.le_def, hsucc i hl] at this; omega
  have hrot : ∀ i, γ (w i) = γ (v (finRotate (n + 1) i)) := by
    intro i
    simp only [w]
    split_ifs with hi
    · subst hi; rw [finRotate_last, hv0, hcl]
    · rw [finRotate_apply]
  have hform : ∀ i θ, 0 ≤ θ → θ ≤ 1 →
      γ (v i + θ * (w i - v i)) = γ (v i) + θ • (γ (v (finRotate (n + 1) i)) - γ (v i)) := by
    intro i θ h1 h2
    rw [← hrot i]
    refine affine_between hpl.continuous (hvw i) (fun t ht => ?_) θ h1 h2
    refine hA t ⟨(hV _ (hvV i)).1.trans ht.1.le, ht.2.trans_le (hw1 i)⟩ fun htV => ?_
    obtain ⟨j, rfl⟩ := hVv t htV
    have h3 : i < j := v.lt_iff_lt.mp ht.1
    exact absurd (hwv i j h3) (not_le.mpr ht.2)
  have hinj2 : ∀ p q : Fin (n + 1) × Set.Ico (0:ℝ) 1,
      v p.1 + p.2 * (w p.1 - v p.1) = v q.1 + q.2 * (w q.1 - v q.1) → p = q := by
    rintro ⟨i, s, hs⟩ ⟨j, t, ht⟩ hst
    simp only at hst
    have hi := hvw i; have hj := hvw j
    rcases lt_trichotomy i j with hij | hij | hij
    · have := hwv i j hij
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · subst hij
      have : s = t := by
        have h5 : (s - t) * (w i - v i) = 0 := by linarith
        rcases mul_eq_zero.mp h5 with h | h <;> linarith
      subst this; rfl
    · have := hwv j i hij
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  let Q : Polygon := {
    n := n + 1
    pos := Nat.succ_pos n
    vertex := fun i => γ (v i)
    embedded := by
      intro p q hpq
      simp only [AffineMap.lineMap_apply_module'] at hpq
      have e1 := hform p.1 p.2 p.2.2.1 p.2.2.2.le
      have e2 := hform q.1 q.2 q.2.2.1 q.2.2.2.le
      have mem : ∀ p : Fin (n + 1) × Set.Ico (0:ℝ) 1, v p.1 + p.2 * (w p.1 - v p.1) ∈ Set.Ico (0:ℝ) 1 := by
        intro p
        have h1 := hvw p.1; have h2 := hw1 p.1; have h3 := (hV _ (hvV p.1)).1
        have h4 := p.2.2.1; have h5 := p.2.2.2
        exact ⟨by nlinarith, by nlinarith⟩
      refine hinj2 p q (hinj (mem p) (mem q) ?_)
      rw [e1, e2, add_comm, hpq, add_comm] }
  exact ⟨Q, v, w, hvw, hvV, hVv, hw1, hwv, hcov, hform⟩
end Extract

section GenLoop
private lemma crossing_set_finite (Q : Polygon) (hQ : Q.IsDiagram) :
    {p : Q.Position | ∃ q : Q.Position, p ≠ q ∧ Q.SameShadow p q}.Finite := by
  let pairs : Set (Q.Position × Q.Position) := {pq | pq.1 ≠ pq.2 ∧ Q.SameShadow pq.1 pq.2}
  have hpairs : pairs.Finite := by
    have hsub : pairs ⊆ ⋃ (ij : Fin Q.n × Fin Q.n),
        {pq : Q.Position × Q.Position | pq ∈ pairs ∧ pq.1.1 = ij.1 ∧ pq.2.1 = ij.2} := by
      intro pq hpq
      exact Set.mem_iUnion.mpr ⟨(pq.1.1, pq.2.1), hpq, rfl, rfl⟩
    refine (Set.finite_iUnion fun ij => ?_).subset hsub
    refine Set.Subsingleton.finite ?_
    intro pq₁ hpq₁ pq₂ hpq₂
    rcases hpq₁ with ⟨⟨hne₁, hsh₁⟩, hi₁, hj₁⟩
    rcases hpq₂ with ⟨⟨hne₂, hsh₂⟩, hi₂, hj₂⟩
    have hdet : planarDet (Q.edge pq₁.1.1) (Q.edge pq₁.2.1) ≠ 0 := (hQ _ _ hne₁ hsh₁).2.2.1
    have h1_0 : Q.vertex ij.1 0 + (pq₁.1.2 : ℝ) * Q.edge ij.1 0 =
        Q.vertex ij.2 0 + (pq₁.2.2 : ℝ) * Q.edge ij.2 0 := by
      have := hsh₁.1
      rw [polygon_point_eq, polygon_point_eq, hi₁, hj₁] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h1_1 : Q.vertex ij.1 1 + (pq₁.1.2 : ℝ) * Q.edge ij.1 1 =
        Q.vertex ij.2 1 + (pq₁.2.2 : ℝ) * Q.edge ij.2 1 := by
      have := hsh₁.2
      rw [polygon_point_eq, polygon_point_eq, hi₁, hj₁] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h2_0 : Q.vertex ij.1 0 + (pq₂.1.2 : ℝ) * Q.edge ij.1 0 =
        Q.vertex ij.2 0 + (pq₂.2.2 : ℝ) * Q.edge ij.2 0 := by
      have := hsh₂.1
      rw [polygon_point_eq, polygon_point_eq, hi₂, hj₂] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h2_1 : Q.vertex ij.1 1 + (pq₂.1.2 : ℝ) * Q.edge ij.1 1 =
        Q.vertex ij.2 1 + (pq₂.2.2 : ℝ) * Q.edge ij.2 1 := by
      have := hsh₂.2
      rw [polygon_point_eq, polygon_point_eq, hi₂, hj₂] at this
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    rw [hi₁, hj₁] at hdet
    have hp_mul : ((pq₁.1.2 : ℝ) - (pq₂.1.2 : ℝ)) * planarDet (Q.edge ij.1) (Q.edge ij.2) = 0 := by
      simp only [planarDet]
      linear_combination (Q.edge ij.2 1) * (h1_0 - h2_0) - (Q.edge ij.2 0) * (h1_1 - h2_1)
    have hq_mul : ((pq₁.2.2 : ℝ) - (pq₂.2.2 : ℝ)) * planarDet (Q.edge ij.1) (Q.edge ij.2) = 0 := by
      simp only [planarDet]
      linear_combination (Q.edge ij.1 1) * (h1_0 - h2_0) - (Q.edge ij.1 0) * (h1_1 - h2_1)
    have hp_eq : (pq₁.1.2 : ℝ) = (pq₂.1.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hp_mul).resolve_right hdet)
    have hq_eq : (pq₁.2.2 : ℝ) = (pq₂.2.2 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hq_mul).resolve_right hdet)
    exact Prod.ext (Prod.ext (hi₁.trans hi₂.symm) (Subtype.ext hp_eq))
      (Prod.ext (hj₁.trans hj₂.symm) (Subtype.ext hq_eq))
  have himg : {p : Q.Position | ∃ q : Q.Position, p ≠ q ∧ Q.SameShadow p q} = Prod.fst '' pairs := by
    ext p; simp [pairs]
  rw [himg]
  exact hpairs.image Prod.fst


/-- small linear shear -/
noncomputable def shL (a b : ℝ) : Space →ₗ[ℝ] Space where
  toFun x := !₂[x 0 + a * x 2, x 1 + b * x 2, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem shL0 (a b x) : shL a b x 0 = x 0 + a * x 2 := rfl
theorem shL1 (a b x) : shL a b x 1 = x 1 + b * x 2 := rfl
theorem shL2 (a b x) : shL a b x 2 = x 2 := rfl

theorem shL_eq (a b : ℝ) (x : Space) : shear a b 1 x = shL a b x := by
  apply space_ext <;> simp [shear, shL0, shL1, shL2]

theorem shL_inj (a b : ℝ) : Function.Injective (shL a b) := by
  intro x y h
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp only [shL0, shL1, shL2] at h0 h1 h2
  rw [h2] at h0 h1
  exact space_ext (by linarith) (by linarith) h2

theorem shL_ai (a b : ℝ) (γ : ℝ → Space) (S : Set ℝ) :
    AmbientIsotopic (γ '' S) ((fun t => shL a b (γ t)) '' S) := by
  rw [Set.image_eq_range, Set.image_eq_range]
  refine ai_of_family (fun t x => !₂[x 0 + t * a * x 2, x 1 + t * b * x 2, x 2])
    (fun t x => !₂[x 0 - t * a * x 2, x 1 - t * b * x 2, x 2]) ?_ ?_ ?_ ?_ ?_ _ _ ?_
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · intro t x; ext i; fin_cases i <;> simp
  · intro t x; ext i; fin_cases i <;> simp
  · intro x; ext i; fin_cases i <;> simp
  · rintro ⟨s, _⟩; apply space_ext <;> simp [shL0, shL1, shL2]

def Dbl (γ : ℝ → Space) : Set ℝ :=
  {s | s ∈ Set.Ico (0:ℝ) 1 ∧ ∃ t ∈ Set.Ico (0:ℝ) 1, s ≠ t ∧ γ s 0 = γ t 0 ∧ γ s 1 = γ t 1}

/-- Regular shadow of a loop. -/
structure Gen (γ : ℝ → Space) (M : Set ℝ) : Prop where
  fin : (Dbl γ).Finite
  reg : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t → γ s 0 = γ t 0 → γ s 1 = γ t 1 →
    s ∉ M ∧ 0 < s ∧ (∀ r ∈ Set.Ico (0:ℝ) 1, γ r 0 = γ s 0 → γ r 1 = γ s 1 → r = s ∨ r = t) ∧
    ∃ r : ℝ, 0 < r ∧ ∃ u v : Space, planarDet u v ≠ 0 ∧
      ∀ h, |h| ≤ r → γ (s + h) = γ s + h • u ∧ γ (t + h) = γ t + h • v

theorem planarDet_smul (c d : ℝ) (u v : Space) : planarDet (c • u) (d • v) = c * d * planarDet u v := by
  simp only [planarDet, PiLp.smul_apply, smul_eq_mul]; ring

theorem gen_loop {γ : ℝ → Space} (h : Lp γ) (M : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, |a| < ε ∧ |b| < ε ∧ Gen (fun t => shL a b (γ t)) (M : Set ℝ) := by
  classical
  obtain ⟨F, hF⟩ := h.1.finite_breaks
  obtain ⟨Q, v, w, hvw, hvV, hVv, hw1, hwv, hcov, hform⟩ := extract h
    ((insert 0 (F ∪ M)).filter fun x => x ∈ Set.Ico (0:ℝ) 1) (by simp) (by simp)
    (fun t ht htV => hF t ⟨ht.1, ht.2.le⟩ fun htF => htV (by
      rw [Finset.mem_filter]; exact ⟨by simp [htF], ht⟩))
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    have := hvV i; rw [Finset.mem_filter] at this; exact this.2.1
  obtain ⟨a, b, ha, hb, hD⟩ := generic_poly Q hε
  refine ⟨a, b, ha, hb, ?_⟩
  let P := shearPoly Q a b
  let v' : Fin P.n → ℝ := v
  let w' : Fin P.n → ℝ := w
  let e : P.Position → ℝ := fun p => v' p.1 + p.2 * (w' p.1 - v' p.1)
  have hf' : ∀ (i : Fin P.n) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      shL a b (γ (v' i + θ * (w' i - v' i))) = P.vertex i + θ • P.edge i := by
    intro i θ h0 h1
    have h2 : P.vertex i = shL a b (Q.vertex i) := shL_eq _ _ _
    have h3 : P.edge i = shL a b (Q.edge i) := by
      change shear a b 1 (Q.vertex (finRotate Q.n i)) - shear a b 1 (Q.vertex i) = _
      rw [shL_eq, shL_eq, ← map_sub]; rfl
    rw [h2, h3, ← map_smul, ← map_add]
    exact congrArg _ (hform i θ h0 h1)
  have hpt : ∀ p : P.Position, P.point p = shL a b (γ (e p)) := by
    intro p
    rw [polygon_point_eq]; exact (hf' p.1 p.2 p.2.2.1 p.2.2.2.le).symm
  have hex : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ p : P.Position, e p = s := by
    intro s hs
    obtain ⟨i, h1, h2⟩ := hcov s hs
    have h3 := hvw i
    have h4 : 0 < w i - v i := by linarith
    refine ⟨(i, ⟨(s - v i) / (w i - v i), div_nonneg (by linarith) h4.le, by rw [div_lt_one h4]; linarith⟩), ?_⟩
    change v i + (s - v i) / (w i - v i) * (w i - v i) = s
    rw [div_mul_cancel₀ _ h4.ne']; ring
  have hloc : ∀ p : P.Position, 0 < (p.2 : ℝ) → ∃ r : ℝ, 0 < r ∧ ∀ h, |h| ≤ r →
      shL a b (γ (e p + h)) = shL a b (γ (e p)) + h • ((w' p.1 - v' p.1)⁻¹ • P.edge p.1) := by
    intro p hp
    have hd : 0 < w' p.1 - v' p.1 := sub_pos.mpr (hvw p.1)
    have h1 := p.2.2.2
    refine ⟨min (p.2 : ℝ) (1 - p.2) * (w' p.1 - v' p.1), mul_pos (lt_min hp (by linarith)) hd, fun h hh => ?_⟩
    have h2 : |h / (w' p.1 - v' p.1)| ≤ min (p.2 : ℝ) (1 - p.2) := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; exact hh
    have h3 := abs_le.mp (h2.trans (min_le_left _ _))
    have h4 := abs_le.mp (h2.trans (min_le_right _ _))
    have h5 : e p + h = v' p.1 + (p.2 + h / (w' p.1 - v' p.1)) * (w' p.1 - v' p.1) := by
      simp only [e]; rw [add_mul, div_mul_cancel₀ _ hd.ne']; ring
    rw [h5, hf' p.1 _ (by linarith) (by linarith), hf' p.1 p.2 p.2.2.1 p.2.2.2.le, div_eq_mul_inv]
    module
  constructor
  · refine ((crossing_set_finite P hD).image e).subset ?_
    rintro s ⟨hs, t, ht, hst, h0, h1⟩
    obtain ⟨p, rfl⟩ := hex s hs
    obtain ⟨q, rfl⟩ := hex t ht
    refine ⟨p, ⟨q, fun h => hst (by rw [h]), ?_, ?_⟩, rfl⟩
    · rw [hpt, hpt]; exact h0
    · rw [hpt, hpt]; exact h1
  · intro s hs t ht hst h0 h1
    obtain ⟨p, rfl⟩ := hex s hs
    obtain ⟨q, rfl⟩ := hex t ht
    have hsh : P.SameShadow p q := ⟨by rw [hpt, hpt]; exact h0, by rw [hpt, hpt]; exact h1⟩
    obtain ⟨hp, hq, hdet, huniq⟩ := hD p q (fun h => hst (by rw [h])) hsh
    have hd : 0 < w' p.1 - v' p.1 := sub_pos.mpr (hvw p.1)
    have hd' : 0 < w' q.1 - v' q.1 := sub_pos.mpr (hvw q.1)
    have hvp : v' p.1 < e p := by simp only [e]; nlinarith
    refine ⟨fun hM => ?_, (hv0 p.1).trans_lt hvp, fun r hr hr0 hr1 => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hVv (e p) (by
        rw [Finset.mem_filter]; exact ⟨by simp [Finset.mem_coe.mp hM], hs⟩)
      have hpw : e p < w' p.1 := by have := p.2.2.2; simp only [e]; nlinarith
      rcases lt_trichotomy p.1 j with h | h | h
      · have := hwv p.1 j h; change e p < w p.1 at hpw; linarith
      · rw [← h] at hj; change v p.1 < e p at hvp; linarith
      · have := hwv j p.1 h; have h2 := hvw j; change v p.1 < e p at hvp; linarith
    · obtain ⟨r, rfl⟩ := hex r hr
      rcases huniq r ⟨by rw [hpt, hpt]; exact hr0, by rw [hpt, hpt]; exact hr1⟩ with h | h
      · left; rw [h]
      · right; rw [h]
    · obtain ⟨r1, hr1, hl1⟩ := hloc p hp
      obtain ⟨r2, hr2, hl2⟩ := hloc q hq
      refine ⟨min r1 r2, lt_min hr1 hr2, _, _, ?_, fun h hh =>
        ⟨hl1 h (hh.trans (min_le_left _ _)), hl2 h (hh.trans (min_le_right _ _))⟩⟩
      rw [planarDet_smul]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hd.ne') (inv_ne_zero hd'.ne')) hdet
end GenLoop

section Robust
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Filter Topology in
theorem robust {p q₁ q₂ : ℝ → E} (hp : PL p) (h₁ : PL q₁) (h₂ : PL q₂) {a b : ℝ}
    (inj : Set.InjOn p (Set.Icc a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d : ℝ, |c| < ε → |d| < ε →
      Set.InjOn (fun t => p t + c • q₁ t + d • q₂ t) (Set.Icc a b) := by
  let F : ℝ × ℝ → ℝ → E := fun c t => p t + c.1 • q₁ t + c.2 • q₂ t
  have hF : Continuous fun z : (ℝ × ℝ) × ℝ => F z.1 z.2 := by
    have := hp.continuous; have := h₁.continuous; have := h₂.continuous
    simp only [F]; fun_prop
  have key : ∀ᶠ c in 𝓝 ((0:ℝ), (0:ℝ)), ∀ y ∈ Set.Icc a b ×ˢ Set.Icc a b,
      y.1 ∈ Set.Icc a b → y.2 ∈ Set.Icc a b → y.1 ≠ y.2 → F c y.1 ≠ F c y.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun c y => y.1 ∈ Set.Icc a b → y.2 ∈ Set.Icc a b → y.1 ≠ y.2 → F c y.1 ≠ F c y.2) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only at hx hy
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨e, he, u, v, h⟩ := hp x
      obtain ⟨e1, he1, u1, v1, h1⟩ := h₁ x
      obtain ⟨e2, he2, u2, v2, h2⟩ := h₂ x
      let K : Set ℝ := Set.Icc 0 1 ∩ ({l | a < x ∨ l = 1} ∩ {l | x < b ∨ l = 0})
      have hK : IsCompact K := by
        refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
        · by_cases hc : a < x <;> simp [hc]
        · by_cases hc : x < b <;> simp [hc]
      let U : ℝ × ℝ → E := fun c => u + c.1 • u1 + c.2 • u2
      let V : ℝ × ℝ → E := fun c => v + c.1 • v1 + c.2 • v2
      have hev : ∀ᶠ c in 𝓝 ((0:ℝ), (0:ℝ)), ∀ l ∈ K, l • U c + (1 - l) • V c ≠ 0 := by
        refine hK.eventually_forall_of_forall_eventually (P := fun c l => l • U c + (1 - l) • V c ≠ 0) ?_
        rintro l ⟨hl, hla, hlb⟩
        have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => z.2 • U z.1 + (1 - z.2) • V z.1 := by
          simp only [U, V]; fun_prop
        refine hcont.continuousAt.eventually_ne ?_
        simp only [U, V, zero_smul, add_zero]
        intro h0
        obtain ⟨η, hη, hηe, hηb, hηa⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ e ∧ x + l * η ≤ b ∧ a ≤ x - (1 - l) * η := by
          simp only [Set.mem_ofPred_eq] at hla hlb
          rcases hla with hla | hla <;> rcases hlb with hlb | hlb
          · refine ⟨min e (min (b - x) (x - a)), by simp [he, hla, hlb], min_le_left _ _, ?_, ?_⟩
            · have : min e (min (b - x) (x - a)) ≤ b - x := (min_le_right _ _).trans (min_le_left _ _)
              have h0 : 0 < min e (min (b - x) (x - a)) := by simp [he, hla, hlb]
              nlinarith [hl.1, hl.2]
            · have : min e (min (b - x) (x - a)) ≤ x - a := (min_le_right _ _).trans (min_le_right _ _)
              have h0 : 0 < min e (min (b - x) (x - a)) := by simp [he, hla, hlb]
              nlinarith [hl.1, hl.2]
          · subst hlb
            refine ⟨min e (x - a), by simp [he, hla], min_le_left _ _, by simpa using hx.2, ?_⟩
            have := min_le_right e (x - a); linarith
          · subst hla
            refine ⟨min e (b - x), by simp [he, hlb], min_le_left _ _, ?_, by simpa using hx.1⟩
            have := min_le_right e (b - x); linarith
          · exact absurd (hla.symm.trans hlb) one_ne_zero
        have e1 := (h (l * η) (by nlinarith [hl.1]) (by nlinarith [hl.1, hl.2])).1
        have e2 := (h ((1 - l) * η) (by nlinarith [hl.2]) (by nlinarith [hl.1, hl.2])).2
        have : p (x + l * η) = p (x - (1 - l) * η) := by
          rw [e1, e2, ← sub_eq_zero]
          calc _ = η • (l • u + (1 - l) • v) := by module
            _ = 0 := by rw [h0, smul_zero]
        have := inj ⟨by nlinarith [hx.1, hl.1], hηb⟩ ⟨hηa, by nlinarith [hx.2, hl.2]⟩ this
        nlinarith
      have hball : ∀ᶠ y in 𝓝 (x, x), y.1 ∈ Metric.ball x (min e (min e1 e2)) ∧
          y.2 ∈ Metric.ball x (min e (min e1 e2)) := by
        have hb : 0 < min e (min e1 e2) := by positivity
        exact Filter.inter_mem ((continuous_fst.tendsto (x, x)) (Metric.ball_mem_nhds x hb))
          ((continuous_snd.tendsto (x, x)) (Metric.ball_mem_nhds x hb))
      rw [nhds_prod_eq]
      filter_upwards [hev.prod_mk hball] with ⟨c, s, t⟩ ⟨hc, hs, ht⟩ hs' ht' hst
      simp only at hc hs ht hs' ht' hst ⊢
      have form : ∀ y, y ∈ Metric.ball x (min e (min e1 e2)) →
          (x ≤ y → F c y = F c x + (y - x) • U c) ∧ (y ≤ x → F c y = F c x - (x - y) • V c) := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have m1 : min e (min e1 e2) ≤ e := min_le_left _ _
        have m2 : min e (min e1 e2) ≤ e1 := (min_le_right _ _).trans (min_le_left _ _)
        have m3 : min e (min e1 e2) ≤ e2 := (min_le_right _ _).trans (min_le_right _ _)
        constructor
        · intro hxy
          have a1 := (h (y - x) (by linarith) (by linarith)).1
          have a2 := (h1 (y - x) (by linarith) (by linarith)).1
          have a3 := (h2 (y - x) (by linarith) (by linarith)).1
          rw [add_sub_cancel] at a1 a2 a3
          simp only [F, U, a1, a2, a3]; module
        · intro hxy
          have a1 := (h (x - y) (by linarith) (by linarith)).2
          have a2 := (h1 (x - y) (by linarith) (by linarith)).2
          have a3 := (h2 (x - y) (by linarith) (by linarith)).2
          rw [sub_sub_cancel] at a1 a2 a3
          simp only [F, V, a1, a2, a3]; module
      have hU : x < b → U c ≠ 0 := fun hb => by
        simpa using hc 1 ⟨by simp, by simp, Or.inl hb⟩
      have hV : a < x → V c ≠ 0 := fun hb => by
        simpa using hc 0 ⟨by simp, Or.inl hb, by simp⟩
      have opp : ∀ s t, s ∈ Metric.ball x (min e (min e1 e2)) → t ∈ Metric.ball x (min e (min e1 e2)) →
          s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ x → x ≤ t → s ≠ t → F c s ≠ F c t := by
        intro s t hs ht hs' ht' hsx hxt hst heq
        rw [(form s hs).2 hsx, (form t ht).1 hxt] at heq
        have hpos : 0 < t - s := by
          rcases lt_or_eq_of_le (hsx.trans hxt) with h | h
          · linarith
          · exact absurd h hst
        refine hc ((t - x) / (t - s)) ⟨⟨div_nonneg (by linarith) hpos.le, ?_⟩, ?_, ?_⟩ ?_
        · rw [div_le_one hpos]; linarith
        · by_cases hsx' : s = x
          · right; rw [hsx']; rw [hsx'] at hpos; exact div_self hpos.ne'
          · left; exact lt_of_le_of_lt hs'.1 (lt_of_le_of_ne hsx hsx')
        · by_cases hxt' : x = t
          · right; rw [hxt']; simp
          · left; exact lt_of_lt_of_le (lt_of_le_of_ne hxt hxt') ht'.2
        · have e3 : (t - x) • U c + (x - s) • V c = 0 := by
            have := sub_eq_zero.mpr heq.symm
            rw [← this]; module
          have e4 : 1 - (t - x) / (t - s) = (x - s) / (t - s) := by
            rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']; ring
          rw [e4, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, e3, smul_zero]
      rcases le_total s x with h3 | h3 <;> rcases le_total t x with h4 | h4
      · intro heq
        rw [(form s hs).2 h3, (form t ht).2 h4] at heq
        have hax : a < x := by
          rcases lt_or_eq_of_le hx.1 with h | h
          · exact h
          · exact absurd ((le_antisymm h3 (h ▸ hs'.1)).trans (le_antisymm h4 (h ▸ ht'.1)).symm) hst
        have : (s - t) • V c = 0 := by
          have := sub_eq_zero.mpr heq
          rw [← this]; module
        rcases smul_eq_zero.mp this with h | h
        · exact hst (by linarith)
        · exact hV hax h
      · exact opp s t hs ht hs' ht' h3 h4 hst
      · exact (opp t s ht hs ht' hs' h4 h3 hst.symm).symm
      · intro heq
        rw [(form s hs).1 h3, (form t ht).1 h4] at heq
        have hax : x < b := by
          rcases lt_or_eq_of_le hx.2 with h | h
          · exact h
          · exact absurd ((le_antisymm (h ▸ hs'.2) h3).trans (le_antisymm (h ▸ ht'.2) h4).symm) hst
        have : (s - t) • U c = 0 := by
          have := sub_eq_zero.mpr heq
          rw [← this]; module
        rcases smul_eq_zero.mp this with h | h
        · exact hst (by linarith)
        · exact hU hax h
    · have hcont : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => F z.1 z.2.1 - F z.1 z.2.2 :=
        (hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
          (hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      have hne : F (0, 0) x - F (0, 0) y ≠ 0 := by
        simp only [F, zero_smul, add_zero]
        exact sub_ne_zero.mpr fun h => hxy (inj hx hy h)
      filter_upwards [hcont.continuousAt.eventually_ne (x := (((0:ℝ), (0:ℝ)), (x, y))) hne] with z hz _ _ _
      exact sub_ne_zero.mp hz
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp key
  refine ⟨ε, hε, fun c d hc hd s hs t ht hst => ?_⟩
  by_contra hne
  refine hb (y := (c, d)) ?_ (s, t) ⟨hs, ht⟩ hs ht hne hst
  rw [Prod.dist_eq]; simp [hc, hd]
end Robust

section RoundA
/-- the inverse of a strictly increasing piecewise linear function, cut off outside. -/
theorem pl_inv {w : ℝ → ℝ} (hw : PL w) {t₁ : ℝ} (h1 : 0 < t₁) (hm : StrictMonoOn w (Set.Icc 0 t₁)) :
    ∃ σ : ℝ → ℝ, PL σ ∧ (∀ s ∈ Set.Icc 0 t₁, σ (w s) = s) ∧ (∀ y, y ≤ w 0 → σ y = 0) ∧
      (∀ y, w t₁ ≤ y → σ y = t₁) ∧ (∀ y, σ y ∈ Set.Icc 0 t₁) ∧
      (∀ y ∈ Set.Icc (w 0) (w t₁), w (σ y) = y) := by
  let W : ℝ → ℝ := fun s => if s ≤ t₁ then (if s ≤ 0 then w 0 + s else w s) else w t₁ + (s - t₁)
  have hWpl : PL W := by
    refine PL.glue (PL.glue ((PL.const (w 0)).add PL.id') hw 0 (by simp))
      ((PL.const (w t₁)).add (PL.id'.sub (PL.const t₁))) t₁ ?_
    simp [h1.not_ge]
  have hWin : ∀ s ∈ Set.Icc 0 t₁, W s = w s := by
    intro s hs
    simp only [W, if_pos hs.2]
    split_ifs with h
    · have : s = 0 := le_antisymm h hs.1
      subst this; simp
    · rfl
  have hWlo : ∀ s, s ≤ 0 → W s = w 0 + s := fun s hs => by
    simp [W, hs, hs.trans h1.le]
  have hWhi : ∀ s, t₁ ≤ s → W s = w t₁ + (s - t₁) := fun s hs => by
    rcases eq_or_lt_of_le hs with h | h
    · subst h; rw [hWin _ ⟨h1.le, le_rfl⟩]; simp
    · simp [W, not_le.mpr h]
  have hmono : StrictMono W := by
    have a1 : StrictMonoOn W (Set.Iic 0) := fun x hx y hy hxy => by
      rw [hWlo x hx, hWlo y hy]; linarith
    have a2 : StrictMonoOn W (Set.Icc 0 t₁) := fun x hx y hy hxy => by
      rw [hWin x hx, hWin y hy]; exact hm hx hy hxy
    have a3 : StrictMonoOn W (Set.Ici t₁) := fun x hx y hy hxy => by
      rw [hWhi x hx, hWhi y hy]; linarith
    have a4 := a1.union a2 isGreatest_Iic (isLeast_Icc h1.le)
    rw [Set.Iic_union_Icc_eq_Iic h1.le] at a4
    exact a4.Iic_union_Ici a3
  have hsurj : Function.Surjective W := by
    refine hWpl.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop.mpr fun b => ?_
      filter_upwards [Filter.eventually_ge_atTop (max t₁ (b - w t₁ + t₁))] with s hs
      rw [hWhi s ((le_max_left _ _).trans hs)]
      have := (le_max_right _ _).trans hs; linarith
    · refine Filter.tendsto_atBot.mpr fun b => ?_
      filter_upwards [Filter.eventually_le_atBot (min 0 (b - w 0))] with s hs
      rw [hWlo s (hs.trans (min_le_left _ _))]
      have := hs.trans (min_le_right _ _); linarith
  choose I hI using hsurj
  have hI' : ∀ s, I (W s) = s := fun s => hmono.injective (hI _)
  have hIpl : PL I := by
    intro y
    obtain ⟨e, he, u, v, h⟩ := hWpl (I y)
    have hu : 0 < u := by
      have h2 := (h e he.le le_rfl).1
      have h3 := hmono (show I y < I y + e by linarith)
      rw [h2, smul_eq_mul] at h3; nlinarith
    have hv : 0 < v := by
      have h2 := (h e he.le le_rfl).2
      have h3 := hmono (show I y - e < I y by linarith)
      rw [h2, smul_eq_mul] at h3; nlinarith
    refine ⟨min (e * u) (e * v), by positivity, u⁻¹, v⁻¹, fun s h0 hs => ?_⟩
    have hs1 := hs.trans (min_le_left _ _)
    have hs2 := hs.trans (min_le_right _ _)
    constructor
    · apply hmono.injective
      have := (h (s * u⁻¹) (by positivity) (by rw [← div_eq_mul_inv, div_le_iff₀ hu]; exact hs1)).1
      rw [hI, smul_eq_mul, this, hI, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
    · apply hmono.injective
      have := (h (s * v⁻¹) (by positivity) (by rw [← div_eq_mul_inv, div_le_iff₀ hv]; exact hs2)).2
      rw [hI, smul_eq_mul, this, hI, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]
  have h01 : W 0 = w 0 := hWin 0 ⟨le_rfl, h1.le⟩
  have h02 : W t₁ = w t₁ := hWin t₁ ⟨h1.le, le_rfl⟩
  have hle : ∀ a b, I a ≤ b ↔ a ≤ W b := fun a b => by rw [← hmono.le_iff_le, hI]
  have hge : ∀ a b, b ≤ I a ↔ W b ≤ a := fun a b => by rw [← hmono.le_iff_le, hI]
  refine ⟨fun y => max 0 (min t₁ (I y)), (PL.const 0).maxP ((PL.const t₁).minP hIpl), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have : I (w s) = s := by rw [← hWin s hs, hI']
    simp only [this, min_eq_right hs.2, max_eq_right hs.1]
  · intro y hy
    have : I y ≤ 0 := (hle _ _).mpr (h01 ▸ hy)
    simp only [min_eq_right (this.trans h1.le), max_eq_left this]
  · intro y hy
    have : t₁ ≤ I y := (hge _ _).mpr (h02 ▸ hy)
    simp only [min_eq_left this, max_eq_right h1.le]
  · intro y
    exact ⟨le_max_left _ _, max_le h1.le (min_le_left _ _)⟩
  · intro y hy
    have a : I y ≤ t₁ := (hle _ _).mpr (h02 ▸ hy.2)
    have b : 0 ≤ I y := (hge _ _).mpr (h01 ▸ hy.1)
    simp only [min_eq_right a, max_eq_right b]
    rw [← hWin _ ⟨b, a⟩, hI]

noncomputable def th (δ s₀ κ u w y : ℝ) : ℝ :=
  max 0 (1 - 1 / δ * |u| - 1 / κ * max 0 (w - s₀) - 2 * abs (|y| - 1))

theorem th_nonneg (δ s₀ κ u w y : ℝ) : 0 ≤ th δ s₀ κ u w y := le_max_left _ _

theorem th_anti {δ s₀ κ : ℝ} (hκ : 0 < κ) (u y : ℝ) {w w' : ℝ} (h : w ≤ w') :
    th δ s₀ κ u w' y ≤ th δ s₀ κ u w y := by
  unfold th
  refine max_le_max le_rfl ?_
  have : 1 / κ * max 0 (w - s₀) ≤ 1 / κ * max 0 (w' - s₀) :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by positivity)
  linarith

/-- the finger move -/
noncomputable def fing (g : ℝ → ℝ) (δ s₀ κ C : ℝ) (x : Space) : Space :=
  !₂[(x 0 - g (x 1)) + g (x 1 - C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2)),
    x 1 - C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2), x 2]

theorem fing_ai {g : ℝ → ℝ} (hg : Continuous g) {δ s₀ κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) :
    Function.Injective (fing g δ s₀ κ C) ∧
    ∀ (γ : ℝ → Space) (S : Set ℝ),
    AmbientIsotopic (γ '' S) ((fun t => fing g δ s₀ κ C (γ t)) '' S) := by
  obtain ⟨I, hI, hI1, hI2⟩ := expand_inv (A := ℝ × ℝ × ℝ)
    (fun a w => w - |a.1| * C * th δ s₀ κ a.2.1 w a.2.2)
    (by unfold th; fun_prop)
    (by
      intro a w₁ w₂ h
      have := mul_le_mul_of_nonneg_left (th_anti (δ := δ) (s₀ := s₀) hκ a.2.1 a.2.2 h)
        (mul_nonneg (abs_nonneg a.1) hC)
      linarith)
  let f : ℝ → Space → Space := fun t x =>
    !₂[(x 0 - g (x 1)) + g (x 1 - |t| * C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2)),
      x 1 - |t| * C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2), x 2]
  let f' : ℝ → Space → Space := fun t x =>
    !₂[(x 0 - g (x 1)) + g (I (t, x 0 - g (x 1), x 2) (x 1)), I (t, x 0 - g (x 1), x 2) (x 1), x 2]
  have h1 : ∀ t x, f' t (f t x) = x := by
    intro t x
    have e0 : (f t x) 0 = (x 0 - g (x 1)) + g (x 1 - |t| * C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2)) := rfl
    have e1 : (f t x) 1 = x 1 - |t| * C * th δ s₀ κ (x 0 - g (x 1)) (x 1) (x 2) := rfl
    have e2 : (f t x) 2 = x 2 := rfl
    have e3 : (f t x) 0 - g ((f t x) 1) = x 0 - g (x 1) := by rw [e0, e1]; ring
    have e4 : I (t, x 0 - g (x 1), x 2) ((f t x) 1) = x 1 := by
      rw [e1]; exact hI1 (t, x 0 - g (x 1), x 2) (x 1)
    apply space_ext
    · change ((f t x) 0 - g ((f t x) 1)) + g (I (t, (f t x) 0 - g ((f t x) 1), (f t x) 2) ((f t x) 1)) = _
      rw [e3, e2, e4]; ring
    · change I (t, (f t x) 0 - g ((f t x) 1), (f t x) 2) ((f t x) 1) = _
      rw [e3, e2, e4]
    · rfl
  have h2 : ∀ t x, f t (f' t x) = x := by
    intro t x
    have e0 : (f' t x) 0 = (x 0 - g (x 1)) + g (I (t, x 0 - g (x 1), x 2) (x 1)) := rfl
    have e1 : (f' t x) 1 = I (t, x 0 - g (x 1), x 2) (x 1) := rfl
    have e2 : (f' t x) 2 = x 2 := rfl
    have e3 : (f' t x) 0 - g ((f' t x) 1) = x 0 - g (x 1) := by rw [e0, e1]; ring
    have e4 : (f' t x) 1 - |t| * C * th δ s₀ κ (x 0 - g (x 1)) ((f' t x) 1) (x 2) = x 1 := by
      rw [e1]; exact hI2 (t, x 0 - g (x 1), x 2) (x 1)
    apply space_ext
    · change ((f' t x) 0 - g ((f' t x) 1)) + g ((f' t x) 1 - |t| * C * th δ s₀ κ ((f' t x) 0 - g ((f' t x) 1)) ((f' t x) 1) ((f' t x) 2)) = _
      rw [e3, e2, e4]; ring
    · change (f' t x) 1 - |t| * C * th δ s₀ κ ((f' t x) 0 - g ((f' t x) 1)) ((f' t x) 1) ((f' t x) 2) = _
      rw [e3, e2, e4]
    · rfl
  have hf1 : ∀ x, f 1 x = fing g δ s₀ κ C x := by
    intro x; simp only [f, fing, abs_one, one_mul]
  refine ⟨fun x y hxy => ?_, fun γ S => ?_⟩
  · rw [← hf1, ← hf1] at hxy
    rw [← h1 1 x, ← h1 1 y, hxy]
  · rw [Set.image_eq_range, Set.image_eq_range]
    refine ai_of_family f f' ?_ ?_ h1 h2 ?_ _ _ (fun i => hf1 _)
    · refine continuous_mk3 ?_ ?_ ?_ <;> (try unfold th) <;> fun_prop
    · have hh : Continuous fun p : ℝ × Space => I (p.1, p.2 0 - g (p.2 1), p.2 2) (p.2 1) :=
        hI.comp (g := fun p : (ℝ × ℝ × ℝ) × ℝ => I p.1 p.2)
          (f := fun p : ℝ × Space => ((p.1, p.2 0 - g (p.2 1), p.2 2), p.2 1)) (by fun_prop)
      refine continuous_mk3 ?_ hh ?_
      · exact (by fun_prop : Continuous fun p : ℝ × Space => p.2 0 - g (p.2 1)).add (hg.comp hh)
      · fun_prop
    · intro x
      apply space_ext <;> simp [f]
end RoundA

section RoundB
def clamp (x : ℝ) : ℝ := max (-1) (min 1 x)
theorem clamp3 {k : ℝ} (h : k = 0 ∨ |k| = 1) : clamp (3 * k) = k := by
  unfold clamp
  rcases h with rfl | h
  · norm_num
  · rcases (abs_eq (zero_le_one)).mp h with rfl | rfl <;> norm_num

theorem heights {γ : ℝ → Space} (h : Lp γ) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : t₁ < t₂) (h3 : t₂ < 1)
    (hB : StrictMonoOn (fun t => γ t 1) (Set.Icc 0 t₁))
    (hT : Set.InjOn (fun t => γ t 0) (Set.Icc t₁ t₂))
    (hfin : (Dbl γ).Finite) (hm1 : t₁ ∉ Dbl γ) (hm2 : t₂ ∉ Dbl γ)
    (htrip : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t → γ s 0 = γ t 0 → γ s 1 = γ t 1 →
      ∀ r ∈ Set.Ico (0:ℝ) 1, γ r 0 = γ s 0 → γ r 1 = γ s 1 → r = s ∨ r = t) :
    ∃ Y : ℝ → ℝ, PL Y ∧ Y 0 = 0 ∧ Y 1 = 0 ∧
      AmbientIsotopic (γ '' Set.Ico 0 1) ((fun t => (!₂[γ t 0, γ t 1, Y t] : Space)) '' Set.Ico 0 1) ∧
      Set.InjOn (fun t => (!₂[γ t 0, γ t 1, Y t] : Space)) (Set.Ico 0 1) ∧
      (∀ s ∈ Set.Icc 0 t₁, Y s = 0) ∧
      (∃ f : ℝ → ℝ, PL f ∧ (∀ p ∈ Set.Icc t₁ t₂, Y p = clamp (f p)) ∧
        ∀ p ∈ Set.Icc t₁ t₂, ((∃ s ∈ Set.Icc 0 t₁, s ≠ p ∧ γ s 0 = γ p 0 ∧ γ s 1 = γ p 1) ∨
          (γ p 0 = γ 0 0 ∧ γ p 1 < γ 0 1)) → |f p| = 3) ∧
      (∀ p ∈ Set.Ico t₂ 1, (∃ s ∈ Set.Icc 0 t₁, γ s 0 = γ p 0 ∧ γ s 1 = γ p 1) → |Y p| = 2) := by
  classical
  obtain ⟨hpl, hcl, hinj⟩ := h
  let sh : ℝ → ℝ × ℝ := fun t => (γ t 0, γ t 1)
  have hsh : ∀ s t, sh s = sh t ↔ γ s 0 = γ t 0 ∧ γ s 1 = γ t 1 := fun s t => Prod.mk_inj
  have hne : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t → sh s = sh t → γ s 2 ≠ γ t 2 := by
    intro s hs t ht hst he h5
    exact hst (hinj hs ht (space_ext ((hsh _ _).mp he).1 ((hsh _ _).mp he).2 h5))
  have hBinj : ∀ s ∈ Set.Icc 0 t₁, ∀ s' ∈ Set.Icc 0 t₁, sh s = sh s' → s = s' := fun s hs s' hs' he =>
    hB.injOn hs hs' ((hsh _ _).mp he).2
  have hTinj : ∀ s ∈ Set.Icc t₁ t₂, ∀ s' ∈ Set.Icc t₁ t₂, sh s = sh s' → s = s' := fun s hs s' hs' he =>
    hT hs hs' ((hsh _ _).mp he).1
  have hlo : ∀ s ∈ Set.Icc 0 t₁, γ 0 1 ≤ γ s 1 := fun s hs =>
    hB.monotoneOn ⟨le_rfl, h1.le⟩ hs hs.1
  let ray : ℝ → Prop := fun p => γ p 0 = γ 0 0 ∧ γ p 1 < γ 0 1
  have hrayB : ∀ p, ray p → ¬ ∃ s ∈ Set.Icc 0 t₁, sh s = sh p := by
    rintro p ⟨_, hp⟩ ⟨s, hs, he⟩
    have := hlo s hs
    rw [((hsh _ _).mp he).2] at this; linarith
  -- targets
  have hex : ∀ c : ℝ × ℝ, ∃ α β : ℝ, 0 < α ∧ ∀ p ∈ Dbl γ, sh p = c →
      (p ≤ t₁ → α * γ p 2 + β = 0) ∧
      (t₁ < p → (∃ s ∈ Set.Icc 0 t₁, sh s = c) → |α * γ p 2 + β| = if p ≤ t₂ then 1 else 2) ∧
      (t₁ < p → p ≤ t₂ → (¬ ∃ s ∈ Set.Icc 0 t₁, sh s = c) → α * γ p 2 + β = if ray p then 1 else 0) := by
    intro c
    by_cases hc : ∃ s ∈ Set.Icc 0 t₁, sh s = c
    · obtain ⟨s, hs, rfl⟩ := hc
      have hs1 : s ∈ Set.Ico (0:ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      by_cases hp : ∃ p ∈ Set.Ico (0:ℝ) 1, s ≠ p ∧ sh s = sh p
      · obtain ⟨p, hp1, hsp, he⟩ := hp
        have hd := sub_ne_zero.mpr (hne s hs1 p hp1 hsp he).symm
        have hpt : t₁ < p := by
          by_contra hc
          exact hsp (hBinj s hs p ⟨hp1.1, not_lt.mp hc⟩ he)
        have hN : (0:ℝ) < if p ≤ t₂ then 1 else 2 := by split_ifs <;> norm_num
        refine ⟨(if p ≤ t₂ then 1 else 2) / |γ p 2 - γ s 2|,
          -((if p ≤ t₂ then 1 else 2) / |γ p 2 - γ s 2|) * γ s 2, div_pos hN (abs_pos.mpr hd), ?_⟩
        intro q hq hqs
        rcases htrip s hs1 p hp1 hsp ((hsh _ _).mp he).1 ((hsh _ _).mp he).2 q hq.1
          ((hsh _ _).mp hqs).1 ((hsh _ _).mp hqs).2 with rfl | rfl
        · exact ⟨fun _ => by ring, fun h => absurd hs.2 (not_le.mpr h), fun h => absurd hs.2 (not_le.mpr h)⟩
        · refine ⟨fun h => absurd h (not_le.mpr hpt), fun _ _ => ?_, fun _ _ h => absurd ⟨s, hs, rfl⟩ h⟩
          rw [show ∀ a : ℝ, a * γ q 2 + -a * γ s 2 = a * (γ q 2 - γ s 2) from fun a => by ring, abs_mul,
            abs_div, abs_abs, div_mul_cancel₀ _ (abs_pos.mpr hd).ne', abs_of_pos hN]
      · refine ⟨1, -γ s 2, one_pos, fun q hq hqs => ?_⟩
        have : q = s := by
          by_contra hne
          exact hp ⟨q, hq.1, Ne.symm hne, hqs.symm⟩
        subst this
        exact ⟨fun _ => by ring, fun h => absurd hs.2 (not_le.mpr h), fun h => absurd hs.2 (not_le.mpr h)⟩
    · by_cases hp : ∃ p ∈ Dbl γ, t₁ < p ∧ p ≤ t₂ ∧ sh p = c
      · obtain ⟨p, hp, hp1, hp2, rfl⟩ := hp
        refine ⟨1, (if ray p then 1 else 0) - γ p 2, one_pos, fun q hq hqs => ⟨fun h => ?_, fun _ h => absurd h hc, fun h h' _ => ?_⟩⟩
        · exact absurd ⟨q, ⟨hq.1.1, h⟩, hqs⟩ hc
        · have := hTinj q ⟨h.le, h'⟩ p ⟨hp1.le, hp2⟩ hqs
          subst this; ring
      · refine ⟨1, 0, one_pos, fun q hq hqs => ⟨fun h => ?_, fun _ h => absurd h hc, fun h h' _ => ?_⟩⟩
        · exact absurd ⟨q, ⟨hq.1.1, h⟩, hqs⟩ hc
        · exact absurd ⟨q, hq, h, h', hqs⟩ hp
  choose α β hα hαβ using hex
  let k : ℝ → ℝ := fun p => α (sh p) * γ p 2 + β (sh p)
  have hrayfin : {p | p ∈ Set.Icc t₁ t₂ ∧ ray p}.Finite :=
    Set.Subsingleton.finite fun p hp q hq => hT hp.1 hq.1 (hp.2.1.trans hq.2.1.symm)
  obtain ⟨f, hf, hfv⟩ := PL.interp (hfin.toFinset ∪ hrayfin.toFinset ∪ {t₁})
    (fun p => if p = t₁ then 0 else if ray p then 3 else 3 * k p)
  have hcl : ∀ {f : ℝ → ℝ}, PL f → PL fun t => clamp (f t) := fun hf =>
    (PL.const (-1)).maxP ((PL.const 1).minP hf)
  obtain ⟨fO, hfO, hfOv⟩ := PL.interp (hfin.toFinset ∪ {t₂, 1})
    (fun p => if p = t₂ then clamp (f t₂) else if p = 1 then 0 else k p)
  have hft1 : f t₁ = 0 := by rw [hfv t₁ (by simp)]; simp
  have hfO2 : fO t₂ = clamp (f t₂) := by rw [hfOv t₂ (by simp)]; simp
  have hfO1 : fO 1 = 0 := by rw [hfOv 1 (by simp)]; simp [h3.ne']
  let Y : ℝ → ℝ := fun t => if t ≤ t₂ then (if t ≤ t₁ then 0 else clamp (f t)) else fO t
  have hYpl : PL Y := by
    refine PL.glue (PL.glue (PL.const 0) (hcl hf) t₁ (by simp [hft1, clamp])) hfO t₂ ?_
    simp [h2, hfO2]
  have hYB : ∀ s ∈ Set.Icc 0 t₁, Y s = 0 := fun s hs => by simp [Y, hs.2, hs.2.trans h2.le]
  have hYT : ∀ p ∈ Set.Icc t₁ t₂, Y p = clamp (f p) := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with h | h
    · subst h; rw [hYB _ ⟨h1.le, le_rfl⟩, hft1]; simp [clamp]
    · simp [Y, hp.2, h]
  have hYO : ∀ p, t₂ < p → Y p = fO p := fun p hp => by simp [Y, hp]
  have hray1 : ¬ ray t₁ := fun h => by have := hlo t₁ ⟨h1.le, le_rfl⟩; exact absurd h.2 (not_lt.mpr this)
  have hkT : ∀ p ∈ Dbl γ, t₁ < p → p ≤ t₂ → (ray p → k p = 1) ∧ (k p = 0 ∨ |k p| = 1) := by
    intro p hp hp1 hp2
    obtain ⟨_, a2, a3⟩ := hαβ (sh p) p hp rfl
    by_cases hc : ∃ s ∈ Set.Icc 0 t₁, sh s = sh p
    · have := a2 hp1 hc; rw [if_pos hp2] at this
      exact ⟨fun hr => absurd hc (hrayB p hr), Or.inr this⟩
    · have := a3 hp1 hp2 hc
      refine ⟨fun hr => by rw [if_pos hr] at this; exact this, ?_⟩
      split_ifs at this
      · right; change |α (sh p) * γ p 2 + β (sh p)| = 1; rw [this]; simp
      · left; exact this
  have hYk : ∀ p ∈ Dbl γ, Y p = k p := by
    intro p hp
    rcases le_or_gt p t₁ with hp1 | hp1
    · rw [hYB p ⟨hp.1.1, hp1⟩]; exact ((hαβ (sh p) p hp rfl).1 hp1).symm
    · rcases le_or_gt p t₂ with hp2 | hp2
      · rw [hYT p ⟨hp1.le, hp2⟩, hfv p (by simp [hp]), if_neg hp1.ne']
        obtain ⟨b1, b2⟩ := hkT p hp hp1 hp2
        split_ifs with hr
        · rw [b1 hr]; simpa using clamp3 (k := 1) (by simp)
        · exact clamp3 b2
      · rw [hYO p hp2, hfOv p (by simp [hp]), if_neg hp2.ne', if_neg hp.1.2.ne]
  have hD : ∀ s ∈ Set.Ico (0:ℝ) 1, sh s ∈ sh '' Dbl γ → s ∈ Dbl γ := by
    rintro s hs ⟨s', hs', he⟩
    by_cases hc : s = s'
    · exact hc ▸ hs'
    · exact ⟨hs, s', hs'.1, hc, ((hsh _ _).mp he).1.symm, ((hsh _ _).mp he).2.symm⟩
  refine ⟨Y, hYpl, hYB 0 ⟨le_rfl, h1.le⟩, (hYO 1 h3).trans hfO1, ?_, ?_, hYB, ⟨f, hf, hYT, ?_⟩, ?_⟩
  · refine fibre hpl.continuous hYpl.continuous (by assumption) ?_ (sh '' Dbl γ) (hfin.image _) α β hα ?_ ?_
    · rw [hYB 0 ⟨le_rfl, h1.le⟩, hYO 1 h3, hfO1]
    · intro s hs t ht hst e0 e1
      exact ⟨s, ⟨hs, t, ht, hst, e0, e1⟩, rfl⟩
    · intro s hs hsD
      exact hYk s (hD s hs hsD)
  · intro s hs t ht he
    by_contra hst
    have e0 : γ s 0 = γ t 0 := by simpa using congrArg (fun x : Space => x 0) he
    have e1 : γ s 1 = γ t 1 := by simpa using congrArg (fun x : Space => x 1) he
    have e2 : Y s = Y t := by simpa using congrArg (fun x : Space => x 2) he
    have hs' : s ∈ Dbl γ := ⟨hs, t, ht, hst, e0, e1⟩
    have ht' : t ∈ Dbl γ := ⟨ht, s, hs, Ne.symm hst, e0.symm, e1.symm⟩
    have hst' : sh s = sh t := (hsh _ _).mpr ⟨e0, e1⟩
    rw [hYk s hs', hYk t ht'] at e2
    simp only [k, hst'] at e2
    have := mul_left_cancel₀ (hα (sh t)).ne' (add_right_cancel e2)
    exact hne s hs t ht hst hst' this
  · intro p hp hor
    have hp01 : p ∈ Set.Ico (0:ℝ) 1 := ⟨h1.le.trans hp.1, hp.2.trans_lt h3⟩
    rcases hor with ⟨s, hs, hsp, e0, e1⟩ | hr
    · have hpD : p ∈ Dbl γ := ⟨hp01, s, ⟨hs.1, by linarith [hs.2]⟩, Ne.symm hsp, e0.symm, e1.symm⟩
      have hp1 : t₁ < p := lt_of_le_of_ne hp.1 fun h => hm1 (h ▸ hpD)
      have hc : ∃ s ∈ Set.Icc 0 t₁, sh s = sh p := ⟨s, hs, (hsh _ _).mpr ⟨e0, e1⟩⟩
      rw [hfv p (by simp [hpD]), if_neg hp1.ne', if_neg fun hr => hrayB p hr hc, abs_mul]
      have := (hαβ (sh p) p hpD rfl).2.1 hp1 hc
      rw [if_pos hp.2] at this
      change |(3:ℝ)| * |α (sh p) * γ p 2 + β (sh p)| = 3
      rw [this]; norm_num
    · have : p ≠ t₁ := fun h => hray1 (h ▸ hr)
      rw [hfv p (by
        rw [Finset.mem_union, Finset.mem_union]; left; right; rw [Set.Finite.mem_toFinset]; exact ⟨hp, hr⟩),
        if_neg this, if_pos (show ray p from hr)]; norm_num
  · rintro p hp ⟨s, hs, e0, e1⟩
    have hsp : p ≠ s := fun h => by have := hs.2; have := hp.1; linarith
    have hpD : p ∈ Dbl γ := ⟨⟨by linarith [hp.1], hp.2⟩, s, ⟨hs.1, by linarith [hs.2]⟩, hsp, e0.symm, e1.symm⟩
    have hp2 : t₂ < p := lt_of_le_of_ne hp.1 fun h => hm2 (h ▸ hpD)
    rw [hYk p hpD]
    have := (hαβ (sh p) p hpD rfl).2.1 (h2.trans hp2) ⟨s, hs, (hsh _ _).mpr ⟨e0, e1⟩⟩
    rwa [if_neg (not_le.mpr hp2)] at this
end RoundB

section RoundC
theorem PL.co {γ : ℝ → Space} (h : PL γ) (i : Fin 3) : PL fun t => γ t i :=
  PL.lin (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap h

theorem PL.mk3 {a b c : ℝ → ℝ} (ha : PL a) (hb : PL b) (hc : PL c) :
    PL fun t => (!₂[a t, b t, c t] : Space) := by
  intro t
  obtain ⟨e, he, u, v, h⟩ := ha t
  obtain ⟨e1, he1, u1, v1, h1⟩ := hb t
  obtain ⟨e2, he2, u2, v2, h2⟩ := hc t
  refine ⟨min e (min e1 e2), by positivity, !₂[u, u1, u2], !₂[v, v1, v2], fun s h0 hs => ?_⟩
  obtain ⟨p1, p2⟩ := h s h0 (hs.trans (min_le_left _ _))
  obtain ⟨q1, q2⟩ := h1 s h0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨r1, r2⟩ := h2 s h0 (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  constructor
  · apply space_ext <;> simp [p1, q1, r1]
  · apply space_ext <;> simp [p2, q2, r2]

theorem th_zero {δ s₀ κ u w y : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (h : s₀ + κ ≤ w ∨ δ ≤ |u|) :
    th δ s₀ κ u w y = 0 := by
  unfold th
  apply max_eq_left
  have a1 : 0 ≤ 1 / δ * |u| := by positivity
  have a2 : 0 ≤ 1 / κ * max 0 (w - s₀) := by positivity
  have a3 := abs_nonneg (|y| - 1)
  rcases h with h | h
  · have : 1 ≤ 1 / κ * max 0 (w - s₀) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hκ]
      exact le_trans (by linarith) (le_max_right _ _)
    linarith
  · have : 1 ≤ 1 / δ * |u| := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
    linarith

theorem th_pos {δ s₀ κ u w y : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (h : th δ s₀ κ u w y ≠ 0) :
    |u| < δ ∧ w < s₀ + κ ∧ 1 / 2 ≤ |y| ∧ |y| ≤ 3 / 2 := by
  have h1 : ¬ (s₀ + κ ≤ w ∨ δ ≤ |u|) := fun h' => h (th_zero hδ hκ h')
  push Not at h1
  have a1 : 0 ≤ 1 / δ * |u| := by positivity
  have a2 : 0 ≤ 1 / κ * max 0 (w - s₀) := by positivity
  have h2 : abs (|y| - 1) < 1 / 2 := by
    by_contra hc
    push Not at hc
    exact h (max_eq_left (by linarith))
  rw [abs_lt] at h2
  exact ⟨h1.2, h1.1, by linarith, by linarith⟩

theorem round1 {γ : ℝ → Space} (h : Lp γ) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : t₁ < t₂) (h3 : t₂ < 1)
    (hB : StrictMonoOn (fun t => γ t 1) (Set.Icc 0 t₁))
    (hT : Set.InjOn (fun t => γ t 0) (Set.Icc t₁ t₂))
    (hfin : (Dbl γ).Finite) (hm1 : t₁ ∉ Dbl γ) (hm2 : t₂ ∉ Dbl γ)
    (htrip : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t → γ s 0 = γ t 0 → γ s 1 = γ t 1 →
      ∀ r ∈ Set.Ico (0:ℝ) 1, γ r 0 = γ s 0 → γ r 1 = γ s 1 → r = s ∨ r = t) :
    ∃ γ' : ℝ → Space, Lp γ' ∧ AmbientIsotopic (γ '' Set.Ico 0 1) (γ' '' Set.Ico 0 1) ∧
      Set.InjOn (fun t => (γ' t 0, γ' t 1)) (Set.Icc 0 t₂) ∧ ∀ t ∈ Set.Icc t₂ 1, γ' t 0 = γ t 0 := by
  classical
  obtain ⟨Y, hY, hY0, hY1, hai, hcinj, hYB, ⟨f, hf, hYT, hf3⟩, hYO⟩ :=
    heights h h1 h2 h3 hB hT hfin hm1 hm2 htrip
  obtain ⟨σ, hσ, hσ1, hσlo, hσhi, hσI, hσ2⟩ := pl_inv (h.1.co 1) h1 hB
  simp only at hσ1 hσlo hσhi hσ2
  let g : ℝ → ℝ := fun y => γ (σ y) 0
  have hg : PL g := PL.comp (h.1.co 0) hσ
  have hgB : ∀ s ∈ Set.Icc 0 t₁, g (γ s 1) = γ s 0 := fun s hs => by simp only [g, hσ1 s hs]
  have hglo : ∀ y, y ≤ γ 0 1 → g y = γ 0 0 := fun y hy => by simp only [g, hσlo y hy]
  have hghi : ∀ y, γ t₁ 1 ≤ y → g y = γ t₁ 0 := fun y hy => by simp only [g, hσhi y hy]
  let lo := γ 0 1
  let hi := γ t₁ 1
  have hlh : lo < hi := hB ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  have hBr : ∀ s ∈ Set.Icc 0 t₁, lo ≤ γ s 1 ∧ γ s 1 ≤ hi := fun s hs =>
    ⟨hB.monotoneOn ⟨le_rfl, h1.le⟩ hs hs.1, hB.monotoneOn hs ⟨h1.le, le_rfl⟩ hs.2⟩
  let xt : ℝ → ℝ := fun p => γ p 0 - g (γ p 1)
  have hxt : PL xt := (h.1.co 0).sub (hg.comp (h.1.co 1))
  have hzero : ∀ p, xt p = 0 → lo ≤ γ p 1 → γ p 1 ≤ hi →
      ∃ s ∈ Set.Icc 0 t₁, γ s 0 = γ p 0 ∧ γ s 1 = γ p 1 := fun p h0 h1 h2 =>
    ⟨σ (γ p 1), hσI _, by simp only [xt, g] at h0; linarith, hσ2 _ ⟨h1, h2⟩⟩
  obtain ⟨s₀, hs0, hs1, hs2⟩ : ∃ s₀, lo ≤ s₀ ∧ s₀ < hi ∧ ∀ p ∈ Dbl γ, γ p 1 < hi → γ p 1 ≤ s₀ := by
    let S : Finset ℝ := insert lo ((hfin.toFinset.image fun p => γ p 1).filter (· < hi))
    have hS : S.Nonempty := ⟨lo, by simp [S]⟩
    refine ⟨S.max' hS, S.le_max' _ (by simp [S]), ?_, fun p hp hlt => S.le_max' _ ?_⟩
    · have := S.max'_mem hS
      simp only [S, Finset.mem_insert, Finset.mem_filter] at this
      rcases this with h | h
      · simp only [S]; rw [h]; exact hlh
      · exact h.2
    · simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset]
      exact Or.inr ⟨⟨p, hp, rfl⟩, hlt⟩
  let κ := (hi - s₀) / 2
  have hκ : 0 < κ := by simp only [κ]; linarith
  have hsκ : s₀ + κ < hi := by simp only [κ]; linarith
  let KT : Set ℝ := Set.Icc t₁ t₂ ∩ {p | γ p 1 ≤ s₀ + κ ∧ |f p| ≤ 1}
  let KO : Set ℝ := Set.Icc t₂ 1 ∩ {p | lo ≤ γ p 1 ∧ γ p 1 ≤ s₀ + κ ∧ 1 / 2 ≤ |Y p| ∧ |Y p| ≤ 3 / 2}
  have cW := (h.1.co 1).continuous
  have hKT : IsCompact KT := isCompact_Icc.inter_right
    ((isClosed_le cW continuous_const).inter (isClosed_le hf.continuous.abs continuous_const))
  have hKO : IsCompact KO := isCompact_Icc.inter_right
    ((isClosed_le continuous_const cW).inter ((isClosed_le cW continuous_const).inter
      ((isClosed_le continuous_const hY.continuous.abs).inter (isClosed_le hY.continuous.abs continuous_const))))
  have hne : ∀ p ∈ KT ∪ KO, xt p ≠ 0 := by
    rintro p (⟨hp, hp1, hp2⟩ | ⟨hp, hp1, hp2, hp3, hp4⟩) h0
    · have : |f p| = 3 := by
        refine hf3 p hp ?_
        rcases lt_or_ge (γ p 1) lo with hl | hl
        · right
          refine ⟨?_, hl⟩
          simp only [xt] at h0; rw [hglo _ hl.le] at h0; linarith
        · left
          obtain ⟨s, hs, e0, e1⟩ := hzero p h0 hl (hp1.trans hsκ.le)
          refine ⟨s, hs, fun hsp => ?_, e0, e1⟩
          have : p = t₁ := le_antisymm (hsp ▸ hs.2) hp.1
          rw [this] at hp1; exact absurd hsκ (not_lt.mpr hp1)
      linarith
    · obtain ⟨s, hs, e0, e1⟩ := hzero p h0 hp1 (hp2.trans hsκ.le)
      rcases eq_or_lt_of_le hp.2 with h | h
      · rw [h, hY1, abs_zero] at hp3; norm_num at hp3
      · have := hYO p ⟨hp.1, h⟩ ⟨s, hs, e0, e1⟩; linarith
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ KT ∪ KO, δ < |xt p| := by
    rcases (KT ∪ KO).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨p, hp, hmin⟩ := (hKT.union hKO).exists_isMinOn he hxt.continuous.abs.continuousOn
      have := abs_pos.mpr (hne p hp)
      exact ⟨|xt p| / 2, by linarith, fun q hq => by have := hmin hq; simp only [Set.mem_ofPred_eq] at this; linarith⟩
  let C := hi - lo + 1
  have hC : 0 < C := by simp only [C]; linarith
  let cur : ℝ → Space := fun t => !₂[γ t 0, γ t 1, Y t]
  let H : ℝ → ℝ := fun t => th δ s₀ κ (xt t) (γ t 1) (Y t)
  let W' : ℝ → ℝ := fun t => γ t 1 - C * H t
  obtain ⟨hfi, hfa⟩ := fing_ai (δ := δ) (s₀ := s₀) hg.continuous hκ hC.le
  have hHpl : PL H :=
    (PL.const 0).maxP ((((PL.const 1).sub (hxt.absP.mulc _)).sub
      (((PL.const 0).maxP ((h.1.co 1).sub (PL.const s₀))).mulc _)).sub
        (((hY.absP).sub (PL.const 1)).absP.mulc 2))
  have hW'pl : PL W' := (h.1.co 1).sub (hHpl.mulc C)
  have hγ' : (fun t => fing g δ s₀ κ C (cur t)) = fun t => (!₂[xt t + g (W' t), W' t, Y t] : Space) := rfl
  have hpl' : PL (fun t => fing g δ s₀ κ C (cur t)) := by
    rw [hγ']; exact (hxt.add (hg.comp hW'pl)).mk3 hW'pl hY
  have hH0 : ∀ t, 0 ≤ H t := fun t => th_nonneg _ _ _ _ _ _
  refine ⟨fun t => fing g δ s₀ κ C (cur t), ⟨hpl', ?_, ?_⟩, ai_trans hai (hfa cur _), ?_, ?_⟩
  · have : cur 0 = cur 1 := by simp only [cur, h.2.1, hY0, hY1]
    simp only [this]
  · intro s hs t ht hst
    exact hcinj hs ht (hfi hst)
  · have hB0 : ∀ s ∈ Set.Icc 0 t₁, H s = 0 := by
      intro s hs
      by_contra hc
      have := (th_pos hδ hκ hc).2.2.1
      rw [hYB s hs, abs_zero] at this; norm_num at this
    have hBx : ∀ s ∈ Set.Icc 0 t₁, xt s = 0 := fun s hs => by simp only [xt, hgB s hs, sub_self]
    have hT1 : ∀ p ∈ Set.Icc t₁ t₂, H p = th δ s₀ κ (xt p) (γ p 1) 1 := by
      intro p hp
      by_cases hc : s₀ + κ ≤ γ p 1 ∨ δ ≤ |xt p|
      · rw [th_zero hδ hκ hc]; exact th_zero hδ hκ hc
      · push Not at hc
        have hf1 : 1 < |f p| := by
          by_contra hc'
          exact absurd (hδK p (Or.inl ⟨hp, hc.1.le, not_lt.mp hc'⟩)) (not_lt.mpr hc.2.le)
        have : |Y p| = 1 := by
          rw [hYT p hp]; unfold clamp
          rcases lt_abs.mp hf1 with h | h
          · rw [min_eq_left h.le]; norm_num
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
        simp only [H, th, this, abs_one]
    have key : ∀ p q, xt p + g (W' p) = xt q + g (W' q) → W' p = W' q → xt p = xt q := fun p q a b => by
      rw [b] at a; linarith
    have cross : ∀ s ∈ Set.Icc 0 t₁, ∀ p ∈ Set.Icc t₁ t₂, xt s = xt p → W' s = W' p → s = p := by
      intro s hs p hp hx hw
      rw [hBx s hs] at hx
      have hw' : γ s 1 = W' p := by rw [← hw]; simp only [W', hB0 s hs]; ring
      rcases le_or_gt hi (γ p 1) with hh | hh
      · have : H p = 0 := th_zero hδ hκ (Or.inl (hsκ.le.trans hh))
        have e : γ s 1 = γ p 1 := by rw [hw']; simp only [W', this]; ring
        have e1 : γ s 1 = hi := le_antisymm (hBr s hs).2 (e ▸ hh)
        have e2 : s = t₁ := hB.injOn hs ⟨h1.le, le_rfl⟩ e1
        have e3 : γ p 0 = γ t₁ 0 := by
          simp only [xt] at hx; rw [hghi _ hh] at hx; linarith
        rw [e2]; exact (hT hp ⟨le_rfl, h2.le⟩ e3).symm
      · exfalso
        have hps : γ p 1 ≤ s₀ := by
          rcases lt_or_ge (γ p 1) lo with hl | hl
          · linarith
          · obtain ⟨r, hr, e0, e1⟩ := hzero p hx.symm hl hh.le
            have hrp : p ≠ r := fun hh' => by
              have : p = t₁ := le_antisymm (hh' ▸ hr.2) hp.1
              rw [this] at hh; exact lt_irrefl _ hh
            exact hs2 p ⟨⟨h1.le.trans hp.1, hp.2.trans_lt h3⟩, r, ⟨hr.1, by linarith [hr.2]⟩, hrp, e0.symm, e1.symm⟩ hh
        have hH1 : H p = 1 := by
          rw [hT1 p hp, ← hx]
          unfold th
          rw [max_eq_left (by linarith : γ p 1 - s₀ ≤ 0)]; norm_num
        have : γ s 1 < lo := by
          rw [hw']; simp only [W', hH1, C]; linarith
        exact absurd (hBr s hs).1 (not_le.mpr this)
    have TT : ∀ p ∈ Set.Icc t₁ t₂, ∀ q ∈ Set.Icc t₁ t₂, xt p = xt q → W' p = W' q → γ p 1 ≤ γ q 1 → p = q := by
      intro p hp q hq hx hw hle
      have ha := th_anti (δ := δ) (s₀ := s₀) hκ (xt p) 1 hle
      simp only [W', hT1 p hp, hT1 q hq] at hw
      rw [← hx] at hw
      have : γ p 1 = γ q 1 := by
        have := mul_le_mul_of_nonneg_left ha hC.le; linarith
      refine hT hp hq ?_
      simp only [xt, this] at hx
      exact sub_left_injective hx
    intro p hp q hq hpq
    have e1 : W' p = W' q := (Prod.mk_inj.mp hpq).2
    have e0 : xt p = xt q := key p q (Prod.mk_inj.mp hpq).1 e1
    rcases le_total p t₁ with hp' | hp' <;> rcases le_total q t₁ with hq' | hq'
    · refine hB.injOn ⟨hp.1, hp'⟩ ⟨hq.1, hq'⟩ ?_
      simp only [W', hB0 p ⟨hp.1, hp'⟩, hB0 q ⟨hq.1, hq'⟩] at e1
      simpa using e1
    · exact cross p ⟨hp.1, hp'⟩ q ⟨hq', hq.2⟩ e0 e1
    · exact (cross q ⟨hq.1, hq'⟩ p ⟨hp', hp.2⟩ e0.symm e1.symm).symm
    · rcases le_total (γ p 1) (γ q 1) with hh | hh
      · exact TT p ⟨hp', hp.2⟩ q ⟨hq', hq.2⟩ e0 e1 hh
      · exact (TT q ⟨hq', hq.2⟩ p ⟨hp', hp.2⟩ e0.symm e1.symm hh).symm
  · intro t ht
    change xt t + g (W' t) = γ t 0
    have : g (W' t) = g (γ t 1) := by
      by_cases hc : H t = 0
      · simp only [W', hc]; ring_nf
      · obtain ⟨b1, b2, b3, b4⟩ := th_pos hδ hκ hc
        have hl : γ t 1 < lo := by
          by_contra hl
          exact absurd (hδK t (Or.inr ⟨ht, not_lt.mp hl, b2.le, b3, b4⟩)) (not_lt.mpr b1.le)
        have : W' t ≤ γ t 1 := by
          have := mul_nonneg hC.le (hH0 t); simp only [W']; linarith
        rw [hglo _ (this.trans hl.le), hglo _ hl.le]
    rw [this]; simp only [xt]; ring
end RoundC

section RoundD
theorem rot_ai (θ : ℝ) (γ : ℝ → Space) (S : Set ℝ) :
    AmbientIsotopic (γ '' S) ((fun t => (!₂[γ t 0, Real.cos θ * γ t 1 - Real.sin θ * γ t 2,
      Real.sin θ * γ t 1 + Real.cos θ * γ t 2] : Space)) '' S) := by
  rw [Set.image_eq_range, Set.image_eq_range]
  refine ai_of_family
    (fun t x => !₂[x 0, Real.cos (t * θ) * x 1 - Real.sin (t * θ) * x 2,
      Real.sin (t * θ) * x 1 + Real.cos (t * θ) * x 2])
    (fun t x => !₂[x 0, Real.cos (t * θ) * x 1 + Real.sin (t * θ) * x 2,
      - Real.sin (t * θ) * x 1 + Real.cos (t * θ) * x 2]) ?_ ?_ ?_ ?_ ?_ _ _ ?_
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · intro t x
    have := Real.sin_sq_add_cos_sq (t * θ)
    apply space_ext <;> simp <;> [linear_combination (x 1) * this; linear_combination (x 2) * this]
  · intro t x
    have := Real.sin_sq_add_cos_sq (t * θ)
    apply space_ext <;> simp <;> [linear_combination (x 1) * this; linear_combination (x 2) * this]
  · intro x; apply space_ext <;> simp
  · rintro ⟨s, _⟩; simp

theorem ai_refl (A : Set Space) : AmbientIsotopic A A :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, by simp⟩

theorem round2 {γ : ℝ → Space} (h : Lp γ) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (hfin : (Dbl γ).Finite)
    (hinj : Set.InjOn (fun t => (γ t 0, γ t 1)) (Set.Icc 0 c)) :
    ∃ γ' : ℝ → Space, Lp γ' ∧ AmbientIsotopic (γ '' Set.Ico 0 1) (γ' '' Set.Ico 0 1) ∧
      (∀ t, γ' t 0 = γ t 0) ∧ ∀ t ∈ Set.Icc 0 c, γ' t 1 = t := by
  classical
  obtain ⟨hpl, hcl, hγi⟩ := h
  let sh : ℝ → ℝ × ℝ := fun t => (γ t 0, γ t 1)
  have hex : ∀ d : ℝ × ℝ, ∃ β : ℝ, ∀ s ∈ Set.Icc 0 c, sh s = d → s = γ s 2 + β := by
    intro d
    by_cases hd : ∃ s ∈ Set.Icc 0 c, sh s = d
    · obtain ⟨s, hs, rfl⟩ := hd
      refine ⟨s - γ s 2, fun s' hs' he => ?_⟩
      have := hinj hs' hs he
      subst this; ring
    · exact ⟨0, fun s hs he => absurd ⟨s, hs, he⟩ hd⟩
  choose β hβ using hex
  obtain ⟨f, hf, hfv⟩ := PL.interp (hfin.toFinset ∪ {c, 1})
    (fun p => if p = c then c else if p = 1 then 0 else γ p 2 + β (sh p))
  let k : ℝ → ℝ := fun t => if t ≤ c then t else f t
  have hfc : f c = c := by rw [hfv c (by simp)]; simp
  have hf1 : f 1 = 0 := by rw [hfv 1 (by simp)]; simp [h1.ne']
  have hk : PL k := PL.glue PL.id' hf c hfc.symm
  have hk0 : k 0 = 0 := by simp [k, h0.le]
  have hk1 : k 1 = 0 := by simp [k, not_le.mpr h1, hf1]
  have hkD : ∀ p ∈ Dbl γ, k p = γ p 2 + β (sh p) := by
    intro p hp
    by_cases hc : p ≤ c
    · simp only [k, if_pos hc]; exact hβ (sh p) p ⟨hp.1.1, hc⟩ rfl
    · simp only [k, if_neg hc]
      rw [hfv p (by simp [hp]), if_neg (fun h => hc h.le), if_neg hp.1.2.ne]
  have hD : ∀ s ∈ Set.Ico (0:ℝ) 1, sh s ∈ sh '' Dbl γ → s ∈ Dbl γ := by
    rintro s hs ⟨s', hs', he⟩
    by_cases hc : s = s'
    · exact hc ▸ hs'
    · exact ⟨hs, s', hs'.1, hc, (Prod.mk_inj.mp he).1.symm, (Prod.mk_inj.mp he).2.symm⟩
  have hai := fibre hpl.continuous hk.continuous hcl (hk0.trans hk1.symm) (sh '' Dbl γ) (hfin.image _)
    (fun _ => 1) β (fun _ => one_pos)
    (fun s hs t ht hst e0 e1 => ⟨s, ⟨hs, t, ht, hst, e0, e1⟩, rfl⟩)
    (fun s hs hsD => by rw [one_mul]; exact hkD s (hD s hs hsD))
  refine ⟨fun t => !₂[γ t 0, k t, - γ t 1], ⟨?_, ?_, ?_⟩, ?_, fun _ => rfl, fun t ht => by simp [k, ht.2]⟩
  · intro t
    have a : PL fun t => γ t 0 := PL.lin (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).toLinearMap hpl
    have b : PL fun t => γ t 1 := PL.lin (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).toLinearMap hpl
    obtain ⟨e, he, u, v, h⟩ := a t
    obtain ⟨e1, he1, u1, v1, h1⟩ := hk t
    obtain ⟨e2, he2, u2, v2, h2⟩ := b.neg t
    refine ⟨min e (min e1 e2), by positivity, !₂[u, u1, u2], !₂[v, v1, v2], fun s h0 hs => ?_⟩
    obtain ⟨p1, p2⟩ := h s h0 (hs.trans (min_le_left _ _))
    obtain ⟨q1, q2⟩ := h1 s h0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨r1, r2⟩ := h2 s h0 (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
    constructor
    · apply space_ext
      · simpa using p1
      · simpa using q1
      · simpa using r1
    · apply space_ext
      · simpa using p2
      · simpa using q2
      · simpa using r2
  · simp only [hcl, hk0, hk1]
  · intro s hs t ht he
    by_contra hst
    have e0 : γ s 0 = γ t 0 := by simpa using congrArg (fun x : Space => x 0) he
    have e2 : γ s 1 = γ t 1 := by simpa using congrArg (fun x : Space => x 2) he
    have e1 : k s = k t := by simpa using congrArg (fun x : Space => x 1) he
    rw [hkD s ⟨hs, t, ht, hst, e0, e2⟩, hkD t ⟨ht, s, hs, Ne.symm hst, e0.symm, e2.symm⟩,
      show sh s = sh t from Prod.ext e0 e2] at e1
    exact hst (hγi hs ht (space_ext e0 e2 (add_right_cancel e1)))
  · refine ai_trans hai ?_
    have := rot_ai (-(Real.pi / 2)) (fun t => (!₂[γ t 0, γ t 1, k t] : Space)) (Set.Ico 0 1)
    simpa using this

theorem eps_fin (m : ℕ) (P : ℕ → ℝ → Prop) (hP : ∀ i e e', e' ≤ e → P i e → P i e')
    (h : ∀ i < m, ∃ e : ℝ, 0 < e ∧ P i e) : ∃ e : ℝ, 0 < e ∧ ∀ i < m, P i e := by
  induction m with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ m ih =>
    obtain ⟨e, he, h1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨e', he', h2⟩ := h m (by omega)
    refine ⟨min e e', lt_min he he', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
    · exact hP _ _ _ (min_le_left _ _) (h1 i h3)
    · exact hP _ _ _ (min_le_right _ _) h2

theorem gen_keep {γ : ℝ → Space} (h : Lp γ) (M : Finset ℝ) (m j : ℕ) (τ : ℕ → ℝ) (c d : ℝ)
    (hX : ∀ i, j ≤ i → i < m → Set.InjOn (fun t => γ t 0) (Set.Icc (τ i) (τ (i + 1))))
    (hP : Set.InjOn (fun t => (γ t 0, γ t 1)) (Set.Icc 0 c))
    (hW : Set.InjOn (fun t => γ t 1) (Set.Icc 0 d)) :
    ∃ γ' : ℝ → Space, Lp γ' ∧ AmbientIsotopic (γ '' Set.Ico 0 1) (γ' '' Set.Ico 0 1) ∧
      Gen γ' (M : Set ℝ) ∧
      (∀ i, j ≤ i → i < m → Set.InjOn (fun t => γ' t 0) (Set.Icc (τ i) (τ (i + 1)))) ∧
      Set.InjOn (fun t => (γ' t 0, γ' t 1)) (Set.Icc 0 c) ∧
      Set.InjOn (fun t => γ' t 1) (Set.Icc 0 d) := by
  have co : ∀ i : Fin 3, PL fun t => γ t i := fun i =>
    PL.lin (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap h.1
  obtain ⟨e1, he1, h1⟩ := eps_fin m (fun i e => j ≤ i → ∀ a b : ℝ, |a| < e → |b| < e →
      Set.InjOn (fun t => γ t 0 + a • γ t 2 + b • (0:ℝ)) (Set.Icc (τ i) (τ (i + 1))))
    (fun i e e' hle hh hj a b ha hb => hh hj a b (ha.trans_le hle) (hb.trans_le hle))
    (fun i hi => by
      by_cases hj : j ≤ i
      · obtain ⟨e, he, hh⟩ := robust (co 0) (co 2) (PL.const (0:ℝ)) (hX i hj hi)
        exact ⟨e, he, fun _ => hh⟩
      · exact ⟨1, one_pos, fun hj' => absurd hj' hj⟩)
  obtain ⟨e2, he2, h2⟩ := robust (co 1) (PL.const (0:ℝ)) (co 2) hW
  have p1 : PL fun t => (γ t 0, γ t 1) :=
    ((PL.lin (LinearMap.inl ℝ ℝ ℝ) (co 0)).add (PL.lin (LinearMap.inr ℝ ℝ ℝ) (co 1))).congr fun t => by simp
  obtain ⟨e3, he3, h3⟩ := robust p1 (PL.lin (LinearMap.inl ℝ ℝ ℝ) (co 2)) (PL.lin (LinearMap.inr ℝ ℝ ℝ) (co 2)) hP
  obtain ⟨a, b, ha, hb, hG⟩ := gen_loop h M (lt_min he1 (lt_min he2 he3))
  have ha1 := ha.trans_le (min_le_left _ _)
  have hb1 := hb.trans_le (min_le_left _ _)
  have ha2 := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb2 := hb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha3 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb3 := hb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun t => shL a b (γ t), ⟨PL.lin _ h.1, by simp only [h.2.1], fun s hs t ht hst =>
    h.2.2 hs ht (shL_inj a b hst)⟩, shL_ai a b γ _, hG, ?_, ?_, ?_⟩
  · intro i hj hi
    have := h1 i hi hj a b ha1 hb1
    simpa [shL0] using this
  · have := h3 a b ha3 hb3
    simpa [shL0, shL1] using this
  · have := h2 a b ha2 hb2
    simpa [shL1] using this
end RoundD

section Induct
structure St (m : ℕ) (γ : ℝ → Space) (τ : ℕ → ℝ) : Prop where
  lp : Lp γ
  z : τ 0 = 0
  o : τ m = 1
  lt : ∀ i < m, τ i < τ (i + 1)
  W : Set.InjOn (fun t => γ t 1) (Set.Icc 0 (τ 1))
  X : ∀ i, 1 ≤ i → i < m → Set.InjOn (fun t => γ t 0) (Set.Icc (τ i) (τ (i + 1)))

theorem St.le {m : ℕ} {γ : ℝ → Space} {τ : ℕ → ℝ} (h : St m γ τ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

theorem round1' {γ : ℝ → Space} (h : Lp γ) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : t₁ < t₂) (h3 : t₂ < 1)
    (hB : Set.InjOn (fun t => γ t 1) (Set.Icc 0 t₁))
    (hT : Set.InjOn (fun t => γ t 0) (Set.Icc t₁ t₂))
    {M : Set ℝ} (hG : Gen γ M) (hm1 : t₁ ∈ M) (hm2 : t₂ ∈ M) :
    ∃ γ' : ℝ → Space, Lp γ' ∧ AmbientIsotopic (γ '' Set.Ico 0 1) (γ' '' Set.Ico 0 1) ∧
      Set.InjOn (fun t => (γ' t 0, γ' t 1)) (Set.Icc 0 t₂) ∧ ∀ t ∈ Set.Icc t₂ 1, γ' t 0 = γ t 0 := by
  have hn : ∀ t ∈ M, t ∉ Dbl γ := by
    rintro t ht ⟨hs, r, hr, hne, e0, e1⟩
    exact (hG.reg t hs r hr hne e0 e1).1 ht
  have htrip : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ t ∈ Set.Ico (0:ℝ) 1, s ≠ t → γ s 0 = γ t 0 → γ s 1 = γ t 1 →
      ∀ r ∈ Set.Ico (0:ℝ) 1, γ r 0 = γ s 0 → γ r 1 = γ s 1 → r = s ∨ r = t :=
    fun s hs t ht hne e0 e1 => (hG.reg s hs t ht hne e0 e1).2.2.1
  rcases (h.1.co 1).continuous.continuousOn.strictMonoOn_of_injOn_Icc' h1.le hB with hm | hm
  · exact round1 h h1 h2 h3 hm hT hG.fin (hn _ hm1) (hn _ hm2) htrip
  · let γr : ℝ → Space := fun t => !₂[γ t 0, - γ t 1, - γ t 2]
    have hD : Dbl γr = Dbl γ := by
      ext s; simp [Dbl, γr]
    have hr := rot_ai Real.pi γ (Set.Ico 0 1)
    have hr' : AmbientIsotopic (γ '' Set.Ico 0 1) (γr '' Set.Ico 0 1) := by
      simpa [γr] using hr
    have hLp : Lp γr := by
      refine ⟨(h.1.co 0).mk3 (h.1.co 1).neg (h.1.co 2).neg, by simp only [γr, h.2.1], ?_⟩
      intro s hs t ht he
      have e0 : γ s 0 = γ t 0 := by simpa [γr] using congrArg (fun x : Space => x 0) he
      have e1 : γ s 1 = γ t 1 := by simpa [γr] using congrArg (fun x : Space => x 1) he
      have e2 : γ s 2 = γ t 2 := by simpa [γr] using congrArg (fun x : Space => x 2) he
      exact h.2.2 hs ht (space_ext e0 e1 e2)
    obtain ⟨γ', a, b, c, d⟩ := round1 hLp h1 h2 h3
      (fun x hx y hy hxy => by have := hm hx hy hxy; simp only [γr] at this ⊢; simpa using this)
      hT (hD ▸ hG.fin) (hD ▸ hn _ hm1) (hD ▸ hn _ hm2)
      (fun s hs t ht hne e0 e1 r hr e2 e3 => htrip s hs t ht hne e0 (neg_inj.mp e1) r hr e2 (neg_inj.mp e3))
    exact ⟨γ', a, ai_trans hr' b, c, d⟩

theorem reduce (m : ℕ) : ∀ (γ : ℝ → Space) (τ : ℕ → ℝ), St (m + 2) γ τ →
    ∃ (γ' : ℝ → Space) (τ' : ℕ → ℝ), St 2 γ' τ' ∧
      AmbientIsotopic (γ '' Set.Ico 0 1) (γ' '' Set.Ico 0 1) := by
  induction m with
  | zero => exact fun γ τ h => ⟨γ, τ, h, ai_refl _⟩
  | succ m ih =>
    intro γ τ h
    have h1 : 0 < τ 1 := by have := h.lt 0 (by omega); rwa [h.z] at this
    have h2 : τ 1 < τ 2 := h.lt 1 (by omega)
    have h3 : τ 2 < 1 := by
      have a := h.lt 2 (by omega)
      have b := h.le (i := 3) (j := m + 1 + 2) (by omega) le_rfl
      rw [h.o] at b; exact a.trans_le b
    obtain ⟨γ₁, l1, a1, g1, x1, _, w1⟩ := gen_keep h.lp {τ 1, τ 2} (m + 1 + 2) 1 τ 0 (τ 1) h.X
      (by simp) h.W
    obtain ⟨γ₂, l2, a2, p2, e2⟩ := round1' l1 h1 h2 h3 w1 (x1 1 le_rfl (by omega)) g1 (by simp) (by simp)
    have x2 : ∀ i, 2 ≤ i → i < m + 1 + 2 → Set.InjOn (fun t => γ₂ t 0) (Set.Icc (τ i) (τ (i + 1))) := by
      intro i hi hi' s hs t ht hst
      have b1 := h.le hi hi'.le
      have b2 := h.le (i := i + 1) (j := m + 1 + 2) (by omega) le_rfl
      rw [h.o] at b2
      simp only [e2 s ⟨b1.trans hs.1, hs.2.trans b2⟩, e2 t ⟨b1.trans ht.1, ht.2.trans b2⟩] at hst
      exact x1 i (by omega) hi' hs ht hst
    obtain ⟨γ₃, l3, a3, g3, x3, p3, _⟩ := gen_keep l2 ∅ (m + 1 + 2) 2 τ (τ 2) 0 x2 p2 (by simp)
    obtain ⟨γ₄, l4, a4, e4, w4⟩ := round2 l3 (h1.trans h2) h3 g3.fin p3
    have hS : St (m + 2) γ₄ (fun i => if i = 0 then 0 else τ (i + 1)) := by
      refine ⟨l4, by simp, ?_, ?_, ?_, ?_⟩
      · simp only [if_neg (show m + 2 ≠ 0 by omega)]; exact h.o
      · intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa using h1.trans h2
        · simp only [if_neg hi0.ne', if_neg (Nat.succ_ne_zero i)]
          exact h.lt (i + 1) (by omega)
      · intro s hs t ht hst
        simp only [if_neg one_ne_zero] at hs ht
        simp only [w4 s hs, w4 t ht] at hst; exact hst
      · intro i hi hi' s hs t ht hst
        simp only [if_neg (show i ≠ 0 by omega), if_neg (Nat.succ_ne_zero i)] at hs ht
        simp only [e4] at hst
        exact x3 (i + 1) (by omega) (by omega) hs ht hst
    obtain ⟨γ', τ', hS', a5⟩ := ih γ₄ _ hS
    exact ⟨γ', τ', hS', ai_trans a1 (ai_trans a2 (ai_trans a3 (ai_trans a4 a5)))⟩
end Induct

section Final
theorem final {γ : ℝ → Space} {τ : ℕ → ℝ} (h : St 2 γ τ) :
    ∃ (Q : Polygon) (seg : Fin Q.n → Fin 3),
    AmbientIsotopic (γ '' Set.Ico 0 1) Q.carrier ∧ Q.IsDiagram ∧ Monotone seg ∧ Function.Surjective seg ∧
      (∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q) ∧
      (∀ p q : Q.Position, seg p.1 = 1 ∧ seg q.1 = 2 ∨ seg p.1 = 2 ∧ seg q.1 = 0 → Q.SameShadow p q → Q.Over p q) := by
  classical
  have h1 : 0 < τ 1 := by have := h.lt 0 (by omega); rwa [h.z] at this
  have h2 : τ 1 < 1 := by have := h.lt 1 (by omega); rwa [show (1 + 1) = 2 from rfl, h.o] at this
  obtain ⟨γ₁, l1, a1, g1, x1, _, w1⟩ := gen_keep h.lp {τ 1} 2 1 τ 0 (τ 1) h.X (by simp) h.W
  have x1 := x1 1 le_rfl (by omega)
  rw [show (1 + 1) = 2 from rfl, h.o] at x1
  obtain ⟨t', ht1, ht2, ht3⟩ : ∃ t', τ 1 < t' ∧ t' < 1 ∧ ∀ s ∈ Dbl γ₁, s < t' := by
    let S : Finset ℝ := insert (τ 1) g1.fin.toFinset
    have hS : S.Nonempty := ⟨τ 1, by simp [S]⟩
    have hm : S.max' hS < 1 := by
      have := S.max'_mem hS
      simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset] at this
      rcases this with hh | hh
      · simp only [S]; rw [hh]; exact h2
      · exact hh.1.2
    have hle : ∀ x ∈ S, x < (S.max' hS + 1) / 2 := fun x hx => by have := S.le_max' x hx; linarith
    exact ⟨(S.max' hS + 1) / 2, hle _ (by simp [S]), by linarith, fun s hs => hle s (by simp [S, hs])⟩
  obtain ⟨F, hF⟩ := l1.1.finite_breaks
  have hreg := g1.reg
  obtain ⟨Q, v, w, hvw, hvV, hVv, hw1, hwv, hcov, hform⟩ := extract l1
    (insert 0 (insert (τ 1) (insert t' ((F.filter fun x => x ∈ Set.Ico (0:ℝ) 1 ∧ x ∉ Dbl γ₁)))))
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | rfl | rfl | hx
      · simp
      · exact ⟨h1.le, h2⟩
      · exact ⟨(h1.trans ht1).le, ht2⟩
      · exact hx.2.1) (by simp)
    (fun t ht htV => by
      by_cases hd : t ∈ Dbl γ₁
      · obtain ⟨_, r, hr, hne, e0, e1⟩ := hd
        obtain ⟨_, _, _, r', hr', u, _, _, hu⟩ := hreg t ht r hr hne e0 e1
        exact ⟨r', hr', u, fun h hh => (hu h hh).1⟩
      · refine hF t ⟨ht.1, ht.2.le⟩ fun htF => htV ?_
        simp only [Finset.mem_insert, Finset.mem_filter]
        exact Or.inr (Or.inr (Or.inr ⟨htF, ht, hd⟩)))
  have hvD : ∀ i, v i ∉ Dbl γ₁ := by
    intro i hd
    have hi := hvV i
    have hd' := hd
    obtain ⟨hs, r, hr, hne, e0, e1⟩ := hd'
    have hh := hreg _ hs r hr hne e0 e1
    simp only [Finset.mem_insert, Finset.mem_filter] at hi
    rcases hi with hi | hi | hi | hi
    · rw [hi] at hh; exact lt_irrefl _ hh.2.1
    · exact hh.1 (by simp [hi])
    · have := ht3 _ hd; rw [hi] at this; exact lt_irrefl _ this
    · exact hi.2.2 hd
  obtain ⟨i0, hi0⟩ := hVv 0 (by simp)
  obtain ⟨i1, hi1⟩ := hVv (τ 1) (by simp)
  obtain ⟨i2, hi2⟩ := hVv t' (by simp)
  let e : Q.Position → ℝ := fun p => v p.1 + p.2 * (w p.1 - v p.1)
  have hd : ∀ i, 0 < w i - v i := fun i => sub_pos.mpr (hvw i)
  have he1 : ∀ p, v p.1 ≤ e p := fun p => by
    have := mul_nonneg p.2.2.1 (hd p.1).le; simp only [e]; linarith
  have he2 : ∀ p, e p < w p.1 := fun p => by
    have := mul_lt_mul_of_pos_right p.2.2.2 (hd p.1); simp only [e]; linarith
  have hltv : ∀ i j, v i < v j → i < j := by
    intro i j hij
    rcases lt_trichotomy i j with hh | hh | hh
    · exact hh
    · subst hh; exact absurd hij (lt_irrefl _)
    · have := hwv j i hh; have := hvw j; linarith
  have hv0 : ∀ i, 0 ≤ v i := fun i => by
    by_contra hc
    have := hwv i i0 (hltv i i0 (by rw [hi0]; exact not_le.mp hc))
    have h5 := hvV i
    simp only [Finset.mem_insert, Finset.mem_filter] at h5
    rcases h5 with h5 | h5 | h5 | h5
    · linarith
    · linarith
    · linarith
    · linarith [h5.2.1.1]
  have heI : ∀ p, e p ∈ Set.Ico (0:ℝ) 1 := fun p => ⟨(hv0 _).trans (he1 p), (he2 p).trans_le (hw1 _)⟩
  have heinj : ∀ p q, e p = e q → p = q := by
    rintro p q hpq
    have a1 := he1 p; have a2 := he2 p; have a3 := he1 q; have a4 := he2 q
    have : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with hh | hh | hh
      · have := hwv _ _ hh; linarith
      · exact hh
      · have := hwv _ _ hh; linarith
    obtain ⟨i, s⟩ := p
    obtain ⟨j, t⟩ := q
    simp only at this; subst this
    have h5 : ((s:ℝ) - t) * (w i - v i) = 0 := by simp only [e] at hpq; linarith
    have h6 : (s:ℝ) = t := by
      rcases mul_eq_zero.mp h5 with h | h
      · linarith
      · exact absurd h (hd i).ne'
    rw [Subtype.ext h6]
  have hpt : ∀ p, Q.point p = γ₁ (e p) := fun p => by
    rw [polygon_point_eq]; exact (hform p.1 p.2 p.2.2.1 p.2.2.2.le).symm
  have hsh : ∀ p q, Q.SameShadow p q ↔ γ₁ (e p) 0 = γ₁ (e q) 0 ∧ γ₁ (e p) 1 = γ₁ (e q) 1 := fun p q => by
    simp only [Polygon.SameShadow, hpt]
  have hDbl : ∀ p q, p ≠ q → Q.SameShadow p q → e p ∈ Dbl γ₁ := fun p q hne hs =>
    ⟨heI p, e q, heI q, fun h => hne (heinj _ _ h), ((hsh _ _).mp hs).1, ((hsh _ _).mp hs).2⟩
  have hsurj : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ p, e p = s := by
    intro s hs
    obtain ⟨i, b1, b2⟩ := hcov s hs
    refine ⟨(i, ⟨(s - v i) / (w i - v i), div_nonneg (by linarith) (hd i).le, by rw [div_lt_one (hd i)]; linarith⟩), ?_⟩
    simp only [e]
    rw [div_mul_cancel₀ _ (hd i).ne']; ring
  have hpos : ∀ p, e p ∈ Dbl γ₁ → 0 < (p.2 : ℝ) := by
    intro p hp
    refine lt_of_le_of_ne p.2.2.1 fun h0 => hvD p.1 ?_
    have : e p = v p.1 := by simp only [e]; rw [← h0]; ring
    rwa [← this]
  have hedge : ∀ p, 0 < (p.2 : ℝ) → ∀ r > 0, ∀ u : Space, (∀ h, |h| ≤ r → γ₁ (e p + h) = γ₁ (e p) + h • u) →
      u = (w p.1 - v p.1)⁻¹ • Q.edge p.1 := by
    intro p hp r hr u hu
    have hlt := p.2.2.2
    let η := min r ((1 - p.2) * (w p.1 - v p.1))
    have hη : 0 < η := lt_min hr (mul_pos (by linarith) (hd _))
    have b1 := hu η (by rw [abs_of_pos hη]; exact min_le_left _ _)
    have b2 : η / (w p.1 - v p.1) ≤ 1 - p.2 := by rw [div_le_iff₀ (hd _)]; exact min_le_right _ _
    have b3 := hform p.1 (p.2 + η / (w p.1 - v p.1)) (by have := div_pos hη (hd p.1); linarith) (by linarith)
    have b4 := hform p.1 p.2 p.2.2.1 p.2.2.2.le
    have b5 : v p.1 + (p.2 + η / (w p.1 - v p.1)) * (w p.1 - v p.1) = e p + η := by
      simp only [e]; rw [add_mul, div_mul_cancel₀ _ (hd _).ne']; ring
    rw [b5, b1, show γ₁ (e p) = _ from b4] at b3
    have b6 : η • u = η • ((w p.1 - v p.1)⁻¹ • Q.edge p.1) := by
      rw [smul_smul, ← div_eq_mul_inv]
      have := sub_eq_zero.mpr b3
      rw [← sub_eq_zero, ← this]; module
    exact smul_right_injective _ hη.ne' b6
  let seg : Fin Q.n → Fin 3 := fun i => if w i ≤ τ 1 then 0 else if w i ≤ t' then 1 else 2
  have hwm : ∀ i j, i ≤ j → w i ≤ w j := fun i j hij => by
    rcases eq_or_lt_of_le hij with hh | hh
    · rw [hh]
    · exact (hwv i j hh).trans (hvw j).le
  have hs0 : ∀ i, seg i = 0 → w i ≤ τ 1 := fun i hi => by
    simp only [seg] at hi; split_ifs at hi with a b
    · exact a
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hsn : ∀ i, seg i ≠ 0 → τ 1 ≤ v i := fun i hi => by
    have : ¬ w i ≤ τ 1 := fun hh => hi (by simp [seg, hh])
    by_contra hc
    exact this (hi1 ▸ hwv i i1 (hltv i i1 (by rw [hi1]; exact not_le.mp hc)))
  have hs2 : ∀ i, seg i = 2 → t' ≤ v i := fun i hi => by
    have : ¬ w i ≤ t' := fun hh => by
      simp only [seg] at hi; split_ifs at hi with a
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    by_contra hc
    exact this (hi2 ▸ hwv i i2 (hltv i i2 (by rw [hi2]; exact not_le.mp hc)))
  have hA : ∀ p q, seg p.1 ≠ 0 → seg q.1 ≠ 0 → Q.SameShadow p q → p = q := fun p q hp hq hs =>
    heinj p q (x1 ⟨(hsn _ hp).trans (he1 p), (heI p).2.le⟩ ⟨(hsn _ hq).trans (he1 q), (heI q).2.le⟩
      ((hsh _ _).mp hs).1)
  refine ⟨Q, seg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Q.carrier = γ₁ '' Set.Ico 0 1 := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨e p, heI p, (hpt p).symm⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨p, rfl⟩ := hsurj s hs
        exact ⟨p, hpt p⟩
    rw [this]; exact a1
  · intro p q hne hs
    have hs' : Q.SameShadow q p := ⟨hs.1.symm, hs.2.symm⟩
    have pp := hpos p (hDbl p q hne hs)
    have pq := hpos q (hDbl q p hne.symm hs')
    obtain ⟨_, _, huniq, r, hr, u, u', hdet, hu⟩ := hreg (e p) (heI p) (e q) (heI q)
      (fun h => hne (heinj _ _ h)) ((hsh _ _).mp hs).1 ((hsh _ _).mp hs).2
    refine ⟨pp, pq, ?_, fun r hr => ?_⟩
    · rw [hedge p pp r hr u fun h hh => (hu h hh).1, hedge q pq r hr u' fun h hh => (hu h hh).2,
        planarDet_smul] at hdet
      exact right_ne_zero_of_mul hdet
    · rcases huniq (e r) (heI r) ((hsh _ _).mp hr).1 ((hsh _ _).mp hr).2 with h | h
      · exact Or.inl (heinj _ _ h)
      · exact Or.inr (heinj _ _ h)
  · intro i j hij
    have := hwm i j hij
    simp only [seg]
    split_ifs <;> first | exact le_rfl | (exfalso; linarith) | decide
  · intro x
    fin_cases x
    · refine ⟨i0, ?_⟩
      have := hwv i0 i1 (hltv _ _ (by rw [hi0, hi1]; exact h1))
      rw [hi1] at this
      simp [seg, this]
    · refine ⟨i1, ?_⟩
      have a := hwv i1 i2 (hltv _ _ (by rw [hi1, hi2]; exact ht1))
      have b := hvw i1
      rw [hi2] at a; rw [hi1] at b
      simp [seg, a, not_le.mpr b]
    · refine ⟨i2, ?_⟩
      have b := hvw i2
      rw [hi2] at b
      simp [seg, not_le.mpr b, not_le.mpr (ht1.trans b)]
  · intro p q hne hseg hs
    by_cases hp : seg p.1 = 0
    · have hq := hseg ▸ hp
      exact hne (heinj p q (w1 ⟨(heI p).1, (he2 p).le.trans (hs0 _ hp)⟩ ⟨(heI q).1, (he2 q).le.trans (hs0 _ hq)⟩
        ((hsh _ _).mp hs).2))
    · exact hne (hA p q hp (hseg ▸ hp) hs)
  · rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩) hs
    · have := hA p q (by rw [hp]; decide) (by rw [hq]; decide) hs
      rw [this, hq] at hp; exact absurd hp (by decide)
    · have hne : p ≠ q := fun h => by rw [h, hq] at hp; exact absurd hp (by decide)
      have b1 := ht3 _ (hDbl p q hne hs)
      have b2 := (hs2 _ hp).trans (he1 p)
      exact absurd b1 (not_lt.mpr b2)
end Final

section Initial
theorem planar_ai (c d : ℝ) (γ : ℝ → Space) (S : Set ℝ) :
    AmbientIsotopic (γ '' S) ((fun t => (!₂[γ t 0 + c * γ t 1, γ t 1 + d * (γ t 0 + c * γ t 1), γ t 2] : Space)) '' S) := by
  rw [Set.image_eq_range, Set.image_eq_range]
  refine ai_of_family
    (fun t x => !₂[x 0 + t * c * x 1, x 1 + t * d * (x 0 + t * c * x 1), x 2])
    (fun t x => !₂[x 0 - t * c * (x 1 - t * d * x 0), x 1 - t * d * x 0, x 2]) ?_ ?_ ?_ ?_ ?_ _ _ ?_
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_mk3 (by fun_prop) (by fun_prop) (by fun_prop)
  · intro t x; apply space_ext <;> simp
  · intro t x; apply space_ext <;> simp
  · intro x; apply space_ext <;> simp
  · rintro ⟨s, _⟩; simp

theorem PL.sum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (f : ℕ → ℝ → E)
    (h : ∀ i, PL (f i)) : PL fun t => ∑ i ∈ Finset.range n, f i t := by
  induction n with
  | zero => simpa using PL.const (0 : E)
  | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (h n)

theorem poly_loop (P : Polygon) : ∃ γ : ℝ → Space, Lp γ ∧ P.carrier = γ '' Set.Ico 0 1 ∧
    ∀ (i : Fin P.n) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → γ (((i : ℕ) + θ) / P.n) = P.vertex i + θ • P.edge i := by
  classical
  have hn := P.pos
  have hnR : (0:ℝ) < P.n := by exact_mod_cast hn
  let V : ℕ → Space := fun i => P.vertex ⟨i % P.n, Nat.mod_lt _ hn⟩
  let c : ℕ → ℝ → ℝ := fun i t => max 0 (min 1 (P.n * t - i))
  let γ : ℝ → Space := fun t => V 0 + ∑ i ∈ Finset.range P.n, c i t • (V (i + 1) - V i)
  have hc : ∀ i, PL (c i) := fun i =>
    (PL.const 0).maxP ((PL.const 1).minP ((PL.id'.mulc _).sub (PL.const (i:ℝ))))
  have hpl : PL γ := by
    refine (PL.const (V 0)).add (PL.sum' _ _ fun i => ?_)
    exact PL.lin (LinearMap.toSpanSingleton ℝ Space (V (i + 1) - V i)) (hc i)
  have hrot : ∀ i : Fin P.n, V (i + 1) = P.vertex (finRotate P.n i) := by
    intro i
    simp only [V]
    congr 1
    apply Fin.ext
    obtain ⟨n, hn'⟩ : ∃ n, P.n = n + 1 := ⟨P.n - 1, by omega⟩
    have gen : ∀ (N : ℕ) (hN : N = n + 1) (i : Fin N), (i.1 + 1) % N = ((finRotate N i : Fin N) : ℕ) := by
      intro N hN i
      subst hN
      by_cases hl : i = Fin.last n
      · subst hl; simp
      · rw [coe_finRotate_of_ne_last hl]
        have : i.1 ≠ n := fun h => hl (Fin.ext h)
        exact Nat.mod_eq_of_lt (by omega)
    exact gen P.n hn' i
  have hV : ∀ i : Fin P.n, V i = P.vertex i := fun i => by
    simp only [V]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have hform : ∀ (j : ℕ) (θ : ℝ), j < P.n → 0 ≤ θ → θ ≤ 1 →
      γ ((j + θ) / P.n) = V j + θ • (V (j + 1) - V j) := by
    intro j θ hj h0 h1
    have hm : (P.n : ℝ) * ((j + θ) / P.n) = j + θ := by field_simp
    have hcv : ∀ i, c i ((j + θ) / P.n) = if i < j then 1 else if i = j then θ else 0 := by
      intro i
      simp only [c, hm]
      split_ifs with a b
      · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast a
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      · subst b; rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast (by omega : j + 1 ≤ i)
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hs : ∑ i ∈ Finset.range P.n, c i ((j + θ) / P.n) • (V (i + 1) - V i) =
        ∑ i ∈ Finset.range (j + 1), c i ((j + θ) / P.n) • (V (i + 1) - V i) := by
      symm
      refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) fun x _ hx => ?_
      simp only [Finset.mem_range] at hx
      rw [hcv, if_neg (by omega), if_neg (by omega), zero_smul]
    have hs2 : ∑ i ∈ Finset.range j, c i ((j + θ) / P.n) • (V (i + 1) - V i) = V j - V 0 := by
      rw [← Finset.sum_range_sub]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hcv, if_pos (Finset.mem_range.mp hx), one_smul]
    simp only [γ]
    rw [hs, Finset.sum_range_succ, hs2, hcv, if_neg (lt_irrefl _), if_pos rfl]; abel
  have hform' : ∀ (i : Fin P.n) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      γ (((i : ℕ) + θ) / P.n) = P.vertex i + θ • P.edge i := by
    intro i θ h0 h1
    rw [hform i θ i.2 h0 h1, hrot, hV]; rfl
  have hpt : ∀ p : P.Position, P.point p = γ (((p.1 : ℕ) + p.2) / P.n) := fun p => by
    rw [polygon_point_eq, hform' p.1 p.2 p.2.2.1 p.2.2.2.le]
  have hex : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ p : P.Position, ((p.1 : ℕ) + (p.2 : ℝ)) / P.n = s := by
    intro s hs
    have h0 : 0 ≤ (P.n:ℝ) * s := mul_nonneg hnR.le hs.1
    have h1 : (P.n:ℝ) * s < P.n := by nlinarith [hs.2]
    refine ⟨(⟨⌊(P.n:ℝ) * s⌋₊, (Nat.floor_lt h0).mpr h1⟩,
      ⟨P.n * s - ⌊(P.n:ℝ) * s⌋₊, by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one ((P.n:ℝ) * s)]⟩), ?_⟩
    simp only
    rw [add_sub_cancel]; field_simp
  have hmem : ∀ p : P.Position, ((p.1 : ℕ) + (p.2 : ℝ)) / P.n ∈ Set.Ico (0:ℝ) 1 := by
    intro p
    have h1 : ((p.1 : ℕ) : ℝ) + 1 ≤ P.n := by exact_mod_cast p.1.2
    have h2 := p.2.2.1
    have h3 := p.2.2.2
    exact ⟨by positivity, by rw [div_lt_one hnR]; linarith⟩
  refine ⟨γ, ⟨hpl, ?_, ?_⟩, ?_, hform'⟩
  · have a := hform 0 0 hn le_rfl zero_le_one
    have b := hform (P.n - 1) 1 (by omega) zero_le_one le_rfl
    have e : ((P.n - 1 : ℕ) : ℝ) + 1 = P.n := by exact_mod_cast Nat.sub_add_cancel hn
    rw [e, div_self hnR.ne', Nat.sub_add_cancel hn, one_smul, add_sub_cancel] at b
    have : V P.n = V 0 := by simp [V]
    rw [b, this]
    simpa using a
  · intro s hs t ht hst
    obtain ⟨p, rfl⟩ := hex s hs
    obtain ⟨q, rfl⟩ := hex t ht
    rw [← hpt, ← hpt] at hst
    rw [P.embedded hst]
  · ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, hmem p, (hpt p).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨p, rfl⟩ := hex s hs
      exact ⟨p, hpt p⟩

theorem initial (P : Polygon) (hP : P.IsDiagram) : ∃ (m : ℕ) (γ : ℝ → Space) (τ : ℕ → ℝ),
    St (m + 2) γ τ ∧ AmbientIsotopic P.carrier (γ '' Set.Ico 0 1) := by
  classical
  obtain ⟨γ, hL, hcar, hform⟩ := poly_loop P
  have hn := P.pos
  have hnR : (0:ℝ) < P.n := by exact_mod_cast hn
  have hedge : ∀ i, ¬ (P.edge i 0 = 0 ∧ P.edge i 1 = 0) := by
    rintro i ⟨h0, h1⟩
    let p : P.Position := (i, ⟨1/2, by norm_num, by norm_num⟩)
    let q : P.Position := (i, ⟨1/3, by norm_num, by norm_num⟩)
    have hpq : p ≠ q := fun h => by
      have := congrArg (fun z : P.Position => (z.2 : ℝ)) h
      simp only [p, q] at this; norm_num at this
    have := (hP p q hpq ⟨by rw [polygon_point_eq, polygon_point_eq]; simp [p, q, h0],
      by rw [polygon_point_eq, polygon_point_eq]; simp [p, q, h1]⟩).2.2.1
    exact this (by simp only [planarDet, p, q]; ring)
  have hn2 : 2 ≤ P.n := by
    by_contra hc
    have h1 : P.n = 1 := by omega
    have hsub : ∀ a b : Fin P.n, a = b := fun a b => Fin.ext (by omega)
    refine hedge ⟨0, hn⟩ ?_
    have : P.edge ⟨0, hn⟩ = 0 := by
      rw [Polygon.edge, hsub (finRotate P.n ⟨0, hn⟩) ⟨0, hn⟩, sub_self]
    simp [this]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, P.edge i 0 + c * P.edge i 1 ≠ 0 := by
    have hfin : (⋃ i : Fin P.n, {c : ℝ | P.edge i 0 + c * P.edge i 1 = 0}).Finite := by
      refine Set.finite_iUnion fun i => Set.Subsingleton.finite fun a ha b hb => ?_
      simp only [Set.mem_ofPred_eq] at ha hb
      by_cases h1 : P.edge i 1 = 0
      · exact absurd ⟨by simpa [h1] using ha, h1⟩ (hedge i)
      · have : (a - b) * P.edge i 1 = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1)
    obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
    exact ⟨c, fun i h => hc (Set.mem_iUnion.mpr ⟨i, h⟩)⟩
  let i0 : Fin P.n := ⟨0, hn⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, P.edge i0 1 + d * (P.edge i0 0 + c * P.edge i0 1) ≠ 0 := by
    by_cases h : P.edge i0 1 = 0
    · exact ⟨1, by have := hc i0; rw [h] at this ⊢; simpa using this⟩
    · exact ⟨0, by simpa using h⟩
  let γ' : ℝ → Space := fun t => !₂[γ t 0 + c * γ t 1, γ t 1 + d * (γ t 0 + c * γ t 1), γ t 2]
  have hx : PL fun t => γ t 0 + c * γ t 1 := (hL.1.co 0).add ((hL.1.co 1).mulc c)
  have hL' : Lp γ' := by
    refine ⟨hx.mk3 ((hL.1.co 1).add (hx.mulc d)) (hL.1.co 2), by simp only [γ', hL.2.1], ?_⟩
    intro s hs t ht he
    have e0 : γ s 0 + c * γ s 1 = γ t 0 + c * γ t 1 := by simpa [γ'] using congrArg (fun x : Space => x 0) he
    have e1 : γ s 1 + d * (γ s 0 + c * γ s 1) = γ t 1 + d * (γ t 0 + c * γ t 1) := by
      simpa [γ'] using congrArg (fun x : Space => x 1) he
    have e2 : γ s 2 = γ t 2 := by simpa [γ'] using congrArg (fun x : Space => x 2) he
    rw [e0] at e1
    have e3 : γ s 1 = γ t 1 := by linarith
    rw [e3] at e0
    exact hL.2.2 hs ht (space_ext (by linarith) e3 e2)
  have hpar : ∀ (i : Fin P.n) (s : ℝ), s ∈ Set.Icc (((i:ℕ):ℝ) / P.n) ((((i:ℕ)+1 : ℕ):ℝ) / P.n) →
      γ s = P.vertex i + (P.n * s - (i:ℕ)) • P.edge i := by
    intro i s hs
    have a := (div_le_iff₀ hnR).mp hs.1
    have b := (le_div_iff₀ hnR).mp hs.2
    push_cast at b
    rw [← hform i (P.n * s - (i:ℕ)) (by linarith) (by linarith)]
    congr 1; field_simp; ring
  refine ⟨P.n - 2, γ', fun i => (i:ℝ) / P.n, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hn2]
    refine ⟨hL', by simp, div_self hnR.ne', ?_, ?_, ?_⟩
    · intro i _
      exact div_lt_div_of_pos_right (by push_cast; linarith) hnR
    · intro s hs t ht hst
      have a := hpar i0 s (by simpa [i0] using hs)
      have b := hpar i0 t (by simpa [i0] using ht)
      have e : γ s 1 + d * (γ s 0 + c * γ s 1) = γ t 1 + d * (γ t 0 + c * γ t 1) := by simpa [γ'] using hst
      rw [a, b] at e
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e
      have : (P.n * (s - t)) * (P.edge i0 1 + d * (P.edge i0 0 + c * P.edge i0 1)) = 0 := by linear_combination e
      have := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd)).resolve_left hnR.ne'
      linarith
    · intro i _ hi s hs t ht hst
      have a := hpar ⟨i, hi⟩ s hs
      have b := hpar ⟨i, hi⟩ t ht
      have e : γ s 0 + c * γ s 1 = γ t 0 + c * γ t 1 := by simpa [γ'] using hst
      rw [a, b] at e
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e
      have : (P.n * (s - t)) * (P.edge ⟨i, hi⟩ 0 + c * P.edge ⟨i, hi⟩ 1) = 0 := by linear_combination e
      have := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (hc _))).resolve_left hnR.ne'
      linarith
  · rw [hcar]; exact planar_ai c d γ _
end Initial

end OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H2

open OMA.P_segment_number_three_nontrivial_knots_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1.H2 := by
  intro P hP
  obtain ⟨m, γ, τ, hS, a1⟩ := initial P hP
  obtain ⟨γ', τ', hS', a2⟩ := reduce m γ τ hS
  obtain ⟨Q, seg, a3, h1, h2, h3, h4, h5⟩ := final hS'
  exact ⟨Q, seg, ai_trans a1 (ai_trans a2 a3), h1, h2, h3, h4, h5⟩
