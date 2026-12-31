import OMAReductions.R_segment_number_three_nontrivial_knots_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Every knot has a segment presentation (generic shear), and a presentation with at most two
-- segments is unknotted (level-preserving isotopy to a loop with one maximum and one minimum).

namespace OMA.P_segment_number_three_nontrivial_knots_R1_H2

open Set

/-- Ambient isotopy in any space, through a level-preserving homeomorphism. -/
def Iso {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ H : (unitInterval × X) ≃ₜ (unitInterval × X),
    (∀ p, (H p).1 = p.1) ∧ (∀ x, H (0, x) = (0, x)) ∧ (fun x => (H (1, x)).2) '' A = B

section tools
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem iso_symm {A B : Set X} (h : Iso A B) : Iso B A := by
  obtain ⟨H, h1, h0, hB⟩ := h
  have h1' : ∀ p, (H.symm p).1 = p.1 := fun p => by
    have := h1 (H.symm p)
    rw [H.apply_symm_apply] at this
    exact this.symm
  refine ⟨H.symm, h1', fun x => by rw [H.symm_apply_eq]; exact (h0 x).symm, ?_⟩
  subst hB
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have : H.symm (1, (H (1, x)).2) = (1, x) := by
      rw [H.symm_apply_eq]
      exact Prod.ext (h1 (1, x)).symm rfl
    simpa [this] using hx
  · intro hy
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    have : H.symm (1, (H (1, y)).2) = (1, y) := by
      rw [H.symm_apply_eq]
      exact Prod.ext (h1 (1, y)).symm rfl
    simp [this]

theorem iso_trans {A B C : Set X} (h : Iso A B) (h' : Iso B C) : Iso A C := by
  obtain ⟨H, h1, h0, rfl⟩ := h
  obtain ⟨G, g1, g0, rfl⟩ := h'
  refine ⟨H.trans G, fun p => by simp [g1, h1], fun x => by simp [h0, g0], ?_⟩
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  have : H (1, x) = (1, (H (1, x)).2) := Prod.ext (h1 _) rfl
  simp only [Homeomorph.trans_apply]
  rw [this]

theorem iso_conj (e : X ≃ₜ Y) {A B : Set X} (h : Iso A B) : Iso (e '' A) (e '' B) := by
  obtain ⟨H, h1, h0, rfl⟩ := h
  let E : (unitInterval × X) ≃ₜ (unitInterval × Y) := (Homeomorph.refl _).prodCongr e
  have hE : ∀ p, E p = (p.1, e p.2) := fun p => rfl
  have hE' : ∀ p, E.symm p = (p.1, e.symm p.2) := fun p => rfl
  refine ⟨(E.symm.trans H).trans E, fun p => ?_, fun x => ?_, ?_⟩
  · simp [hE, hE', h1]
  · simp [hE, hE', h0]
  · simp only [Set.image_image, Homeomorph.trans_apply, hE, hE', e.symm_apply_apply]

theorem iso_mk (f g : ℝ → X → X) (hf : Continuous fun p : ℝ × X => f p.1 p.2)
    (hg : Continuous fun p : ℝ × X => g p.1 p.2) (l : ∀ t x, g t (f t x) = x)
    (r : ∀ t x, f t (g t x) = x) (h0 : ∀ x, f 0 x = x) (A : Set X) : Iso A (f 1 '' A) := by
  refine ⟨⟨⟨fun p => (p.1, f p.1 p.2), fun p => (p.1, g p.1 p.2), fun p => by simp [l],
    fun p => by simp [r]⟩, ?_, ?_⟩, fun p => rfl, fun x => ?_, ?_⟩
  · exact continuous_fst.prodMk
      (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · exact continuous_fst.prodMk
      (hg.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · change ((0 : unitInterval), f ((0 : unitInterval) : ℝ) x) = _
    simp [h0]
  · change (fun x => f ((1 : unitInterval) : ℝ) x) '' A = _
    simp

theorem iso_mk' (f g : ℝ → X → X) (hf : Continuous fun p : ℝ × X => f p.1 p.2)
    (hg : Continuous fun p : ℝ × X => g p.1 p.2) (l : ∀ t x, g t (f t x) = x)
    (r : ∀ t x, f t (g t x) = x) (h0 : ∀ x, f 0 x = x) {A B : Set X} (h : f 1 '' A = B) :
    Iso A B := h ▸ iso_mk f g hf hg l r h0 A

end tools

/-- Vertical shear. -/
theorem iso_shear (F : ℂ → ℝ) (hF : Continuous F) {A B : Set (ℂ × ℝ)}
    (h : (fun p : ℂ × ℝ => (p.1, p.2 + F p.1)) '' A = B) : Iso A B := by
  refine iso_mk' (fun t p => (p.1, p.2 + t * F p.1)) (fun t p => (p.1, p.2 - t * F p.1))
    (by fun_prop) (by fun_prop) (fun t x => by simp) (fun t x => by simp) (fun x => by simp) ?_
  simpa using h

/-- Horizontal shear. -/
theorem iso_hshear (m : ℝ → ℂ) (hF : Continuous m) {A B : Set (ℂ × ℝ)}
    (h : (fun p : ℂ × ℝ => (p.1 + m p.2, p.2)) '' A = B) : Iso A B := by
  refine iso_mk' (fun t p => (p.1 + (t : ℂ) * m p.2, p.2)) (fun t p => (p.1 - (t : ℂ) * m p.2, p.2))
    (by fun_prop) (by fun_prop) (fun t x => by simp) (fun t x => by simp) (fun x => by simp) ?_
  simpa using h

/-- Scaling of the lower half of each vertical line. -/
theorem iso_scale (L : ℂ → ℝ) (hL : Continuous L) {A B : Set (ℂ × ℝ)}
    (h : (fun p : ℂ × ℝ => (p.1, max p.2 0 + Real.exp (L p.1) * min p.2 0)) '' A = B) :
    Iso A B := by
  have key : ∀ (a b z : ℝ), a = -b →
      max (max z 0 + Real.exp a * min z 0) 0 + Real.exp b * min (max z 0 + Real.exp a * min z 0) 0
        = z := by
    intro a b z hab
    have hm : Real.exp b * Real.exp a = 1 := by rw [← Real.exp_add, hab]; simp
    have := Real.exp_pos a
    rcases le_total z 0 with hz | hz
    · have h1 : Real.exp a * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this.le hz
      rw [max_eq_right hz, min_eq_left hz, zero_add, max_eq_right h1, min_eq_left h1, zero_add,
        ← mul_assoc, hm, one_mul]
    · rw [max_eq_left hz, min_eq_right hz, mul_zero, add_zero, max_eq_left hz, min_eq_right hz,
        mul_zero, add_zero]
  refine iso_mk' (fun t p => (p.1, max p.2 0 + Real.exp (t * L p.1) * min p.2 0))
    (fun t p => (p.1, max p.2 0 + Real.exp (-(t * L p.1)) * min p.2 0))
    (by fun_prop) (by fun_prop) (fun t x => ?_) (fun t x => ?_) (fun x => ?_) ?_
  · exact Prod.ext rfl (key _ _ _ (by simp))
  · exact Prod.ext rfl (key _ _ _ rfl)
  · simp [max_add_min]
  · simpa using h

/-- Complex multiplication on each level. -/
theorem iso_mul (D : ℝ → ℂ) (hD : Continuous D) (h0 : ∀ y, D y ≠ 0) {A B : Set (ℂ × ℝ)}
    (h : (fun p : ℂ × ℝ => (p.1 * D p.2, p.2)) '' A = B) : Iso A B := by
  let E : ℝ → ℝ → ℂ := fun t y => D (t * y) * Complex.exp (-((1 - (t : ℂ)) * Complex.log (D 0)))
  have hE : Continuous fun p : ℝ × (ℂ × ℝ) => E p.1 p.2.2 := by
    have : Continuous fun p : ℝ × (ℂ × ℝ) => D (p.1 * p.2.2) := hD.comp (by fun_prop)
    simp only [E]
    fun_prop
  have hE0 : ∀ t y, E t y ≠ 0 := fun t y => mul_ne_zero (h0 _) (Complex.exp_ne_zero _)
  refine iso_mk' (fun t p => (p.1 * E t p.2, p.2)) (fun t p => (p.1 / E t p.2, p.2))
    ?_ ?_ (fun t x => ?_) (fun t x => ?_) (fun x => ?_) ?_
  · fun_prop
  · exact ((by fun_prop : Continuous fun p : ℝ × (ℂ × ℝ) => p.2.1).div hE
      (fun p => hE0 _ _)).prodMk (by fun_prop)
  · simp [hE0]
  · simp [hE0]
  · have : E 0 x.2 = 1 := by
      simp only [E, zero_mul, Complex.ofReal_zero, sub_zero, one_mul]
      rw [Complex.exp_neg, Complex.exp_log (h0 0), mul_inv_cancel₀ (h0 0)]
    simp [this]
  · have : ∀ y, E 1 y = D y := fun y => by simp [E]
    simpa [this] using h

/-- Signed power. -/
noncomputable def spow (a x : ℝ) : ℝ := (max x 0) ^ a - (max (-x) 0) ^ a

theorem spow_inv {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * b = 1) :
    spow b (spow a x) = x := by
  unfold spow
  rcases le_total x 0 with hx | hx
  · have hx' : 0 ≤ -x := by linarith
    have h1 := Real.rpow_nonneg hx' a
    rw [max_eq_right hx, max_eq_left hx', Real.zero_rpow ha.ne', zero_sub, neg_neg,
      max_eq_left h1, max_eq_right (by linarith : -(-x) ^ a ≤ 0), Real.zero_rpow hb.ne',
      ← Real.rpow_mul hx', h, Real.rpow_one]
    ring
  · have hx' : -x ≤ 0 := by linarith
    have h1 := Real.rpow_nonneg hx a
    rw [max_eq_right hx', max_eq_left hx, Real.zero_rpow ha.ne', sub_zero,
      max_eq_left h1, max_eq_right (by linarith : -x ^ a ≤ 0), Real.zero_rpow hb.ne',
      ← Real.rpow_mul hx, h, Real.rpow_one]
    ring

theorem spow_one (x : ℝ) : spow 1 x = x := by
  unfold spow
  rcases le_total x 0 with hx | hx <;> simp [hx]

theorem spow_two (x : ℝ) : spow 2 x = x * |x| := by
  unfold spow
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonpos hx]
    norm_num; ring
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]
    norm_num; ring

theorem iso_pow {A B : Set (ℂ × ℝ)}
    (h : (fun p : ℂ × ℝ => ((⟨p.1.re * |p.1.re|, p.1.im⟩ : ℂ), p.2)) '' A = B) : Iso A B := by
  have hc : ∀ a : ℝ × (ℂ × ℝ) → ℝ, Continuous a → (∀ p, 0 < a p) →
      Continuous fun p : ℝ × (ℂ × ℝ) => (((spow (a p) p.2.1.re : ℝ) : ℂ) + p.2.1.im * Complex.I,
        p.2.2) := by
    intro a ha hpos
    have h1 : Continuous fun p : ℝ × (ℂ × ℝ) => spow (a p) p.2.1.re := by
      unfold spow
      exact (Continuous.rpow (by fun_prop) ha (fun p => Or.inr (hpos p))).sub
        (Continuous.rpow (by fun_prop) ha (fun p => Or.inr (hpos p)))
    fun_prop
  refine iso_mk' (fun t p => (((spow (Real.exp (t * Real.log 2)) p.1.re : ℝ) : ℂ)
      + p.1.im * Complex.I, p.2))
    (fun t p => (((spow (Real.exp (-(t * Real.log 2))) p.1.re : ℝ) : ℂ) + p.1.im * Complex.I, p.2))
    (hc (fun p => Real.exp (p.1 * Real.log 2)) (by fun_prop) (fun p => Real.exp_pos _))
    (hc (fun p => Real.exp (-(p.1 * Real.log 2))) (by fun_prop) (fun p => Real.exp_pos _))
    (fun t x => ?_) (fun t x => ?_) (fun x => ?_) ?_
  · refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact spow_inv (Real.exp_pos _) (Real.exp_pos _) (by rw [← Real.exp_add]; simp)
    · simp
  · refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact spow_inv (Real.exp_pos _) (Real.exp_pos _) (by rw [← Real.exp_add]; simp)
    · simp
  · refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [spow_one]
    · simp
  · rw [← h]
    apply Set.image_congr
    intro x _
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · simp [Real.exp_log, spow_two]
    · simp

/-- The circle in the plane at height zero. -/
def C0 : Set (ℂ × ℝ) := {p | p.1.re ^ 2 + p.1.im ^ 2 = 1 ∧ p.2 = 0}
/-- The lens in the plane `im = 0`. -/
def Lens : Set (ℂ × ℝ) := {p | p.1.im = 0 ∧ |p.1.re| + p.2 ^ 2 = 1}

theorem iso_circle_lens : Iso C0 Lens := by
  have h1 : Iso C0 {p : ℂ × ℝ | p.1.im = 0 ∧ p.1.re ^ 2 + p.2 ^ 2 = 1} := by
    refine iso_mk' (fun t p => ((p.1.re : ℂ) + ((p.1.im * Real.cos (t * (Real.pi / 2))
        - p.2 * Real.sin (t * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I,
        p.1.im * Real.sin (t * (Real.pi / 2)) + p.2 * Real.cos (t * (Real.pi / 2))))
      (fun t p => ((p.1.re : ℂ) + ((p.1.im * Real.cos (t * (Real.pi / 2))
        + p.2 * Real.sin (t * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I,
        - p.1.im * Real.sin (t * (Real.pi / 2)) + p.2 * Real.cos (t * (Real.pi / 2))))
      (by fun_prop) (by fun_prop) (fun t x => ?_) (fun t x => ?_) (fun x => ?_) ?_
    · have := Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        linear_combination x.1.im * this
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        linear_combination x.2 * this
    · have := Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        linear_combination x.1.im * this
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
        linear_combination x.2 * this
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    · ext ⟨w, z⟩
      simp only [C0, Set.mem_image, Set.mem_setOf_eq, one_mul, Real.cos_pi_div_two,
        Real.sin_pi_div_two, mul_zero, mul_one, zero_sub, add_zero, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨w', z', ⟨h1, rfl⟩, rfl, rfl⟩
        simpa using h1
      · rintro ⟨h1, h2⟩
        refine ⟨⟨w.re, z⟩, 0, ⟨h2, rfl⟩, ?_, rfl⟩
        apply Complex.ext <;> simp [h1]
  refine iso_trans h1 (iso_pow ?_)
  ext ⟨w, z⟩
  simp only [Lens, Set.mem_image, Set.mem_setOf_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨w', z', ⟨h1, h2⟩, rfl, rfl⟩
    refine ⟨h1, ?_⟩
    simp only [abs_mul, abs_abs, abs_mul_abs_self]
    nlinarith
  · rintro ⟨h1, h2⟩
    have hs := Real.sq_sqrt (abs_nonneg w.re)
    have hs0 := Real.sqrt_nonneg |w.re|
    rcases le_total 0 w.re with h | h
    · refine ⟨⟨√|w.re|, 0⟩, z, ⟨rfl, by simp only; rw [hs]; exact h2⟩, ?_, rfl⟩
      apply Complex.ext
      · simp only [abs_of_nonneg hs0]
        rw [← sq, hs, abs_of_nonneg h]
      · simp [h1]
    · refine ⟨⟨-√|w.re|, 0⟩, z, ⟨rfl, by simp only; rw [neg_sq, hs]; exact h2⟩, ?_, rfl⟩
      apply Complex.ext
      · simp only [abs_neg, abs_of_nonneg hs0]
        rw [neg_mul, ← sq, hs, abs_of_nonpos h, neg_neg]
      · simp [h1]

/-- Extension from a compact set of parameters. -/
theorem ext_one {x : ℝ → ℂ} {S : Set ℝ} (hS : IsCompact S) (hx : ContinuousOn x S)
    (hi : InjOn x S) {f : ℝ → ℝ} (hf : ContinuousOn f S) :
    ∃ F : C(ℂ, ℝ), ∀ s ∈ S, F (x s) = f s := by
  haveI := isCompact_iff_compactSpace.mp hS
  have hc : Continuous (S.restrict x) := continuousOn_iff_continuous_restrict.mp hx
  have he := hc.isClosedEmbedding (injOn_iff_injective.mp hi)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' he
    ⟨S.restrict f, continuousOn_iff_continuous_restrict.mp hf⟩
  exact ⟨F, fun s hs => congrFun hF ⟨s, hs⟩⟩

/-- Extension from two compact arcs, with values that agree. -/
theorem ext_two {x : ℝ → ℂ} {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (hx : Continuous x) (hiS : InjOn x S) (hiT : InjOn x T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (hfg : ∀ s ∈ S, ∀ t ∈ T, x s = x t → f s = g t) :
    ∃ F : C(ℂ, ℝ), (∀ s ∈ S, F (x s) = f s) ∧ ∀ t ∈ T, F (x t) = g t := by
  classical
  obtain ⟨F, hF⟩ := ext_one hS hx.continuousOn hiS hf
  obtain ⟨G, hG⟩ := ext_one hT hx.continuousOn hiT hg
  have cS : IsClosed (x '' S) := (hS.image hx).isClosed
  have cT : IsClosed (x '' T) := (hT.image hx).isClosed
  let H : ℂ → ℝ := fun w => if w ∈ x '' S then F w else G w
  have h1 : ∀ w ∈ x '' S, H w = F w := fun w hw => if_pos hw
  have h2 : ∀ w ∈ x '' T, H w = G w := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : x t ∈ x '' S
    · rw [h1 _ h]
      obtain ⟨s, hs, hst⟩ := h
      rw [hG t ht, ← hst, hF s hs, hfg s hs t ht hst]
    · exact if_neg h
  have hH : ContinuousOn H (x '' S ∪ x '' T) :=
    (F.continuous.continuousOn.congr h1).union_of_isClosed
      (G.continuous.continuousOn.congr h2) cS cT
  obtain ⟨K, hK⟩ := ContinuousMap.exists_restrict_eq (cS.union cT)
    ⟨_, continuousOn_iff_continuous_restrict.mp hH⟩
  have hK' : ∀ w ∈ x '' S ∪ x '' T, K w = H w := fun w hw =>
    congrArg (fun f : C(_, ℝ) => f ⟨w, hw⟩) hK
  refine ⟨K, fun s hs => ?_, fun t ht => ?_⟩
  · rw [hK' _ (Or.inl ⟨s, hs, rfl⟩), h1 _ ⟨s, hs, rfl⟩, hF s hs]
  · rw [hK' _ (Or.inr ⟨t, ht, rfl⟩), h2 _ ⟨t, ht, rfl⟩, hG t ht]

/-- The heights along the loop after the first normalisation. -/
noncomputable def gg (N e s : ℝ) : ℝ := min (-1 + 2 * s / e) (-1 + 2 * (N - s) / (N - e))

theorem gg_cont (N e : ℝ) : Continuous (gg N e) := by unfold gg; fun_prop

theorem gg_right {N e s : ℝ} (he : 0 < e) (heN : e < N) (hs : e ≤ s) :
    gg N e s = -1 + 2 * (N - s) / (N - e) := by
  unfold gg
  apply min_eq_right
  have h1 : 2 * (N - s) / (N - e) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 2 ≤ 2 * s / e := by
    rw [le_div_iff₀ he]; linarith
  linarith

theorem gg_left {N e s : ℝ} (he : 0 < e) (heN : e < N) (hs : s ≤ e) :
    gg N e s = -1 + 2 * s / e := by
  unfold gg
  apply min_eq_left
  have h1 : 2 ≤ 2 * (N - s) / (N - e) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 2 * s / e ≤ 2 := by
    rw [div_le_iff₀ he]; linarith
  linarith

/-- Step 1: the heights can be changed to the standard ones. -/
theorem step1 {x : ℝ → ℂ} {z : ℝ → ℝ} (hx : Continuous x) (hz : Continuous z) {N k e : ℝ}
    (hk : 0 < k) (hkN : k < N) (he : 0 < e) (hek : e < k) (x0 : x 0 = x N) (z0 : z 0 = z N)
    (hfin : {s' : ℝ | ∃ s, 0 ≤ s ∧ s < s' ∧ s' < N ∧ x s = x s'}.Finite)
    (hcr : ∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → e < s ∧ s < k ∧ k < s' ∧ z s' < z s) :
    Iso ((fun s => (x s, z s)) '' Icc 0 N) ((fun s => (x s, gg N e s)) '' Icc 0 N) := by
  have iA : InjOn x (Icc 0 k) := by
    intro s hs s' hs' h
    rcases lt_trichotomy s s' with hl | hl | hl
    · have := (hcr s s' hs.1 hl (lt_of_le_of_lt hs'.2 hkN) h).2.2.1
      exact absurd hs'.2 (not_le.mpr this)
    · exact hl
    · have := (hcr s' s hs'.1 hl (lt_of_le_of_lt hs.2 hkN) h.symm).2.2.1
      exact absurd hs.2 (not_le.mpr this)
  have aux : ∀ s ∈ Icc k N, ∀ s' ∈ Icc k N, s < s' → x s ≠ x s' := by
    intro s hs s' hs' hl h
    rcases lt_or_eq_of_le hs'.2 with h2 | h2
    · have := (hcr s s' (by linarith [hs.1]) hl h2 h).2.1
      linarith [hs.1]
    · rw [h2, ← x0] at h
      have := (hcr 0 s le_rfl (by linarith [hs.1]) (by linarith) h.symm).1
      linarith
  have iB : InjOn x (Icc k N) := by
    intro s hs s' hs' h
    rcases lt_trichotomy s s' with hl | hl | hl
    · exact absurd h (aux s hs s' hs' hl)
    · exact hl
    · exact absurd h.symm (aux s' hs' s hs hl)
  -- the three kinds of common points of the two arcs
  have cases3 : ∀ s ∈ Icc 0 k, ∀ s' ∈ Icc k N, x s = x s' →
      (s = k ∧ s' = k) ∨ (s = 0 ∧ s' = N) ∨
        (e < s ∧ s < s' ∧ k < s' ∧ s' < N ∧ z s' < z s) := by
    intro s hs s' hs' h
    rcases lt_or_eq_of_le (hs.2.trans hs'.1) with hl | hl
    · rcases lt_or_eq_of_le hs'.2 with h2 | h2
      · have := hcr s s' hs.1 hl h2 h
        exact Or.inr (Or.inr ⟨this.1, hl, this.2.2.1, h2, this.2.2.2⟩)
      · refine Or.inr (Or.inl ⟨?_, h2⟩)
        rw [h2, ← x0] at h
        exact iA hs ⟨le_rfl, hk.le⟩ h
    · exact Or.inl ⟨le_antisymm hs.2 (hl ▸ hs'.1), le_antisymm (hl ▸ hs.2) hs'.1⟩
  have cA : IsCompact (x '' Icc 0 k) := isCompact_Icc.image hx
  have neA : (x '' Icc 0 k).Nonempty := ⟨x 0, 0, ⟨le_rfl, hk.le⟩, rfl⟩
  obtain ⟨Za, hZa⟩ := ext_one isCompact_Icc hx.continuousOn iA (f := fun s => -z s)
    (by fun_prop)
  obtain ⟨F, hFA, hFB⟩ := ext_two (S := Icc 0 k) (T := Icc k N) isCompact_Icc isCompact_Icc hx iA iB
    (f := fun s => -z s)
    (g := fun s => min (Za (x s)) (-z s) - Metric.infDist (x s) (x '' Icc 0 k))
    (by fun_prop)
    (((((Za.continuous.comp hx).min hz.neg)).sub
      ((Metric.continuous_infDist_pt _).comp hx)).continuousOn) (by
      intro s hs s' hs' h
      have h1 : Metric.infDist (x s') (x '' Icc 0 k) = 0 :=
        Metric.infDist_zero_of_mem ⟨s, hs, h⟩
      have h2 : Za (x s') = -z s := by rw [← h]; exact hZa s hs
      have h3 : z s' ≤ z s := by
        rcases cases3 s hs s' hs' h with ⟨a, b⟩ | ⟨a, b⟩ | h
        · rw [a, b]
        · rw [a, b, z0]
        · exact h.2.2.2.2.le
      simp only [h1, h2, sub_zero]
      rw [min_eq_left (by linarith)])
  set w : ℝ → ℝ := fun s => z s + F (x s) with hw
  have wA : ∀ s ∈ Icc 0 k, w s = 0 := fun s hs => by simp [hw, hFA s hs]
  have wB : ∀ s ∈ Ioo k N, w s < 0 := by
    intro s hs
    have hs' : s ∈ Icc k N := ⟨hs.1.le, hs.2.le⟩
    simp only [hw, hFB s hs']
    have h0 : 0 ≤ Metric.infDist (x s) (x '' Icc 0 k) := Metric.infDist_nonneg
    by_cases h : x s ∈ x '' Icc 0 k
    · obtain ⟨r, hr, hrs⟩ := h
      have h2 : Za (x s) = -z r := by rw [← hrs]; exact hZa r hr
      have h3 : z s < z r := by
        rcases cases3 r hr s hs' hrs with ⟨a, b⟩ | ⟨a, b⟩ | h
        · exact absurd b hs.1.ne'
        · exact absurd b hs.2.ne
        · exact h.2.2.2.2
      have := min_le_left (Za (x s)) (-z s)
      linarith
    · have h1 : 0 < Metric.infDist (x s) (x '' Icc 0 k) :=
        (cA.isClosed.notMem_iff_infDist_pos neA).mp h
      have := min_le_right (Za (x s)) (-z s)
      linarith
  have wN : w N = 0 := by
    have := wA 0 ⟨le_rfl, hk.le⟩
    simp only [hw] at this ⊢
    rw [← x0, ← z0]; exact this
  have wB' : ∀ s ∈ Icc k N, w s ≤ 0 := by
    intro s hs
    rcases lt_or_eq_of_le hs.1 with h1 | h1
    · rcases lt_or_eq_of_le hs.2 with h2 | h2
      · exact (wB s ⟨h1, h2⟩).le
      · rw [h2, wN]
    · rw [← h1, wA k ⟨hk.le, le_rfl⟩]
  obtain ⟨Ga, hGa⟩ := ext_one isCompact_Icc hx.continuousOn iA (f := gg N e)
    (gg_cont N e).continuousOn
  set T : Set ℝ := {s' : ℝ | ∃ s, 0 ≤ s ∧ s < s' ∧ s' < N ∧ x s = x s'} with hT
  have hTB : ∀ s' ∈ T, k < s' ∧ s' < N := by
    rintro s' ⟨s, h1, h2, h3, h4⟩
    exact ⟨(hcr s s' h1 h2 h3 h4).2.2.1, h3⟩
  obtain ⟨L, hL⟩ := ext_one hfin.isCompact hx.continuousOn
    (iB.mono (show T ⊆ Icc k N from fun s hs => ⟨(hTB s hs).1.le, (hTB s hs).2.le⟩))
    (f := fun s' => Real.log ((Ga (x s') - gg N e s') / (-w s'))) (hfin.continuousOn _)
  have gdec : ∀ s s', e < s → s < s' → gg N e s' < gg N e s := by
    intro s s' h1 h2
    have hNe : 0 < N - e := by linarith
    rw [gg_right he (by linarith) h1.le, gg_right he (by linarith) (h1.trans h2).le]
    have : 2 * (N - s') / (N - e) < 2 * (N - s) / (N - e) :=
      div_lt_div_of_pos_right (by linarith) hNe
    linarith
  have g0 : gg N e 0 = -1 := by rw [gg_left he (by linarith) he.le]; simp
  have gN : gg N e N = -1 := by rw [gg_right he (by linarith) (by linarith)]; simp
  obtain ⟨G, hGA, hGB⟩ := ext_two (S := Icc 0 k) (T := Icc k N) isCompact_Icc isCompact_Icc hx iA iB
    (f := gg N e) (g := fun s => gg N e s - Real.exp (L (x s)) * w s)
    (gg_cont N e).continuousOn
    (by
      have := gg_cont N e
      have h2 : Continuous fun s => F (x s) := F.continuous.comp hx
      have h3 : Continuous fun s => L (x s) := L.continuous.comp hx
      simp only [hw]
      exact Continuous.continuousOn (by fun_prop)) (by
      intro s hs s' hs' h
      rcases cases3 s hs s' hs' h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨h1, h2, h3, h4, h5⟩
      · simp [a, b, wA k ⟨hk.le, le_rfl⟩]
      · simp [a, b, wN, g0, gN]
      · have hw' := wB s' ⟨h3, h4⟩
        have hg := gdec s s' h1 h2
        have h6 : Ga (x s') = gg N e s := by rw [← h]; exact hGa s hs
        rw [hL s' ⟨s, hs.1, h2, h4, h⟩, h6,
          Real.exp_log (div_pos (by linarith) (by linarith))]
        have : -w s' ≠ 0 := by linarith
        have h7 : w s' ≠ 0 := by linarith
        field_simp
        ring)
  refine iso_trans (iso_shear F F.continuous rfl) (iso_trans (iso_scale L L.continuous rfl)
    (iso_shear G G.continuous ?_))
  simp only [Set.image_image]
  apply Set.image_congr
  intro s hs
  refine Prod.ext rfl ?_
  change max (w s) 0 + Real.exp (L (x s)) * min (w s) 0 + G (x s) = gg N e s
  rcases le_total s k with h | h
  · rw [wA s ⟨hs.1, h⟩, hGA s ⟨hs.1, h⟩]; simp
  · have h1 := wB' s ⟨h, hs.2⟩
    rw [hGB s ⟨h, hs.2⟩, max_eq_right h1, min_eq_left h1]; ring

/-- Step 2: a loop with the standard heights is the lens. -/
theorem step2 {x : ℝ → ℂ} (hx : Continuous x) {N e : ℝ} (hN : 2 ≤ N)
    (he : 0 < e) (he1 : e < 1 / 2) (x0 : x 0 = x N)
    (hcr : ∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → e < s)
    {a b : ℂ} (ha : ∀ s ∈ Icc (0 : ℝ) 1, x s = x 0 + (s : ℂ) * a)
    (hb : ∀ s ∈ Icc (N - 1) N, x s = x 0 + ((N - s : ℝ) : ℂ) * b) :
    Iso ((fun s => (x s, gg N e s)) '' Icc 0 N) Lens := by
  have hNe : 0 < N - e := by linarith
  let s1 : ℝ → ℝ := fun y => e * (1 + y) / 2
  let s2 : ℝ → ℝ := fun y => N - (N - e) * (1 + y) / 2
  have c1 : Continuous s1 := by simp only [s1]; fun_prop
  have c2 : Continuous s2 := by simp only [s2]; fun_prop
  have hs1 : ∀ y ∈ Icc (-1 : ℝ) 1, s1 y ∈ Icc 0 e := by
    intro y hy
    simp only [s1]
    constructor <;> nlinarith [hy.1, hy.2]
  have hs2 : ∀ y ∈ Icc (-1 : ℝ) 1, s2 y ∈ Icc e N := by
    intro y hy
    simp only [s2]
    constructor <;> nlinarith [hy.1, hy.2]
  have hne : ∀ y ∈ Ioo (-1 : ℝ) 1, x (s1 y) - x (s2 y) ≠ 0 := by
    intro y hy h
    have h1 := hs1 y ⟨hy.1.le, hy.2.le⟩
    have h2 : s1 y < s2 y := by simp only [s1, s2]; nlinarith [hy.1, hy.2]
    have h3 : s2 y < N := by simp only [s2]; nlinarith [hy.1, hy.2]
    have := hcr _ _ h1.1 h2 h3 (sub_eq_zero.mp h)
    linarith [h1.2]
  have hN0 : 0 < N := by linarith
  let η : ℝ := 1 / N
  have hη : 0 < η := by positivity
  have hηN : N * η = 1 := by simp only [η]; field_simp
  have hη1 : η ≤ 1 / 2 := by
    simp only [η]; exact one_div_le_one_div_of_le (by norm_num) hN
  let d1 : ℂ := (e : ℂ) * a - ((N - e : ℝ) : ℂ) * b
  let d2 : ℂ := -((N : ℂ) * a)
  have low : ∀ y, -1 ≤ y → y ≤ -1 + η → x (s1 y) - x (s2 y) = (((1 + y) / 2 : ℝ) : ℂ) * d1 := by
    intro y h1 h2
    have m1 : s1 y ∈ Icc (0 : ℝ) 1 := by
      have := hs1 y ⟨h1, by linarith⟩
      exact ⟨this.1, by linarith [this.2]⟩
    have m2 : s2 y ∈ Icc (N - 1) N := by
      refine ⟨?_, (hs2 y ⟨h1, by linarith⟩).2⟩
      simp only [s2]
      nlinarith [mul_nonneg hNe.le (by linarith : 0 ≤ η - (1 + y)), mul_pos he hη]
    rw [ha _ m1, hb _ m2]
    simp only [s1, s2, d1]
    push_cast
    ring
  have high : ∀ y, y ≤ 1 → 1 - η ≤ y → x (s1 y) - x (s2 y) = (((1 - y) / 2 : ℝ) : ℂ) * d2 := by
    intro y h1 h2
    have m1 : s1 y ∈ Icc (0 : ℝ) 1 := by
      have := hs1 y ⟨by linarith, h1⟩
      exact ⟨this.1, by linarith [this.2]⟩
    have m2 : s2 y ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by linarith [(hs2 y ⟨by linarith, h1⟩).1], ?_⟩
      simp only [s2]
      nlinarith [mul_nonneg hNe.le (by linarith : 0 ≤ η - (1 - y)), mul_pos he hη]
    rw [ha _ m1, ha _ m2]
    simp only [s1, s2, d2]
    push_cast
    ring
  have d1ne : d1 ≠ 0 := by
    intro h
    apply hne (-1 + η) ⟨by linarith, by linarith⟩
    rw [low _ (by linarith) le_rfl, h, mul_zero]
  have d2ne : d2 ≠ 0 := by
    intro h
    apply hne (1 - η) ⟨by linarith, by linarith⟩
    rw [high _ (by linarith) le_rfl, h, mul_zero]
  let Q : ℝ → ℂ := fun y =>
    if y ≤ -1 + η then d1 / ((4 * max (1 - y) 1 : ℝ) : ℂ) else
      if 1 - η ≤ y then d2 / ((4 * max (1 + y) 1 : ℝ) : ℂ) else
        (x (s1 y) - x (s2 y)) / ((2 * max (1 - y ^ 2) η : ℝ) : ℂ)
  have p1 : ∀ y : ℝ, ((4 * max (1 - y) 1 : ℝ) : ℂ) ≠ 0 := fun y => by
    have : 0 < max (1 - y) 1 := lt_max_of_lt_right one_pos
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have p2 : ∀ y : ℝ, ((4 * max (1 + y) 1 : ℝ) : ℂ) ≠ 0 := fun y => by
    have : 0 < max (1 + y) 1 := lt_max_of_lt_right one_pos
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have p3 : ∀ y : ℝ, ((2 * max (1 - y ^ 2) η : ℝ) : ℂ) ≠ 0 := fun y => by
    have : 0 < max (1 - y ^ 2) η := lt_max_of_lt_right hη
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have e1 : ∀ y, -1 ≤ y → y ≤ -1 + η → x (s1 y) - x (s2 y) =
      ((2 * (1 - y ^ 2) : ℝ) : ℂ) * (d1 / ((4 * max (1 - y) 1 : ℝ) : ℂ)) := by
    intro y h1 h2
    have h3 := p1 y
    rw [low y h1 h2, mul_div_assoc', eq_div_iff h3, max_eq_left (by linarith)]
    push_cast
    ring
  have e2 : ∀ y, y ≤ 1 → 1 - η ≤ y → x (s1 y) - x (s2 y) =
      ((2 * (1 - y ^ 2) : ℝ) : ℂ) * (d2 / ((4 * max (1 + y) 1 : ℝ) : ℂ)) := by
    intro y h1 h2
    have h3 := p2 y
    rw [high y h1 h2, mul_div_assoc', eq_div_iff h3, max_eq_left (by linarith)]
    push_cast
    ring
  have e3 : ∀ y, -1 + η ≤ y → y ≤ 1 - η → x (s1 y) - x (s2 y) =
      ((2 * (1 - y ^ 2) : ℝ) : ℂ) *
        ((x (s1 y) - x (s2 y)) / ((2 * max (1 - y ^ 2) η : ℝ) : ℂ)) := by
    intro y h1 h2
    have h3 := p3 y
    have h4 : max (1 - y ^ 2) η = 1 - y ^ 2 := max_eq_left (by nlinarith)
    rw [h4] at h3 ⊢
    rw [mul_div_cancel₀ _ h3]
  have two : ∀ y, -1 < y → y < 1 → ((2 * (1 - y ^ 2) : ℝ) : ℂ) ≠ 0 := fun y h1 h2 =>
    Complex.ofReal_ne_zero.mpr (by nlinarith)
  have cQ : Continuous Q := by
    have cx : Continuous fun y => x (s1 y) - x (s2 y) := (hx.comp c1).sub (hx.comp c2)
    refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_const continuous_id ?_)
      continuous_id continuous_const ?_
    · exact continuous_const.div (by fun_prop) p1
    · exact continuous_const.div (by fun_prop) p2
    · exact cx.div (by fun_prop) p3
    · intro y hy
      have hy' : y = 1 - η := hy.symm
      apply mul_left_cancel₀ (two y (by linarith) (by linarith))
      rw [← e2 y (by linarith) (by linarith), ← e3 y (by linarith) (by linarith)]
    · intro y hy
      have hy' : y = -1 + η := hy
      rw [if_neg (by linarith)]
      apply mul_left_cancel₀ (two y (by linarith) (by linarith))
      rw [← e1 y (by linarith) (by linarith), ← e3 y (by linarith) (by linarith)]
  have hQ : ∀ y ∈ Icc (-1 : ℝ) 1, x (s1 y) - x (s2 y) = ((2 * (1 - y ^ 2) : ℝ) : ℂ) * Q y := by
    intro y hy
    simp only [Q]
    split_ifs with h1 h2
    · exact e1 y hy.1 h1
    · exact e2 y hy.2 h2
    · exact e3 y (not_le.mp h1).le (not_le.mp h2).le
  have hQ0 : ∀ y, Q y ≠ 0 := by
    intro y
    simp only [Q]
    split_ifs with h1 h2
    · exact div_ne_zero d1ne (p1 y)
    · exact div_ne_zero d2ne (p2 y)
    · exact div_ne_zero (hne y ⟨by linarith [not_le.mp h1], by linarith [not_le.mp h2]⟩) (p3 y)
  let m : ℝ → ℂ := fun y => -((x (s1 y) + x (s2 y)) / 2)
  have cm : Continuous m := (((hx.comp c1).add (hx.comp c2)).div_const 2).neg
  have key1 : ∀ y ∈ Icc (-1 : ℝ) 1, (x (s1 y) + m y) * (Q y)⁻¹ = ((1 - y ^ 2 : ℝ) : ℂ) := by
    intro y hy
    rw [mul_inv_eq_iff_eq_mul₀ (hQ0 y)]
    have := hQ y hy
    simp only [m]
    push_cast at this ⊢
    linear_combination this / 2
  have key2 : ∀ y ∈ Icc (-1 : ℝ) 1, (x (s2 y) + m y) * (Q y)⁻¹ = ((-(1 - y ^ 2) : ℝ) : ℂ) := by
    intro y hy
    rw [mul_inv_eq_iff_eq_mul₀ (hQ0 y)]
    have := hQ y hy
    simp only [m]
    push_cast at this ⊢
    linear_combination -this / 2
  have g1 : ∀ y ∈ Icc (-1 : ℝ) 1, gg N e (s1 y) = y := by
    intro y hy
    rw [gg_left he (by linarith) (hs1 y hy).2]
    simp only [s1]
    field_simp
    ring
  have g2 : ∀ y ∈ Icc (-1 : ℝ) 1, gg N e (s2 y) = y := by
    intro y hy
    rw [gg_right he (by linarith) (hs2 y hy).1]
    simp only [s2]
    field_simp
    ring
  have cover : ∀ s ∈ Icc 0 N, ∃ y ∈ Icc (-1 : ℝ) 1, s = s1 y ∨ s = s2 y := by
    intro s hs
    rcases le_total s e with h | h
    · refine ⟨-1 + 2 * s / e, ⟨?_, ?_⟩, Or.inl ?_⟩
      · have : 0 ≤ 2 * s / e := div_nonneg (by linarith [hs.1]) he.le
        linarith
      · have : 2 * s / e ≤ 2 := by rw [div_le_iff₀ he]; linarith
        linarith
      · simp only [s1]; field_simp; ring
    · refine ⟨-1 + 2 * (N - s) / (N - e), ⟨?_, ?_⟩, Or.inr ?_⟩
      · have : 0 ≤ 2 * (N - s) / (N - e) := div_nonneg (by linarith [hs.2]) hNe.le
        linarith
      · have : 2 * (N - s) / (N - e) ≤ 2 := by rw [div_le_iff₀ hNe]; linarith
        linarith
      · simp only [s2]; field_simp; ring
  refine iso_trans (iso_hshear m cm rfl)
    (iso_mul (fun y => (Q y)⁻¹) (cQ.inv₀ hQ0) (fun y => inv_ne_zero (hQ0 y)) ?_)
  simp only [Set.image_image]
  ext ⟨w, y⟩
  simp only [Set.mem_image, Prod.mk.injEq, Lens, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    obtain ⟨y, hy, rfl | rfl⟩ := cover s hs
    · have h1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      rw [g1 y hy, key1 y hy]
      refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re, abs_of_nonneg h1]; ring
    · have h1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      rw [g2 y hy, key2 y hy]
      refine ⟨Complex.ofReal_im _, ?_⟩
      rw [Complex.ofReal_re, abs_neg, abs_of_nonneg h1]; ring
  · rintro ⟨h1, h2⟩
    have h3 : y ^ 2 ≤ 1 := by linarith [abs_nonneg w.re]
    have hy : y ∈ Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    rcases le_total 0 w.re with h | h
    · refine ⟨s1 y, ⟨(hs1 y hy).1, by linarith [(hs1 y hy).2]⟩, ?_, g1 y hy⟩
      rw [g1 y hy, key1 y hy]
      rw [abs_of_nonneg h] at h2
      apply Complex.ext
      · rw [Complex.ofReal_re]; linarith
      · rw [Complex.ofReal_im, h1]
    · refine ⟨s2 y, ⟨by linarith [(hs2 y hy).1], (hs2 y hy).2⟩, ?_, g2 y hy⟩
      rw [g2 y hy, key2 y hy]
      rw [abs_of_nonpos h] at h2
      apply Complex.ext
      · rw [Complex.ofReal_re]; linarith
      · rw [Complex.ofReal_im, h1]

/-- Reflection in the plane at height zero. -/
noncomputable def refl0 : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)

theorem loop_up {x : ℝ → ℂ} {z : ℝ → ℝ} (hx : Continuous x) (hz : Continuous z) {N k : ℝ}
    (hk : 1 ≤ k) (hkN : k + 1 ≤ N) (x0 : x 0 = x N) (z0 : z 0 = z N)
    (hfin : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ x p.1 = x p.2}.Finite)
    (hcr : ∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → 0 < s ∧ s < k ∧ k < s' ∧ z s' < z s)
    {a b : ℂ} (ha : ∀ s ∈ Icc (0 : ℝ) 1, x s = x 0 + (s : ℂ) * a)
    (hb : ∀ s ∈ Icc (N - 1) N, x s = x 0 + ((N - s : ℝ) : ℂ) * b) :
    Iso ((fun s => (x s, z s)) '' Icc 0 N) C0 := by
  obtain ⟨e, he0, he1, he⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 / 2 ∧
      ∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → e < s := by
    have h1 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧
        x p.1 = x p.2}, e < p.1 := by
      rw [Filter.eventually_all_finite hfin]
      rintro p ⟨h1, h2, h3, h4⟩
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hcr _ _ h1 h2 h3 h4).1)
    have h2 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Ioi 0), e < 1 / 2 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    obtain ⟨e, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨e, h5, h4, fun s s' q1 q2 q3 q4 => h3 (s, s') ⟨q1, q2, q3, q4⟩⟩
  refine iso_trans (iso_trans (step1 hx hz (k := k) (e := e) (by linarith) (by linarith) he0
    (by linarith) x0 z0 ?_ ?_) (step2 hx (by linarith) he0 he1 x0 he ha hb))
    (iso_symm iso_circle_lens)
  · refine (hfin.image Prod.snd).subset ?_
    rintro s' ⟨s, h⟩
    exact ⟨(s, s'), h, rfl⟩
  · intro s s' h1 h2 h3 h4
    exact ⟨he s s' h1 h2 h3 h4, (hcr s s' h1 h2 h3 h4).2⟩

theorem loop_all {x : ℝ → ℂ} {z : ℝ → ℝ} (hx : Continuous x) (hz : Continuous z) {N k : ℝ}
    (hk : 1 ≤ k) (hkN : k + 1 ≤ N) (x0 : x 0 = x N) (z0 : z 0 = z N)
    (hfin : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧ x p.1 = x p.2}.Finite)
    (hcr : ∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → 0 < s ∧ s < k ∧ k < s')
    (hz1 : (∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → z s' < z s) ∨
      (∀ s s', 0 ≤ s → s < s' → s' < N → x s = x s' → z s < z s'))
    {a b : ℂ} (ha : ∀ s ∈ Icc (0 : ℝ) 1, x s = x 0 + (s : ℂ) * a)
    (hb : ∀ s ∈ Icc (N - 1) N, x s = x 0 + ((N - s : ℝ) : ℂ) * b) :
    Iso ((fun s => (x s, z s)) '' Icc 0 N) C0 := by
  rcases hz1 with h | h
  · refine loop_up hx hz hk hkN x0 z0 hfin (fun s s' h1 h2 h3 h4 => ?_) ha hb
    have := hcr s s' h1 h2 h3 h4
    exact ⟨this.1, this.2.1, this.2.2, h s s' h1 h2 h3 h4⟩
  · have h1 := loop_up hx hz.neg hk hkN x0 (by simp only [Pi.neg_apply, z0]) hfin
      (fun s s' h1 h2 h3 h4 => by
        have := hcr s s' h1 h2 h3 h4
        exact ⟨this.1, this.2.1, this.2.2, neg_lt_neg (h s s' h1 h2 h3 h4)⟩) ha hb
    have h2 := iso_conj refl0 h1
    have h3 : refl0 '' C0 = C0 := by
      ext ⟨w, z⟩
      simp only [refl0, C0, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨p, ⟨q1, q2⟩, q3⟩
        have q4 : p.1 = w := congrArg Prod.fst q3
        have q5 : -p.2 = z := congrArg Prod.snd q3
        exact ⟨q4 ▸ q1, by rw [← q5, q2, neg_zero]⟩
      · rintro ⟨q1, q2⟩
        exact ⟨(w, z), ⟨q1, q2⟩, Prod.ext rfl (by change -z = z; rw [q2, neg_zero])⟩
    have h4 : refl0 '' ((fun s => (x s, (-z) s)) '' Icc 0 N) = (fun s => (x s, z s)) '' Icc 0 N := by
      rw [Set.image_image]
      apply Set.image_congr
      intro s _
      exact Prod.ext rfl (neg_neg _)
    rw [h3, h4] at h2
    exact h2

open OMA.S_segment_number_three_nontrivial_knots

/-- Cut-off of a real number to `[0, 1]`. -/
noncomputable def cl (s : ℝ) : ℝ := max 0 (min 1 s)

theorem cl_mid {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cl s = s := by
  unfold cl; rw [min_eq_right h1, max_eq_right h0]
theorem cl_hi {s : ℝ} (h : 1 ≤ s) : cl s = 1 := by
  unfold cl; rw [min_eq_left h, max_eq_right zero_le_one]
theorem cl_lo {s : ℝ} (h : s ≤ 0) : cl s = 0 := by
  unfold cl; rw [min_eq_right (by linarith), max_eq_left h]

/-- The path through the points `V 0, …, V n`. -/
noncomputable def pl {E : Type*} [AddCommGroup E] [Module ℝ E] (V : ℕ → E) (n : ℕ) (s : ℝ) : E :=
  V 0 + ∑ i ∈ Finset.range n, cl (s - i) • (V (i + 1) - V i)

theorem pl_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : ℕ → E) (n : ℕ) :
    Continuous (pl V n) := by
  unfold pl cl
  fun_prop

theorem pl_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (V : ℕ → E) {n j : ℕ} (hj : j < n)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : pl V n (j + t) = V j + t • (V (j + 1) - V j) := by
  have A : ∀ m, m ≤ j → ∑ i ∈ Finset.range m, cl ((j + t : ℝ) - i) • (V (i + 1) - V i)
      = V m - V 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h2 : ((m : ℝ) + 1) ≤ j := by exact_mod_cast hm
      rw [Finset.sum_range_succ, ih (by omega), cl_hi (by linarith), one_smul]
      abel
  have B : ∀ m, ∑ i ∈ Finset.range (j + 1 + m), cl ((j + t : ℝ) - i) • (V (i + 1) - V i)
      = V j - V 0 + t • (V (j + 1) - V j) := by
    intro m
    induction m with
    | zero =>
      rw [add_zero, Finset.sum_range_succ, A j le_rfl, add_sub_cancel_left, cl_mid h0 h1]
    | succ m ih =>
      have h2 : (j + t : ℝ) - ((j + 1 + m : ℕ) : ℝ) ≤ 0 := by
        push_cast
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      rw [← add_assoc, Finset.sum_range_succ, ih, cl_lo h2, zero_smul, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  unfold pl
  have := B m
  simp only [Nat.succ_eq_add_one] at this ⊢
  rw [this]
  abel

/-- Space as plane times line. -/
noncomputable def prj : Space ≃ₜ ℂ × ℝ where
  toFun v := (⟨v 0, v 1⟩, v 2)
  invFun p := !₂[p.1.re, p.1.im, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by
    have : (fun v : Space => (⟨v 0, v 1⟩ : ℂ)) = fun v => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
      funext v
      apply Complex.ext <;> simp
    refine Continuous.prodMk ?_ (by fun_prop)
    rw [this]
    fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd

theorem prj_apply (v : Space) : prj v = ((⟨v 0, v 1⟩ : ℂ), v 2) := rfl

theorem ambient_of_prj {A B : Set Space} (h : Iso (prj '' A) (prj '' B)) : AmbientIsotopic A B := by
  have h1 := iso_conj prj.symm h
  have h2 : ∀ S : Set Space, prj.symm '' (prj '' S) = S := fun S =>
    prj.toEquiv.symm_image_image S
  rw [h2, h2] at h1
  exact h1

theorem prj_circle : prj '' {x : Space | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} = C0 := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hp
    exact ⟨prj.symm p, hp, prj.apply_symm_apply p⟩

/-- The vertices, numbered by all naturals. -/
def vt (K : Polygon) (i : ℕ) : Space := K.vertex ⟨i % K.n, Nat.mod_lt _ K.pos⟩

theorem vt_val (K : Polygon) (i : Fin K.n) : vt K i = K.vertex i := by
  unfold vt
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.2)

theorem rot_val : ∀ (n : ℕ) (i : Fin n), ((finRotate n i : Fin n) : ℕ) = (i + 1) % n
  | 0, i => i.elim0
  | n + 1, i => by
    rw [coe_finRotate]
    split_ifs with h
    · rw [h]; simp
    · have h1 : (i : ℕ) < n := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega)]

theorem vt_succ (K : Polygon) (i : Fin K.n) : vt K (i + 1) = K.vertex (finRotate K.n i) := by
  unfold vt
  congr 1
  exact Fin.ext (rot_val _ _).symm

theorem point_coord (K : Polygon) (p : K.Position) (c : Fin 3) :
    K.point p c = K.vertex p.1 c + (p.2 : ℝ) * K.edge p.1 c := by
  unfold Polygon.point Polygon.edge
  rw [AffineMap.lineMap_apply_module']
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Plane coordinate of the loop. -/
noncomputable def xx (K : Polygon) : ℝ → ℂ := pl (fun i => (prj (vt K i)).1) K.n
/-- Height of the loop. -/
noncomputable def zz (K : Polygon) : ℝ → ℝ := pl (fun i => (prj (vt K i)).2) K.n

theorem xx_pos (K : Polygon) (p : K.Position) :
    xx K ((p.1 : ℕ) + (p.2 : ℝ)) = ⟨K.point p 0, K.point p 1⟩ := by
  unfold xx
  rw [pl_eq _ p.1.2 p.2.2.1 p.2.2.2.le, vt_succ, vt_val, point_coord, point_coord]
  unfold Polygon.edge
  apply Complex.ext
  · simp [prj_apply]
  · simp [prj_apply]

theorem zz_pos (K : Polygon) (p : K.Position) :
    zz K ((p.1 : ℕ) + (p.2 : ℝ)) = K.point p 2 := by
  unfold zz
  rw [pl_eq _ p.1.2 p.2.2.1 p.2.2.2.le, vt_succ, vt_val, point_coord]
  unfold Polygon.edge
  simp [prj_apply]

theorem shadow_iff (K : Polygon) (p q : K.Position) : K.SameShadow p q ↔
    xx K ((p.1 : ℕ) + (p.2 : ℝ)) = xx K ((q.1 : ℕ) + (q.2 : ℝ)) := by
  rw [xx_pos, xx_pos, Complex.ext_iff]
  rfl

theorem pos_ex (K : Polygon) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < K.n) :
    ∃ p : K.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) = s := by
  refine ⟨(⟨⌊s⌋₊, (Nat.floor_lt h0).mpr h1⟩, ⟨s - ⌊s⌋₊, ?_, ?_⟩), ?_⟩
  · linarith [Nat.floor_le h0]
  · linarith [Nat.lt_floor_add_one s]
  · simp

theorem pl_ends {E : Type*} [AddCommGroup E] [Module ℝ E] (V : ℕ → E) {n : ℕ} (hn : 0 < n) :
    pl V n 0 = V 0 ∧ pl V n n = V n := by
  constructor
  · have := pl_eq V hn le_rfl zero_le_one
    simpa using this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := pl_eq V (Nat.lt_succ_self m) zero_le_one le_rfl
    push_cast
    simpa using this

theorem vt_n (K : Polygon) : vt K K.n = vt K 0 := by
  unfold vt
  congr 1
  exact Fin.ext (by simp)

theorem xx_close (K : Polygon) : xx K 0 = xx K K.n := by
  unfold xx
  rw [(pl_ends _ K.pos).1, (pl_ends _ K.pos).2, vt_n]

theorem zz_close (K : Polygon) : zz K 0 = zz K K.n := by
  unfold zz
  rw [(pl_ends _ K.pos).1, (pl_ends _ K.pos).2, vt_n]

theorem carrier_loop (K : Polygon) :
    prj '' K.carrier = (fun s => (xx K s, zz K s)) '' Icc (0 : ℝ) K.n := by
  have hp : ∀ p : K.Position, prj (K.point p) =
      (xx K ((p.1 : ℕ) + (p.2 : ℝ)), zz K ((p.1 : ℕ) + (p.2 : ℝ))) := fun p => by
    rw [xx_pos, zz_pos]; rfl
  ext w
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨(p.1 : ℕ) + (p.2 : ℝ), ⟨?_, ?_⟩, (hp p).symm⟩
    · exact add_nonneg (Nat.cast_nonneg _) p.2.2.1
    · have h1 : ((p.1 : ℕ) : ℝ) + 1 ≤ K.n := by exact_mod_cast p.1.2
      linarith [p.2.2.2]
  · rintro ⟨s, hs, rfl⟩
    rcases lt_or_eq_of_le hs.2 with h | h
    · obtain ⟨p, rfl⟩ := pos_ex K hs.1 h
      exact ⟨_, ⟨p, rfl⟩, hp p⟩
    · obtain ⟨p, h0⟩ := pos_ex K le_rfl (by exact_mod_cast K.pos : (0 : ℝ) < K.n)
      refine ⟨_, ⟨p, rfl⟩, ?_⟩
      simp only
      rw [hp p, h0, h, xx_close, zz_close]

/-- Two edges with independent shadows cross at most once. -/
theorem cross_unique (K : Polygon) (i j : Fin K.n) (hd : planarDet (K.edge i) (K.edge j) ≠ 0)
    {t t' r r' : Ico (0 : ℝ) 1} (h : K.SameShadow (i, t) (j, t')) (h' : K.SameShadow (i, r) (j, r')) :
    t = r ∧ t' = r' := by
  obtain ⟨a0, a1⟩ := h
  obtain ⟨b0, b1⟩ := h'
  simp only [point_coord] at a0 a1 b0 b1
  unfold planarDet at hd
  constructor
  · apply Subtype.ext
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hd
    linear_combination (a0 - b0) * K.edge j 1 - (a1 - b1) * K.edge j 0
  · apply Subtype.ext
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hd
    linear_combination (a0 - b0) * K.edge i 1 - (a1 - b1) * K.edge i 0

theorem two_le_n (K : Polygon) : 2 ≤ K.n := by
  by_contra h
  have h1 : K.n = 1 := by have := K.pos; omega
  haveI : Subsingleton (Fin K.n) := by rw [h1]; infer_instance
  let i : Fin K.n := ⟨0, K.pos⟩
  have h2 := K.embedded (a₁ := (i, ⟨0, by norm_num, by norm_num⟩))
    (a₂ := (i, ⟨1 / 2, by norm_num, by norm_num⟩)) (by
      simp only [Subsingleton.elim (finRotate K.n i) i, AffineMap.lineMap_same_apply])
  have h3 := congrArg (fun p : Fin K.n × Ico (0 : ℝ) 1 => (p.2 : ℝ)) h2
  norm_num at h3

theorem cut_ex {n m : ℕ} (hn : 2 ≤ n) (hm : m < 3) (seg : Fin n → Fin m) (h1 : Monotone seg)
    (h2 : Function.Surjective seg) : ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ n ∧ ∀ i j : Fin n, i ≤ j →
      seg i ≠ seg j → (i : ℕ) < k ∧ k ≤ j ∧ (seg i : ℕ) = 0 ∧ (seg j : ℕ) = 1 := by
  classical
  have hv : ∀ i j : Fin n, i ≤ j → seg i ≠ seg j → (seg i : ℕ) = 0 ∧ (seg j : ℕ) = 1 := by
    intro i j hij hne
    have a := Fin.le_def.mp (h1 hij)
    have b : (seg i : ℕ) ≠ seg j := fun h => hne (Fin.ext h)
    have c := (seg j).2
    omega
  by_cases hex : ∃ k, ∃ h : k < n, (seg ⟨k, h⟩ : ℕ) = 1
  · obtain ⟨hk, hk1⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, hk, ?_⟩
    · by_contra h0
      have h0' : Nat.find hex = 0 := by omega
      obtain ⟨i, hi⟩ := h2 ⟨0, by have := (seg ⟨0, by omega⟩).2; omega⟩
      have h3 := Fin.le_def.mp (h1 (show (⟨Nat.find hex, hk⟩ : Fin n) ≤ i from
        Fin.le_def.mpr (by simp only [h0']; exact Nat.zero_le _)))
      rw [hk1, hi] at h3
      simp at h3
    · intro i j hij hne
      obtain ⟨a, b⟩ := hv i j hij hne
      refine ⟨?_, Nat.find_min' hex ⟨j.2, b⟩, a, b⟩
      by_contra h3
      have h4 := Fin.le_def.mp (h1 (show (⟨Nat.find hex, hk⟩ : Fin n) ≤ i from
        Fin.le_def.mpr (by simp only; omega)))
      rw [hk1, a] at h4
      omega
  · refine ⟨1, le_rfl, hn, fun i j hij hne => ?_⟩
    exact absurd ⟨j, j.2, (hv i j hij hne).2⟩ hex

/-- A knot with a presentation of at most two segments is trivial. -/
theorem trivial_of_two (P : Polygon) {m : ℕ} (hm : m < 3) (seg : Fin P.n → Fin m)
    (h : P.IsSegmentPresentation seg) : P.IsTrivial := by
  obtain ⟨hD, h1, h2, h3, h4⟩ := h
  have hn := two_le_n P
  obtain ⟨k, k1, k2, hk⟩ := cut_ex hn hm seg h1 h2
  have crs : ∀ s s' : ℝ, 0 ≤ s → s < s' → s' < P.n → xx P s = xx P s' →
      ∃ p q : P.Position, ((p.1 : ℕ) : ℝ) + (p.2 : ℝ) = s ∧ ((q.1 : ℕ) : ℝ) + (q.2 : ℝ) = s' ∧
        P.SameShadow p q ∧ p ≠ q ∧ p.1 ≤ q.1 ∧ seg p.1 ≠ seg q.1 := by
    intro s s' a1 a2 a3 a4
    obtain ⟨p, rfl⟩ := pos_ex P a1 (a2.trans a3)
    obtain ⟨q, rfl⟩ := pos_ex P (a1.trans a2.le) a3
    have hs := (shadow_iff P p q).mpr a4
    have hne : p ≠ q := by rintro rfl; exact lt_irrefl _ a2
    refine ⟨p, q, rfl, rfl, hs, hne, ?_, fun h => h3 p q hne h hs⟩
    have b1 := p.2.2.1
    have b2 := q.2.2.2
    have b3 : ((p.1 : ℕ) : ℝ) < ((q.1 : ℕ) : ℝ) + 1 := by linarith
    have b4 : (p.1 : ℕ) < q.1 + 1 := by exact_mod_cast b3
    exact Fin.le_def.mpr (by omega)
  have key : Iso ((fun s => (xx P s, zz P s)) '' Icc (0 : ℝ) P.n) C0 := by
    refine loop_all (x := xx P) (z := zz P) (pl_cont _ _) (pl_cont _ _) (k := k) (by exact_mod_cast k1)
      (by exact_mod_cast k2) (xx_close P) (zz_close P) ?_ ?_ ?_
      (a := (prj (vt P 1)).1 - (prj (vt P 0)).1)
      (b := (prj (vt P (P.n - 1))).1 - (prj (vt P P.n)).1) ?_ ?_
    · refine (Set.finite_iUnion (fun ij : Fin P.n × Fin P.n => Set.Subsingleton.finite
        (s := {p : ℝ × ℝ | ∃ t t' : Ico (0 : ℝ) 1, p = (((ij.1 : ℕ) : ℝ) + t, ((ij.2 : ℕ) : ℝ) + t') ∧
          P.SameShadow (ij.1, t) (ij.2, t') ∧ planarDet (P.edge ij.1) (P.edge ij.2) ≠ 0})
          ?_)).subset ?_
      · rintro _ ⟨t, t', rfl, a, b⟩ _ ⟨r, r', rfl, c, _⟩
        obtain ⟨rfl, rfl⟩ := cross_unique P _ _ b a c
        rfl
      · rintro ⟨s, s'⟩ ⟨a1, a2, a3, a4⟩
        obtain ⟨p, q, c1, c2, c3, c4, -, -⟩ := crs s s' a1 a2 a3 a4
        exact Set.mem_iUnion.mpr ⟨(p.1, q.1), p.2, q.2, Prod.ext c1.symm c2.symm, c3,
          (hD p q c4 c3).2.2.1⟩
    · intro s s' a1 a2 a3 a4
      obtain ⟨p, q, c1, c2, c3, c4, c5, c6⟩ := crs s s' a1 a2 a3 a4
      obtain ⟨d1, d2, -, -⟩ := hk _ _ c5 c6
      obtain ⟨e1, e2, -, -⟩ := hD p q c4 c3
      have f1 : ((p.1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast d1
      have f2 : (k : ℝ) ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast d2
      have f3 := p.2.2.2
      have f4 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · by_cases hm2 : m = 2
      · subst hm2
        rcases h4 0 1 (by decide) with h5 | h5
        · left
          intro s s' a1 a2 a3 a4
          obtain ⟨p, q, c1, c2, c3, c4, c5, c6⟩ := crs s s' a1 a2 a3 a4
          obtain ⟨-, -, d3, d4⟩ := hk _ _ c5 c6
          have := (h5 p q (Fin.ext d3) (Fin.ext d4) c3).2
          rw [← c1, ← c2, zz_pos, zz_pos]
          exact this
        · right
          intro s s' a1 a2 a3 a4
          obtain ⟨p, q, c1, c2, c3, c4, c5, c6⟩ := crs s s' a1 a2 a3 a4
          obtain ⟨-, -, d3, d4⟩ := hk _ _ c5 c6
          have := (h5 p q (Fin.ext d3) (Fin.ext d4) c3).2
          rw [← c1, ← c2, zz_pos, zz_pos]
          exact this
      · left
        intro s s' a1 a2 a3 a4
        obtain ⟨p, q, c1, c2, c3, c4, c5, c6⟩ := crs s s' a1 a2 a3 a4
        obtain ⟨-, -, d3, d4⟩ := hk _ _ c5 c6
        have := (seg q.1).2
        omega
    · intro s hs
      have e2 := pl_eq (fun i => (prj (vt P i)).1) P.pos hs.1 hs.2
      rw [Nat.cast_zero, zero_add] at e2
      have e1 : xx P s = _ := e2
      have e0 : xx P 0 = (prj (vt P 0)).1 := (pl_ends (fun i => (prj (vt P i)).1) P.pos).1
      rw [e1, e0]
      simp only [Complex.real_smul, zero_add]
    · intro s hs
      have hc : ((P.n - 1 : ℕ) : ℝ) = P.n - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have e1 := pl_eq (fun i => (prj (vt P i)).1) (n := P.n) (j := P.n - 1) (by omega)
        (t := s - (P.n - 1)) (by linarith [hs.1]) (by linarith [hs.2])
      have e2 : P.n - 1 + 1 = P.n := by omega
      rw [hc, e2, add_sub_cancel] at e1
      have e0 : xx P 0 = (prj (vt P P.n)).1 := by
        rw [vt_n]; exact (pl_ends (fun i => (prj (vt P i)).1) P.pos).1
      have e3 : xx P s = _ := e1
      rw [e3, e0]
      simp only [Complex.real_smul]
      push_cast
      ring
  apply ambient_of_prj
  rw [prj_circle, carrier_loop]
  exact key

/-- Functions of two reals that are given by a polynomial. -/
def IsP (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, ∀ a b, f a b = MvPolynomial.eval ![a, b] P

theorem isP_const (c : ℝ) : IsP fun _ _ => c := ⟨MvPolynomial.C c, fun a b => by simp⟩
theorem isP_fst : IsP fun a _ => a := ⟨MvPolynomial.X 0, fun a b => by simp⟩
theorem isP_snd : IsP fun _ b => b := ⟨MvPolynomial.X 1, fun a b => by simp⟩
theorem IsP.add {f g : ℝ → ℝ → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun a b => f a b + g a b := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun a b => by simp [hP, hQ]⟩
theorem IsP.sub {f g : ℝ → ℝ → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun a b => f a b - g a b := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun a b => by simp [hP, hQ]⟩
theorem IsP.mul {f g : ℝ → ℝ → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun a b => f a b * g a b := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun a b => by simp [hP, hQ]⟩

/-- A point that is generic for finitely many polynomials. -/
theorem generic (S : Set (ℝ → ℝ → ℝ)) (hS : S.Finite) (hp : ∀ f ∈ S, IsP f) :
    ∃ a b, ∀ f ∈ S, f a b = 0 → ∀ a' b', f a' b' = 0 := by
  classical
  choose! P hP using hp
  let Q : MvPolynomial (Fin 2) ℝ := ∏ f ∈ hS.toFinset, if P f = 0 then 1 else P f
  have hQ : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun f _ => ?_
    split_ifs with h
    · exact one_ne_zero
    · exact h
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext fun x => by rw [h x, map_zero])
  refine ⟨x 0, x 1, fun f hf h0 a' b' => ?_⟩
  have hx' : ![x 0, x 1] = x := by
    funext i; fin_cases i <;> rfl
  rw [hP f hf, hx'] at h0
  by_cases h : P f = 0
  · rw [hP f hf, h, map_zero]
  · exfalso
    apply hx
    simp only [Q, map_prod]
    refine Finset.prod_eq_zero (hS.mem_toFinset.mpr hf) ?_
    rw [if_neg h, h0]

/-- The planar determinant of the sheared vectors. -/
def PD (u v : Space) (a b : ℝ) : ℝ :=
  (u 0 + a * u 2) * (v 1 + b * v 2) - (u 1 + b * u 2) * (v 0 + a * v 2)

theorem isP_co (c d : ℝ) : IsP fun a _ => c + a * d :=
  (isP_const c).add (isP_fst.mul (isP_const d))
theorem isP_co' (c d : ℝ) : IsP fun _ b => c + b * d :=
  (isP_const c).add (isP_snd.mul (isP_const d))
theorem isP_PD (u v : Space) : IsP (PD u v) :=
  ((isP_co _ _).mul (isP_co' _ _)).sub ((isP_co' _ _).mul (isP_co _ _))

theorem PD_zero {u v : Space} (h : ∀ a b, PD u v a b = 0) :
    u 0 * v 1 - u 1 * v 0 = 0 ∧ u 2 * v 1 - u 1 * v 2 = 0 ∧ u 0 * v 2 - u 2 * v 0 = 0 := by
  have h0 := h 0 0
  have h1 := h 1 0
  have h2 := h 0 1
  unfold PD at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0
  · linear_combination h1 - h0
  · linear_combination h2 - h0

/-- A vertical (after the shear) vector is parallel only to vertical vectors. -/
theorem vert_of_par {w0 w1 w2 e0 e1 e2 a b : ℝ} (h0 : w0 + a * w2 = 0) (h1 : w1 + b * w2 = 0)
    (h2 : w2 ≠ 0) (m1 : w2 * e1 - w1 * e2 = 0) (m2 : w0 * e2 - w2 * e0 = 0) :
    e0 + a * e2 = 0 ∧ e1 + b * e2 = 0 := by
  constructor
  · apply (mul_eq_zero.mp _).resolve_left h2
    linear_combination e2 * h0 - m2
  · apply (mul_eq_zero.mp _).resolve_left h2
    linear_combination e2 * h1 + m1

/-- The determinant that vanishes when three sheared lines meet in one point of the plane. -/
def T3 (u e v f w g : Space) (a b : ℝ) : ℝ :=
  PD f g a b * PD u e a b + PD g e a b * PD v f a b + PD e f a b * PD w g a b

theorem triple_aux {u0 u1 u2 v0 v1 v2 w0 w1 w2 e0 e1 e2 f0 f1 f2 g0 g1 g2 a b t r s m n : ℝ}
    (hu0 : u0 = w0 + s * g0 - m * a - t * e0) (hu1 : u1 = w1 + s * g1 - m * b - t * e1)
    (hu2 : u2 = w2 + s * g2 + m - t * e2)
    (hv0 : v0 = w0 + s * g0 - n * a - r * f0) (hv1 : v1 = w1 + s * g1 - n * b - r * f1)
    (hv2 : v2 = w2 + s * g2 + n - r * f2) (x y : ℝ) :
    let A := a + x
    let B := b + y
    let D := fun p0 p1 p2 q0 q1 q2 : ℝ =>
      (p0 + A * p2) * (q1 + B * q2) - (p1 + B * p2) * (q0 + A * q2)
    D f0 f1 f2 g0 g1 g2 * D u0 u1 u2 e0 e1 e2 + D g0 g1 g2 e0 e1 e2 * D v0 v1 v2 f0 f1 f2
        + D e0 e1 e2 f0 f1 f2 * D w0 w1 w2 g0 g1 g2 =
      D f0 f1 f2 g0 g1 g2 * (m * (x * (e1 + b * e2) - y * (e0 + a * e2)))
        + D g0 g1 g2 e0 e1 e2 * (n * (x * (f1 + b * f2) - y * (f0 + a * f2))) := by
  intro A B D
  have h1 : D u0 u1 u2 e0 e1 e2 = D w0 w1 w2 e0 e1 e2 + s * D g0 g1 g2 e0 e1 e2
      + m * (x * (e1 + b * e2) - y * (e0 + a * e2)) := by
    simp only [D, A, B]; rw [hu0, hu1, hu2]; ring
  have h2 : D v0 v1 v2 f0 f1 f2 = D w0 w1 w2 f0 f1 f2 + s * D g0 g1 g2 f0 f1 f2
      + n * (x * (f1 + b * f2) - y * (f0 + a * f2)) := by
    simp only [D, A, B]; rw [hv0, hv1, hv2]; ring
  have h3 : D f0 f1 f2 g0 g1 g2 * D w0 w1 w2 e0 e1 e2 + D g0 g1 g2 e0 e1 e2 * D w0 w1 w2 f0 f1 f2
      + D e0 e1 e2 f0 f1 f2 * D w0 w1 w2 g0 g1 g2 = 0 := by
    simp only [D]; ring
  have h4 : D g0 g1 g2 f0 f1 f2 = - D f0 f1 f2 g0 g1 g2 := by simp only [D]; ring
  rw [h1, h2, h4]
  linear_combination h3

/-- The shear. -/
noncomputable def sh (a b : ℝ) (v : Space) : Space := !₂[v 0 + a * v 2, v 1 + b * v 2, v 2]

theorem sh0 (a b : ℝ) (v : Space) : sh a b v 0 = v 0 + a * v 2 := rfl
theorem sh1 (a b : ℝ) (v : Space) : sh a b v 1 = v 1 + b * v 2 := rfl
theorem sh2 (a b : ℝ) (v : Space) : sh a b v 2 = v 2 := rfl

theorem space_ext {u v : Space} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem sh_inj (a b : ℝ) : Function.Injective (sh a b) := by
  intro u v h
  have h0 : sh a b u 0 = sh a b v 0 := by rw [h]
  have h1 : sh a b u 1 = sh a b v 1 := by rw [h]
  have h2 : sh a b u 2 = sh a b v 2 := by rw [h]
  rw [sh0, sh0] at h0
  rw [sh1, sh1] at h1
  rw [sh2, sh2] at h2
  rw [h2] at h0 h1
  exact space_ext (by linarith) (by linarith) h2

theorem sh_line (a b : ℝ) (u v : Space) (t : ℝ) :
    AffineMap.lineMap (sh a b u) (sh a b v) t = sh a b (AffineMap.lineMap u v t) := by
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
  apply space_ext <;>
    simp only [sh0, sh1, sh2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

/-- The sheared polygon. -/
noncomputable def shP (K : Polygon) (a b : ℝ) : Polygon where
  n := K.n
  pos := K.pos
  vertex i := sh a b (K.vertex i)
  embedded := by
    intro p q h
    simp only [sh_line] at h
    exact K.embedded (sh_inj a b h)

theorem shP_point (K : Polygon) (a b : ℝ) (p : K.Position) :
    (shP K a b).point p = sh a b (K.point p) := sh_line a b _ _ _

theorem shP_edge (K : Polygon) (a b : ℝ) (i : Fin K.n) :
    (shP K a b).edge i = sh a b (K.edge i) := by
  change sh a b (K.vertex (finRotate K.n i)) - sh a b (K.vertex i)
    = sh a b (K.vertex (finRotate K.n i) - K.vertex i)
  apply space_ext <;> simp only [sh0, sh1, sh2, PiLp.sub_apply] <;> ring

theorem shP_iso (K : Polygon) (a b : ℝ) : AmbientIsotopic K.carrier (shP K a b).carrier := by
  apply ambient_of_prj
  refine iso_hshear (fun z => (z : ℂ) * ⟨a, b⟩) (by fun_prop) ?_
  have h1 : (shP K a b).carrier = sh a b '' K.carrier := by
    unfold Polygon.carrier
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p => shP_point K a b p)
  rw [h1, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro v _
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [prj_apply, sh0, sh1, sh2, mul_comm]
  · simp [prj_apply, sh0, sh1, sh2, mul_comm]

theorem edge_ne (K : Polygon) (i : Fin K.n) (h0 : K.edge i 0 = 0) (h1 : K.edge i 1 = 0)
    (h2 : K.edge i 2 = 0) : False := by
  have h : K.point (i, ⟨0, by norm_num, by norm_num⟩) =
      K.point (i, ⟨1 / 2, by norm_num, by norm_num⟩) := by
    apply space_ext <;> rw [point_coord, point_coord] <;> simp [h0, h1, h2]
  have h3 := congrArg (fun p : Fin K.n × Ico (0 : ℝ) 1 => (p.2 : ℝ)) (K.embedded h)
  norm_num at h3

/-- Some shear of a polygon is a diagram. -/
theorem exists_diagram (K : Polygon) : ∃ a b, (shP K a b).IsDiagram := by
  let S1 : Set (ℝ → ℝ → ℝ) := Set.range fun i : Fin K.n => fun a _ => K.edge i 0 + a * K.edge i 2
  let S2 : Set (ℝ → ℝ → ℝ) := Set.range fun i : Fin K.n => fun _ b => K.edge i 1 + b * K.edge i 2
  let S3 : Set (ℝ → ℝ → ℝ) := Set.range fun p : Fin K.n × Fin K.n =>
    PD (K.vertex p.1 - K.vertex p.2) (K.edge p.2)
  let S4 : Set (ℝ → ℝ → ℝ) := Set.range fun p : Fin K.n × Fin K.n => PD (K.edge p.1) (K.edge p.2)
  let S5 : Set (ℝ → ℝ → ℝ) := Set.range fun p : Fin K.n × Fin K.n × Fin K.n =>
    T3 (K.vertex p.1) (K.edge p.1) (K.vertex p.2.1) (K.edge p.2.1) (K.vertex p.2.2) (K.edge p.2.2)
  obtain ⟨a, b, hab⟩ := generic (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5))))
    ((Set.finite_range _).union ((Set.finite_range _).union ((Set.finite_range _).union
      ((Set.finite_range _).union (Set.finite_range _))))) (by
      rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact isP_co _ _
      · exact isP_co' _ _
      · exact isP_PD _ _
      · exact isP_PD _ _
      · exact (((isP_PD _ _).mul (isP_PD _ _)).add ((isP_PD _ _).mul (isP_PD _ _))).add
          ((isP_PD _ _).mul (isP_PD _ _)))
  have g1 : ∀ i, K.edge i 0 + a * K.edge i 2 = 0 → K.edge i 1 + b * K.edge i 2 = 0 → False := by
    intro i h1 h2
    have k1 := hab _ (Or.inl ⟨i, rfl⟩) h1
    have k2 := hab _ (Or.inr (Or.inl ⟨i, rfl⟩)) h2
    have a1 := k1 0 0
    have a2 := k1 1 0
    have a3 := k2 0 0
    simp only [zero_mul, add_zero, one_mul] at a1 a2 a3
    exact edge_ne K i a1 a3 (by linarith)
  have g3 : ∀ i j, PD (K.vertex i - K.vertex j) (K.edge j) a b = 0 →
      ∀ a' b', PD (K.vertex i - K.vertex j) (K.edge j) a' b' = 0 := fun i j h =>
    hab _ (Or.inr (Or.inr (Or.inl ⟨(i, j), rfl⟩))) h
  have g4 : ∀ i j, PD (K.edge i) (K.edge j) a b = 0 →
      ∀ a' b', PD (K.edge i) (K.edge j) a' b' = 0 := fun i j h =>
    hab _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨(i, j), rfl⟩)))) h
  have g5 : ∀ i j k, T3 (K.vertex i) (K.edge i) (K.vertex j) (K.edge j) (K.vertex k) (K.edge k) a b
      = 0 → ∀ a' b', T3 (K.vertex i) (K.edge i) (K.vertex j) (K.edge j) (K.vertex k) (K.edge k) a' b'
      = 0 := fun i j k h => hab _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨(i, j, k), rfl⟩)))) h
  -- same shadow in coordinates
  have sd : ∀ p q : K.Position, (shP K a b).SameShadow p q →
      (K.point p 0 - K.point q 0) + a * (K.point p 2 - K.point q 2) = 0 ∧
      (K.point p 1 - K.point q 1) + b * (K.point p 2 - K.point q 2) = 0 := by
    rintro p q ⟨h0, h1⟩
    rw [shP_point, shP_point, sh0, sh0] at h0
    rw [shP_point, shP_point, sh1, sh1] at h1
    constructor <;> linarith
  have ht : ∀ p q : K.Position, p ≠ q → (shP K a b).SameShadow p q →
      K.point p 2 - K.point q 2 ≠ 0 := by
    intro p q hne h h2
    obtain ⟨h0, h1⟩ := sd p q h
    rw [h2, mul_zero, add_zero] at h0 h1
    exact hne (K.embedded (space_ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)))
  have trans : ∀ p q : K.Position, p ≠ q → (shP K a b).SameShadow p q →
      PD (K.edge p.1) (K.edge q.1) a b ≠ 0 := by
    intro p q hne h hd
    obtain ⟨h0, h1⟩ := sd p q h
    have h2 := ht p q hne h
    obtain ⟨m0, m1, m2⟩ := PD_zero (g4 _ _ hd)
    have h3 : PD (K.vertex p.1 - K.vertex q.1) (K.edge q.1) a b = 0 := by
      simp only [point_coord] at h0 h1
      unfold PD at hd ⊢
      simp only [PiLp.sub_apply]
      linear_combination (K.edge q.1 1 + b * K.edge q.1 2) * h0
        - (K.edge q.1 0 + a * K.edge q.1 2) * h1 - (p.2 : ℝ) * hd
    obtain ⟨n0, n1, n2⟩ := PD_zero (g3 _ _ h3)
    simp only [PiLp.sub_apply] at n0 n1 n2
    obtain ⟨c1, c2⟩ := vert_of_par (e0 := K.edge q.1 0) (e1 := K.edge q.1 1) (e2 := K.edge q.1 2)
      h0 h1 h2
      (by simp only [point_coord]; linear_combination n1 + (p.2 : ℝ) * m1)
      (by simp only [point_coord]; linear_combination n2 + (p.2 : ℝ) * m2)
    exact g1 _ c1 c2
  have inter : ∀ p q : K.Position, p ≠ q → (shP K a b).SameShadow p q → 0 < (p.2 : ℝ) := by
    intro p q hne h
    refine lt_of_le_of_ne p.2.2.1 fun hp => ?_
    obtain ⟨h0, h1⟩ := sd p q h
    have h2 := ht p q hne h
    have h3 : PD (K.vertex p.1 - K.vertex q.1) (K.edge q.1) a b = 0 := by
      simp only [point_coord, ← hp] at h0 h1
      unfold PD
      simp only [PiLp.sub_apply]
      linear_combination (K.edge q.1 1 + b * K.edge q.1 2) * h0
        - (K.edge q.1 0 + a * K.edge q.1 2) * h1
    obtain ⟨n0, n1, n2⟩ := PD_zero (g3 _ _ h3)
    simp only [PiLp.sub_apply] at n0 n1 n2
    obtain ⟨c1, c2⟩ := vert_of_par (e0 := K.edge q.1 0) (e1 := K.edge q.1 1) (e2 := K.edge q.1 2)
      h0 h1 h2
      (by simp only [point_coord, ← hp]; linear_combination n1)
      (by simp only [point_coord, ← hp]; linear_combination n2)
    exact g1 _ c1 c2
  have symm : ∀ p q : K.Position, (shP K a b).SameShadow p q → (shP K a b).SameShadow q p :=
    fun p q h => ⟨h.1.symm, h.2.symm⟩
  refine ⟨a, b, fun (p : K.Position) (q : K.Position) hne h =>
    ⟨inter p q hne h, inter q p hne.symm (symm _ _ h), ?_, ?_⟩⟩
  · rw [shP_edge, shP_edge]
    exact trans p q hne h
  · intro (r : K.Position) hr
    by_contra hcon
    push Not at hcon
    obtain ⟨hrp, hrq⟩ := hcon
    have hrq' : (shP K a b).SameShadow r q := ⟨hr.1.trans h.1, hr.2.trans h.2⟩
    have d1 := trans p q hne h
    have d2 := trans q r (Ne.symm hrq) (symm _ _ hrq')
    have m1 := ht p r (Ne.symm hrp) (symm _ _ hr)
    obtain ⟨a0, a1⟩ := sd p r (symm _ _ hr)
    obtain ⟨b0, b1⟩ := sd q r (symm _ _ hrq')
    have aux := fun x y => triple_aux (u0 := K.vertex p.1 0) (u1 := K.vertex p.1 1)
      (u2 := K.vertex p.1 2) (v0 := K.vertex q.1 0) (v1 := K.vertex q.1 1) (v2 := K.vertex q.1 2)
      (w0 := K.vertex r.1 0) (w1 := K.vertex r.1 1) (w2 := K.vertex r.1 2)
      (e0 := K.edge p.1 0) (e1 := K.edge p.1 1) (e2 := K.edge p.1 2)
      (f0 := K.edge q.1 0) (f1 := K.edge q.1 1) (f2 := K.edge q.1 2)
      (g0 := K.edge r.1 0) (g1 := K.edge r.1 1) (g2 := K.edge r.1 2)
      (a := a) (b := b) (t := p.2) (r := q.2) (s := r.2)
      (m := K.point p 2 - K.point r 2) (n := K.point q 2 - K.point r 2)
      (by simp only [point_coord] at a0 ⊢; linear_combination a0)
      (by simp only [point_coord] at a1 ⊢; linear_combination a1)
      (by simp only [point_coord]; ring)
      (by simp only [point_coord] at b0 ⊢; linear_combination b0)
      (by simp only [point_coord] at b1 ⊢; linear_combination b1)
      (by simp only [point_coord]; ring) x y
    have T0 : ∀ a' b', T3 (K.vertex p.1) (K.edge p.1) (K.vertex q.1) (K.edge q.1) (K.vertex r.1)
        (K.edge r.1) a' b' = 0 := by
      apply g5
      have := aux 0 0
      simp only [add_zero, zero_mul, sub_zero, mul_zero] at this
      exact this
    generalize K.point p 2 - K.point r 2 = m at *
    generalize K.point q 2 - K.point r 2 = n at *
    have x1 := (aux 1 0).symm.trans (T0 (a + 1) (b + 0))
    have x2 := (aux (-1) 0).symm.trans (T0 (a + -1) (b + 0))
    have y1 := (aux 0 1).symm.trans (T0 (a + 0) (b + 1))
    have y2 := (aux 0 (-1)).symm.trans (T0 (a + 0) (b + -1))
    simp only at x1 x2 y1 y2
    unfold PD at d1 d2
    generalize K.edge p.1 0 = e0 at *
    generalize K.edge p.1 1 = e1 at *
    generalize K.edge p.1 2 = e2 at *
    generalize K.edge q.1 0 = f0 at *
    generalize K.edge q.1 1 = f1 at *
    generalize K.edge q.1 2 = f2 at *
    generalize K.edge r.1 0 = g0 at *
    generalize K.edge r.1 1 = g1 at *
    generalize K.edge r.1 2 = g2 at *
    have X : ((f0 + a * f2) * (g1 + b * g2) - (f1 + b * f2) * (g0 + a * g2)) * m * (e1 + b * e2)
        + ((g0 + a * g2) * (e1 + b * e2) - (g1 + b * g2) * (e0 + a * e2)) * n * (f1 + b * f2)
        = 0 := by linear_combination (x1 - x2) / 2
    have Y : ((f0 + a * f2) * (g1 + b * g2) - (f1 + b * f2) * (g0 + a * g2)) * m * (e0 + a * e2)
        + ((g0 + a * g2) * (e1 + b * e2) - (g1 + b * g2) * (e0 + a * e2)) * n * (f0 + a * f2)
        = 0 := by linear_combination -(y1 - y2) / 2
    apply mul_ne_zero (mul_ne_zero d2 m1) d1
    linear_combination (f1 + b * f2) * Y - (f0 + a * f2) * X

theorem exists_pres (K : Polygon) : ∃ (m : ℕ) (P : Polygon) (seg : Fin P.n → Fin m),
    AmbientIsotopic K.carrier P.carrier ∧ P.IsSegmentPresentation seg := by
  obtain ⟨a, b, hD⟩ := exists_diagram K
  generalize hP : shP K a b = P at hD
  refine ⟨P.n, P, id, hP ▸ shP_iso K a b, hD, monotone_id, Function.surjective_id, ?_, ?_⟩
  · intro p q hne he hs
    have := (hD p q hne hs).2.2.1
    simp only [id] at he
    rw [he] at this
    exact this (by unfold planarDet; ring)
  · intro i j hij
    by_cases h : ∃ t t' : Ico (0 : ℝ) 1, P.SameShadow (i, t) (j, t')
    · obtain ⟨t, t', h⟩ := h
      have hne : ((i, t) : P.Position) ≠ (j, t') := fun h => hij (congrArg Prod.fst h)
      have hd := (hD _ _ hne h).2.2.1
      have hz : P.point (i, t) 2 ≠ P.point (j, t') 2 := fun h2 =>
        hne (P.embedded (space_ext h.1 h.2 h2))
      rcases lt_or_gt_of_ne hz with hl | hl
      · right
        rintro ⟨i', r⟩ ⟨j', r'⟩ hi hj hs
        simp only [id] at hi hj
        subst hi hj
        obtain ⟨rfl, rfl⟩ := cross_unique P _ _ hd h hs
        exact ⟨⟨hs.1.symm, hs.2.symm⟩, hl⟩
      · left
        rintro ⟨i', r⟩ ⟨j', r'⟩ hi hj hs
        simp only [id] at hi hj
        subst hi hj
        obtain ⟨rfl, rfl⟩ := cross_unique P _ _ hd h hs
        exact ⟨hs, hl⟩
    · left
      rintro ⟨i', r⟩ ⟨j', r'⟩ hi hj hs
      simp only [id] at hi hj
      subst hi hj
      exact absurd ⟨r, r', hs⟩ h

theorem lower (K : Polygon) (hK : ¬ K.IsTrivial) : 3 ≤ K.segmentNumber := by
  unfold Polygon.segmentNumber
  obtain ⟨m, P, seg, h1, h2⟩ := exists_pres K
  refine le_csInf ⟨m, P, seg, h1, h2⟩ ?_
  rintro m' ⟨P', seg', h1', h2'⟩
  by_contra h
  exact hK (iso_trans h1' (trivial_of_two P' (by omega) seg' h2'))

end OMA.P_segment_number_three_nontrivial_knots_R1_H2

theorem OMA.solution : OMA.R_segment_number_three_nontrivial_knots_R1.H2 := by
  intro K hK
  exact OMA.P_segment_number_three_nontrivial_knots_R1_H2.lower K hK
