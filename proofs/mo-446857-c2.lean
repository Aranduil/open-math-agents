import OMAStatements.S_mo_446857_c2

namespace OMA.P_mo_446857_c2
open OMA.S_mo_446857_c2 Real
open scoped RealInnerProductSpace ContDiff

noncomputable def r : ℝ := √(1 / 2)

lemma r_pos : 0 < r := by unfold r; positivity
lemma r_sq : r * r = 1 / 2 := mul_self_sqrt (by norm_num)
lemma key (t : ℝ) : (r * cos t) ^ 2 + (r * sin t) ^ 2 = 1 / 2 := by
  linear_combination r ^ 2 * sin_sq_add_cos_sq t + r_sq

def T : Set E4 := {x | x 0 ^ 2 + x 1 ^ 2 = 1 / 2 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 / 2}

noncomputable def Y (a b : ℝ) (x : ℝ × ℝ) : E4 :=
  !₂[r * cos (a + x.1), r * sin (a + x.1), r * cos (b + x.2), r * sin (b + x.2)]

lemma hasDerivAt_vec {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 t : ℝ} (h0 : HasDerivAt f0 d0 t)
    (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) (h3 : HasDerivAt f3 d3 t) :
    HasDerivAt (fun s => (!₂[f0 s, f1 s, f2 s, f3 s] : E4)) !₂[d0, d1, d2, d3] t := by
  have : HasDerivAt (fun s => ![f0 s, f1 s, f2 s, f3 s]) ![d0, d1, d2, d3] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t this

lemma hc (a t : ℝ) : HasDerivAt (fun s => r * cos (a + s)) (-(r * sin (a + t))) t := by
  simpa using (((hasDerivAt_id t).const_add a).cos).const_mul r

lemma hs (a t : ℝ) : HasDerivAt (fun s => r * sin (a + s)) (r * cos (a + t)) t := by
  simpa using (((hasDerivAt_id t).const_add a).sin).const_mul r

lemma duY (a b : ℝ) : du (Y a b) = fun x => !₂[-(r * sin (a + x.1)), r * cos (a + x.1), 0, 0] :=
  funext fun x => (hasDerivAt_vec (hc a x.1) (hs a x.1) (hasDerivAt_const _ (r * cos (b + x.2)))
    (hasDerivAt_const _ (r * sin (b + x.2)))).deriv

lemma dvY (a b : ℝ) : dv (Y a b) = fun x => !₂[0, 0, -(r * sin (b + x.2)), r * cos (b + x.2)] :=
  funext fun x => (hasDerivAt_vec (hasDerivAt_const _ (r * cos (a + x.1)))
    (hasDerivAt_const _ (r * sin (a + x.1))) (hc b x.2) (hs b x.2)).deriv

lemma duuY (a b : ℝ) : du (du (Y a b)) = fun x =>
    !₂[-(r * cos (a + x.1)), -(r * sin (a + x.1)), 0, 0] := by
  rw [duY]
  exact funext fun x => (hasDerivAt_vec (hs a x.1).neg (hc a x.1) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _)).deriv

lemma dvvY (a b : ℝ) : dv (dv (Y a b)) = fun x =>
    !₂[0, 0, -(r * cos (b + x.2)), -(r * sin (b + x.2))] := by
  rw [dvY]
  exact funext fun x => (hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hs b x.2).neg (hc b x.2)).deriv

lemma zmc (a b : ℝ) (x : ℝ × ℝ) : ZeroMeanCurvatureAt (Y a b) x := by
  intro n h0 _ _
  rw [duuY, dvvY, duY, dvY]
  simp [Y, PiLp.inner_apply, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, mul_pow, ← mul_add,
    sq r, r_sq, -mul_eq_zero] at h0 ⊢
  linear_combination (-1 / 2) * h0

lemma smoothY (a b : ℝ) : ContDiff ℝ ∞ (Y a b) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [Y] <;> fun_prop

lemma Y_mem (a b : ℝ) (x : ℝ × ℝ) : Y a b x ∈ T := ⟨key _, key _⟩

abbrev I : Set ℝ := Set.Ioo (-(π / 2)) (π / 2)

lemma polar {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1 / 2) :
    ∃ u, (0 < x → u ∈ I) ∧ x = r * cos u ∧ y = r * sin u := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = r := congrArg sqrt (by rw [Complex.normSq_mk, ← sq, ← sq, h])
  refine ⟨Complex.arg ⟨x, y⟩, fun hp => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hp)), ?_⟩
  rw [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact ⟨rfl, rfl⟩

lemma T_param {p : E4} (h : p ∈ T) : ∃ a b, p = Y a b (0, 0) := by
  obtain ⟨a, -, ha, ha'⟩ := polar h.1
  obtain ⟨b, -, hb, hb'⟩ := polar h.2
  refine ⟨a, b, ?_⟩
  ext i
  fin_cases i <;> simp [Y, *]

noncomputable def Z (a b : ℝ) (y : E4) : ℝ × ℝ :=
  (arcsin ((-sin a * y 0 + cos a * y 1) / r), arcsin ((-sin b * y 2 + cos b * y 3) / r))

lemma contZ (a b : ℝ) : Continuous (Z a b) := by
  unfold Z; fun_prop

lemma ang (a u : ℝ) : (-sin a * (r * cos (a + u)) + cos a * (r * sin (a + u))) / r = sin u := by
  rw [div_eq_iff r_pos.ne', cos_add, sin_add]
  linear_combination (r * sin u) * sin_sq_add_cos_sq a

lemma ang' (a u : ℝ) : cos a * (r * cos (a + u)) + sin a * (r * sin (a + u)) = r * cos u := by
  rw [cos_add, sin_add]
  linear_combination (r * cos u) * sin_sq_add_cos_sq a

lemma ZY (a b : ℝ) (x : ℝ × ℝ) (hx : x ∈ I ×ˢ I) : Z a b (Y a b x) = x :=
  Prod.ext ((congrArg arcsin (ang a x.1)).trans (arcsin_sin hx.1.1.le hx.1.2.le))
    ((congrArg arcsin (ang b x.2)).trans (arcsin_sin hx.2.1.le hx.2.2.le))

lemma half {a x y : ℝ} (h : x ^ 2 + y ^ 2 = 1 / 2) (hp : 0 < cos a * x + sin a * y) :
    ∃ u ∈ I, x = r * cos (a + u) ∧ y = r * sin (a + u) := by
  have hsc := sin_sq_add_cos_sq a
  obtain ⟨u, hu, ec, es⟩ := polar (x := cos a * x + sin a * y) (y := cos a * y - sin a * x)
    (by linear_combination (x ^ 2 + y ^ 2) * hsc + h)
  refine ⟨u, hu hp, ?_, ?_⟩
  · rw [cos_add]
    linear_combination (-x) * hsc + cos a * ec - sin a * es
  · rw [sin_add]
    linear_combination (-y) * hsc + sin a * ec + cos a * es

lemma isParam (a b : ℝ) : IsLocalParam T (I ×ˢ I) (Y a b) where
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  smooth := (smoothY a b).contDiffOn
  regular x _ := by
    rw [duY, dvY, LinearIndependent.pair_iff]
    intro s t h
    have : s ^ 2 + t ^ 2 = 0 := by
      have := congrArg (fun v : E4 => ‖v‖ ^ 2) h
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at this
      linear_combination 2 * this - 2 * s ^ 2 * key (a + x.1) - 2 * t ^ 2 * key (b + x.2)
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  embedding := .of_comp ((smoothY a b).continuous.comp continuous_subtype_val) (contZ a b) (by
    convert Topology.IsEmbedding.subtypeVal
    exact funext fun x => ZY a b x.1 x.2)
  image := by
    refine ⟨{y | 0 < cos a * y 0 + sin a * y 1 ∧ 0 < cos b * y 2 + sin b * y 3}, ?_,
      Set.ext fun y => ⟨?_, ?_⟩⟩
    · refine (isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_) <;> fun_prop
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Y_mem a b x, (mul_pos r_pos (cos_pos_of_mem_Ioo hx.1)).trans_eq (ang' a x.1).symm,
        (mul_pos r_pos (cos_pos_of_mem_Ioo hx.2)).trans_eq (ang' b x.2).symm⟩
    · rintro ⟨hT, h1, h2⟩
      obtain ⟨u, hu, e0, e1⟩ := half hT.1 h1
      obtain ⟨v, hv, e2, e3⟩ := half hT.2 h2
      refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Y, *]

lemma T_sub : T ⊆ Metric.sphere (0 : E4) 1 := fun x hx => by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  linarith [hx.1, hx.2]

lemma T_surface : IsClosedMinimalSurface T where
  subset_sphere := T_sub
  compact := (isCompact_sphere (0 : E4) 1).of_isClosed_subset
    (by refine (isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_) <;> fun_prop) T_sub
  connected := by
    have : T = Set.range (Y 0 0) := by
      refine Set.Subset.antisymm (fun p h => ?_) (Set.range_subset_iff.2 (Y_mem 0 0))
      obtain ⟨a, b, rfl⟩ := T_param h
      exact ⟨(a, b), by simp [Y]⟩
    rw [this]
    exact isConnected_range (smoothY 0 0).continuous
  param p hp := by
    obtain ⟨a, b, rfl⟩ := T_param hp
    have h : (0 : ℝ) ∈ I := by constructor <;> linarith [pi_pos]
    exact ⟨_, _, isParam a b, ⟨(0, 0), ⟨h, h⟩, rfl⟩, fun x _ => zmc a b x⟩

noncomputable def N : E4 := !₂[0, 1, 0, -1]

lemma N_ne : N ≠ 0 := fun h => by simpa [N] using congrArg (fun v : E4 => v 1) h

lemma mem_P (x : E4) : x ∈ (ℝ ∙ N)ᗮ ↔ x 1 = x 3 := by
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right, N, PiLp.inner_apply, Fin.sum_univ_four,
    add_neg_eq_zero]

lemma pair_deriv {c : ℝ → E4} {v : E4} (hd : HasDerivAt c v 0) (i j : Fin 4)
    (h : ∀ᶠ t in nhds 0, c t i ^ 2 + c t j ^ 2 = 1 / 2) : c 0 i * v i + c 0 j * v j = 0 := by
  have k := fun i => (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (c 0) i).comp_hasDerivAt 0 hd
  have := (((k i).pow 2).add ((k j).pow 2)).unique
    ((hasDerivAt_const 0 (1 / 2 : ℝ)).congr_of_eventuallyEq h)
  simp at this
  linarith

end OMA.P_mo_446857_c2

open OMA.S_mo_446857_c2 OMA.P_mo_446857_c2 Real in
theorem OMA.solution : type_of% @OMA.S_mo_446857_c2.main := by
  have hr := r_pos
  refine ⟨T, (ℝ ∙ N)ᗮ, Y 0 0 (0, 0), Y 0 0 (π / 2, π / 2), T_surface, ?_, Y_mem _ _ _,
    ?_, Y_mem _ _ _, ?_, ?_, ?_, ?_⟩
  · have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton N_ne
  · simp [mem_P, Y]
  · simp [mem_P, Y]
  · intro h
    have := congrArg (fun v : E4 => v 0) h
    simp [Y, hr.ne'] at this
  · intro n hn
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hn
    obtain ⟨c, rfl⟩ := hn
    refine ⟨fun t => Y 0 0 (c / r * t, -(c / r * t)), .of_forall fun t => Y_mem _ _ _, by simp, ?_⟩
    have k := (hasDerivAt_id (0 : ℝ)).const_mul (c / r)
    refine (hasDerivAt_vec ((hc 0 _).comp 0 k) ((hs 0 _).comp 0 k) ((hc 0 _).comp 0 k.neg)
      ((hs 0 _).comp 0 k.neg)).congr_deriv ?_
    ext i
    fin_cases i <;> simp [N] <;> field_simp
  · rintro v ⟨c, hc, h0, hd⟩
    have a1 := pair_deriv hd 0 1 (hc.mono fun t h => h.1)
    have a2 := pair_deriv hd 2 3 (hc.mono fun t h => h.2)
    simp [h0, Y, hr.ne'] at a1 a2
    rw [mem_P, a1, a2]
