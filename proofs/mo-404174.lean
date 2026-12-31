import OMAStatements.S_mo_404174

open OMA.S_mo_404174 Complex
namespace InvariantForms
noncomputable section

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Form := LinearMap.BilinForm ℝ M

private def U : M := !![I, 0; 0, -I]
private def V : M := !![0, 1; -1, 0]
private def W : M := !![0, I; I, 0]

-- The unit quaternion (1 + i + j + k)/2 cycles the three directions.
private def R : M :=
  !![(1 + I) / 2, (1 + I) / 2; (-1 + I) / 2, (1 - I) / 2]

private theorem hu : IsSu2 U := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  · simp [U, Matrix.trace, Fin.sum_univ_two]

private theorem hv : IsSu2 V := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  · simp [V, Matrix.trace, Fin.sum_univ_two]

private theorem hw : IsSu2 W := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  · simp [W, Matrix.trace, Fin.sum_univ_two]

private theorem unitU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  · simp [U, Matrix.det_fin_two]

private theorem unitR : R ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [map_ofNat, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.star_eq_conjTranspose,
        Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · apply Complex.ext <;> norm_num [R, Matrix.det_fin_two, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]

private theorem actUU : U * U * star U = U := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose]

private theorem actUV : U * V * star U = -V := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose]

private theorem actRU : R * U * star R = V := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [map_ofNat, R, U, V, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem actRV : R * V * star R = W := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [map_ofNat, R, V, W, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem actRW : R * W * star R = U := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [map_ofNat, R, W, U, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private def metric (k : ℝ) : Form where
  toFun X := {
    toFun := fun Y => -(X * Y).trace.re + k * (X 0 0).im * (Y 0 0).im
    map_add' := by
      intro Y Z
      simp [mul_add]
      ring
    map_smul' := by
      intro t Y
      simp [Complex.real_smul]
      ring }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    simp [add_mul]
    ring
  map_smul' := by
    intro t X
    apply LinearMap.ext
    intro Y
    simp [Complex.real_smul]
    ring

private theorem metric_apply (k : ℝ) (X Y : M) :
    metric k X Y = -(X * Y).trace.re + k * (X 0 0).im * (Y 0 0).im := rfl

private theorem coords (X : M) (h : IsSu2 X) :
    ∃ a b c : ℝ, X = a • U + b • V + c • W := by
  refine ⟨(X 0 0).im, (X 0 1).re, (X 0 1).im, ?_⟩
  have d := congrArg re (congrFun (congrFun h.1 0) 0)
  have e := congrFun (congrFun h.1 0) 1
  have f := congrArg re e
  have g := congrArg im e
  have t := congrArg re h.2
  have u := congrArg im h.2
  simp [Matrix.trace, Fin.sum_univ_two] at d f g t u
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [U, V, W, Complex.real_smul] <;> linarith

private theorem value (a b c x y z : ℝ) :
    -((a • U + b • V + c • W) * (x • U + y • V + z • W)).trace.re =
      2 * (a * x + b * y + c * z) := by
  simp [Matrix.trace, Fin.sum_univ_two, U, V, W, Complex.real_smul]
  ring

private theorem inner_metric (k : ℝ) (hk : 0 ≤ k) : IsInner (metric k) := by
  constructor
  · intro X Y
    rw [metric_apply, metric_apply, Matrix.trace_mul_comm]
    ring
  intro X h hn
  have pos : 0 < -(X * X).trace.re := by
    obtain ⟨a, b, c, rfl⟩ := coords X h
    rw [value]
    have hsum : 0 < a * a + b * b + c * c := by
      by_contra! he
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg c]
      exact hn (by simp [ha, hb, hc])
    exact mul_pos (by norm_num) hsum
  rw [metric_apply, mul_assoc]
  exact add_pos_of_pos_of_nonneg pos (mul_nonneg hk (mul_self_nonneg _))

private theorem invariant : AdInv (metric 0) := by
  intro g hg X Y _ _
  have hg' := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hg).1
  have h : g * X * star g * (g * Y * star g) = g * (X * Y) * star g := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (g * X) (star g), hg', mul_one, mul_assoc g X]
  simp only [metric_apply, zero_mul, add_zero, h, Matrix.trace_mul_cycle g (X * Y) (star g),
    hg', one_mul]

private theorem not_invariant : ¬ AdInv (metric 1) := by
  intro h
  have he := h R unitR U U hu hu
  rw [actRU, metric_apply, metric_apply] at he
  norm_num [V, U, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] at he

private theorem classify (B : Form) (h : IsInner B) (hi : AdInv B) :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu2 X → IsSu2 Y → B X Y = c * (-(X * Y).trace.re) := by
  have nu : U ≠ 0 := by
    intro he
    have := congrFun (congrFun he 0) 0
    simp [U] at this
  have uv : B U V = 0 := by
    have he := hi U unitU U V hu hv
    rw [actUU, actUV, map_neg] at he
    linarith
  have vw := hi R unitR U V hu hv
  rw [actRU, actRV, uv] at vw
  have wu := hi R unitR V W hv hw
  rw [actRV, actRW, vw] at wu
  have vu := (h.1 V U).trans uv
  have wv := (h.1 W V).trans vw
  have uw := (h.1 U W).trans wu
  have vv := hi R unitR U U hu hu
  rw [actRU] at vv
  have ww := hi R unitR V V hv hv
  rw [actRV, vv] at ww
  refine ⟨B U U / 2, half_pos (h.2 U hu nu), ?_⟩
  intro X Y hx hy
  obtain ⟨a, b, c, rfl⟩ := coords X hx
  obtain ⟨x, y, z, rfl⟩ := coords Y hy
  rw [value]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    uv, vu, vw, wv, wu, uw, vv, ww]
  ring

end
end InvariantForms

open InvariantForms

theorem OMA.solution : type_of% @OMA.S_mo_404174.main :=
  ⟨⟨metric 1, inner_metric 1 zero_le_one, not_invariant⟩,
   ⟨metric 0, inner_metric 0 le_rfl, invariant⟩, classify⟩
