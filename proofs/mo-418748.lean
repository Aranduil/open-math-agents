import OMAStatements.S_mo_418748
import Mathlib

namespace OMA.Mo418748

open scoped ComplexOrder MatrixOrder
open Matrix MeasureTheory Set Filter Topology

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private lemma trace_diagonal_mul_conj {d : ℕ} (a b : Fin d → ℝ) (C : Mat d) :
    Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * C *
      Matrix.diagonal (fun k => (b k : ℂ)) * Cᴴ) =
      ((∑ i : Fin d, ∑ k : Fin d, a i * b k * ‖C i k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hnorm : C i k * star (C i k) = ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    (a i : ℂ) * C i k * (b k : ℂ) * star (C i k)
        = (a i : ℂ) * (b k : ℂ) * (C i k * star (C i k)) := by ring
    _ = (a i : ℂ) * (b k : ℂ) * ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
    _ = (a i : ℂ) * (b k : ℂ) * (‖C i k‖ : ℂ) ^ 2 := by push_cast; rfl

private lemma cfc_rpow_eq_spectral {d : ℕ} {A : Mat d} (hA : A.PosSemidef)
    (r : ℝ) :
    CFC.rpow A r =
      (hA.isHermitian.eigenvectorUnitary : Mat d) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Mat d) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

-- A common trace identity for the product and both quadratic terms.
private lemma spectral {d : ℕ} (U V : unitaryGroup (Fin d) ℂ) (a b : Fin d → ℝ)
    (W : Mat d) :
    Matrix.trace (Wᴴ * ((U : Mat d) * diagonal (fun i => (a i : ℂ)) * star (U : Mat d)) *
      W * ((V : Mat d) * diagonal (fun k => (b k : ℂ)) * star (V : Mat d))) =
      ((∑ i, ∑ k, a i * b k * ‖((star (U : Mat d) * W * (V : Mat d)) i k)‖^2 : ℝ) : ℂ) := by
  rw [← trace_diagonal_mul_conj a b]
  simp only [conjTranspose_mul,star_eq_conjTranspose,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Wᴴ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (U : Mat d)]
  simp only [Matrix.mul_assoc]

private lemma trace_rpow_mul_rpow {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (r s : ℝ) :
    Matrix.trace (CFC.rpow X r * CFC.rpow Y s) =
      ((∑ i : Fin d, ∑ k : Fin d,
          (hX.isHermitian.eigenvalues i ^ r) * (hY.isHermitian.eigenvalues k ^ s) *
          ‖((star (hX.isHermitian.eigenvectorUnitary : Mat d) *
            (hY.isHermitian.eigenvectorUnitary : Mat d)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cfc_rpow_eq_spectral hX r, cfc_rpow_eq_spectral hY s]
  simpa using spectral hX.isHermitian.eigenvectorUnitary hY.isHermitian.eigenvectorUnitary
    (fun i => hX.isHermitian.eigenvalues i ^ r) (fun k => hY.isHermitian.eigenvalues k ^ s) 1

private lemma trace_posSemidef_mul_im {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (Matrix.trace (X * Y)).im = 0 := by
  have h := trace_rpow_mul_rpow hX hY 1 1
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, CFC.rpow_one X hX.nonneg, CFC.rpow_one Y hY.nonneg] at h
  rw [h, Complex.ofReal_im]

private lemma trace_conj_mul_left {d : ℕ} {X : Mat d} (hX : X.PosSemidef)
    (V : unitaryGroup (Fin d) ℂ) (W : Mat d) :
    Matrix.trace (Wᴴ * X * W) =
      ((∑ i : Fin d, ∑ k : Fin d, hX.isHermitian.eigenvalues i *
          ‖((star (hX.isHermitian.eigenvectorUnitary : Mat d) * W *
            (V : Mat d)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  have h := spectral hX.isHermitian.eigenvectorUnitary V hX.isHermitian.eigenvalues (fun _ => 1) W
  have e := cfc_rpow_eq_spectral hX 1
  rw [CFC.rpow_eq_pow,CFC.rpow_one X hX.nonneg] at e
  simp only [Real.rpow_one] at e
  rw [← e] at h
  simpa only [Complex.ofReal_one,diagonal_one,Matrix.mul_one,V.2.2,mul_one] using h

private lemma trace_conj_mul_right {d : ℕ} {Y : Mat d} (hY : Y.PosSemidef)
    (U : unitaryGroup (Fin d) ℂ) (Z : Mat d) :
    Matrix.trace (Zᴴ * Z * Y) =
      ((∑ i : Fin d, ∑ k : Fin d, hY.isHermitian.eigenvalues k *
          ‖((star (U : Mat d) * Z *
            (hY.isHermitian.eigenvectorUnitary : Mat d)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  have h := spectral U hY.isHermitian.eigenvectorUnitary (fun _ => 1) hY.isHermitian.eigenvalues Z
  have e := cfc_rpow_eq_spectral hY 1
  rw [CFC.rpow_eq_pow,CFC.rpow_one Y hY.nonneg] at e
  simp only [Real.rpow_one] at e
  rw [← e] at h
  simpa only [Complex.ofReal_one,diagonal_one,Matrix.mul_one,U.2.2,one_mul] using h

-- The same completed square gives both the lower bound and its optimizer.
-- At a joint zero eigenvalue the whole expression vanishes.
private lemma gap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (c w : ℂ) :
    t⁻¹ * (x * ‖w‖ ^ 2) + y * ‖c - w‖ ^ 2 - x*y/(x+t*y)*‖c‖^2 =
      (x/t+y) * ‖w - ((t*y/(x+t*y) : ℝ) : ℂ)*c‖^2 := by
  by_cases h : x + t*y = 0
  · have hz : x = 0 := by nlinarith
    have : y = 0 := by nlinarith
    simp [hz,this]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  field_simp
  ring

private noncomputable def psum {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ k : Fin d,
    (hX.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues k /
      (hX.isHermitian.eigenvalues i + t * hY.isHermitian.eigenvalues k)) *
    ‖((star (hX.isHermitian.eigenvectorUnitary : Mat d) *
      (hY.isHermitian.eigenvectorUnitary : Mat d)) i k)‖ ^ 2

private lemma psum_le_quad {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {t : ℝ} (ht : 0 < t) (W : Mat d) :
    psum hX hY t ≤
      t⁻¹ * (Matrix.trace (Wᴴ * X * W)).re + (Matrix.trace ((1 - W)ᴴ * (1 - W) * Y)).re := by
  have h1 := trace_conj_mul_left hX hY.isHermitian.eigenvectorUnitary W
  have h2 := trace_conj_mul_right hY hX.isHermitian.eigenvectorUnitary (1 - W)
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  set U : Mat d := hX.isHermitian.eigenvectorUnitary.1
  set V : Mat d := hY.isHermitian.eigenvectorUnitary.1
  have hsub : (star U * (1 - W) * V) i k = (star U * V) i k - (star U * W * V) i k := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  rw [← sub_nonneg,gap (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k) ht]
  exact mul_nonneg (add_nonneg (div_nonneg (hX.eigenvalues_nonneg i) ht.le)
    (hY.eigenvalues_nonneg k)) (sq_nonneg _)

private lemma exists_psum_eq_quad {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ∃ W : Mat d,
      psum hX hY t =
        t⁻¹ * (Matrix.trace (Wᴴ * X * W)).re + (Matrix.trace ((1 - W)ᴴ * (1 - W) * Y)).re := by
  set U : Mat d := hX.isHermitian.eigenvectorUnitary.1
  set V : Mat d := hY.isHermitian.eigenvectorUnitary.1
  set C : Mat d := star U * V
  set Wt : Mat d :=
    Matrix.of fun i k =>
      ((t * hY.isHermitian.eigenvalues k /
        (hX.isHermitian.eigenvalues i + t * hY.isHermitian.eigenvalues k) : ℝ) : ℂ) * C i k
  refine ⟨U * Wt * star V, ?_⟩
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hWmul : star U * (U * Wt * star V) * V = Wt := by
    calc
      star U * (U * Wt * star V) * V
          = (star U * U) * Wt * (star V * V) := by simp only [Matrix.mul_assoc]
      _ = Wt := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have h1 := trace_conj_mul_left hX hY.isHermitian.eigenvectorUnitary (U * Wt * star V)
  have h2 := trace_conj_mul_right hY hX.isHermitian.eigenvectorUnitary (1 - U * Wt * star V)
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hsub : (star U * (1 - U * Wt * star V) * V) i k = C i k - Wt i k := by
    have : star U * (1 - U * Wt * star V) * V = C - Wt := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWmul]
    rw [this]; rfl
  rw [hsub, hWmul]
  symm
  rw [← sub_eq_zero,gap (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k) ht]
  simp [Wt,C]

private lemma sum_psum_le {d n : ℕ}
    {X Y : Fin n → Mat d}
    (hX : ∀ j, (X j).PosSemidef) (hY : ∀ j, (Y j).PosSemidef)
    (hSX : (∑ j, X j).PosSemidef) (hSY : (∑ j, Y j).PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin n, psum (hX j) (hY j) t ≤ psum hSX hSY t := by
  obtain ⟨W, hW⟩ := exists_psum_eq_quad hSX hSY ht
  rw [hW]
  have htrX : Matrix.trace (Wᴴ * (∑ j, X j) * W) = ∑ j, Matrix.trace (Wᴴ * X j * W) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  have htrY : Matrix.trace ((1 - W)ᴴ * (1 - W) * ∑ j, Y j) =
      ∑ j, Matrix.trace ((1 - W)ᴴ * (1 - W) * Y j) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [htrX, htrY, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => psum_le_quad (hX j) (hY j) ht W

private lemma integrable_and_integral_term {r x y : ℝ} (hr : r ∈ Ioo 0 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (r - 1) * (x * y / (x + t * y))) =
      x ^ r * y ^ (1 - r) * (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [Real.zero_rpow hr.1.ne']
  rcases hy.eq_or_lt with rfl|hy
  · simp [Real.zero_rpow (sub_pos.mpr hr.2).ne']
  have heq : EqOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y)))
      (fun t : ℝ => y * Real.rpowIntegrand₀₁ r t (x / y)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    have hxy : 0 ≤ x / y := by positivity
    rw [Real.rpowIntegrand₀₁_eq_pow_div hr ht0.le hxy]
    have hden : x + t * y ≠ 0 := by positivity
    have hden' : t + x / y ≠ 0 := by positivity
    field_simp
    ring
  have hint0 : IntegrableOn (fun t : ℝ => y * Real.rpowIntegrand₀₁ r t (x / y)) (Ioi 0) :=
    (Real.integrableOn_rpowIntegrand₀₁_Ioi hr (by positivity)).const_mul y
  have hint : IntegrableOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) :=
    hint0.congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hr (by positivity)]
  rw [Real.div_rpow hx.le hy.le]
  have hyr : y * (x ^ r / y ^ r) = x ^ r * y ^ (1 - r) := by
    rw [Real.rpow_sub hy, Real.rpow_one]
    ring
  rw [← mul_assoc, hyr]

private lemma integral_psum {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum hX hY t) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (r - 1) * psum hX hY t) =
      (Matrix.trace (CFC.rpow X r * CFC.rpow Y (1 - r))).re *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
  set U : Mat d := hX.isHermitian.eigenvectorUnitary.1
  set V : Mat d := hY.isHermitian.eigenvectorUnitary.1
  set lam := hX.isHermitian.eigenvalues
  set mu := hY.isHermitian.eigenvalues
  have hfun : (fun t : ℝ => t ^ (r - 1) * psum hX hY t) =
      fun t => ∑ i : Fin d, ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2 := by
    ext t
    simp only [psum, Finset.mul_sum, mul_assoc, U, V, lam, mu]
  rw [hfun]
  have hint_ik : ∀ i k : Fin d,
      IntegrableOn (fun t : ℝ => (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) *
        ‖((star U * V) i k)‖ ^ 2) (Ioi 0) := by
    intro i k
    exact (integrable_and_integral_term hr (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k)).1.mul_const _
  have hint_i : ∀ i : Fin d,
      IntegrableOn (fun t : ℝ => ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2) (Ioi 0) := by
    intro i
    exact integrable_finsetSum _ fun k _ => hint_ik i k
  refine ⟨integrable_finsetSum _ fun i _ => hint_i i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint_i i]
  have hsum : ∑ i : Fin d, ∫ t in Ioi 0, ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2 =
      (∑ i : Fin d, ∑ k : Fin d,
        lam i ^ r * mu k ^ (1 - r) * ‖((star U * V) i k)‖ ^ 2) *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => hint_ik i k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const,
      (integrable_and_integral_term hr (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k)).2]
    ring
  rw [hsum, trace_rpow_mul_rpow hX hY r (1 - r), Complex.ofReal_re]

private lemma superadd_posSemidef {d n : ℕ}
    {X Y : Fin n → Mat d}
    (hX : ∀ j, (X j).PosSemidef) (hY : ∀ j, (Y j).PosSemidef)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re ≤
      (Matrix.trace (CFC.rpow (∑ j, X j) r * CFC.rpow (∑ j, Y j) (1 - r))).re := by
  have hSX : (∑ j, X j).PosSemidef :=
    Matrix.LE.le.posSemidef (Finset.sum_nonneg fun j _ => (hX j).nonneg)
  have hSY : (∑ j, Y j).PosSemidef :=
    Matrix.LE.le.posSemidef (Finset.sum_nonneg fun j _ => (hY j).nonneg)
  have hCr_pos : 0 < ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1 := by
    have hle := Real.le_integral_rpowIntegrand₀₁_one hr
    have hpos : 0 < -1 / (2 * (r - 1)) := by
      have : 2 * (r - 1) < 0 := by linarith [hr.2]
      exact div_pos_of_neg_of_neg (by norm_num) this
    linarith
  have h1 : ∀ j, IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum (hX j) (hY j) t) (Ioi 0) :=
    fun j => (integral_psum (hX j) (hY j) hr).1
  have h2 : IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum hSX hSY t) (Ioi 0) :=
    (integral_psum hSX hSY hr).1
  have hmono : (∫ t in Ioi 0, ∑ j : Fin n, t ^ (r - 1) * psum (hX j) (hY j) t) ≤
      ∫ t in Ioi 0, t ^ (r - 1) * psum hSX hSY t := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun j _ => h1 j) h2 measurableSet_Ioi ?_
    intro t ht
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_psum_le hX hY hSX hSY ht) (Real.rpow_nonneg (le_of_lt ht) _)
  rw [integral_finsetSum _ fun j _ => h1 j] at hmono
  have hlhs : ∑ j : Fin n, ∫ t in Ioi 0, t ^ (r - 1) * psum (hX j) (hY j) t =
      (∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re) *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (integral_psum (hX j) (hY j) hr).2
  rw [hlhs, (integral_psum hSX hSY hr).2] at hmono
  exact le_of_mul_le_mul_right hmono hCr_pos

private lemma cfc_rpow_rpow_inv {d : ℕ} {A : Mat d}
    (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    CFC.rpow (CFC.rpow A p) (1 / p) = A := by
  rw [CFC.rpow_eq_pow,CFC.rpow_eq_pow,CFC.rpow_rpow_of_exponent_nonneg A _ _
    hp.le (by positivity) hA.nonneg,mul_one_div_cancel hp.ne',CFC.rpow_one A hA.nonneg]

end OMA.Mo418748

open scoped ComplexOrder MatrixOrder
open OMA.Mo418748 in
theorem OMA.solution : type_of% @OMA.S_mo_418748.main := by
  intro d n p q hp hq hpq A B hA hB
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 1 / p ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hp0]
    exact hp
  have h1r : 1 - 1 / p = 1 / q := by linarith
  let X : Fin n → Mat d := fun j => CFC.rpow (A j) p
  let Y : Fin n → Mat d := fun j => CFC.rpow (B j) q
  have hX : ∀ j, (X j).PosSemidef := fun j => Matrix.LE.le.posSemidef CFC.rpow_nonneg
  have hY : ∀ j, (Y j).PosSemidef := fun j => Matrix.LE.le.posSemidef CFC.rpow_nonneg
  have hXr : ∀ j, CFC.rpow (X j) (1 / p) = A j := fun j => OMA.Mo418748.cfc_rpow_rpow_inv (hA j) hp0
  have hYq : ∀ j, CFC.rpow (Y j) (1 - 1 / p) = B j := fun j => by
    rw [h1r]
    exact OMA.Mo418748.cfc_rpow_rpow_inv (hB j) hq0
  have hre : (Matrix.trace (∑ j, A j * B j)).re ≤
      (Matrix.trace (CFC.rpow (∑ j, X j) (1 / p) * CFC.rpow (∑ j, Y j) (1 / q))).re := by
    rw [Matrix.trace_sum, Complex.re_sum, ← h1r]
    have hsup := OMA.Mo418748.superadd_posSemidef hX hY hr
    simpa only [hXr, hYq] using hsup
  have himL : (Matrix.trace (∑ j, A j * B j)).im = 0 := by
    rw [Matrix.trace_sum, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => OMA.Mo418748.trace_posSemidef_mul_im (hA j) (hB j)
  have himR : (Matrix.trace (CFC.rpow (∑ j, X j) (1 / p) * CFC.rpow (∑ j, Y j) (1 / q))).im = 0 :=
    OMA.Mo418748.trace_posSemidef_mul_im (Matrix.LE.le.posSemidef CFC.rpow_nonneg)
      (Matrix.LE.le.posSemidef CFC.rpow_nonneg)
  exact Complex.le_def.mpr ⟨hre, by rw [himL, himR]⟩
