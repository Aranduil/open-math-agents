import OMAStatements.S_mo_496006_c2
import Mathlib
namespace OMA.P_mo_496006_c2
open Matrix Finset
open scoped Real

private noncomputable def sc (i : ℕ) : ℝ := if i = 0 then 1 else √2
private noncomputable def cM (m : ℕ) (r : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => (sc i / √(2 * m + 1)) * (sc j * Real.cos (2 * i * j * (r * π / (2 * m + 1))))
private noncomputable def sM (m : ℕ) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (-1) ^ (i.val + 1) * ((-1) ^ (j.val + 1) * -(2 / √(2 * m + 1)) *
    Real.sin (2 * (i + 1) * (j + 1) * (r * π / (2 * m + 1))))
private noncomputable def gm (m : ℕ) (r : ℝ) : ℝ := (cM m r).det * (sM m r).det

private lemma sc_zero : sc 0 = 1 := by simp [sc]
private lemma sc_succ (i : ℕ) : sc (i + 1) = √2 := by simp [sc]
private lemma sc_sq (i : ℕ) : sc (i + 1) * sc (i + 1) = 2 := by
  rw [sc_succ]; exact Real.mul_self_sqrt (by norm_num)
private lemma sc_pos (i : ℕ) : 0 < sc i := by unfold sc; split_ifs <;> positivity
private lemma npos (m : ℕ) : (0 : ℝ) < 2 * m + 1 := by positivity
private lemma sqn (m : ℕ) : √(2 * (m : ℝ) + 1) * √(2 * m + 1) = 2 * m + 1 :=
  Real.mul_self_sqrt (npos m).le

private noncomputable def K (m : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ j : Fin m, Real.cos (2 * ((j : ℝ) + 1) * x)

private lemma K_mul_sin (m : ℕ) (x : ℝ) : K m x * Real.sin x = Real.sin ((2 * m + 1) * x) := by
  unfold K
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.cos (2 * ((j : ℝ) + 1) * x)) m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * x = 2 * ((m : ℝ) + 1) * x + x := by push_cast; ring
    have e2 : (2 * (m : ℝ) + 1) * x = 2 * ((m : ℝ) + 1) * x - x := by ring
    rw [e2, Real.sin_sub] at ih
    rw [e1, Real.sin_add]
    linear_combination ih

private lemma psd_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det ^ 2 ≤ Real.exp ((∑ i, ∑ j, M i j ^ 2) - N) ∧
    (M.det ^ 2 = Real.exp ((∑ i, ∑ j, M i j ^ 2) - N) → M * Mᵀ = 1) := by
  have hP : (M * Mᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M
  have hH := hP.isHermitian
  have hdet : M.det ^ 2 = ∏ i, hH.eigenvalues i := by
    have := hH.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    simpa [sq] using this
  have htr : ∑ i, ∑ j, M i j ^ 2 = ∑ i, hH.eigenvalues i := by
    have := hH.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, Matrix.mul_apply, sq] using this
  have hexp : Real.exp ((∑ i, ∑ j, M i j ^ 2) - N) = ∏ i, Real.exp (hH.eigenvalues i - 1) := by
    rw [htr, ← Real.exp_sum]; simp [Finset.sum_sub_distrib]
  have h0 := fun i => hP.eigenvalues_nonneg i
  have h1 : ∀ i, hH.eigenvalues i ≤ Real.exp (hH.eigenvalues i - 1) := fun i => by
    linarith [Real.add_one_le_exp (hH.eigenvalues i - 1)]
  rw [hdet, hexp]
  refine ⟨Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => h1 i), fun h => ?_⟩
  have h2 : ∀ i, hH.eigenvalues i = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hpos : ∀ i ∈ Finset.univ, 0 < hH.eigenvalues i := by
      intro j _
      refine lt_of_le_of_ne (h0 j) fun hz => ?_
      have h3 : ∏ i, hH.eigenvalues i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz.symm
      rw [h] at h3
      exact (Finset.prod_pos fun i _ => Real.exp_pos _).ne' h3
    exact absurd h (Finset.prod_lt_prod hpos (fun i _ => h1 i) ⟨i, Finset.mem_univ i, by
      have := Real.add_one_lt_exp (sub_ne_zero.2 hi); linarith⟩).ne
  have h4 := hH.spectral_theorem
  have e : hH.eigenvalues = fun _ => 1 := funext h2
  rw [h4, e]
  have : (diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ fun _ : Fin N => (1 : ℝ))) = 1 := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [this, map_one]

private lemma total (m : ℕ) (r : ℝ) :
    (∑ i, ∑ j, cM m r i j ^ 2) + ∑ i, ∑ j, sM m r i j ^ 2 = 2 * m + 1 := by
  have hn := npos m
  have hs : √(2 * (m : ℝ) + 1) ^ 2 = 2 * m + 1 := Real.sq_sqrt hn.le
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h00 : cM m r 0 0 ^ 2 = 1 / (2 * m + 1) := by
    simp [cM, sc, div_pow, hs]
  have h01 : ∀ j : Fin m, cM m r 0 j.succ ^ 2 = 2 / (2 * m + 1) := by
    intro j; simp [cM, sc, div_pow, mul_pow, hs, h2]; ring
  have h10 : ∀ i : Fin m, cM m r i.succ 0 ^ 2 = 2 / (2 * m + 1) := by
    intro j; simp [cM, sc, div_pow, hs, h2]
  have h11 : ∀ i j : Fin m, cM m r i.succ j.succ ^ 2 + sM m r i j ^ 2 = 4 / (2 * m + 1) := by
    intro i j
    have hc := Real.sin_sq_add_cos_sq (2 * ((i : ℝ) + 1) * (j + 1) * (r * π / (2 * m + 1)))
    have e1 : ((-1 : ℝ) ^ (i.val + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have e2 : ((-1 : ℝ) ^ (j.val + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [cM, sM, Fin.val_succ, sc_succ, mul_pow, div_pow, neg_sq, hs, h2, e1, e2]
    push_cast
    linear_combination (4 / (2 * (m : ℝ) + 1)) * hc
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h00]
  simp_rw [h01, Fin.sum_univ_succ, h10]
  rw [Finset.sum_add_distrib]
  have : (∑ i : Fin m, ∑ j : Fin m, cM m r i.succ j.succ ^ 2) + ∑ i, ∑ j, sM m r i j ^ 2
      = m * (m * (4 / (2 * m + 1))) := by
    simp_rw [← Finset.sum_add_distrib, h11]; simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (1 : ℝ) / (2 * m + 1) + m * (2 / (2 * m + 1)) + m * (2 / (2 * m + 1))
      + m * (m * (4 / (2 * m + 1))) = 2 * m + 1 := by field_simp; ring
  linarith

private lemma gm_bound (m : ℕ) (r : ℝ) :
    gm m r ^ 2 ≤ 1 ∧ (gm m r ^ 2 = 1 → cM m r * (cM m r)ᵀ = 1) := by
  obtain ⟨a1, a2⟩ := psd_bound (cM m r)
  obtain ⟨b1, b2⟩ := psd_bound (sM m r)
  have ht := total m r
  set a := Real.exp ((∑ i, ∑ j, cM m r i j ^ 2) - ((m + 1 : ℕ) : ℝ)) with ha
  set b := Real.exp ((∑ i, ∑ j, sM m r i j ^ 2) - (m : ℝ)) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; linarith
  have ap : 0 < a := Real.exp_pos _
  have bp : 0 < b := Real.exp_pos _
  have x0 := sq_nonneg (cM m r).det
  have y0 := sq_nonneg (sM m r).det
  have hg : gm m r ^ 2 = (cM m r).det ^ 2 * (sM m r).det ^ 2 := by simp [gm, mul_pow]
  rw [hg]
  refine ⟨by rw [← hab]; exact mul_le_mul a1 b1 y0 ap.le, fun h => a2 ?_⟩
  refine le_antisymm a1 (not_lt.1 fun hlt => ?_)
  have : (cM m r).det ^ 2 * (sM m r).det ^ 2 < a * b :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left b1 x0) (mul_lt_mul_of_pos_right hlt bp)
  linarith

private lemma gm_eq_int (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (h : gm m r ^ 2 = 1) :
    ∃ k : ℤ, r = k := by
  have h1 := (gm_bound m r).2 h
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have h2 := congrFun (congrFun h1 0) (Fin.succ 0)
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero 0).symm] at h2
  set M := l + 1 with hM
  have hq := sqn M
  have hsq : √(2 * (M : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (npos M)).ne'
  have hK : K M (r * π / (2 * M + 1)) = 0 := by
    rw [Fin.sum_univ_succ] at h2
    have e : ∀ j : Fin M, cM M r 0 j.succ * (cM M r)ᵀ j.succ (Fin.succ 0) =
        √2 / (2 * M + 1) * (2 * Real.cos (2 * ((j : ℝ) + 1) * (r * π / (2 * M + 1)))) := by
      intro j
      simp only [cM, Matrix.transpose_apply, Fin.val_succ, Fin.val_zero, sc_zero, sc_succ]
      have h22 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [← hq]
      field_simp
      simp
      ring_nf
    have e0 : cM M r 0 0 * (cM M r)ᵀ 0 (Fin.succ 0) = √2 / (2 * M + 1) := by
      simp only [cM, Matrix.transpose_apply, Fin.val_succ, Fin.val_zero, sc_zero, sc_succ]
      rw [← hq]
      field_simp
      simp
    rw [e0, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    have h3 : √2 / (2 * (M : ℝ) + 1) * K M (r * π / (2 * M + 1)) = 0 := by
      unfold K; linarith
    exact (mul_eq_zero.1 h3).resolve_left (div_pos (by positivity) (npos M)).ne'
  have h4 := K_mul_sin M (r * π / (2 * M + 1))
  rw [hK, zero_mul, mul_div_cancel₀ _ (npos M).ne'] at h4
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h4.symm
  exact ⟨k, (mul_right_cancel₀ Real.pi_ne_zero hk).symm⟩

private lemma det_scale {N : ℕ} (a b : Fin N → ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.det (fun i j => a i * (b j * M i j)) = (∏ i, a i) * ((∏ j, b j) * M.det) := by
  rw [← Matrix.det_mul_row b M, ← Matrix.det_mul_column a]
  rfl

private lemma det_poly_pos {N : ℕ} (v : Fin N → ℝ) (p : Fin N → Polynomial ℝ)
    (hd : ∀ i, (p i).natDegree = i) (hl : ∀ i, 0 < (p i).leadingCoeff) :
    ∃ c : ℝ, 0 < c ∧ Matrix.det (fun i j : Fin N => (p i).eval (v j)) =
      c * (Matrix.vandermonde v).det := by
  have h := Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p
    (fun i => (hd i).le)
  refine ⟨∏ i, (p i).leadingCoeff, Finset.prod_pos fun i _ => hl i, ?_⟩
  have e : Matrix.det (fun i j : Fin N => (p i).eval (v j)) =
      (Matrix.of fun i j : Fin N => (p j).eval (v i)).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [e, h, Matrix.det_mul, mul_comm]
  congr 1
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Polynomial.leadingCoeff, hd]
  · intro i j hij
    simp only [Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hij)

private lemma gm_one_pos (m : ℕ) : 0 < gm m 1 := by
  have hn := npos m
  have hq : 0 < √(2 * (m : ℝ) + 1) := Real.sqrt_pos.2 hn
  set θ : ℕ → ℝ := fun j => 2 * j * (1 * π / (2 * m + 1)) with hθ
  obtain ⟨c, hc, hA⟩ := det_poly_pos (fun j : Fin (m + 1) => Real.cos (θ j))
    (fun i => Polynomial.Chebyshev.T ℝ (i.val : ℤ)) (fun i => by simp)
    (fun i => by rw [Polynomial.Chebyshev.leadingCoeff_T]; positivity)
  obtain ⟨d, hd, hB⟩ := det_poly_pos (fun j : Fin m => Real.cos (θ (j + 1)))
    (fun i => Polynomial.Chebyshev.U ℝ (i.val : ℤ)) (fun i => by simp)
    (fun i => by rw [Polynomial.Chebyshev.leadingCoeff_U_natCast]; positivity)
  have eA : (cM m 1).det = (∏ i : Fin (m + 1), sc i / √(2 * m + 1)) *
      ((∏ j : Fin (m + 1), sc j) *
        Matrix.det (fun i j : Fin (m + 1) => (Polynomial.Chebyshev.T ℝ (i.val : ℤ)).eval
          (Real.cos (θ j)))) := by
    refine Eq.trans ?_ (det_scale (fun i : Fin (m + 1) => sc i / √(2 * m + 1))
      (fun j : Fin (m + 1) => sc j)
      (fun i j : Fin (m + 1) => (Polynomial.Chebyshev.T ℝ (i.val : ℤ)).eval (Real.cos (θ j))))
    congr 1; ext i j
    simp only [cM, Polynomial.Chebyshev.T_real_cos, hθ]
    congr 3; push_cast; ring
  have eB : (sM m 1).det = (∏ i : Fin m, (-1 : ℝ) ^ (i.val + 1)) *
      ((∏ j : Fin m, ((-1 : ℝ) ^ (j.val + 1) * -(2 / √(2 * m + 1)) * Real.sin (θ (j + 1)))) *
        Matrix.det (fun i j : Fin m => (Polynomial.Chebyshev.U ℝ (i.val : ℤ)).eval
          (Real.cos (θ (j + 1))))) := by
    refine Eq.trans ?_ (det_scale (fun i : Fin m => (-1 : ℝ) ^ (i.val + 1))
      (fun j : Fin m => (-1 : ℝ) ^ (j.val + 1) * -(2 / √(2 * m + 1)) * Real.sin (θ (j + 1)))
      (fun i j : Fin m => (Polynomial.Chebyshev.U ℝ (i.val : ℤ)).eval (Real.cos (θ (j + 1)))))
    congr 1; ext i j
    have h := Polynomial.Chebyshev.U_real_cos (θ (j + 1)) (i.val : ℤ)
    have e : 2 * ((i : ℝ) + 1) * (j + 1) * (1 * π / (2 * m + 1)) =
        (((i.val : ℤ) : ℝ) + 1) * θ (j + 1) := by simp only [hθ]; push_cast; ring
    simp only [sM]
    rw [e, ← h]; ring
  have hV : (Matrix.vandermonde fun j : Fin (m + 1) => Real.cos (θ j)).det =
      (∏ j : Fin m, (Real.cos (θ (j + 1)) - 1)) *
        (Matrix.vandermonde fun j : Fin m => Real.cos (θ (j + 1))).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [hθ]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_Ioi_succ]
      rfl
  have hrange : ∀ j : ℕ, j < m → 0 < θ (j + 1) ∧ θ (j + 1) < π := by
    intro j hj
    have hj' : ((j : ℝ) + 1) ≤ m := by exact_mod_cast hj
    refine ⟨by simp only [hθ]; positivity, ?_⟩
    simp only [hθ]
    rw [show 2 * ((j + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1)) =
      (2 * ((j : ℝ) + 1)) * π / (2 * m + 1) by push_cast; ring, div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  have hV0 : (Matrix.vandermonde fun j : Fin m => Real.cos (θ (j + 1))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    have h1 := hrange i i.2
    have h2 := hrange j j.2
    have h3 := Real.injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ hij
    simp only [hθ] at h3
    have hp : (1 * π / (2 * (m : ℝ) + 1)) ≠ 0 := by positivity
    have h4 := mul_right_cancel₀ hp h3
    ext
    have : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by linarith
    have := Nat.cast_injective this
    omega
  set V := (Matrix.vandermonde fun j : Fin m => Real.cos (θ (j + 1))).det
  unfold gm
  rw [eA, eB, hA, hB, hV]
  set E := ∏ i : Fin m, (-1 : ℝ) ^ (i.val + 1) with hE
  have hE2 : E * E = 1 := by
    rw [hE, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← mul_pow]; simp
  have hs : (∏ j : Fin m, ((-1 : ℝ) ^ (j.val + 1) * -(2 / √(2 * m + 1)) * Real.sin (θ (j + 1)))) =
      E * ∏ j : Fin m, (-(2 / √(2 * m + 1)) * Real.sin (θ (j + 1))) := by
    rw [hE, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hX : 0 < (∏ j : Fin m, (Real.cos (θ (j + 1)) - 1)) *
      ∏ j : Fin m, (-(2 / √(2 * m + 1)) * Real.sin (θ (j + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j _ => ?_
    have h1 := hrange j j.2
    have h2 := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
    have h3 : Real.cos (θ (j + 1)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.2.le h1.1
    have h4 : 0 < 2 / √(2 * (m : ℝ) + 1) := by positivity
    have := mul_pos (mul_pos (sub_pos.2 h3) h4) h2
    linarith
  have hP1 : 0 < ∏ i : Fin (m + 1), sc i / √(2 * (m : ℝ) + 1) :=
    Finset.prod_pos fun i _ => div_pos (sc_pos _) hq
  have hP2 : 0 < ∏ i : Fin (m + 1), sc i := Finset.prod_pos fun i _ => sc_pos _
  rw [hs]
  have hV2 : 0 < V * V := mul_self_pos.2 hV0
  have := mul_pos (mul_pos (mul_pos (mul_pos hP1 hP2) (mul_pos hc hd)) hX) hV2
  refine lt_of_lt_of_eq this ?_
  linear_combination (-(∏ i : Fin (m + 1), sc i / √(2 * (m : ℝ) + 1)) * (∏ i : Fin (m + 1), sc i) *
    (c * d) * ((∏ j : Fin m, (Real.cos (θ (j + 1)) - 1)) *
      ∏ j : Fin m, (-(2 / √(2 * m + 1)) * Real.sin (θ (j + 1)))) * (V * V)) * hE2

private lemma gm_gcd (m : ℕ) (k : ℤ) (h : Int.gcd k (2 * m + 1 : ℕ) ≠ 1) : gm m k = 0 := by
  have hn := npos m
  obtain ⟨a, ha⟩ : ((Int.gcd k (2 * m + 1 : ℕ) : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left ..
  obtain ⟨b, hb⟩ : Int.gcd k (2 * m + 1 : ℕ) ∣ 2 * m + 1 := by
    exact_mod_cast Int.gcd_dvd_right k ((2 * m + 1 : ℕ) : ℤ)
  set d := Int.gcd k (2 * m + 1 : ℕ)
  have hd0 : d ≠ 0 := by rintro h0; rw [h0] at hb; omega
  have hb0 : b ≠ 0 := by rintro h0; rw [h0] at hb; omega
  have hbm : b ≤ m := by nlinarith [show 2 ≤ d by omega]
  have e : (cM m k).det = (∏ i : Fin (m + 1), sc i / √(2 * m + 1)) * ((∏ j : Fin (m + 1), sc j) *
      Matrix.det (fun i j : Fin (m + 1) => Real.cos (2 * i * j * ((k : ℝ) * π / (2 * m + 1))))) :=
    det_scale (fun i : Fin (m + 1) => sc i / √(2 * m + 1)) (fun j : Fin (m + 1) => sc j)
      (fun i j : Fin (m + 1) => Real.cos (2 * i * j * ((k : ℝ) * π / (2 * m + 1))))
  have hz : Matrix.det (fun i j : Fin (m + 1) =>
      Real.cos (2 * i * j * ((k : ℝ) * π / (2 * m + 1)))) = 0 := by
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin (m + 1))) (j := (⟨b, by omega⟩ : Fin (m + 1)))
      (fun h0 => hb0 (by simpa using (congrArg Fin.val h0).symm)) ?_
    ext j
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero]
    have hbn : (2 * (m : ℝ) + 1) = d * b := by exact_mod_cast hb
    have hk : (k : ℝ) = d * a := by exact_mod_cast ha
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    rw [hbn, hk, show 2 * (b : ℝ) * (j : ℝ) * (d * a * π / (d * b)) = ((a * j : ℤ) : ℝ) * (2 * π) by
      push_cast; field_simp]
    exact (Real.cos_int_mul_two_pi _).symm
  unfold gm
  rw [e, hz]; simp

private lemma K_int (m : ℕ) (a : ℤ) (h : |a| < 2 * m + 1) :
    K m (a * π / (2 * m + 1)) = if a = 0 then (2 * (m : ℝ) + 1) else (0 : ℝ) := by
  have hn := npos m
  split_ifs with h0
  · subst h0; simp [K]; ring
  · have h1 := K_mul_sin m (a * π / (2 * m + 1))
    rw [mul_div_cancel₀ _ hn.ne', Real.sin_int_mul_pi] at h1
    refine (mul_eq_zero.1 h1).resolve_right fun h2 => ?_
    obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h2
    have h3 : (z : ℝ) * (2 * m + 1) = a := by
      field_simp at hz
      have := Real.pi_pos
      nlinarith
    have h4 : z * (2 * m + 1) = a := by exact_mod_cast h3
    have hz0 : z ≠ 0 := by rintro rfl; exact h0 (by simpa using h4.symm)
    have : 1 ≤ |z| := Int.one_le_abs hz0
    rw [← h4, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * m + 1)] at h
    nlinarith

private lemma gm_one_sq (m : ℕ) : gm m 1 ^ 2 = 1 := by
  have hn := npos m
  have hq := sqn m
  have hsq : √(2 * (m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  set w : ℝ := π / (2 * m + 1) with hw
  have hKw : ∀ a : ℤ, |a| < 2 * m + 1 → K m (a * w) = if a = 0 then (2 * (m : ℝ) + 1) else (0 : ℝ) := by
    intro a ha; rw [← K_int m a ha, hw, mul_div_assoc]
  have hA : cM m 1 * (cM m 1)ᵀ = 1 := by
    ext i i'
    have h1 := hKw ((i : ℤ) - i') (by rw [abs_lt]; omega)
    have h2 := hKw ((i : ℤ) + i') (by rw [abs_lt]; omega)
    have key : (cM m 1 * (cM m 1)ᵀ) i i' = sc i * sc i' / (2 * m + 1) *
        ((K m (((i : ℤ) - i' : ℤ) * w) + K m (((i : ℤ) + i' : ℤ) * w)) / 2) := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have e : ∀ j : Fin m, cM m 1 i j.succ * (cM m 1)ᵀ j.succ i' = sc i * sc i' / (2 * m + 1) *
          (Real.cos (2 * ((j : ℝ) + 1) * (((i : ℤ) - i' : ℤ) * w)) +
            Real.cos (2 * ((j : ℝ) + 1) * (((i : ℤ) + i' : ℤ) * w))) := by
        intro j
        simp only [cM, Matrix.transpose_apply, Fin.val_succ]
        rw [show 2 * ((j : ℝ) + 1) * (((i : ℤ) - i' : ℤ) * w) =
            2 * i * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1)) -
            2 * i' * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1)) by rw [hw]; push_cast; ring,
          show 2 * ((j : ℝ) + 1) * (((i : ℤ) + i' : ℤ) * w) =
            2 * i * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1)) +
            2 * i' * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1)) by rw [hw]; push_cast; ring,
          Real.cos_sub, Real.cos_add]
        have h3 := sc_sq j
        generalize Real.cos (2 * i * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1))) = x
        generalize Real.cos (2 * i' * ((j.val + 1 : ℕ) : ℝ) * (1 * π / (2 * m + 1))) = y
        rw [show sc i / √(2 * m + 1) * (sc (j.val + 1) * x) * (sc i' / √(2 * m + 1) * (sc (j.val + 1) * y))
          = sc i * sc i' / (√(2 * m + 1) * √(2 * m + 1)) * (sc (j.val + 1) * sc (j.val + 1)) * (x * y) by
            field_simp, h3, hq]
        ring
      have e0 : cM m 1 i 0 * (cM m 1)ᵀ 0 i' = sc i * sc i' / (2 * m + 1) := by
        simp only [cM, Matrix.transpose_apply, Fin.val_zero, sc_zero]
        rw [← hq]; simp; field_simp
      rw [e0, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Finset.sum_add_distrib]
      unfold K; ring
    rw [key, h1, h2, Matrix.one_apply]
    by_cases hii : i = i'
    · subst hii
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · simp [h0, sc_zero]; field_simp
      · obtain ⟨l, hl⟩ : ∃ l, i.val = l + 1 := ⟨i.val - 1, by omega⟩
        rw [hl, sc_sq]
        have : ¬ (((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) = 0) := by omega
        simp only [this, sub_self, if_true, if_false]
        field_simp; ring
    · have h3 : i.val ≠ i'.val := fun h => hii (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega), if_neg hii]; simp
  have hB : sM m 1 * (sM m 1)ᵀ = 1 := by
    ext i i'
    have h1 := hKw ((i : ℤ) - i') (by rw [abs_lt]; omega)
    have h2 := hKw ((i : ℤ) + i' + 2) (by rw [abs_lt]; omega)
    have key : (sM m 1 * (sM m 1)ᵀ) i i' = (-1) ^ (i.val + 1) * (-1) ^ (i'.val + 1) *
        (1 / (2 * m + 1)) * (K m (((i : ℤ) - i' : ℤ) * w) - K m (((i : ℤ) + i' + 2 : ℤ) * w)) := by
      rw [Matrix.mul_apply]
      have e : ∀ j : Fin m, sM m 1 i j * (sM m 1)ᵀ j i' =
          (-1) ^ (i.val + 1) * (-1) ^ (i'.val + 1) * (1 / (2 * m + 1)) * 2 *
          (Real.cos (2 * ((j : ℝ) + 1) * (((i : ℤ) - i' : ℤ) * w)) -
            Real.cos (2 * ((j : ℝ) + 1) * (((i : ℤ) + i' + 2 : ℤ) * w))) := by
        intro j
        simp only [sM, Matrix.transpose_apply]
        rw [show 2 * ((j : ℝ) + 1) * (((i : ℤ) - i' : ℤ) * w) =
            2 * (i + 1) * (j + 1) * (1 * π / (2 * m + 1)) -
            2 * (i' + 1) * (j + 1) * (1 * π / (2 * m + 1)) by rw [hw]; push_cast; ring,
          show 2 * ((j : ℝ) + 1) * (((i : ℤ) + i' + 2 : ℤ) * w) =
            2 * (i + 1) * (j + 1) * (1 * π / (2 * m + 1)) +
            2 * (i' + 1) * (j + 1) * (1 * π / (2 * m + 1)) by rw [hw]; push_cast; ring,
          Real.cos_sub, Real.cos_add]
        have h3 : (-1 : ℝ) ^ (j.val + 1) * (-1) ^ (j.val + 1) = 1 := by rw [← mul_pow]; simp
        generalize Real.sin (2 * (i + 1) * (j + 1) * (1 * π / (2 * m + 1))) = x
        generalize Real.sin (2 * (i' + 1) * (j + 1) * (1 * π / (2 * m + 1))) = y
        have h4 : (2 / √(2 * (m : ℝ) + 1)) * (2 / √(2 * m + 1)) = 4 / (2 * m + 1) := by
          rw [div_mul_div_comm, hq]; norm_num
        linear_combination ((-1) ^ (i.val + 1) * (-1) ^ (i'.val + 1) * (x * y) *
          ((2 / √(2 * (m : ℝ) + 1)) * (2 / √(2 * m + 1)))) * h3 +
          ((-1) ^ (i.val + 1) * (-1) ^ (i'.val + 1) * (x * y)) * h4
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Finset.sum_sub_distrib]
      unfold K; ring
    have h2z : ¬ ((i : ℤ) + i' + 2 = 0) := by omega
    rw [key, h1, h2, Matrix.one_apply, if_neg h2z]
    by_cases hii : i = i'
    · subst hii
      rw [← mul_pow]
      simp
      field_simp
    · have h3 : i.val ≠ i'.val := fun h => hii (Fin.ext h)
      have h4 : ¬ ((i : ℤ) - i' = 0) := by omega
      rw [if_neg h4, if_neg hii]; simp
  have a := congrArg Matrix.det hA
  have b := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at a b
  unfold gm
  linear_combination (sM m 1).det ^ 2 * a + b

private def tt (m : ℕ) (k : ℤ) (i : ℕ) : ℤ := ((k * (i + 1) : ℤ) : ZMod (2 * m + 1)).valMinAbs

private lemma tt_spec (m : ℕ) (k : ℤ) (i : ℕ) : ∃ z : ℤ, k * (i + 1) = tt m k i + (2 * m + 1) * z := by
  have h : ((tt m k i : ℤ) : ZMod (2 * m + 1)) = ((k * (i + 1) : ℤ) : ZMod (2 * m + 1)) :=
    ZMod.coe_valMinAbs _
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by push_cast at hz; linarith⟩

private lemma tt_le (m : ℕ) (k : ℤ) (i : ℕ) : (tt m k i).natAbs ≤ m := by
  have := ZMod.natAbs_valMinAbs_le ((k * (i + 1) : ℤ) : ZMod (2 * m + 1))
  unfold tt; omega

private lemma dvd_small {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) {a z : ℤ}
    (h : k * a = (2 * m + 1) * z) (ha : |a| < 2 * m + 1) : a = 0 := by
  have h1 : ((2 * m + 1 : ℕ) : ℤ) ∣ k * a := ⟨z, by push_cast; exact h⟩
  exact Int.eq_zero_of_abs_lt_dvd (hk.symm.dvd_of_dvd_mul_left h1) (by push_cast; exact ha)

private lemma tt_ne {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) (i : Fin m) :
    tt m k i ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := tt_spec m k i
  rw [h, zero_add] at hz
  have := dvd_small hk hz (by rw [abs_lt]; omega)
  omega

private def fo {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) (i : Fin m) : Fin m :=
  ⟨(tt m k i).natAbs - 1, by have := tt_le m k i; have := tt_ne hk i; omega⟩

private lemma fo_val {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) (i : Fin m) :
    (fo hk i).val + 1 = (tt m k i).natAbs := by
  have := tt_ne hk i
  simp only [fo]; omega

private lemma fo_inj {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) :
    Function.Injective (fo hk) := by
  intro i j hij
  have h1 := fo_val hk i
  rw [hij, fo_val hk j] at h1
  obtain ⟨z, hz⟩ := tt_spec m k i
  obtain ⟨y, hy⟩ := tt_spec m k j
  rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
  · have := dvd_small hk (a := (i : ℤ) - j) (z := z - y) (by rw [h] at hy; linear_combination hz - hy)
      (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  · have := dvd_small hk (a := (i : ℤ) + j + 2) (z := z + y)
      (by rw [h] at hy; linear_combination hz + hy) (by rw [abs_lt]; omega)
    omega

private noncomputable def fe {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fo hk) (Finite.injective_iff_bijective.1 (fo_inj hk))

private lemma sign_eis {m q : ℕ} (hq : Odd q) (hk : IsCoprime (q : ℤ) ((2 * m + 1 : ℕ) : ℤ))
    (i : Fin m) : (tt m q i).sign =
      (-1) ^ ((i.val + 1) * q / (2 * m + 1)) * ((-1) ^ (i.val + 1) * (-1) ^ ((fe hk i).val + 1)) := by
  have hv : (fe hk i).val + 1 = (tt m q i).natAbs := fo_val hk i
  rw [hv, ← pow_add, ← pow_add]
  obtain ⟨z, hz⟩ := tt_spec m q i
  have hle := tt_le m q i
  have hne := tt_ne hk i
  set t := tt m q i
  have hdm := Nat.div_add_mod ((i.val + 1) * q) (2 * m + 1)
  have hlt := Nat.mod_lt ((i.val + 1) * q) (show 0 < 2 * m + 1 by omega)
  set f := (i.val + 1) * q / (2 * m + 1)
  set ρ := (i.val + 1) * q % (2 * m + 1)
  have hdm' : (2 * (m : ℤ) + 1) * f + ρ = (i + 1) * q := by exact_mod_cast hdm
  have hw : (ρ : ℤ) - t = (2 * m + 1) * (z - f) := by linear_combination hdm' + hz
  obtain ⟨c, hc⟩ := hq
  have hz01 : z - f = 0 ∨ z - f = 1 := by
    have h1 : -1 < z - f := by
      by_contra hcon
      have : (2 * (m : ℤ) + 1) * (z - f) ≤ (2 * m + 1) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    have h2 : z - f < 2 := by
      by_contra hcon
      have : (2 * (m : ℤ) + 1) * 2 ≤ (2 * m + 1) * (z - f) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    omega
  have hpar : ((i : ℤ) + 1) * q = 2 * ((i + 1) * c) + (i + 1) := by rw [hc]; push_cast; ring
  have hfm : (2 * (m : ℤ) + 1) * f = 2 * (m * f) + f := by ring
  rw [hfm, hpar] at hdm'
  generalize ((i : ℤ) + 1) * c = A at hdm'
  generalize (m : ℤ) * f = B at hdm'
  rcases hz01 with h | h
  · rw [h, mul_zero] at hw
    rw [Int.sign_eq_one_of_pos (by omega), Even.neg_one_pow]
    rw [Nat.even_iff]; omega
  · rw [h, mul_one] at hw
    rw [Int.sign_eq_neg_one_of_neg (by omega), Odd.neg_one_pow]
    rw [Nat.odd_iff]; omega

private lemma prod_sign_nat {m q : ℕ} (hq : Odd q)
    (hk : IsCoprime (q : ℤ) ((2 * m + 1 : ℕ) : ℤ)) :
    ∏ i : Fin m, (tt m q i).sign =
      (-1) ^ ∑ x ∈ Finset.Ico 1 ((2 * m + 1) / 2).succ, x * q / (2 * m + 1) := by
  have h1 : ∏ i : Fin m, (-1 : ℤ) ^ ((fe hk i).val + 1) = ∏ i : Fin m, (-1 : ℤ) ^ (i.val + 1) :=
    Equiv.prod_comp (fe hk) fun i : Fin m => (-1 : ℤ) ^ (i.val + 1)
  rw [Finset.prod_congr rfl fun i _ => sign_eis hq hk i, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, h1, ← Finset.prod_mul_distrib (f := fun i : Fin m => (-1 : ℤ) ^ (i.val + 1)),
    Finset.prod_eq_one (f := fun i : Fin m => (-1 : ℤ) ^ (i.val + 1) * (-1) ^ (i.val + 1))
      (fun i _ => by rw [← mul_pow]; simp), mul_one, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range, show ((2 * m + 1) / 2).succ - 1 = m by omega,
    ← Fin.sum_univ_eq_sum_range (fun i => (1 + i) * q / (2 * m + 1)) m]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm 1 i.val]

private lemma gauss_jacobi {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) :
    ∏ i : Fin m, (tt m k i).sign = jacobiSym k (2 * m + 1) := by
  set n : ℕ := 2 * m + 1 with hn
  set a : ℤ := k + n * (n * (1 - k)) with ha
  have h4 : a = 1 + 4 * ((m ^ 2 + m) * (1 - k)) := by rw [ha, hn]; push_cast; ring
  have c1 : IsCoprime a 4 := by
    rw [h4]; exact (isCoprime_one_left).add_mul_left_left _
  have c2 : IsCoprime a (n : ℤ) := hk.add_mul_left_left _
  have hc : IsCoprime a ((4 * n : ℕ) : ℤ) := by push_cast; exact c1.mul_right c2
  obtain ⟨q, hqn, hqp, hqa⟩ := Nat.forall_exists_prime_gt_and_zmodEq (n + 2) (by omega) hc
  haveI := Fact.mk hqp
  have hqa' : (q : ℤ) ≡ a [ZMOD 4 * n] := by exact_mod_cast hqa
  have q4 : q % 4 = 1 := by
    have h1 : (q : ℤ) ≡ a [ZMOD 4] := hqa'.of_mul_right _
    have h2 : (q : ℤ) % 4 = 1 := by rw [h1, h4]; omega
    omega
  have qk : (q : ℤ) ≡ k [ZMOD n] := by
    have h1 : (q : ℤ) ≡ a [ZMOD n] := hqa'.of_mul_left _
    refine h1.trans ?_
    rw [ha]; exact (Int.modEq_iff_dvd.2 ⟨-(n * (1 - k)), by ring⟩)
  have hqk : ∀ i, tt m q i = tt m k i := by
    intro i
    unfold tt
    congr 1
    rw [ZMod.intCast_eq_intCast_iff]
    exact qk.mul_right _
  have hodd : Odd q := Nat.odd_iff.2 (by omega)
  have hcop : IsCoprime (q : ℤ) (n : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine hqp.coprime_iff_not_dvd.2 fun hd => ?_
    have := Nat.le_of_dvd (by omega) hd; omega
  have hn0 : (n : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hL := ZMod.sum_mul_div_add_sum_mul_div_eq_mul q n hn0
  have hE := ZMod.eisenstein_lemma (p := q) (by omega) (a := n) (by omega) hn0
  have hJ : jacobiSym k n = jacobiSym q n := jacobiSym.mod_left' qk.symm
  have hR : jacobiSym q n = jacobiSym n q :=
    jacobiSym.quadratic_reciprocity_one_mod_four q4 (by rw [Nat.odd_iff]; omega)
  rw [hJ, hR, ← jacobiSym.legendreSym.to_jacobiSym, hE,
    Finset.prod_congr rfl fun i _ => by rw [← hqk i], prod_sign_nat hodd hcop]
  have hev : Even (q / 2 * (n / 2)) := (Nat.even_iff.2 (by omega)).mul_right _
  rw [← hL] at hev
  have h5 := hev.neg_one_pow (α := ℤ)
  rw [pow_add] at h5
  rcases neg_one_pow_eq_or ℤ (∑ x ∈ Finset.Ico 1 (n / 2).succ, x * q / n) with h | h <;>
    rw [h] at h5 ⊢ <;> linarith

private lemma na_pos {b : ℤ} (h : 0 ≤ b) : (b : ℝ) = (b.natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]

private lemma na_neg {b : ℤ} (h : b ≤ 0) : (b : ℝ) = -(b.natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; push_cast; ring

private lemma ang_cos (m j : ℕ) {a b z : ℤ} (h : a = b + (2 * m + 1) * z) :
    Real.cos (2 * (a : ℝ) * j * (π / (2 * m + 1))) =
      Real.cos (2 * (b.natAbs : ℝ) * j * (π / (2 * m + 1))) := by
  have hn := (npos m).ne'
  rw [show 2 * (a : ℝ) * j * (π / (2 * m + 1)) =
    2 * (b : ℝ) * j * (π / (2 * m + 1)) + ((z * j : ℤ) : ℝ) * (2 * π) by
      rw [h]; push_cast; field_simp, Real.cos_add_int_mul_two_pi]
  rcases le_total 0 b with h1 | h1
  · rw [na_pos h1]
  · rw [na_neg h1, ← Real.cos_neg]; congr 1; ring

private lemma ang_sin (m j : ℕ) {a b z : ℤ} (h : a = b + (2 * m + 1) * z) (hb : b ≠ 0) :
    Real.sin (2 * (a : ℝ) * j * (π / (2 * m + 1))) =
      (b.sign : ℝ) * Real.sin (2 * (b.natAbs : ℝ) * j * (π / (2 * m + 1))) := by
  have hn := (npos m).ne'
  rw [show 2 * (a : ℝ) * j * (π / (2 * m + 1)) =
    2 * (b : ℝ) * j * (π / (2 * m + 1)) + ((z * j : ℤ) : ℝ) * (2 * π) by
      rw [h]; push_cast; field_simp, Real.sin_add_int_mul_two_pi]
  rcases lt_or_gt_of_ne hb with h0 | h0
  · rw [Int.sign_eq_neg_one_of_neg h0, na_neg h0.le]
    rw [show 2 * -(b.natAbs : ℝ) * j * (π / (2 * m + 1)) =
      -(2 * (b.natAbs : ℝ) * j * (π / (2 * m + 1))) by ring, Real.sin_neg]
    simp
  · rw [Int.sign_eq_one_of_pos h0, na_pos h0.le]
    simp

private lemma gm_perm {m : ℕ} {k : ℤ} (hk : IsCoprime k ((2 * m + 1 : ℕ) : ℤ)) :
    gm m k = ((∏ i : Fin m, (tt m k i).sign : ℤ) : ℝ) * gm m 1 := by
  set σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, fe hk) with hσ
  have hs : Equiv.Perm.sign σ = Equiv.Perm.sign (fe hk) := by simp [hσ]
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hσs : ∀ i : Fin m, σ i.succ = (fe hk i).succ := by intro i; simp [hσ]
  have hf : ∀ i : Fin m, (fe hk i).val + 1 = (tt m k i).natAbs := fo_val hk
  have hA : cM m k = (cM m 1).submatrix σ id := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hσ0, cM]
    · rw [Matrix.submatrix_apply, hσs]
      obtain ⟨z, hz⟩ := tt_spec m k i
      have h := ang_cos m j hz
      simp only [cM, Fin.val_succ, sc_succ, id]
      rw [hf]
      congr 2
      rw [show 2 * ((i.val + 1 : ℕ) : ℝ) * (j : ℝ) * ((k : ℝ) * π / (2 * m + 1)) =
        2 * ((k * (i + 1) : ℤ) : ℝ) * j * (π / (2 * m + 1)) by push_cast; ring, h, one_mul]
  have hB : sM m k = fun i j => ((-1) ^ (i.val + 1) * (-1) ^ ((fe hk i).val + 1) *
      ((tt m k i).sign : ℝ)) * (sM m 1).submatrix (fe hk) id i j := by
    ext i j
    obtain ⟨z, hz⟩ := tt_spec m k i
    have h := ang_sin m (j.val + 1) hz (tt_ne hk i)
    have h1 : (-1 : ℝ) ^ ((fe hk i).val + 1) * (-1) ^ ((fe hk i).val + 1) = 1 := by
      rw [← mul_pow]; simp
    have h2 : ((fe hk i).val : ℝ) + 1 = ((tt m k i).natAbs : ℝ) := by exact_mod_cast hf i
    simp only [sM, Matrix.submatrix_apply, id]
    rw [show 2 * ((i.val : ℝ) + 1) * ((j : ℝ) + 1) * ((k : ℝ) * π / (2 * m + 1)) =
        2 * ((k * (i + 1) : ℤ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * (π / (2 * m + 1)) by push_cast; ring,
      h, h2, one_mul]
    push_cast
    linear_combination (-((-1) ^ (i.val + 1) * ((tt m k i).sign : ℝ) *
      ((-1) ^ (j.val + 1) * -(2 / √(2 * m + 1)) *
        Real.sin (2 * ((tt m k i).natAbs : ℝ) * ((j.val : ℝ) + 1) * (π / (2 * m + 1)))))) * h1
  have hp : ∏ i : Fin m, ((-1 : ℝ) ^ (i.val + 1) * (-1) ^ ((fe hk i).val + 1) *
      ((tt m k i).sign : ℝ)) = ((∏ i : Fin m, (tt m k i).sign : ℤ) : ℝ) := by
    have h1 : ∏ i : Fin m, (-1 : ℝ) ^ ((fe hk i).val + 1) = ∏ i : Fin m, (-1 : ℝ) ^ (i.val + 1) :=
      Equiv.prod_comp (fe hk) fun i : Fin m => (-1 : ℝ) ^ (i.val + 1)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [← mul_pow]; simp), one_mul]
    push_cast; rfl
  have dA : (cM m k).det = ((Equiv.Perm.sign (fe hk) : ℤ) : ℝ) * (cM m 1).det := by
    rw [hA, Matrix.det_permute, hs]
  have dB : (sM m k).det = ((∏ i : Fin m, (tt m k i).sign : ℤ) : ℝ) *
      (((Equiv.Perm.sign (fe hk) : ℤ) : ℝ) * (sM m 1).det) := by
    rw [hB, ← hp, ← Matrix.det_permute]
    exact Matrix.det_mul_column (fun i : Fin m => (-1 : ℝ) ^ (i.val + 1) *
      (-1) ^ ((fe hk i).val + 1) * ((tt m k i).sign : ℝ)) ((sM m 1).submatrix (fe hk) id)
  unfold gm
  rw [dA, dB]
  have h3 : ((Equiv.Perm.sign (fe hk) : ℤ) : ℝ) * ((Equiv.Perm.sign (fe hk) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (fe hk)) with h | h <;> simp [h]
  linear_combination (((∏ i : Fin m, (tt m k i).sign : ℤ) : ℝ) * (cM m 1).det * (sM m 1).det) * h3

private lemma gm_int (m : ℕ) (k : ℤ) : gm m k = (jacobiSym k (2 * m + 1) : ℝ) := by
  have h1 : gm m 1 = 1 := (pow_eq_one_iff_of_nonneg (gm_one_pos m).le two_ne_zero).1 (gm_one_sq m)
  by_cases hc : Int.gcd k (2 * m + 1 : ℕ) = 1
  · have hk := Int.isCoprime_iff_gcd_eq_one.2 hc
    rw [gm_perm hk, h1, mul_one, gauss_jacobi hk]
  · rw [gm_gcd m k hc, jacobiSym.eq_zero_iff_not_coprime.2 hc]; simp

private lemma det_cast {N M : ℕ} (h : N = M) (f : ℕ → ℕ → ℝ) :
    Matrix.det (fun i j : Fin N => f i j) = Matrix.det (fun i j : Fin M => f i j) := by
  subst h; rfl

private lemma g_eq (m : ℕ) (r : ℝ) : OMA.S_mo_496006_c2.g (2 * m + 1) r = gm m r := by
  have hc : ((2 * m + 1 : ℕ) : ℝ) = 2 * m + 1 := by push_cast; ring
  have h22 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hA : (OMA.S_mo_496006_c2.cosineMatrix (2 * m + 1) r).det = (cM m r).det := by
    refine Eq.trans (det_cast (show (2 * m + 1 + 1) / 2 = m + 1 by omega) (fun i j =>
      if i = 0 ∧ j = 0 then 1 / √((2 * m + 1 : ℕ) : ℝ)
      else if i = 0 ∨ j = 0 then √2 / √((2 * m + 1 : ℕ) : ℝ)
      else 2 / √((2 * m + 1 : ℕ) : ℝ) *
        Real.cos (2 * i * j * r * π / ((2 * m + 1 : ℕ) : ℝ)))) ?_
    congr 1; ext i j
    simp only [cM, hc]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [hi, hj, sc]
      · simp [hi, hj, sc, div_eq_mul_inv, mul_comm]
    · by_cases hj : j.val = 0
      · simp [hi, hj, sc]
      · rw [if_neg (fun h => hi h.1), if_neg (fun h => h.elim hi hj),
          show 2 * (i.val : ℝ) * j.val * r * π / (2 * m + 1) =
            2 * i.val * j.val * (r * π / (2 * m + 1)) by ring]
        simp only [sc, hi, hj, if_false]
        linear_combination (-(Real.cos (2 * i.val * j.val * (r * π / (2 * m + 1))) /
          √(2 * (m : ℝ) + 1))) * h22
  have hB : (OMA.S_mo_496006_c2.sineMatrix (2 * m + 1) r).det = (sM m r).det := by
    refine Eq.trans (det_cast (show (2 * m + 1 - 1) / 2 = m by omega) (fun i j =>
      (-1 : ℝ) ^ ((i + 1) + (j + 1) + 1) * (2 / √((2 * m + 1 : ℕ) : ℝ)) *
        Real.sin (2 * ((i + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * r * π / ((2 * m + 1 : ℕ) : ℝ)))) ?_
    congr 1; ext i j
    simp only [sM, hc]
    rw [show 2 * ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * r * π / (2 * m + 1) =
      2 * (i.val + 1) * (j.val + 1) * (r * π / (2 * m + 1)) by push_cast; ring]
    ring
  unfold OMA.S_mo_496006_c2.g gm
  rw [hA, hB]

theorem main : type_of% @OMA.S_mo_496006_c2.main := by
  intro n hn ho
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by omega
  refine ⟨fun k => (g_eq m k).trans (gm_int m k), fun r => ?_, fun r s hs => ?_⟩
  · rw [g_eq]; exact (sq_le_one_iff_abs_le_one _).1 (gm_bound m r).1
  · rw [g_eq]
    constructor
    · intro h
      have h1 : gm m r ^ 2 = 1 := by rw [h]; rcases hs with rfl | rfl <;> norm_num
      obtain ⟨k, rfl⟩ := gm_eq_int m hm r h1
      exact ⟨k, rfl, by rw [gm_int] at h; exact_mod_cast h⟩
    · rintro ⟨k, rfl, h⟩
      rw [gm_int, h]

end OMA.P_mo_496006_c2
theorem OMA.solution : type_of% @OMA.S_mo_496006_c2.main := OMA.P_mo_496006_c2.main
