import OMAStatements.S_mo_215810_c2

namespace OMA.P_mo_215810_c2

open Polynomial Filter Topology Matrix
open scoped BigOperators

/-! ### Part 1: Real stability and differential operators `(1 - ∂_j)` -/

private def RealStable {σ : Type*} (p : MvPolynomial σ ℂ) : Prop :=
  ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval z p ≠ 0

private lemma poly_deriv_prod_div (s : Multiset ℂ) (c t : ℂ) (hs : ∀ r ∈ s, t ≠ r) :
    (C c * (s.map fun r => X - C r).prod).derivative.eval t =
      (C c * (s.map fun r => X - C r).prod).eval t * (s.map fun r => (t - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hta : t - a ≠ 0 := sub_ne_zero.mpr (hs a (by simp))
    have hih := ih (fun r hr => hs r (by simp [hr]))
    have heq : C c * ((a ::ₘ s).map fun r => X - C r).prod =
        (X - C a) * (C c * (s.map fun r => X - C r).prod) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]; ring
    set q0 : Polynomial ℂ := C c * (s.map fun r => X - C r).prod
    have hq : C c * ((a ::ₘ s).map fun r => X - C r).prod = (X - C a) * q0 := heq
    rw [hq, derivative_mul, show (X - C a : Polynomial ℂ).derivative = 1 by simp, one_mul,
        eval_add, eval_mul, eval_mul, Multiset.map_cons, Multiset.sum_cons]
    have hXa_ev : (X - C a : Polynomial ℂ).eval t = t - a := by simp
    have hih' : q0.derivative.eval t = q0.eval t * (s.map fun r => (t - r)⁻¹).sum := hih
    have hq0_ev : eval t (C c) * eval t (Multiset.map (fun r => X - C r) s).prod = q0.eval t := by
      rw [← eval_mul]
    have hq1_ev : eval t ((X - C a) * q0) = (t - a) * q0.eval t := by
      rw [eval_mul, hXa_ev]
    rw [hXa_ev, hih', hq1_ev,
        show eval t (C c) * eval t (Multiset.map (fun x => X - C x) s).prod = q0.eval t from hq0_ev]
    field_simp [hta]

private lemma realStable_univar_one_sub_deriv (g : Polynomial ℂ)
    (hg : ∀ t : ℂ, 0 < t.im → g.eval t ≠ 0) {t : ℂ} (ht : 0 < t.im) :
    g.eval t - g.derivative.eval t ≠ 0 := by
  have hne : g ≠ 0 := fun h0 => hg t ht (by simp [h0])
  have hsp : g.Splits := IsAlgClosed.splits g
  have hfac : g = C g.leadingCoeff * (g.roots.map fun r => X - C r).prod :=
    hsp.eq_prod_roots
  by_cases hd : g.roots = 0
  · rw [hfac, hd]
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, derivative_C, eval_zero, sub_zero,
      eval_C]
    exact leadingCoeff_ne_zero.mpr hne
  · have hroots_im : ∀ r ∈ g.roots, r.im ≤ 0 := fun r hr => by
      by_contra hpos
      push Not at hpos
      exact hg r hpos ((mem_roots hne).mp hr)
    have htr : ∀ r ∈ g.roots, t ≠ r := fun r hr heq => by
      linarith [hroots_im r hr, heq ▸ ht]
    have hderiv : g.derivative.eval t = g.eval t * (g.roots.map fun r => (t - r)⁻¹).sum := by
      have hp := poly_deriv_prod_div g.roots g.leadingCoeff t htr
      rwa [← hfac] at hp
    rw [hderiv, show g.eval t - g.eval t * (g.roots.map fun r => (t - r)⁻¹).sum =
        g.eval t * (1 - (g.roots.map fun r => (t - r)⁻¹).sum) by ring]
    refine mul_ne_zero (hg t ht) ?_
    intro h0
    have hsum_eq : (g.roots.map fun r => (t - r)⁻¹).sum = 1 := by linear_combination -h0
    have him_neg : ∀ s : Multiset ℂ, s ≠ 0 → (∀ r ∈ s, r.im ≤ 0) →
        ((s.map fun r => (t - r)⁻¹).sum).im < 0 := by
      intro s hs hrim
      induction s using Multiset.induction_on with
      | empty => exact absurd rfl hs
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have ha : ((t - a)⁻¹).im < 0 := by
          rw [Complex.inv_im, Complex.sub_im]
          have hpos : 0 < t.im - a.im := by linarith [hrim a (by simp)]
          have hns : 0 < Complex.normSq (t - a) :=
            Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun heq => by linarith [heq ▸ hpos]))
          exact div_neg_of_neg_of_pos (by linarith) hns
        by_cases hse : s = 0
        · rw [hse]; simpa using ha
        · linarith [ih hse (fun r hr => hrim r (by simp [hr]))]
    have hlt := him_neg g.roots hd hroots_im
    rw [hsum_eq, Complex.one_im] at hlt
    linarith

private lemma realStable_one_sub_pderiv {σ : Type*} [DecidableEq σ]
    (j : σ) {p : MvPolynomial σ ℂ} (hp : RealStable p) :
    RealStable (p - MvPolynomial.pderiv j p) := by
  intro z hz
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun i => if i = j then Polynomial.X else Polynomial.C (z i)
  have heval : ∀ (q : MvPolynomial σ ℂ) (t : ℂ),
      (φ q).eval t = MvPolynomial.eval (Function.update z j t) q := by
    intro q t
    induction q using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p₁ i ih =>
      simp only [map_mul, eval_mul, ih, φ, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
  have hderiv : ∀ q : MvPolynomial σ ℂ, (φ q).derivative = φ (MvPolynomial.pderiv j q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      simp only [map_mul, derivative_mul, ih, MvPolynomial.pderiv_mul]
      by_cases hi : i = j
      · subst hi; simp [φ, mul_comm]
      · simp [φ, hi]
  have hsub : MvPolynomial.eval z (p - MvPolynomial.pderiv j p) =
      (φ p).eval (z j) - (φ p).derivative.eval (z j) := by
    rw [map_sub, hderiv, heval, heval, Function.update_eq_self]
  rw [hsub]
  refine realStable_univar_one_sub_deriv (φ p) ?_ (hz j)
  intro t ht
  rw [heval]
  refine hp _ fun i => ?_
  by_cases hi : i = j
  · subst hi; simpa using ht
  · simpa [Function.update_of_ne hi] using hz i

/-! ### Part 2: Hurwitz limit lemma via the maximum modulus principle -/

private lemma hurwitz_limit {f : ℕ → Polynomial ℂ} {p : Polynomial ℂ}
    (hp : p ≠ 0) {D : ℕ} (hdeg : ∀ n, (f n).natDegree ≤ D)
    (hlim : ∀ k, Tendsto (fun n => (f n).coeff k) atTop (𝓝 (p.coeff k)))
    (hf : ∀ n z, 0 < z.im → (f n).eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0 := by
  intro z₀ hz₀ hzero
  let others : Finset ℂ := p.roots.toFinset.erase z₀
  obtain ⟨δ, hδp, hδim, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < z₀.im ∧ ∀ r ∈ others, δ < ‖r - z₀‖ := by
    by_cases ho : others.Nonempty
    · let d0 := others.inf' ho fun r => ‖r - z₀‖
      have hd0 : 0 < d0 := by
        rw [Finset.lt_inf'_iff]
        intro r hr
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr))
      refine ⟨min (z₀.im / 2) (d0 / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · intro r hr
        exact lt_of_le_of_lt (min_le_right _ _)
          (lt_of_lt_of_le (half_lt_self hd0) (Finset.inf'_le _ hr))
    · refine ⟨z₀.im / 2, by linarith, by linarith, fun r hr => ?_⟩
      exact False.elim (ho ⟨r, hr⟩)
  have hS_ne : (Metric.sphere z₀ δ).Nonempty :=
    ⟨z₀ + (δ : ℂ), by simp [abs_of_pos hδp]⟩
  have hS_pos : ∀ z ∈ Metric.sphere z₀ δ, 0 < ‖p.eval z‖ := by
    intro z hz
    rw [norm_pos_iff]
    intro hz0
    have hmem : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz0)
    have hne : z ≠ z₀ := by
      intro heq
      rw [heq, Metric.mem_sphere, dist_self] at hz
      linarith
    have hlt := hδr z (Finset.mem_erase.mpr ⟨hne, hmem⟩)
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    linarith
  obtain ⟨zmin, hzmin, hmin⟩ :=
    (isCompact_sphere z₀ δ).exists_isMinOn hS_ne (continuous_norm.comp p.continuous).continuousOn
  set m : ℝ := ‖p.eval zmin‖
  have hm : 0 < m := hS_pos zmin hzmin
  set M : ℕ := max D p.natDegree + 1
  have hcoeff_tend : Tendsto (fun n => ∑ k ∈ Finset.range M,
      ‖(f n).coeff k - p.coeff k‖ * (‖z₀‖ + δ) ^ k) atTop (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.range M,
        Tendsto (fun n => ‖(f n).coeff k - p.coeff k‖ * (‖z₀‖ + δ) ^ k) atTop (𝓝 0) := fun k _ => by
      have h0 : Tendsto (fun n => ‖(f n).coeff k - p.coeff k‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using (hlim k).sub_const (p.coeff k))
      simpa only [zero_mul] using h0.mul_const ((‖z₀‖ + δ) ^ k)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range M) hterm
  have hev := (tendsto_order.mp hcoeff_tend).2 (m / 2) (by linarith)
  obtain ⟨N, hN⟩ := hev.exists
  have hdiff : ∀ z ∈ Metric.closedBall z₀ δ, ‖(f N).eval z - p.eval z‖ < m / 2 := by
    intro z hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + δ := by
      have hd : ‖z - z₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + δ := by linarith
    have hev_sub : (f N).eval z - p.eval z =
        ∑ k ∈ Finset.range M, ((f N).coeff k - p.coeff k) * z ^ k := by
      rw [← eval_sub, eval_eq_sum_range' (lt_of_le_of_lt (natDegree_sub_le _ _)
        (by exact Nat.lt_succ_of_le (max_le (le_trans (hdeg N) (le_max_left _ _))
          (le_max_right _ _))))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [coeff_sub]
    rw [hev_sub]
    calc ‖∑ k ∈ Finset.range M, ((f N).coeff k - p.coeff k) * z ^ k‖
        ≤ ∑ k ∈ Finset.range M, ‖((f N).coeff k - p.coeff k) * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range M, ‖(f N).coeff k - p.coeff k‖ * (‖z₀‖ + δ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn k) (norm_nonneg _)
      _ < m / 2 := hN
  have hcl_im : ∀ z ∈ Metric.closedBall z₀ δ, 0 < z.im := by
    intro z hz
    have hd : |z.im - z₀.im| ≤ δ := by
      calc |z.im - z₀.im| = |(z - z₀).im| := by rw [Complex.sub_im]
        _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
        _ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    linarith [(abs_le.mp hd).1]
  have hinv_diff : DiffContOnCl ℂ (fun z => ((f N).eval z)⁻¹) (Metric.ball z₀ δ) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (((f N).differentiable.differentiableAt.inv
        (hf N z (hcl_im z (Metric.ball_subset_closedBall hz)))).differentiableWithinAt)
    · intro z hz
      have hcb : z ∈ Metric.closedBall z₀ δ := Metric.closure_ball_subset_closedBall hz
      exact ((f N).continuous.continuousAt.inv₀
        (hf N z (hcl_im z hcb))).continuousWithinAt
  have hfront : ∀ z ∈ frontier (Metric.ball z₀ δ), ‖((f N).eval z)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    have hsp : z ∈ Metric.sphere z₀ δ := by
      rwa [frontier_ball z₀ hδp.ne'] at hz
    have hcb : z ∈ Metric.closedBall z₀ δ := Metric.sphere_subset_closedBall hsp
    have hge : m / 2 ≤ ‖(f N).eval z‖ := by
      have hm1 : m ≤ ‖p.eval z‖ := hmin hsp
      have h1 := hdiff z hcb
      have htri : ‖p.eval z‖ ≤ ‖(f N).eval z‖ + ‖p.eval z - (f N).eval z‖ := by
        calc ‖p.eval z‖ = ‖(f N).eval z + (p.eval z - (f N).eval z)‖ := by ring_nf
          _ ≤ ‖(f N).eval z‖ + ‖p.eval z - (f N).eval z‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by linarith) hge
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hinv_diff hfront (subset_closure (Metric.mem_ball_self hδp))
  have hz0_lt : ‖(f N).eval z₀‖ < m / 2 := by
    simpa [hzero] using hdiff z₀ (Metric.mem_closedBall_self hδp.le)
  have hz0_pos : 0 < ‖(f N).eval z₀‖ := norm_pos_iff.mpr (hf N z₀ hz₀)
  rw [norm_inv] at hmax
  have hz0_ge : m / 2 ≤ ‖(f N).eval z₀‖ := by
    have := (inv_le_inv₀ hz0_pos (by linarith : 0 < m / 2)).mp hmax
    exact this
  linarith

/-! ### Part 3: Real stability of determinantal pencils -/

private lemma quad_form_real_symm_im {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsSymm) (u : V → ℂ) :
    (∑ i : V, star (u i) * ∑ j : V, (A i j : ℂ) * u j).im = 0 := by
  set S : ℂ := ∑ i : V, star (u i) * ∑ j : V, (A i j : ℂ) * u j
  have hstar : star S = S := by
    simp only [S, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : A i j = A j i := congr_fun (congr_fun hA j) i
    rw [hij]; ring
  have h := congr_arg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

private lemma quad_form_real_psd_re {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (hpsd : ∀ v : V → ℝ, 0 ≤ ∑ i : V, v i * ∑ j : V, A i j * v j)
    (u : V → ℂ) :
    0 ≤ (∑ i : V, star (u i) * ∑ j : V, (A i j : ℂ) * u j).re := by
  have heq : (∑ i : V, star (u i) * ∑ j : V, (A i j : ℂ) * u j).re =
      (∑ i : V, (u i).re * ∑ j : V, A i j * (u j).re) +
      (∑ i : V, (u i).im * ∑ j : V, A i j * (u j).im) := by
    simp only [Finset.mul_sum, Complex.re_sum, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, add_zero, sub_zero, neg_mul, sub_neg_eq_add,
      ← Finset.sum_add_distrib]
  rw [heq]
  exact add_nonneg (hpsd fun i => (u i).re) (hpsd fun i => (u i).im)

private lemma realStable_det_pencil {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (B : Matrix V V ℝ) (hB : B.IsSymm)
    (A : Fin r → Matrix V V ℝ) (hAs : ∀ j, (A j).IsSymm)
    (hAp : ∀ j (v : V → ℝ), 0 ≤ ∑ i : V, v i * ∑ k : V, A j i k * v k) :
    RealStable
      (((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℂ) • (1 : Matrix V V (MvPolynomial (Option (Fin r)) ℂ)) +
        B.map (fun x => MvPolynomial.C (x : ℂ)) +
        ∑ j : Fin r, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin r)) ℂ) •
          (A j).map (fun x => MvPolynomial.C (x : ℂ))).det) := by
  intro z hz hdet
  set M : Matrix V V ℂ :=
    z none • (1 : Matrix V V ℂ) + B.map Complex.ofReal +
    ∑ j : Fin r, z (some j) • (A j).map Complex.ofReal
  have hMdet : M.det = 0 := by
    set MP : Matrix V V (MvPolynomial (Option (Fin r)) ℂ) :=
      (MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℂ) • (1 : Matrix V V (MvPolynomial (Option (Fin r)) ℂ)) +
        B.map (fun x => MvPolynomial.C (x : ℂ)) +
        ∑ j : Fin r, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin r)) ℂ) •
          (A j).map (fun x => MvPolynomial.C (x : ℂ))
    have hm : M = (MvPolynomial.eval z).mapMatrix MP := by
      ext i k
      simp only [M, MP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul,
        map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
      congr 1; congr 1
      by_cases hik : i = k <;> simp [hik]
    rw [hm, ← RingHom.map_det]
    exact show MvPolynomial.eval z MP.det = 0 from hdet |> fun h => by
      simpa only [map_zero] using h
  obtain ⟨u, hu_ne, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  have hzero : (∑ i : V, star (u i) * (M *ᵥ u) i).im = 0 := by
    simp [hMu]
  have hsplit : ∑ i : V, star (u i) * (M *ᵥ u) i =
      z none * (∑ i : V, star (u i) * u i) +
      (∑ i : V, star (u i) * ∑ k : V, (B i k : ℂ) * u k) +
      ∑ j : Fin r, z (some j) * (∑ i : V, star (u i) * ∑ k : V, (A j i k : ℂ) * u k) := by
    have hmul : ∀ i : V, (M *ᵥ u) i =
        z none * u i + (∑ k : V, (B i k : ℂ) * u k) +
        ∑ j : Fin r, z (some j) * (∑ k : V, (A j i k : ℂ) * u k) := fun i => by
      simp only [M, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, Matrix.sum_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      · congr 1
        simp [mul_assoc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hmul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, Complex.add_im, Complex.add_im, Complex.mul_im, Complex.im_sum,
      quad_form_real_symm_im B hB u, add_zero] at hzero
  have hu_im : (∑ i : V, star (u i) * u i).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Complex.star_def, Complex.mul_im]; ring
  have hu_re_pos : 0 < (∑ i : V, star (u i) * u i).re := by
    obtain ⟨i0, hi0⟩ : ∃ i0 : V, u i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (funext hall)
    rw [Complex.re_sum]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have : 0 < Complex.normSq (u i0) := Complex.normSq_pos.mpr hi0
      rw [Complex.normSq_apply] at this
      linarith
  have hsum_nn : 0 ≤ ∑ j : Fin r,
      (z (some j) * ∑ i : V, star (u i) * ∑ k : V, (A j i k : ℂ) * u k).im := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.mul_im, quad_form_real_symm_im (A j) (hAs j) u, mul_zero, zero_add]
    exact mul_nonneg (hz (some j)).le (quad_form_real_psd_re (A j) (hAp j) u)
  have hu_im' : (∑ i : V, (star (u i) * u i).im) = 0 := by
    rw [← Complex.im_sum]; exact hu_im
  rw [hu_im', mul_zero, zero_add] at hzero
  have hpos : 0 < (z none).im * (∑ i : V, star (u i) * u i).re :=
    mul_pos (hz none) hu_re_pos
  rw [Complex.im_sum] at hzero
  linarith

/-! ### Part 4: Jacobi formula and edge-mixing identity -/

private def linDet {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (M H : Matrix V V R) : R :=
  ∑ τ : Equiv.Perm V, (Equiv.Perm.sign τ : R) *
    ∑ i : V, H (τ i) i * ∏ j ∈ Finset.univ.erase i, M (τ j) j

private lemma linDet_add {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (M H₁ H₂ : Matrix V V R) :
    linDet M (H₁ + H₂) = linDet M H₁ + linDet M H₂ := by
  simp only [linDet, Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private lemma linDet_smul {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (M : Matrix V V R) (c : R) (H : Matrix V V R) :
    linDet M (c • H) = c * linDet M H := by
  simp only [linDet, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eval0_pderiv_prod_linear {σ V : Type*} [DecidableEq σ] [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (z : σ) (a b : V → R) :
    MvPolynomial.eval (0 : σ → R)
      (MvPolynomial.pderiv z (∏ i : V, (MvPolynomial.C (a i) + MvPolynomial.X z * MvPolynomial.C (b i)))) =
    ∑ i : V, b i * ∏ j ∈ Finset.univ.erase i, a j := by
  have haux : ∀ s : Finset V,
      MvPolynomial.eval (0 : σ → R)
        (MvPolynomial.pderiv z (∏ i ∈ s, (MvPolynomial.C (a i) + MvPolynomial.X z * MvPolynomial.C (b i)))) =
      ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih]
      have hpx : MvPolynomial.eval (0 : σ → R)
          (MvPolynomial.pderiv z (MvPolynomial.C (a x) + MvPolynomial.X z * MvPolynomial.C (b x))) = b x := by
        simp [MvPolynomial.pderiv_mul]
      have hfx : MvPolynomial.eval (0 : σ → R)
          (MvPolynomial.C (a x) + MvPolynomial.X z * MvPolynomial.C (b x)) = a x := by
        simp
      have hps : MvPolynomial.eval (0 : σ → R)
          (∏ i ∈ s, (MvPolynomial.C (a i) + MvPolynomial.X z * MvPolynomial.C (b i))) =
          ∏ i ∈ s, a i := by
        simp [map_prod]
      rw [hpx, hfx, hps, Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ x := fun h => hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hx])]
      ring
  exact haux Finset.univ

private lemma eval0_pderiv_det_add {σ V : Type*} [DecidableEq σ] [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] (z : σ) (M H : Matrix V V R) :
    MvPolynomial.eval (0 : σ → R)
      (MvPolynomial.pderiv z
        ((M.map MvPolynomial.C + (MvPolynomial.X z : MvPolynomial σ R) • H.map MvPolynomial.C).det)) =
    linDet M H := by
  rw [Matrix.det_apply, map_sum, map_sum]
  simp only [linDet]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, MvPolynomial.pderiv_mul]
  have hpc : MvPolynomial.pderiv z ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) = 0 := by
    rw [show ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ R) = MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : R) by simp]
    exact MvPolynomial.pderiv_C
  rw [hpc, zero_mul, zero_add, map_mul, map_intCast]
  congr 1
  have hprod : (∏ i : V, ((M.map MvPolynomial.C + (MvPolynomial.X z : MvPolynomial σ R) • H.map MvPolynomial.C : Matrix V V (MvPolynomial σ R)) (τ i) i)) =
      ∏ i : V, (MvPolynomial.C (M (τ i) i) + MvPolynomial.X z * MvPolynomial.C (H (τ i) i)) := by
    refine Finset.prod_congr rfl fun i _ => by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [hprod]
  exact eval0_pderiv_prod_linear z (fun i => M (τ i) i) (fun i => H (τ i) i)

private def edgeVec {V : Type*} [DecidableEq V] (u v : V) (σ : ℝ) : V → ℝ :=
  fun i => (if i = u then 1 else 0) + (if i = v then σ else 0)

private def edgeRank1 {V : Type*} [DecidableEq V] (u v : V) (σ : ℝ) : Matrix V V ℝ :=
  fun i j => edgeVec u v σ i * edgeVec u v σ j

private lemma edgeRank1_symm {V : Type*} [DecidableEq V] (u v : V) (σ : ℝ) :
    (edgeRank1 u v σ).IsSymm := by
  ext i j; simp [edgeRank1, mul_comm]

private lemma edgeRank1_psd {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (σ : ℝ)
    (x : V → ℝ) :
    0 ≤ ∑ i : V, x i * ∑ j : V, edgeRank1 u v σ i j * x j := by
  have hsq : ∑ i : V, x i * ∑ j : V, edgeRank1 u v σ i j * x j =
      (∑ i : V, x i * edgeVec u v σ i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [edgeRank1]; ring
  rw [hsq]; exact sq_nonneg _

private lemma det_add_edgeRank1_eq {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Algebra ℝ R] (M : Matrix V V R) (u v : V) (huv : u ≠ v) (σ : ℝ) (t : R) :
    (M + t • (edgeRank1 u v σ).map (algebraMap ℝ R)).det =
      M.det + t * linDet M ((edgeRank1 u v σ).map (algebraMap ℝ R)) := by
  set H : Matrix V V R := (edgeRank1 u v σ).map (algebraMap ℝ R)
  set f : Polynomial R :=
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • H.map Polynomial.C).det
  have hrow : ∀ r : R, (M + r • H).det = f.eval r := fun r => by
    have hm : M + r • H = (Polynomial.evalRingHom r).mapMatrix
        (M.map Polynomial.C + (Polynomial.X : Polynomial R) • H.map Polynomial.C) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [hm, ← RingHom.map_det]; rfl
  -- Subtract (algebraMap ℝ R σ) * row u from row v so X appears only in row u!
  have hlin : f.natDegree ≤ 1 := by
    set A : Matrix V V (Polynomial R) :=
      M.map Polynomial.C + (Polynomial.X : Polynomial R) • H.map Polynomial.C
    let B : Matrix V V (Polynomial R) :=
      A.updateRow v (A v - Polynomial.C (algebraMap ℝ R σ) • A u)
    have hdet_eq : f = B.det := by
      have h := Matrix.det_updateRow_add_smul_self A huv.symm (-Polynomial.C (algebraMap ℝ R σ))
      dsimp only [f, B]
      rw [← h]
      congr 1; ext i j
      by_cases hi : i = v
      · subst hi; simp [sub_eq_add_neg]
      · simp [hi]
    rw [hdet_eq]
    have hB_other : ∀ i : V, i ≠ u → ∀ j : V, (B i j).natDegree = 0 := by
      intro i hi j
      by_cases hvi : i = v
      · subst hvi
        have hHu : edgeVec u i σ u = 1 := by simp [edgeVec, huv]
        have hHv : edgeVec u i σ i = σ := by simp [edgeVec, huv.symm]
        have hval : B i j = Polynomial.C (M i j - algebraMap ℝ R σ * M u j) := by
          simp only [B, Matrix.updateRow_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            A, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, H, edgeRank1,
            hHu, hHv, map_mul, one_mul, map_sub]
          ring
        rw [hval, Polynomial.natDegree_C]
      · have hHi : edgeVec u v σ i = 0 := by simp [edgeVec, hi, hvi]
        have hval : B i j = Polynomial.C (M i j) := by
          simp only [B, Matrix.updateRow_ne hvi, A, Matrix.add_apply, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, H, edgeRank1, hHi, zero_mul, map_zero, mul_zero,
            add_zero]
        rw [hval, Polynomial.natDegree_C]
    have hB_u : ∀ j : V, (B u j).natDegree ≤ 1 := by
      intro j
      simp only [B, Matrix.updateRow_ne huv, A, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      exact (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_mul_le).trans (by simp [natDegree_X_le])))
    rw [Matrix.det_apply]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun τ _ => ?_)
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    refine (natDegree_mul_le).trans ?_
    have hlc : ((Equiv.Perm.sign τ : ℤ) : Polynomial R).natDegree = 0 := by
      rw [show ((Equiv.Perm.sign τ : ℤ) : Polynomial R) = Polynomial.C ((Equiv.Perm.sign τ : ℤ) : R) by simp]
      exact Polynomial.natDegree_C _
    rw [hlc, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    have hsum : ∑ i : V, (B (τ i) i).natDegree = (B u (τ⁻¹ u)).natDegree := by
      rw [Finset.sum_eq_single (τ⁻¹ u)]
      · simp
      · intro i _ hi
        refine hB_other (τ i) ?_ i
        intro heq
        have h1 : τ⁻¹ (τ i) = τ⁻¹ u := congr_arg (fun x => τ⁻¹ x) heq
        exact hi (by simpa using h1)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact hB_u _
  have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X,
            if_neg (by omega : 1 ≠ k + 2), mul_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hc0 : f.coeff 0 = M.det := by
    have := hrow 0
    simp only [zero_smul, add_zero] at this
    rw [this, hf_eq]; simp
  have hc1 : f.coeff 1 = linDet M H := by
    have hev := eval0_pderiv_det_add () M H
    let e : Polynomial R →ₐ[R] MvPolynomial Unit R :=
      Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit R)
    have hmap : e f = (M.map MvPolynomial.C + (MvPolynomial.X () : MvPolynomial Unit R) •
        H.map MvPolynomial.C).det := by
      change e.toRingHom f = _
      dsimp only [f]
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul]
      change e (Polynomial.C (M i j)) + e Polynomial.X * e (Polynomial.C (H i j)) =
        MvPolynomial.C (M i j) + MvPolynomial.X () * MvPolynomial.C (H i j)
      simp only [e, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    have hpd : MvPolynomial.pderiv () (e f) = MvPolynomial.C (f.coeff 1) := by
      rw [hf_eq]
      simp [e, MvPolynomial.algebraMap_eq]
    rw [← hmap, hpd, MvPolynomial.eval_C] at hev
    exact hev
  rw [hrow t, hf_eq, hc0, hc1]
  simp only [eval_add, eval_mul, eval_C, eval_X]; ring

private lemma eval0_step_unit {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix V V R) (u v : V) (huv : u ≠ v) (w : ℝ) :
    let H : Matrix V V ℝ := (1 - w) • edgeRank1 u v 1 + w • edgeRank1 u v (-1)
    let M' : Matrix V V (MvPolynomial Unit R) :=
      M.map MvPolynomial.C + (MvPolynomial.X () : MvPolynomial Unit R) •
        H.map (MvPolynomial.C ∘ algebraMap ℝ R)
    MvPolynomial.eval (0 : Unit → R) (M'.det - MvPolynomial.pderiv () M'.det) =
    algebraMap ℝ R (1 - w) * (M - (edgeRank1 u v 1).map (algebraMap ℝ R)).det +
    algebraMap ℝ R w * (M - (edgeRank1 u v (-1)).map (algebraMap ℝ R)).det := by
  intro H M'
  have h1 : MvPolynomial.eval (0 : Unit → R) M'.det = M.det := by
    have hm : M'.map (MvPolynomial.eval (0 : Unit → R)) = M := by
      ext i j; simp [M']
    rw [← hm, RingHom.map_det]; rfl
  have h2 : MvPolynomial.eval (0 : Unit → R) (MvPolynomial.pderiv () M'.det) =
      linDet M (H.map (algebraMap ℝ R)) := by
    have hM' : M' = M.map MvPolynomial.C + (MvPolynomial.X () : MvPolynomial Unit R) •
        (H.map (algebraMap ℝ R)).map MvPolynomial.C := by
      ext i j; simp [M']
    rw [hM']
    exact eval0_pderiv_det_add () M (H.map (algebraMap ℝ R))
  have hH : H.map (algebraMap ℝ R) =
      algebraMap ℝ R (1 - w) • (edgeRank1 u v 1).map (algebraMap ℝ R) +
      algebraMap ℝ R w • (edgeRank1 u v (-1)).map (algebraMap ℝ R) := by
    ext i j
    change algebraMap ℝ R (H i j) =
      algebraMap ℝ R (1 - w) * algebraMap ℝ R (edgeRank1 u v 1 i j) +
      algebraMap ℝ R w * algebraMap ℝ R (edgeRank1 u v (-1) i j)
    simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
  have hd0 : (M - (edgeRank1 u v 1).map (algebraMap ℝ R)).det =
      M.det - linDet M ((edgeRank1 u v 1).map (algebraMap ℝ R)) := by
    have := det_add_edgeRank1_eq M u v huv 1 (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  have hd1 : (M - (edgeRank1 u v (-1)).map (algebraMap ℝ R)).det =
      M.det - linDet M ((edgeRank1 u v (-1)).map (algebraMap ℝ R)) := by
    have := det_add_edgeRank1_eq M u v huv (-1) (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  rw [map_sub, h1, h2, hH, linDet_add, linDet_smul, linDet_smul, hd0, hd1]
  have hsum : algebraMap ℝ R (1 - w) + algebraMap ℝ R w = 1 := by
    rw [← map_add, sub_add_cancel, map_one]
  linear_combination -M.det * hsum

/-! ### Part 5: Real-rootedness helper and MSS Lemma 4.2 -/

private lemma splits_deriv_sq_ge {p : Polynomial ℝ} (hp : p.Splits) (x : ℝ) :
    p.eval x * p.derivative.derivative.eval x ≤ (p.derivative.eval x) ^ 2 := by
  by_cases h0 : p = 0
  · simp [h0]
  by_cases hx : p.eval x = 0
  · rw [hx, zero_mul]; exact sq_nonneg _
  have hfac : p = C p.leadingCoeff * (p.roots.map fun r => X - C r).prod := hp.eq_prod_roots
  have htr : ∀ r ∈ p.roots, x ≠ r := fun r hr heq => hx (heq ▸ (mem_roots h0).mp hr)
  have hprod_deriv : ∀ (s : Multiset ℝ) (c : ℝ), (∀ r ∈ s, x ≠ r) →
      let q := C c * (s.map fun r => X - C r).prod
      q.eval x * q.derivative.derivative.eval x - (q.derivative.eval x) ^ 2 =
        -(q.eval x) ^ 2 * (s.map fun r => ((x - r) ^ 2)⁻¹).sum := by
    intro s c hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hih := ih (fun r hr => hs r (by simp [hr]))
      set q0 : Polynomial ℝ := C c * (s.map fun r => X - C r).prod
      set q1 : Polynomial ℝ := C c * ((a ::ₘ s).map fun r => X - C r).prod
      have hq1 : q1 = (X - C a) * q0 := by
        simp only [q1, q0, Multiset.map_cons, Multiset.prod_cons]; ring
      have hXa : (X - C a : Polynomial ℝ).derivative = 1 := by simp
      have hd1 : q1.derivative = q0 + (X - C a) * q0.derivative := by
        rw [hq1, derivative_mul, hXa, one_mul]
      have hd2 : q1.derivative.derivative = 2 * q0.derivative + (X - C a) * q0.derivative.derivative := by
        rw [hd1, derivative_add, derivative_mul (f := X - C a) (g := q0.derivative), hXa, one_mul]
        ring
      have hne : x - a ≠ 0 := sub_ne_zero.mpr (hs a (by simp))
      have he1 : q1.eval x = (x - a) * q0.eval x := by rw [hq1]; simp
      have hed1 : q1.derivative.eval x = q0.eval x + (x - a) * q0.derivative.eval x := by
        rw [hd1]; simp
      have hed2 : q1.derivative.derivative.eval x =
          2 * q0.derivative.eval x + (x - a) * q0.derivative.derivative.eval x := by
        rw [hd2]; simp
      dsimp only
      change q1.eval x * q1.derivative.derivative.eval x - (q1.derivative.eval x) ^ 2 =
        -(q1.eval x) ^ 2 * ((a ::ₘ s).map fun r => ((x - r) ^ 2)⁻¹).sum
      rw [he1, hed1, hed2, Multiset.map_cons, Multiset.sum_cons]
      have hkey : ((x - a) * q0.eval x) *
            (2 * q0.derivative.eval x + (x - a) * q0.derivative.derivative.eval x) -
            (q0.eval x + (x - a) * q0.derivative.eval x) ^ 2 =
          (x - a) ^ 2 * (q0.eval x * q0.derivative.derivative.eval x - (q0.derivative.eval x) ^ 2) -
            (q0.eval x) ^ 2 := by ring
      rw [hkey, hih]
      field_simp [hne]
      ring
  have hmain := hprod_deriv p.roots p.leadingCoeff htr
  dsimp only at hmain
  rw [← hfac] at hmain
  have hnn : 0 ≤ (p.roots.map fun r => ((x - r) ^ 2)⁻¹).sum :=
    Multiset.sum_nonneg fun y hy => by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      positivity
  nlinarith [sq_nonneg (p.eval x)]

private lemma monic_eval_pos_of_large {p : Polynomial ℝ} (hp : p.Monic) (R : ℝ)
    (hR : 1 + ∑ k ∈ Finset.range p.natDegree, |p.coeff k| ≤ R) {x : ℝ} (hx : R ≤ x) :
    0 < p.eval x := by
  have hx1 : 1 ≤ x := by
    have : 0 ≤ ∑ k ∈ Finset.range p.natDegree, |p.coeff k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hxp : 0 < x := by linarith
  have hsum : p.eval x = x ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, p.coeff k * x ^ k := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  rw [hsum]
  by_cases hd : p.natDegree = 0
  · simp [hd]
  · have hbound : |∑ k ∈ Finset.range p.natDegree, p.coeff k * x ^ k| ≤
        (∑ k ∈ Finset.range p.natDegree, |p.coeff k|) * x ^ (p.natDegree - 1) := by
      calc |∑ k ∈ Finset.range p.natDegree, p.coeff k * x ^ k|
          ≤ ∑ k ∈ Finset.range p.natDegree, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range p.natDegree, |p.coeff k| * x ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_pos (pow_pos hxp k)]
        _ ≤ ∑ k ∈ Finset.range p.natDegree, |p.coeff k| * x ^ (p.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hk; omega)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hpow : x ^ p.natDegree = x * x ^ (p.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
    have hpos_pow : 0 < x ^ (p.natDegree - 1) := pow_pos hxp _
    have hlt : ∑ k ∈ Finset.range p.natDegree, |p.coeff k| < x := by linarith
    have := (abs_le.mp hbound).1
    nlinarith

private lemma monic_eval_pos_of_gt_maxRoot {p : Polynomial ℝ} (hp : p.Monic) (hsp : p.Splits)
    {r x : ℝ} (hmax : ∀ y ∈ p.roots, y ≤ r) (hx : r < x) :
    0 < p.eval x := by
  have hfac : p = C p.leadingCoeff * (p.roots.map fun y => X - C y).prod := hsp.eq_prod_roots
  rw [hfac, hp.leadingCoeff, C_1, one_mul, eval_multiset_prod, Multiset.map_map]
  refine Multiset.prod_pos fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  linarith [hmax y hy]

set_option maxHeartbeats 600000 in
private lemma mss_lemma_4_2 : ∀ (d : ℕ) (p₁ p₂ : Polynomial ℝ),
    p₁.Monic → p₂.Monic → p₁.natDegree = d → p₂.natDegree = d →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • p₁ + t • p₂).Splits) →
    ∃ b : Bool, OMA.S_mo_215810_c2.maxRoot (if b then p₂ else p₁) ≤
      OMA.S_mo_215810_c2.maxRoot ((1 / 2 : ℝ) • (p₁ + p₂)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p₁ p₂ hm₁ hm₂ hd₁ hd₂ hsp
    by_cases hd0 : d = 0
    · subst hd0
      have h1 : p₁ = 1 := eq_one_of_monic_natDegree_zero hm₁ hd₁
      have h2 : p₂ = 1 := eq_one_of_monic_natDegree_zero hm₂ hd₂
      refine ⟨false, ?_⟩
      simp [h1, h2, OMA.S_mo_215810_c2.maxRoot]
    set q : Polynomial ℝ := (1 / 2 : ℝ) • (p₁ + p₂)
    have hq_eq : q = (1 - (1 / 2 : ℝ)) • p₁ + (1 / 2 : ℝ) • p₂ := by
      ext k; simp only [q, coeff_smul, coeff_add, smul_eq_mul]; ring
    have hq_sp : q.Splits := hq_eq ▸ hsp (1 / 2) (by constructor <;> norm_num)
    have hq_cd : q.coeff d = 1 := by
      have h1 : p₁.coeff d = 1 := hd₁ ▸ hm₁.coeff_natDegree
      have h2 : p₂.coeff d = 1 := hd₂ ▸ hm₂.coeff_natDegree
      simp only [q, coeff_smul, coeff_add, smul_eq_mul, h1, h2]; norm_num
    have hq_deg : q.natDegree = d := by
      have hlt : q.natDegree ≤ d := (natDegree_smul_le _ _).trans
        ((natDegree_add_le _ _).trans (max_le hd₁.le hd₂.le))
      exact le_antisymm hlt (le_natDegree_of_ne_zero (by rw [hq_cd]; norm_num))
    have hq_mon : q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hq_deg, hq_cd]
    have hq_roots_ne : q.roots.toFinset.Nonempty := by
      have hcard : q.roots.card = d := by rw [hq_sp.natDegree_eq_card_roots.symm, hq_deg]
      obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
      exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
    set r : ℝ := q.roots.toFinset.max' hq_roots_ne
    have hmax_q : OMA.S_mo_215810_c2.maxRoot q = WithBot.some r :=
      le_antisymm
        (Finset.max_le fun y hy => WithBot.coe_le_coe.mpr (Finset.le_max' _ y hy))
        (Finset.le_max (Finset.max'_mem _ hq_roots_ne))
    have hr_root : q.eval r = 0 :=
      (mem_roots hq_mon.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.max'_mem _ hq_roots_ne))
    have hr_ge : ∀ y ∈ q.roots, y ≤ r := fun y hy =>
      Finset.le_max' _ y (Multiset.mem_toFinset.mpr hy)
    have hmax_le_of_roots : ∀ p : Polynomial ℝ, p.Monic → (∀ y ∈ p.roots, y ≤ r) →
        OMA.S_mo_215810_c2.maxRoot p ≤ WithBot.some r := fun p _ hle => by
      dsimp only [OMA.S_mo_215810_c2.maxRoot]
      by_cases hne : p.roots.toFinset.Nonempty
      · refine Finset.max_le fun y hy => WithBot.coe_le_coe.mpr (hle y (Multiset.mem_toFinset.mp hy))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.max_empty]; exact bot_le
    -- Case 1: Both p₁ and p₂ vanish at r -> factor out (X - C r) and recurse!
    by_cases hboth : p₁.eval r = 0 ∧ p₂.eval r = 0
    · by_cases hd1 : d = 1
      · have h1 : p₁ = X - C r := by
          have hdvd : (X - C r) ∣ p₁ := dvd_iff_isRoot.mpr hboth.1
          obtain ⟨u, hu⟩ := hdvd
          have hun : u.natDegree = 0 := by
            have := congr_arg natDegree hu
            rw [hd₁, hd1, natDegree_mul (X_sub_C_ne_zero r) (by intro h; simp [h] at hu; exact hm₁.ne_zero hu),
                natDegree_X_sub_C] at this
            omega
          have hlc : u.leadingCoeff = 1 := by
            have := congr_arg leadingCoeff hu
            rw [hm₁.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at this
            exact this.symm
          have hu1 : u = 1 := eq_one_of_monic_natDegree_zero hlc hun
          rw [hu, hu1, mul_one]
        refine ⟨false, ?_⟩
        rw [hmax_q]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine hmax_le_of_roots p₁ hm₁ fun y hy => ?_
        rw [h1, roots_X_sub_C, Multiset.mem_singleton] at hy; linarith
      · obtain ⟨p₁', hp₁'⟩ := dvd_iff_isRoot.mpr hboth.1
        obtain ⟨p₂', hp₂'⟩ := dvd_iff_isRoot.mpr hboth.2
        have hmon1' : p₁'.Monic := by
          have := congr_arg leadingCoeff hp₁'
          rw [hm₁.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at this
          exact this.symm
        have hmon2' : p₂'.Monic := by
          have := congr_arg leadingCoeff hp₂'
          rw [hm₂.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at this
          exact this.symm
        have hdeg1' : p₁'.natDegree = d - 1 := by
          have := congr_arg natDegree hp₁'
          rw [hd₁, natDegree_mul (X_sub_C_ne_zero r) hmon1'.ne_zero, natDegree_X_sub_C] at this
          omega
        have hdeg2' : p₂'.natDegree = d - 1 := by
          have := congr_arg natDegree hp₂'
          rw [hd₂, natDegree_mul (X_sub_C_ne_zero r) hmon2'.ne_zero, natDegree_X_sub_C] at this
          omega
        have hsp' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • p₁' + t • p₂').Splits := fun t ht => by
          have hfac : (1 - t) • p₁ + t • p₂ = (X - C r) * ((1 - t) • p₁' + t • p₂') := by
            rw [hp₁', hp₂', mul_add, mul_smul_comm, mul_smul_comm]
          have hs := hsp t ht
          rw [hfac] at hs
          have hne0 : (1 - t) • p₁' + t • p₂' ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hfac
            have hcd : ((1 - t) • p₁ + t • p₂).coeff d = 1 := by
              have h1 : p₁.coeff d = 1 := hd₁ ▸ hm₁.coeff_natDegree
              have h2 : p₂.coeff d = 1 := hd₂ ▸ hm₂.coeff_natDegree
              simp only [coeff_add, coeff_smul, smul_eq_mul, h1, h2]; ring
            rw [hfac, coeff_zero] at hcd; norm_num at hcd
          exact hs.of_dvd (mul_ne_zero (X_sub_C_ne_zero r) hne0) (dvd_mul_left _ _)
        obtain ⟨b, hb⟩ := ih (d - 1) (by omega) p₁' p₂' hmon1' hmon2' hdeg1' hdeg2' hsp'
        have hq'_le : OMA.S_mo_215810_c2.maxRoot ((1 / 2 : ℝ) • (p₁' + p₂')) ≤ WithBot.some r := by
          have hqfac : q = (X - C r) * ((1 / 2 : ℝ) • (p₁' + p₂')) := by
            simp only [q, hp₁', hp₂']
            rw [← mul_add, mul_smul_comm]
          refine hmax_le_of_roots _ ?_ fun y hy => hr_ge y ?_
          · have := congr_arg leadingCoeff hqfac
            rw [hq_mon.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at this
            exact this.symm
          · rw [hqfac, roots_mul (by
              rw [← hqfac]; exact hq_mon.ne_zero)]
            exact Multiset.mem_add.mpr (Or.inr hy)
        refine ⟨b, ?_⟩
        rw [hmax_q]
        have hpb := le_trans hb hq'_le
        cases b with
        | false =>
          refine hmax_le_of_roots p₁ hm₁ fun y hy => ?_
          rw [hp₁', roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hmon1'.ne_zero),
              roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy'
          · exact le_rfl
          · have hmem : y ∈ p₁'.roots.toFinset := Multiset.mem_toFinset.mpr hy'
            exact WithBot.coe_le_coe.mp (le_trans (Finset.le_max hmem) hpb)
        | true =>
          refine hmax_le_of_roots p₂ hm₂ fun y hy => ?_
          rw [hp₂', roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hmon2'.ne_zero),
              roots_X_sub_C, Multiset.mem_add, Multiset.mem_singleton] at hy
          rcases hy with rfl | hy'
          · exact le_rfl
          · have hmem : y ∈ p₂'.roots.toFinset := Multiset.mem_toFinset.mpr hy'
            exact WithBot.coe_le_coe.mp (le_trans (Finset.le_max hmem) hpb)
    -- Case 2: At least one of p₁(r), p₂(r) is nonzero. Since p₁(r)+p₂(r)=0, one is > 0!
    have hsum0 : p₁.eval r + p₂.eval r = 0 := by
      have : (1 / 2 : ℝ) * (p₁.eval r + p₂.eval r) = 0 := by
        have h0 := hr_root
        simp only [q, eval_smul, eval_add, smul_eq_mul] at h0
        exact h0
      linarith
    suffices hdir : ∀ (a b : Polynomial ℝ), a.Monic → b.Monic → a.natDegree = d → b.natDegree = d →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • a + t • b).Splits) →
        (1 / 2 : ℝ) • (a + b) = q → 0 < a.eval r →
        OMA.S_mo_215810_c2.maxRoot a ≤ WithBot.some r by
      rw [hmax_q]
      by_cases h1 : 0 < p₁.eval r
      · exact ⟨false, hdir p₁ p₂ hm₁ hm₂ hd₁ hd₂ hsp rfl h1⟩
      · have h2 : 0 < p₂.eval r := by
          by_contra h2'
          exact hboth ⟨by linarith, by linarith⟩
        refine ⟨true, hdir p₂ p₁ hm₂ hm₁ hd₂ hd₁ ?_ (by simp [q, add_comm]) h2⟩
        intro t ht
        have := hsp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        convert this using 1; ext k; simp; ring
    -- Main contradiction proof for `0 < a.eval r`!
    intro a b hma hmb hda hdb hab hqab ha_pos
    refine hmax_le_of_roots a hma fun y₁ hy₁ => ?_
    by_contra hy₁_gt
    push Not at hy₁_gt
    let ql : ℝ → Polynomial ℝ := fun t => (1 - t) • a + t • b
    have hql_mon : ∀ t : ℝ, (ql t).Monic := fun t => by
      have hlt : (ql t).natDegree ≤ d :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hda.le)
          ((natDegree_smul_le _ _).trans hdb.le))
      have h1 : a.coeff d = 1 := hda ▸ hma.coeff_natDegree
      have h2 : b.coeff d = 1 := hdb ▸ hmb.coeff_natDegree
      have hcd : (ql t).coeff d = 1 := by
        simp only [ql, coeff_add, coeff_smul, smul_eq_mul, h1, h2]; ring
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
          le_antisymm hlt (le_natDegree_of_ne_zero (by rw [hcd]; norm_num)), hcd]
    have hql_deg : ∀ t : ℝ, (ql t).natDegree = d := fun t => by
      have hlt : (ql t).natDegree ≤ d :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hda.le)
          ((natDegree_smul_le _ _).trans hdb.le))
      have h1 : a.coeff d = 1 := hda ▸ hma.coeff_natDegree
      have h2 : b.coeff d = 1 := hdb ▸ hmb.coeff_natDegree
      have hcd : (ql t).coeff d = 1 := by
        simp only [ql, coeff_add, coeff_smul, smul_eq_mul, h1, h2]; ring
      exact le_antisymm hlt (le_natDegree_of_ne_zero (by rw [hcd]; norm_num))
    -- Uniform Cauchy root bound R for all t ∈ [0, 1]
    set Bcoef : ℝ := ∑ k ∈ Finset.range d, (|a.coeff k| + |b.coeff k|)
    set R : ℝ := max (1 + Bcoef) (max (r + 1) (y₁ + 1))
    have hql_pos_R : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, R ≤ x → 0 < (ql t).eval x := by
      intro t ht x hx
      refine monic_eval_pos_of_large (hql_mon t) R ?_ hx
      rw [hql_deg t]
      have hle : ∑ k ∈ Finset.range d, |(ql t).coeff k| ≤ Bcoef := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [ql, coeff_add, coeff_smul, smul_eq_mul]
        have h1 : |(1 - t) * a.coeff k + t * b.coeff k| ≤
            (1 - t) * |a.coeff k| + t * |b.coeff k| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1])
        linarith [mul_le_of_le_one_left (abs_nonneg (a.coeff k)) (by linarith [ht.1] : 1 - t ≤ 1),
          mul_le_of_le_one_left (abs_nonneg (b.coeff k)) ht.2]
      exact (by linarith : 1 + ∑ k ∈ Finset.range d, |(ql t).coeff k| ≤ 1 + Bcoef).trans
        (le_max_left _ _)
    -- S = {t ∈ [0, 1/2] | ∃ x > r, (ql t).eval x = 0}
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (1 / 2) | ∃ x : ℝ, r < x ∧ (ql t).eval x = 0}
    have h0S : (0 : ℝ) ∈ S :=
      ⟨⟨le_rfl, by norm_num⟩, y₁, hy₁_gt, by simpa [ql] using (mem_roots hma.ne_zero).mp hy₁⟩
    have hS_bdd : BddAbove S := ⟨1 / 2, fun _ ht => ht.1.2⟩
    set t0 : ℝ := sSup S
    have ht0_ge : 0 ≤ t0 := le_csSup hS_bdd h0S
    have ht0_le : t0 ≤ 1 / 2 := csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2
    -- Show t0 < 1/2 since for small ε > 0, ql(1/2 - ε) > 0 on [r, ∞)!
    have ht0_lt : t0 < 1 / 2 := by
      have hcont_a : ContinuousAt a.eval r := a.continuous.continuousAt
      obtain ⟨δ0, hδ0p, hδ0a⟩ := Metric.continuousAt_iff.mp hcont_a (a.eval r / 2) (by linarith)
      set δ : ℝ := min δ0 1
      have hδp : 0 < δ := lt_min hδ0p one_pos
      have hδ_le1 : δ ≤ 1 := min_le_right _ _
      have ha_near : ∀ x ∈ Set.Icc r (r + δ / 2), 0 < a.eval x := fun x hx => by
        have hd : dist x r < δ0 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2, min_le_left δ0 1]
        have := hδ0a hd
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).1]
      have hne_K : (Set.Icc (r + δ / 2) R).Nonempty :=
        ⟨R, by have : r + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _); linarith, le_rfl⟩
      obtain ⟨xK, hxK, hminK⟩ :=
        isCompact_Icc.exists_isMinOn hne_K q.continuous.continuousOn
      set η : ℝ := q.eval xK
      have hη_pos : 0 < η := monic_eval_pos_of_gt_maxRoot hq_mon hq_sp hr_ge (by linarith [hxK.1])
      obtain ⟨xM, _, hmaxM⟩ :=
        isCompact_Icc.exists_isMaxOn hne_K (continuous_abs.comp a.continuous).continuousOn
      set M : ℝ := |a.eval xM| + 1
      have hM_pos : 0 < M := by positivity
      set ε : ℝ := min (1 / 8) (η / (4 * M))
      have hε_pos : 0 < ε := by positivity
      have hε_le : ε ≤ 1 / 8 := min_le_left _ _
      have hε_small : 2 * ε * M ≤ (1 - 2 * ε) * η := by
        have h1 : ε ≤ η / (4 * M) := min_le_right _ _
        have h2 : 2 * ε * M ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * M)
          have hne : M ≠ 0 := hM_pos.ne'
          field_simp [hne] at this
          linarith
        nlinarith
      have hno_root : ∀ t ∈ Set.Icc (1 / 2 - ε) (1 / 2), ∀ x : ℝ, r < x → 0 < (ql t).eval x := by
        intro t ht x hx
        have hτ_nn : 0 ≤ 1 - 2 * t := by linarith [ht.2]
        have hτ_le : 1 - 2 * t ≤ 2 * ε := by linarith [ht.1]
        have hdecomp : (ql t).eval x = (2 * t) * q.eval x + (1 - 2 * t) * a.eval x := by
          have hq_ev : q.eval x = (1 / 2) * (a.eval x + b.eval x) := by
            rw [← hqab]; simp only [eval_smul, eval_add, smul_eq_mul]
          rw [hq_ev]; simp only [ql, eval_add, eval_smul, smul_eq_mul]; ring
        rw [hdecomp]
        by_cases hx1 : x ≤ r + δ / 2
        · have hax : 0 < a.eval x := ha_near x ⟨hx.le, hx1⟩
          have h2t : 0 < 2 * t := by linarith [ht.1, hε_le]
          have hqp : 0 < q.eval x := monic_eval_pos_of_gt_maxRoot hq_mon hq_sp hr_ge hx
          nlinarith
        · by_cases hx2 : x ≤ R
          · have hqx : η ≤ q.eval x := hminK ⟨by linarith, hx2⟩
            have hax : |a.eval x| ≤ M := by
              have hle : |a.eval x| ≤ |a.eval xM| := hmaxM ⟨by linarith, hx2⟩
              dsimp only [M]; linarith
            have ha_lo : -M ≤ a.eval x := by linarith [(abs_le.mp hax).1]
            have h2t : 1 - 2 * ε ≤ 2 * t := by linarith [ht.1]
            have h_half : 2 * ε * M < (1 - 2 * ε) * η := by
              have h1 : ε ≤ η / (4 * M) := min_le_right _ _
              have h2 : 2 * ε * M ≤ η / 2 := by
                have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * M)
                field_simp [hM_pos.ne'] at this; linarith
              have h3 : (3 / 4 : ℝ) * η ≤ (1 - 2 * ε) * η := by nlinarith [hε_le, hη_pos]
              linarith [hη_pos]
            have h1 : (1 - 2 * ε) * η ≤ 2 * t * q.eval x := by
              have := mul_le_mul h2t hqx hη_pos.le (by linarith : 0 ≤ 2 * t)
              exact this
            have h2 : -(2 * ε * M) ≤ (1 - 2 * t) * a.eval x := by
              have ha1 : (1 - 2 * t) * (-M) ≤ (1 - 2 * t) * a.eval x :=
                mul_le_mul_of_nonneg_left ha_lo hτ_nn
              have ha2 : -(2 * ε * M) ≤ (1 - 2 * t) * (-M) := by nlinarith [hτ_le, hM_pos]
              exact le_trans ha2 ha1
            linarith
          · have h := hql_pos_R t ⟨by linarith [ht.1, hε_le], by linarith [ht.2]⟩ x (by linarith)
            rw [hdecomp] at h; exact h
      have hup : t0 ≤ 1 / 2 - ε := by
        refine csSup_le ⟨0, h0S⟩ fun t ht => ?_
        by_contra hgt; push Not at hgt
        obtain ⟨x, hrx, hxz⟩ := ht.2
        have hpos := hno_root t ⟨hgt.le, ht.1.2⟩ x hrx
        linarith
      linarith
    -- Pick sequences t_n ∈ S → t0 and x_n ∈ [r, R] with (ql t_n).eval x_n = 0
    have ht0_mem : ∃ x0 : ℝ, r < x0 ∧ (ql t0).eval x0 = 0 := by
      have hseq : ∀ n : ℕ, ∃ t ∈ S, t0 - 1 / ((n : ℝ) + 1) < t := fun n =>
        exists_lt_of_lt_csSup ⟨0, h0S⟩ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose t htS htl using hseq
      choose x hxgt hxz using fun n => (htS n).2
      have hxIcc : ∀ n, x n ∈ Set.Icc r R := fun n => by
        refine ⟨(hxgt n).le, ?_⟩
        by_contra hbig; push Not at hbig
        have hpos := hql_pos_R (t n) ⟨(htS n).1.1, by linarith [(htS n).1.2]⟩ (x n) hbig.le
        linarith [hxz n]
      obtain ⟨x0, hx0I, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hxIcc
      have ht_lim : Tendsto (t ∘ φ) atTop (𝓝 t0) := by
        have h0 : Tendsto (fun n : ℕ => t0 - (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 t0) := by
          have hsub : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [sub_zero, Function.comp_apply] using
            (tendsto_const_nhds (x := t0)).sub (hsub.comp hφ_mono.tendsto_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
          (fun n => (htl (φ n)).le) (fun n => le_csSup hS_bdd (htS (φ n)))
      have hev_lim : Tendsto (fun n => (ql (t (φ n))).eval (x (φ n))) atTop (𝓝 ((ql t0).eval x0)) := by
        have h1 : Tendsto (fun n => (1 - t (φ n)) * a.eval (x (φ n)) + t (φ n) * b.eval (x (φ n)))
            atTop (𝓝 ((1 - t0) * a.eval x0 + t0 * b.eval x0)) :=
          ((tendsto_const_nhds.sub ht_lim).mul (a.continuous.continuousAt.tendsto.comp hφ_lim)).add
            (ht_lim.mul (b.continuous.continuousAt.tendsto.comp hφ_lim))
        simpa [ql] using h1
      have hz0 : (ql t0).eval x0 = 0 :=
        tendsto_nhds_unique hev_lim (by simpa [hxz] using tendsto_const_nhds)
      have hne_r : x0 ≠ r := fun heq => by
        rw [heq] at hz0
        have : (ql t0).eval r = (1 - 2 * t0) * a.eval r := by
          have hb_r : b.eval r = -a.eval r := by
            have h0 := hr_root
            rw [← hqab] at h0
            simp only [eval_smul, eval_add, smul_eq_mul] at h0
            linarith
          simp [ql, hb_r]; ring
        rw [this] at hz0
        have : 0 < (1 - 2 * t0) * a.eval r := mul_pos (by linarith) ha_pos
        linarith
      exact ⟨x0, lt_of_le_of_ne hx0I.1 hne_r.symm, hz0⟩
    obtain ⟨x0, hx0_gt, hx0_z⟩ := ht0_mem
    -- For every t ∈ (t0, 1/2], (ql t).eval x > 0 for all x > r!
    have hpos_above : ∀ t : ℝ, t0 < t → t ≤ 1 / 2 → ∀ x : ℝ, r < x → 0 < (ql t).eval x := by
      intro t hgt hle x hrx
      have hne : (ql t).eval x ≠ 0 := fun hz => by
        have htS : t ∈ S := ⟨⟨by linarith, hle⟩, x, hrx, hz⟩
        linarith [le_csSup hS_bdd htS]
      by_contra hnp; push Not at hnp
      have hneg : (ql t).eval x < 0 := lt_of_le_of_ne hnp hne
      have hposR : 0 < (ql t).eval (max x R) :=
        hql_pos_R t ⟨by linarith, by linarith⟩ (max x R) (le_max_right _ _)
      obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc (le_max_left x R) (ql t).continuous.continuousOn
        ⟨hneg.le, hposR.le⟩
      have htS : t ∈ S := ⟨⟨by linarith, hle⟩, w, lt_of_lt_of_le hrx hw.1, hwz⟩
      linarith [le_csSup hS_bdd htS]
    -- Hence (ql t0).eval x ≥ 0 for all x > r!
    have hnn_t0 : ∀ x : ℝ, r < x → 0 ≤ (ql t0).eval x := by
      intro x hrx
      have hlim : Tendsto (fun n : ℕ => (ql (t0 + (1 / 2 - t0) / ((n : ℝ) + 1))).eval x)
          atTop (𝓝 ((ql t0).eval x)) := by
        have ht : Tendsto (fun n : ℕ => t0 + (1 / 2 - t0) / ((n : ℝ) + 1)) atTop (𝓝 t0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 - t0)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add this
        simpa [ql] using
          ((tendsto_const_nhds.sub ht).mul_const (a.eval x)).add (ht.mul_const (b.eval x))
      refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact (hpos_above _ (by linarith [div_pos (by linarith : 0 < 1 / 2 - t0) hnp])
        (by linarith [div_le_self (by linarith : 0 ≤ 1 / 2 - t0) hge1]) x hrx).le
    -- h = b - a satisfies h(x0) > 0!
    set h : Polynomial ℝ := b - a
    have hh_pos : 0 < h.eval x0 := by
      have hε1p : 0 < (1 / 2 - t0) / 2 := by linarith
      have hpos1 := hpos_above (t0 + (1 / 2 - t0) / 2) (by linarith) (by linarith) x0 hx0_gt
      have heq1 : (ql (t0 + (1 / 2 - t0) / 2)).eval x0 =
          (ql t0).eval x0 + ((1 / 2 - t0) / 2) * h.eval x0 := by
        simp only [ql, h, eval_add, eval_smul, eval_sub, smul_eq_mul]; ring
      rw [heq1, hx0_z, zero_add] at hpos1
      exact pos_of_mul_pos_right hpos1 hε1p.le
    -- Factor ql t0 = (X - C x0)^m * g with g(x0) ≠ 0; since ≥ 0 near x0, m ≥ 2 and g(x0) > 0!
    set m : ℕ := (ql t0).rootMultiplicity x0
    obtain ⟨g, hg_fac, hg_ne⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (ql t0)
      (hql_mon t0).ne_zero x0
    have hm_pos : 1 ≤ m := by
      have : 0 < m := (rootMultiplicity_pos (hql_mon t0).ne_zero).mpr hx0_z
      omega
    have hg_ev_ne : g.eval x0 ≠ 0 := fun h0 => hg_ne (dvd_iff_isRoot.mpr h0)
    obtain ⟨δg, hδg_p, hδg_s⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt (|g.eval x0| / 2)
      (by positivity)
    set δ0 : ℝ := min (δg / 2) ((x0 - r) / 2)
    have hδ0_p : 0 < δ0 := by positivity
    have hg_pos : 0 < g.eval x0 := by
      by_contra hnp
      have hg_neg : g.eval x0 < 0 := lt_of_le_of_ne (not_lt.mp hnp) hg_ev_ne
      have hd : dist (x0 + δ0) x0 < δg := by
        rw [Real.dist_eq, show x0 + δ0 - x0 = δ0 by ring, abs_of_pos hδ0_p]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hgv := hδg_s hd
      rw [Real.dist_eq, abs_of_neg hg_neg] at hgv
      have hg_neg' : g.eval (x0 + δ0) < 0 := by linarith [(abs_lt.mp hgv).2]
      have hq_nn := hnn_t0 (x0 + δ0) (by linarith)
      rw [hg_fac] at hq_nn
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hq_nn
      nlinarith [pow_pos hδ0_p m]
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by omega
      have hd : dist (x0 - δ0) x0 < δg := by
        rw [Real.dist_eq, show x0 - δ0 - x0 = -δ0 by ring, abs_neg, abs_of_pos hδ0_p]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hgv := hδg_s hd
      rw [Real.dist_eq, abs_of_pos hg_pos] at hgv
      have hg_p' : 0 < g.eval (x0 - δ0) := by linarith [(abs_lt.mp hgv).1]
      have hq_nn := hnn_t0 (x0 - δ0) (by
        have : δ0 ≤ (x0 - r) / 2 := min_le_right _ _
        linarith)
      rw [hg_fac, show (ql t0).rootMultiplicity x0 = 1 from hm1, pow_one] at hq_nn
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_sub_cancel_left] at hq_nn
      linarith [mul_pos hδ0_p hg_p']
    -- Choose c > 0 so c^m = (m - 1) * h(x0) / (2 * g(x0)) and evaluate at x = x0 + t, ε = (t/c)^m!
    obtain ⟨K, hK_def, hK_pos⟩ : ∃ K : ℝ, K = ((m : ℝ) - 1) * h.eval x0 / (2 * g.eval x0) ∧ 0 < K := by
      have hm1p : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        linarith
      exact ⟨_, rfl, by positivity⟩
    obtain ⟨c, hc_pos, hcm⟩ : ∃ c : ℝ, 0 < c ∧ c ^ m = K := by
      refine ⟨K ^ ((1 : ℝ) / (m : ℝ)), Real.rpow_pos_of_pos hK_pos _, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le,
          one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one]
    have hK_inv : K⁻¹ * h.eval x0 = 2 * g.eval x0 / ((m : ℝ) - 1) := by
      have hm1ne : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        linarith
      have hne_g : g.eval x0 ≠ 0 := hg_pos.ne'
      have hne_h : h.eval x0 ≠ 0 := hh_pos.ne'
      rw [hK_def]; field_simp [hm1ne, hne_g, hne_h]
    let P : ℝ → Polynomial ℝ := fun t => ql t0 + ((t / c) ^ m) • h
    let Av : ℝ → ℝ := fun t => g.eval (x0 + t) + K⁻¹ * h.eval (x0 + t)
    let Bv : ℝ → ℝ := fun t => (m : ℝ) * g.eval (x0 + t) + t * g.derivative.eval (x0 + t) +
      t * (K⁻¹ * h.derivative.eval (x0 + t))
    let Cv : ℝ → ℝ := fun t => (m : ℝ) * ((m : ℝ) - 1) * g.eval (x0 + t) +
      2 * (m : ℝ) * t * g.derivative.eval (x0 + t) + t ^ 2 * g.derivative.derivative.eval (x0 + t) +
      t ^ 2 * (K⁻¹ * h.derivative.derivative.eval (x0 + t))
    have hlim_disc : Tendsto (fun t : ℝ => (Bv t) ^ 2 - Av t * Cv t) (𝓝 0)
        (𝓝 (-((m : ℝ) * (g.eval x0) ^ 2))) := by
      have hxadd : Tendsto (fun t : ℝ => x0 + t) (𝓝 0) (𝓝 x0) := by
        have ht0 : Tendsto (fun t : ℝ => x0 + t) (𝓝 (0 : ℝ)) (𝓝 (x0 + 0)) :=
          (tendsto_const_nhds (x := x0)).add tendsto_id
        rwa [add_zero] at ht0
      have hg0 : Tendsto (fun t : ℝ => g.eval (x0 + t)) (𝓝 0) (𝓝 (g.eval x0)) :=
        g.continuous.continuousAt.tendsto.comp hxadd
      have hg1 : Tendsto (fun t : ℝ => g.derivative.eval (x0 + t)) (𝓝 0) (𝓝 (g.derivative.eval x0)) :=
        g.derivative.continuous.continuousAt.tendsto.comp hxadd
      have hg2 : Tendsto (fun t : ℝ => g.derivative.derivative.eval (x0 + t)) (𝓝 0) (𝓝 (g.derivative.derivative.eval x0)) :=
        g.derivative.derivative.continuous.continuousAt.tendsto.comp hxadd
      have hh0 : Tendsto (fun t : ℝ => h.eval (x0 + t)) (𝓝 0) (𝓝 (h.eval x0)) :=
        h.continuous.continuousAt.tendsto.comp hxadd
      have hh1 : Tendsto (fun t : ℝ => h.derivative.eval (x0 + t)) (𝓝 0) (𝓝 (h.derivative.eval x0)) :=
        h.derivative.continuous.continuousAt.tendsto.comp hxadd
      have hh2 : Tendsto (fun t : ℝ => h.derivative.derivative.eval (x0 + t)) (𝓝 0) (𝓝 (h.derivative.derivative.eval x0)) :=
        h.derivative.derivative.continuous.continuousAt.tendsto.comp hxadd
      have hA : Tendsto Av (𝓝 0) (𝓝 (g.eval x0 + K⁻¹ * h.eval x0)) :=
        hg0.add (hh0.const_mul K⁻¹)
      have hB : Tendsto Bv (𝓝 0) (𝓝 ((m : ℝ) * g.eval x0)) := by
        simpa only [mul_zero, zero_mul, add_zero, id_eq] using
          ((hg0.const_mul (m : ℝ)).add (tendsto_id.mul hg1)).add (tendsto_id.mul (hh1.const_mul K⁻¹))
      have hC : Tendsto Cv (𝓝 0) (𝓝 ((m : ℝ) * ((m : ℝ) - 1) * g.eval x0)) := by
        simpa only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, id_eq] using
          (((hg0.const_mul ((m : ℝ) * ((m : ℝ) - 1))).add ((tendsto_id.const_mul (2 * (m : ℝ))).mul hg1)).add
            ((tendsto_id.pow 2).mul hg2)).add ((tendsto_id.pow 2).mul (hh2.const_mul K⁻¹))
      have hlim_eq : ((m : ℝ) * g.eval x0) ^ 2 -
          (g.eval x0 + K⁻¹ * h.eval x0) * ((m : ℝ) * ((m : ℝ) - 1) * g.eval x0) =
          -((m : ℝ) * (g.eval x0) ^ 2) := by
        rw [hK_inv]
        have hm1ne : (m : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          linarith
        field_simp [hm1ne]; ring
      rw [← hlim_eq]
      exact (hB.pow 2).sub (hA.mul hC)
    have hneg_lim : -((m : ℝ) * (g.eval x0) ^ 2) < 0 := by
      have : 0 < (m : ℝ) * (g.eval x0) ^ 2 := by positivity
      linarith
    have hev_neg := (tendsto_order.mp hlim_disc).2 0 hneg_lim
    obtain ⟨δt, hδt_p, hδt⟩ := Metric.eventually_nhds_iff.mp hev_neg
    obtain ⟨t, ht_pos, ht_le1, ht_le2⟩ :
        ∃ t : ℝ, 0 < t ∧ t ≤ δt / 2 ∧ t ≤ c * ((1 / 2 - t0) / 2) ^ ((1 : ℝ) / (m : ℝ)) :=
      ⟨min (δt / 2) (c * ((1 / 2 - t0) / 2) ^ ((1 : ℝ) / (m : ℝ))),
        lt_min (half_pos hδt_p)
          (mul_pos hc_pos (Real.rpow_pos_of_pos (show 0 < (1 / 2 - t0) / 2 by linarith only [ht0_lt]) _)),
        min_le_left _ _, min_le_right _ _⟩
    have hdisc_neg : (Bv t) ^ 2 - Av t * Cv t < 0 :=
      hδt (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith)
    have hε_mem : t0 + (t / c) ^ m ∈ Set.Icc (0 : ℝ) 1 := by
      have hle : t ≤ c * ((1 / 2 - t0) / 2) ^ ((1 : ℝ) / (m : ℝ)) := ht_le2
      have hd : t / c ≤ ((1 / 2 - t0) / 2) ^ ((1 : ℝ) / (m : ℝ)) := by
        rwa [div_le_iff₀ hc_pos, mul_comm]
      have hpow : (t / c) ^ m ≤ (1 / 2 - t0) / 2 := by
        calc (t / c) ^ m
            ≤ (((1 / 2 - t0) / 2) ^ ((1 : ℝ) / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hd m
          _ = (1 / 2 - t0) / 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (1 / 2 - t0) / 2),
                  one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one]
      have hnn : 0 ≤ (t / c) ^ m := pow_nonneg (div_pos ht_pos hc_pos).le m
      exact ⟨add_nonneg ht0_ge hnn, by linarith⟩
    have hP_eq : P t = (1 - (t0 + (t / c) ^ m)) • a + (t0 + (t / c) ^ m) • b := by
      ext k; simp only [P, ql, h, coeff_add, coeff_smul, coeff_sub, smul_eq_mul]; ring
    have hP_sp : (P t).Splits := hP_eq ▸ hab _ hε_mem
    have hP_ineq := splits_deriv_sq_ge hP_sp (x0 + t)
    have hdiv_pow : (t / c) ^ m = t ^ m * K⁻¹ := by
      rw [div_pow, hcm, div_eq_mul_inv]
    have hq_fac' : ql t0 = (X - C x0) ^ m * g := hg_fac
    have hP_ev : (P t).eval (x0 + t) = t ^ m * Av t := by
      change (ql t0 + ((t / c) ^ m) • h).eval (x0 + t) = t ^ m * Av t
      rw [hq_fac', hdiv_pow]
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_smul, smul_eq_mul,
        add_sub_cancel_left, Av]
      ring
    have hX0d : (X - C x0 : Polynomial ℝ).derivative = 1 := by simp
    have hd_q : (ql t0).derivative =
        C (m : ℝ) * (X - C x0) ^ (m - 1) * g + (X - C x0) ^ m * g.derivative := by
      rw [hq_fac', derivative_mul, derivative_pow, hX0d, mul_one, C_eq_natCast]
    have hP'_ev : (P t).derivative.eval (x0 + t) = t ^ (m - 1) * Bv t := by
      change (ql t0 + ((t / c) ^ m) • h).derivative.eval (x0 + t) = t ^ (m - 1) * Bv t
      rw [derivative_add, derivative_smul, hd_q, hdiv_pow]
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_smul, smul_eq_mul,
        add_sub_cancel_left, Bv]
      have htm : t ^ m = t ^ (m - 1) * t := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [htm]; ring
    have hd2_q : (ql t0).derivative.derivative =
        C ((m : ℝ) * ((m : ℝ) - 1)) * (X - C x0) ^ (m - 2) * g +
        C (2 * (m : ℝ)) * (X - C x0) ^ (m - 1) * g.derivative +
        (X - C x0) ^ m * g.derivative.derivative := by
      rw [hd_q, derivative_add, derivative_mul, derivative_mul, derivative_mul,
          derivative_C, zero_mul, zero_add,
          derivative_pow, derivative_pow, hX0d, mul_one, mul_one]
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hm_pos
      have hm2 : m - 1 - 1 = m - 2 := by omega
      rw [hm2, map_mul, map_mul, map_ofNat]
      rw [hm_cast]; ring
    have hP''_ev : (P t).derivative.derivative.eval (x0 + t) = t ^ (m - 2) * Cv t := by
      change (ql t0 + ((t / c) ^ m) • h).derivative.derivative.eval (x0 + t) = t ^ (m - 2) * Cv t
      rw [derivative_add, derivative_smul, derivative_add, derivative_smul, hd2_q, hdiv_pow]
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_smul, smul_eq_mul,
        add_sub_cancel_left, Cv]
      have htm1 : t ^ (m - 1) = t ^ (m - 2) * t := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      have htm : t ^ m = t ^ (m - 2) * t ^ 2 := by
        rw [← pow_add, show m - 2 + 2 = m by omega]
      rw [htm, htm1]; ring
    rw [hP_ev, hP'_ev, hP''_ev] at hP_ineq
    have hpow_eq : (t ^ (m - 1)) ^ 2 = t ^ m * t ^ (m - 2) := by
      rw [← pow_mul, ← pow_add, show (m - 1) * 2 = m + (m - 2) by omega]
    have hprod_pos : 0 < t ^ m * t ^ (m - 2) := by positivity
    nlinarith

/-! ### Part 6: Expected characteristic polynomial = mixed polynomial, real-rootedness, and induction -/

private noncomputable def mixedPoly {V : Type*} [Fintype V] [DecidableEq V] :
    (r : ℕ) → Matrix V V ℝ → (Fin r → V × V) → (Fin r → ℝ) → Polynomial ℝ
  | 0, B, _, _ => (-B).charpoly
  | r + 1, B, e, wt =>
    (1 - wt 0) • mixedPoly r (B - edgeRank1 (e 0).1 (e 0).2 1) (e ∘ Fin.succ) (wt ∘ Fin.succ) +
    wt 0 • mixedPoly r (B - edgeRank1 (e 0).1 (e 0).2 (-1)) (e ∘ Fin.succ) (wt ∘ Fin.succ)

private lemma mixedPoly_monic_deg {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (B : Matrix V V ℝ) (e : Fin r → V × V) (wt : Fin r → ℝ),
      (mixedPoly r B e wt).Monic ∧ (mixedPoly r B e wt).natDegree = Fintype.card V
  | 0, B, _, _ => ⟨Matrix.charpoly_monic (-B), Matrix.charpoly_natDegree_eq_dim (-B)⟩
  | r + 1, B, e, wt => by
    obtain ⟨hm0, hd0⟩ := mixedPoly_monic_deg r (B - edgeRank1 (e 0).1 (e 0).2 1)
      (e ∘ Fin.succ) (wt ∘ Fin.succ)
    obtain ⟨hm1, hd1⟩ := mixedPoly_monic_deg r (B - edgeRank1 (e 0).1 (e 0).2 (-1))
      (e ∘ Fin.succ) (wt ∘ Fin.succ)
    set n := Fintype.card V
    have hle : (mixedPoly (r + 1) B e wt).natDegree ≤ n :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans hd0.le)
        ((natDegree_smul_le _ _).trans hd1.le))
    have hcn : (mixedPoly (r + 1) B e wt).coeff n = 1 := by
      have h0 : (mixedPoly r (B - edgeRank1 (e 0).1 (e 0).2 1) (e ∘ Fin.succ) (wt ∘ Fin.succ)).coeff n = 1 :=
        hd0 ▸ hm0.coeff_natDegree
      have h1 : (mixedPoly r (B - edgeRank1 (e 0).1 (e 0).2 (-1)) (e ∘ Fin.succ) (wt ∘ Fin.succ)).coeff n = 1 :=
        hd1 ▸ hm1.coeff_natDegree
      simp only [mixedPoly, coeff_add, coeff_smul, smul_eq_mul, h0, h1]; ring
    have hdeg : (mixedPoly (r + 1) B e wt).natDegree = n :=
      le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcn]; norm_num))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn], hdeg⟩

private lemma pderiv_comm_local {σ R : Type*} [DecidableEq σ] [CommRing R] (i j : σ)
    (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p₁ k ih =>
    simp only [MvPolynomial.pderiv_mul, map_add, ih]
    have h1i : MvPolynomial.pderiv i (1 : MvPolynomial σ R) = 0 := by
      simpa using (MvPolynomial.pderiv_C (i := i) (a := (1 : R)))
    have h1j : MvPolynomial.pderiv j (1 : MvPolynomial σ R) = 0 := by
      simpa using (MvPolynomial.pderiv_C (i := j) (a := (1 : R)))
    by_cases hk1 : k = i <;> by_cases hk2 : k = j
    · subst hk1; subst hk2
      simp only [MvPolynomial.pderiv_X_self, mul_one, map_add, MvPolynomial.pderiv_mul, h1i]
    · subst hk1
      simp only [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hk2, mul_one,
        mul_zero, add_zero, map_zero, map_add, MvPolynomial.pderiv_mul, h1j]
    · subst hk2
      simp only [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hk1, mul_one,
        mul_zero, add_zero, map_zero, map_add, MvPolynomial.pderiv_mul, h1i]
    · simp only [MvPolynomial.pderiv_X_of_ne hk1, MvPolynomial.pderiv_X_of_ne hk2,
        mul_zero, add_zero, map_zero, MvPolynomial.pderiv_mul]

private noncomputable def applyOneSubList {σ R : Type*} [DecidableEq σ] [CommRing R] :
    List σ → MvPolynomial σ R → MvPolynomial σ R
  | [], p => p
  | i :: l, p => applyOneSubList l (p - MvPolynomial.pderiv i p)

private lemma applyOneSubList_add {σ R : Type*} [DecidableEq σ] [CommRing R]
    (l : List σ) (p q : MvPolynomial σ R) :
    applyOneSubList l (p + q) = applyOneSubList l p + applyOneSubList l q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih =>
    simp only [applyOneSubList, map_add]
    rw [show p + q - (MvPolynomial.pderiv i p + MvPolynomial.pderiv i q) =
        (p - MvPolynomial.pderiv i p) + (q - MvPolynomial.pderiv i q) by ring]
    exact ih _ _

private lemma applyOneSubList_C_mul {σ R : Type*} [DecidableEq σ] [CommRing R]
    (l : List σ) (c : R) (p : MvPolynomial σ R) :
    applyOneSubList l (MvPolynomial.C c * p) = MvPolynomial.C c * applyOneSubList l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    simp only [applyOneSubList, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
    rw [show MvPolynomial.C c * p - MvPolynomial.C c * MvPolynomial.pderiv i p =
        MvPolynomial.C c * (p - MvPolynomial.pderiv i p) by ring]
    exact ih _

private lemma applyOneSubList_realStable {σ : Type*} [DecidableEq σ]
    (l : List σ) {p : MvPolynomial σ ℂ} (hp : RealStable p) :
    RealStable (applyOneSubList l p) := by
  induction l generalizing p with
  | nil => exact hp
  | cons i l ih => exact ih (realStable_one_sub_pderiv i hp)

private lemma applyOneSubList_map {σ R S : Type*} [DecidableEq σ] [CommRing R] [CommRing S]
    (l : List σ) (f : R →+* S) (p : MvPolynomial σ R) :
    MvPolynomial.map f (applyOneSubList l p) = applyOneSubList l (MvPolynomial.map f p) := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    simp only [applyOneSubList, map_sub]
    have hpd : MvPolynomial.map f (MvPolynomial.pderiv i p) =
        MvPolynomial.pderiv i (MvPolynomial.map f p) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ k ihp =>
        simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.map_X, ihp]
        by_cases hk : k = i
        · subst hk; simp only [MvPolynomial.pderiv_X_self, map_one]
        · simp only [MvPolynomial.pderiv_X_of_ne hk, map_zero]
    calc MvPolynomial.map f (applyOneSubList l (p - MvPolynomial.pderiv i p))
        = applyOneSubList l (MvPolynomial.map f (p - MvPolynomial.pderiv i p)) := ih _
      _ = applyOneSubList l (MvPolynomial.map f p - MvPolynomial.pderiv i (MvPolynomial.map f p)) := by
          rw [map_sub, hpd]

private lemma eval_update_zero_pderiv_of_ne {σ R : Type*} [DecidableEq σ] [CommRing R]
    (i j : σ) (hij : i ≠ j) (p : MvPolynomial σ R) :
    MvPolynomial.aeval (Function.update (fun k => (MvPolynomial.X k : MvPolynomial σ R)) j 0)
      (MvPolynomial.pderiv i p) =
    MvPolynomial.pderiv i
      (MvPolynomial.aeval (Function.update (fun k => (MvPolynomial.X k : MvPolynomial σ R)) j 0) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X p₁ k ih =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X, ih]
    by_cases hk1 : k = j
    · subst hk1
      simp only [Function.update_self, MvPolynomial.pderiv_X_of_ne hij.symm, mul_zero,
        map_zero, add_zero]
    · simp only [Function.update_of_ne hk1]
      by_cases hk2 : k = i
      · subst hk2; simp only [MvPolynomial.pderiv_X_self, map_one]
      · simp only [MvPolynomial.pderiv_X_of_ne hk2, map_zero]

private lemma eval_update_zero_applyOneSubList {σ R : Type*} [DecidableEq σ] [CommRing R]
    (l : List σ) (j : σ) (hjl : j ∉ l) (p : MvPolynomial σ R) :
    MvPolynomial.aeval (Function.update (fun k => (MvPolynomial.X k : MvPolynomial σ R)) j 0) (applyOneSubList l p) =
      applyOneSubList l (MvPolynomial.aeval (Function.update (fun k => (MvPolynomial.X k : MvPolynomial σ R)) j 0) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    have hne : i ≠ j := fun h => hjl (by simp [h])
    have hjl' : j ∉ l := fun h => hjl (by simp [h])
    simp only [applyOneSubList]
    rw [ih hjl', map_sub, eval_update_zero_pderiv_of_ne i j hne]

private noncomputable def evalZ0 {r : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial (Option (Fin r)) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun o => match o with | none => Polynomial.X | some _ => 0

private noncomputable def edgeMix {V : Type*} [DecidableEq V] (e : V × V) (w : ℝ) :
    Matrix V V ℝ :=
  (1 - w) • edgeRank1 e.1 e.2 1 + w • edgeRank1 e.1 e.2 (-1)

private noncomputable def pencilDet {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (B : Matrix V V ℝ) (e : Fin r → V × V) (wt : Fin r → ℝ) :
    MvPolynomial (Option (Fin r)) ℝ :=
  ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℝ) • (1 : Matrix V V _) +
    B.map MvPolynomial.C +
    ∑ j : Fin r, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin r)) ℝ) •
      (edgeMix (e j) (wt j)).map MvPolynomial.C).det

private lemma evalZ0_applyOneSub_pencilDet {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (B : Matrix V V ℝ) (e : Fin r → V × V) (wt : Fin r → ℝ),
      (∀ j, (e j).1 ≠ (e j).2) →
      evalZ0 (applyOneSubList ((List.finRange r).map some) (pencilDet B e wt)) =
        mixedPoly r B e wt := by
  intro r
  induction r with
  | zero =>
    intro B e wt _
    simp only [List.finRange_zero, List.map_nil, applyOneSubList, pencilDet, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, mixedPoly, Matrix.charpoly, Matrix.charmatrix]
    change (evalZ0 (r := 0) (R := ℝ)).toRingHom _ = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [evalZ0, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.neg_apply, smul_eq_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      sub_eq_add_neg]
    by_cases hik : i = j <;> simp [hik]
  | succ r ih =>
    intro B e wt he
    set z0 : Option (Fin (r + 1)) := some 0
    set ltail : List (Option (Fin (r + 1))) := (List.finRange r).map (fun j => some j.succ)
    have hlist : (List.finRange (r + 1)).map some = z0 :: ltail := by
      simp [List.finRange_succ, z0, ltail, List.map_map, Function.comp_def]
    rw [hlist, applyOneSubList]
    have hnotmem : z0 ∉ ltail := by
      simp [z0, ltail]
    -- Factor evalZ0 through setting z0 := 0 first!
    let ev0 : MvPolynomial (Option (Fin (r + 1))) ℝ →ₐ[ℝ] MvPolynomial (Option (Fin (r + 1))) ℝ :=
      MvPolynomial.aeval (Function.update (fun k => MvPolynomial.X k) z0 0)
    have hev_fac : ∀ p : MvPolynomial (Option (Fin (r + 1))) ℝ,
        evalZ0 p = evalZ0 (ev0 p) := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [evalZ0, ev0]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ k ihp =>
        simp only [map_mul, ihp, ev0, MvPolynomial.aeval_X]
        by_cases hk : k = z0
        · subst hk; simp [evalZ0, z0]
        · simp [Function.update_of_ne hk]
    rw [hev_fac, eval_update_zero_applyOneSubList ltail z0 hnotmem]
    -- Compute ev0 (pencilDet - pderiv z0 pencilDet) via eval0_step_unit!
    let emb : Option (Fin r) → Option (Fin (r + 1)) := Option.map Fin.succ
    let prj : Option (Fin (r + 1)) → MvPolynomial (Option (Fin r)) ℝ := fun o =>
      match o with
      | none => MvPolynomial.X none
      | some j => Fin.cases 0 (fun j' => MvPolynomial.X (some j')) j
    let drop0 : MvPolynomial (Option (Fin (r + 1))) ℝ →ₐ[ℝ] MvPolynomial (Option (Fin r)) ℝ :=
      MvPolynomial.aeval prj
    let lift0 : MvPolynomial (Option (Fin r)) ℝ →ₐ[ℝ] MvPolynomial (Option (Fin (r + 1))) ℝ :=
      MvPolynomial.rename emb
    set M0 : Matrix V V (MvPolynomial (Option (Fin r)) ℝ) :=
      (MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℝ) • (1 : Matrix V V _) +
      B.map MvPolynomial.C +
      ∑ j : Fin r, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin r)) ℝ) •
        (edgeMix (e j.succ) (wt j.succ)).map MvPolynomial.C
    let ψ : MvPolynomial (Option (Fin (r + 1))) ℝ →ₐ[ℝ]
        MvPolynomial Unit (MvPolynomial (Option (Fin r)) ℝ) :=
      MvPolynomial.aeval fun o => match o with
        | none => MvPolynomial.C (MvPolynomial.X none)
        | some j => Fin.cases (MvPolynomial.X ())
            (fun j' => MvPolynomial.C (MvPolynomial.X (some j'))) j
    have hψ_pen : ψ (pencilDet B e wt) =
        (M0.map MvPolynomial.C + (MvPolynomial.X () : MvPolynomial Unit (MvPolynomial (Option (Fin r)) ℝ)) •
          (edgeMix (e 0) (wt 0)).map (MvPolynomial.C ∘ algebraMap ℝ (MvPolynomial (Option (Fin r)) ℝ))).det := by
      change ψ.toRingHom _ = _
      dsimp only [pencilDet]
      rw [RingHom.map_det]
      congr 1; ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_sum,
        M0, Fin.sum_univ_succ, Function.comp_apply, MvPolynomial.algebraMap_eq]
      by_cases hik : i = k
      · subst hik; simp [ψ]; ring
      · simp [ψ, hik]; ring
    have hψ_ev : ∀ p : MvPolynomial (Option (Fin (r + 1))) ℝ,
        drop0 p = MvPolynomial.eval (0 : Unit → MvPolynomial (Option (Fin r)) ℝ) (ψ p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [drop0, ψ]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ o ihp =>
        simp only [map_mul, ihp, drop0, ψ, MvPolynomial.aeval_X, prj]
        cases o with
        | none => simp
        | some j => refine Fin.cases ?_ ?_ j <;> simp
    have hψ_pd : ∀ p : MvPolynomial (Option (Fin (r + 1))) ℝ,
        MvPolynomial.eval (0 : Unit → MvPolynomial (Option (Fin r)) ℝ)
          (ψ (MvPolynomial.pderiv z0 p)) =
        MvPolynomial.eval (0 : Unit → MvPolynomial (Option (Fin r)) ℝ)
          (MvPolynomial.pderiv () (ψ p)) := by
      intro p
      have hstrong : ∀ q : MvPolynomial (Option (Fin (r + 1))) ℝ,
          ψ (MvPolynomial.pderiv z0 q) = MvPolynomial.pderiv () (ψ q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [ψ]
        | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | mul_X q₁ o ihq =>
          simp only [MvPolynomial.pderiv_mul, map_add, map_mul, ihq, ψ, MvPolynomial.aeval_X]
          cases o with
          | none => simp [z0, MvPolynomial.pderiv_X_of_ne (by simp [z0] : (none : Option (Fin (r + 1))) ≠ z0)]
          | some j =>
            refine Fin.cases ?_ (fun j' => ?_) j
            · simp [z0]
            · simp [z0, MvPolynomial.pderiv_X_of_ne (show some j'.succ ≠ z0 by simp [z0])]
      rw [hstrong p]
    have hstep_drop : drop0 (pencilDet B e wt - MvPolynomial.pderiv z0 (pencilDet B e wt)) =
        MvPolynomial.C (1 - wt 0) * pencilDet (B - edgeRank1 (e 0).1 (e 0).2 1) (e ∘ Fin.succ) (wt ∘ Fin.succ) +
        MvPolynomial.C (wt 0) * pencilDet (B - edgeRank1 (e 0).1 (e 0).2 (-1)) (e ∘ Fin.succ) (wt ∘ Fin.succ) := by
      rw [map_sub, hψ_ev, hψ_ev, hψ_pd, ← map_sub, hψ_pen]
      have hstep := eval0_step_unit M0 (e 0).1 (e 0).2 (he 0) (wt 0)
      rw [show (edgeMix (e 0) (wt 0)) =
          (1 - wt 0) • edgeRank1 (e 0).1 (e 0).2 1 + wt 0 • edgeRank1 (e 0).1 (e 0).2 (-1) from rfl]
      refine hstep.trans ?_
      simp only [MvPolynomial.algebraMap_eq]
      dsimp only [pencilDet]
      refine congrArg₂ (· + ·)
        (congrArg (MvPolynomial.C (1 - wt 0) * ·) (congrArg Matrix.det ?_))
        (congrArg (MvPolynomial.C (wt 0) * ·) (congrArg Matrix.det ?_))
      · ext i k
        simp only [M0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.map_apply, Matrix.one_apply, MvPolynomial.algebraMap_eq, smul_eq_mul,
          Function.comp_apply, map_sub]
        ring
      · ext i k
        simp only [M0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.map_apply, Matrix.one_apply, MvPolynomial.algebraMap_eq, smul_eq_mul,
          Function.comp_apply, map_sub]
        ring
    have hev0_eq : ∀ p : MvPolynomial (Option (Fin (r + 1))) ℝ,
        ev0 p = lift0 (drop0 p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [ev0, lift0, drop0]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ o ihp =>
        simp only [map_mul, ihp, ev0, lift0, drop0, MvPolynomial.aeval_X, prj]
        cases o with
        | none => simp [z0, emb]
        | some j => refine Fin.cases ?_ (fun j' => ?_) j <;> simp [z0, emb]
    have hren_comm : ∀ (l : List (Option (Fin r))) (q : MvPolynomial (Option (Fin r)) ℝ),
        applyOneSubList (l.map emb) (lift0 q) = lift0 (applyOneSubList l q) := by
      intro l
      induction l with
      | nil => intro q; rfl
      | cons a l ihl =>
        intro q
        simp only [List.map_cons, applyOneSubList, ← map_sub]
        have hpd : MvPolynomial.pderiv (emb a) (lift0 q) = lift0 (MvPolynomial.pderiv a q) := by
          have hinj : Function.Injective emb := Option.map_injective (Fin.succ_injective r)
          induction q using MvPolynomial.induction_on with
          | C c => simp [lift0]
          | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | mul_X q₁ b ihq =>
            simp only [MvPolynomial.pderiv_mul, map_add, map_mul, ihq, lift0,
              MvPolynomial.rename_X]
            by_cases hb : b = a
            · subst hb; simp
            · have hne : emb b ≠ emb a := fun h => hb (hinj h)
              simp only [MvPolynomial.pderiv_X_of_ne hb, MvPolynomial.pderiv_X_of_ne hne,
                mul_zero, add_zero, map_zero]
        rw [hpd, ← map_sub, ihl]
    have hevalZ0_lift : ∀ q : MvPolynomial (Option (Fin r)) ℝ, evalZ0 (lift0 q) = evalZ0 q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [evalZ0, lift0]
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X q₁ a ihq =>
        rw [map_mul, map_mul, ihq, map_mul]
        cases a <;> simp [evalZ0, lift0, emb]
    have hlt_map : ltail = ((List.finRange r).map some).map emb := by
      simp [ltail, emb, List.map_map, Function.comp_def]
    rw [hev0_eq, hstep_drop, hlt_map, hren_comm, hevalZ0_lift,
        applyOneSubList_add, applyOneSubList_C_mul, applyOneSubList_C_mul,
        map_add, map_mul, map_mul]
    have hc_ev : ∀ c : ℝ, evalZ0 (r := r) (MvPolynomial.C c) = Polynomial.C c := fun c => by
      simp [evalZ0]
    rw [hc_ev, hc_ev,
        ih (B - edgeRank1 (e 0).1 (e 0).2 1) (e ∘ Fin.succ) (wt ∘ Fin.succ) (fun j => he j.succ),
        ih (B - edgeRank1 (e 0).1 (e 0).2 (-1)) (e ∘ Fin.succ) (wt ∘ Fin.succ) (fun j => he j.succ)]
    simp [mixedPoly, Polynomial.smul_eq_C_mul]

private lemma mixedPoly_splits {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (B : Matrix V V ℝ) (hB : B.IsSymm) (e : Fin r → V × V) (he : ∀ j, (e j).1 ≠ (e j).2)
    (wt : Fin r → ℝ) (hwt : ∀ j, wt j ∈ Set.Icc (0 : ℝ) 1) :
    (mixedPoly r B e wt).Splits := by
  have hmix_symm : ∀ j, (edgeMix (e j) (wt j)).IsSymm := fun j => by
    ext i k
    have h0 : edgeRank1 (e j).1 (e j).2 1 k i = edgeRank1 (e j).1 (e j).2 1 i k :=
      congr_fun (congr_fun (edgeRank1_symm (e j).1 (e j).2 1) i) k
    have h1 : edgeRank1 (e j).1 (e j).2 (-1) k i = edgeRank1 (e j).1 (e j).2 (-1) i k :=
      congr_fun (congr_fun (edgeRank1_symm (e j).1 (e j).2 (-1)) i) k
    simp only [edgeMix, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h0, h1]
  have hmix_psd : ∀ j (v : V → ℝ),
      0 ≤ ∑ i : V, v i * ∑ k : V, edgeMix (e j) (wt j) i k * v k := fun j v => by
    have heq : ∑ i : V, v i * ∑ k : V, edgeMix (e j) (wt j) i k * v k =
        (1 - wt j) * (∑ i : V, v i * ∑ k : V, edgeRank1 (e j).1 (e j).2 1 i k * v k) +
        wt j * (∑ i : V, v i * ∑ k : V, edgeRank1 (e j).1 (e j).2 (-1) i k * v k) := by
      simp only [edgeMix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact add_nonneg
      (mul_nonneg (by linarith [(hwt j).2]) (edgeRank1_psd _ _ _ _))
      (mul_nonneg (hwt j).1 (edgeRank1_psd _ _ _ _))
  set Q : MvPolynomial (Option (Fin r)) ℝ :=
    applyOneSubList ((List.finRange r).map some) (pencilDet B e wt)
  set QC : MvPolynomial (Option (Fin r)) ℂ := MvPolynomial.map Complex.ofRealHom Q
  have hQC_rs : RealStable QC := by
    have hmap_pen : QC = applyOneSubList ((List.finRange r).map some)
        (MvPolynomial.map Complex.ofRealHom (pencilDet B e wt)) :=
      applyOneSubList_map _ _ _
    rw [hmap_pen]
    refine applyOneSubList_realStable _ ?_
    have hpen_eq : MvPolynomial.map Complex.ofRealHom (pencilDet B e wt) =
        ((MvPolynomial.X none : MvPolynomial (Option (Fin r)) ℂ) • (1 : Matrix V V (MvPolynomial (Option (Fin r)) ℂ)) +
          B.map (fun x => MvPolynomial.C (x : ℂ)) +
          ∑ j : Fin r, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin r)) ℂ) •
            (edgeMix (e j) (wt j)).map (fun x => MvPolynomial.C (x : ℂ))).det := by
      simp only [pencilDet]
      rw [RingHom.map_det]
      congr 1; ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_sum,
        MvPolynomial.map_X, MvPolynomial.map_C]
      congr 1; congr 1
      by_cases hik : i = k <;> simp [hik]
    rw [hpen_eq]
    exact realStable_det_pencil B hB (fun j => edgeMix (e j) (wt j)) hmix_symm hmix_psd
  set p : Polynomial ℝ := mixedPoly r B e wt
  have hp_eq : evalZ0 Q = p := evalZ0_applyOneSub_pencilDet r B e wt he
  set pC : Polynomial ℂ := p.map Complex.ofRealHom
  have hp_mon : p.Monic := (mixedPoly_monic_deg r B e wt).1
  have hpC_ne : pC ≠ 0 := by
    intro h0; exact hp_mon.ne_zero (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (by simpa [pC] using h0))
  -- Apply Hurwitz to f_n(x) = QC(x, I/(n+1), ..., I/(n+1)) → pC(x)!
  let evN : ℕ → MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial ℂ := fun n =>
    MvPolynomial.aeval fun o => match o with
      | none => Polynomial.X
      | some _ => Polynomial.C (Complex.I / ((n : ℂ) + 1))
  let f : ℕ → Polynomial ℂ := fun n => evN n QC
  have hdeg : ∀ n, (f n).natDegree ≤ QC.totalDegree := fun n => by
    have hsum : ∀ q : MvPolynomial (Option (Fin r)) ℂ, (evN n q).natDegree ≤ q.totalDegree := by
      intro q
      rw [show (evN n q) = ∑ d ∈ q.support, evN n (MvPolynomial.monomial d (q.coeff d)) by
        conv_lhs => rw [MvPolynomial.as_sum q]; rw [map_sum]]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
      have hterm : (evN n (MvPolynomial.monomial d (q.coeff d))).natDegree ≤ d.sum (fun _ k => k) := by
        rw [MvPolynomial.monomial_eq, map_mul]
        rw [show (evN n) (d.prod fun i e => MvPolynomial.X i ^ e) =
            ∏ i ∈ d.support, (evN n (MvPolynomial.X i)) ^ d i by
          rw [Finsupp.prod, map_prod]
          refine Finset.prod_congr rfl fun i _ => map_pow _ _ _]
        refine (natDegree_mul_le).trans ?_
        have hlc : (evN n (MvPolynomial.C (q.coeff d))).natDegree = 0 := by simp [evN]
        rw [hlc, zero_add]
        refine (natDegree_prod_le _ _).trans ?_
        rw [Finsupp.sum]
        refine Finset.sum_le_sum fun o _ => ?_
        refine (natDegree_pow_le).trans ?_
        cases o with
        | none => simp [evN]
        | some _ => simp [evN]
      exact hterm.trans (Finset.le_sup (f := fun s => s.sum fun _ k => k) hd)
    exact hsum QC
  have hcoeff_tend : ∀ k : ℕ, Tendsto (fun n => (f n).coeff k) atTop (𝓝 (pC.coeff k)) := by
    have hlim_eq : evalZ0 QC = pC := by
      rw [show pC = (evalZ0 Q).map Complex.ofRealHom by rw [hp_eq]]
      have aux : ∀ q : MvPolynomial (Option (Fin r)) ℝ,
          evalZ0 (MvPolynomial.map Complex.ofRealHom q) = (evalZ0 q).map Complex.ofRealHom := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [evalZ0]
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q₁ o ihq =>
          rw [map_mul, MvPolynomial.map_X, map_mul, ihq, map_mul]
          congr 1
          cases o <;> simp [evalZ0]
      exact aux Q
    rw [← hlim_eq]
    have haux : ∀ q : MvPolynomial (Option (Fin r)) ℂ,
        ∀ k : ℕ, Tendsto (fun n => (evN n q).coeff k) atTop (𝓝 ((evalZ0 q).coeff k)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => intro k; simp [evN, evalZ0]
      | add q₁ q₂ ih₁ ih₂ =>
        intro k
        simpa [map_add, coeff_add] using (ih₁ k).add (ih₂ k)
      | mul_X q₁ o ihq =>
        intro k
        cases o with
        | none =>
          cases k with
          | zero => simp [evN, evalZ0]
          | succ k =>
            simp only [evN, evalZ0, map_mul, MvPolynomial.aeval_X, coeff_mul_X]
            exact ihq k
        | some _ =>
          have hI : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
            have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).const_mul Complex.I
            simpa [div_eq_mul_inv] using hc
          have hmul := (ihq k).mul hI
          simpa [evN, evalZ0, coeff_mul_C] using hmul
    exact haux QC
  have hfn_nz : ∀ n (z : ℂ), 0 < z.im → (f n).eval z ≠ 0 := fun n z hz => by
    have hev : (f n).eval z = MvPolynomial.eval
        (fun o => match o with | none => z | some _ => Complex.I / ((n : ℂ) + 1)) QC := by
      change (evN n QC).eval z = _
      induction QC using MvPolynomial.induction_on with
      | C c => simp [evN]
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X q₁ o ihq => simp only [map_mul, eval_mul, ihq, evN, MvPolynomial.aeval_X, MvPolynomial.eval_X]; cases o <;> simp
    rw [hev]
    refine hQC_rs _ fun o => ?_
    cases o with
    | none => exact hz
    | some _ =>
      have him : (Complex.I / ((n : ℂ) + 1)).im = 1 / ((n : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.div_ofReal_im, Complex.I_im]
      rw [him]; positivity
  have hpC_uhp : ∀ z : ℂ, 0 < z.im → pC.eval z ≠ 0 :=
    hurwitz_limit hpC_ne hdeg hcoeff_tend hfn_nz
  -- Every complex root of pC is real -> p.Splits!
  have hall_real : ∀ z : ℂ, pC.eval z = 0 → z.im = 0 := fun z hz => by
    have h1 : z.im ≤ 0 := not_lt.mp fun hpos => hpC_uhp z hpos hz
    have hconj : pC.eval (star z) = 0 := by
      have h1 := Polynomial.aeval_conj p z
      have h2 : Polynomial.aeval z p = pC.eval z := by
        simp only [pC, Polynomial.aeval_def, Polynomial.eval_map]; rfl
      have h3 : Polynomial.aeval ((starRingEnd ℂ) z) p = pC.eval (star z) := by
        simp only [pC, Polynomial.aeval_def, Polynomial.eval_map, Complex.star_def]; rfl
      rw [h2, h3, hz, map_zero] at h1
      exact h1
    have h2 : (star z).im ≤ 0 := not_lt.mp fun hpos => hpC_uhp (star z) hpos hconj
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  rw [Polynomial.splits_iff_card_roots]
  have hspC : pC.Splits := IsAlgClosed.splits pC
  have hcardC : pC.roots.card = p.natDegree := by
    rw [← hspC.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hmap_roots : p.roots.map Complex.ofRealHom = pC.roots := by
    ext z
    by_cases hz : z.im = 0
    · have hzeq : z = (z.re : ℂ) := Complex.ext rfl hz
      rw [hzeq, show (z.re : ℂ) = Complex.ofRealHom z.re from rfl,
          Multiset.count_map_eq_count' Complex.ofRealHom _ Complex.ofReal_injective,
          Polynomial.count_roots, Polynomial.count_roots]
      have hmap_dvd : ∀ m : ℕ, (Polynomial.X - Polynomial.C (z.re : ℂ)) ^ m ∣ pC ↔
          (Polynomial.X - Polynomial.C z.re) ^ m ∣ p := fun m => by
        constructor
        · intro hd
          exact (Polynomial.map_dvd_map Complex.ofRealHom Complex.ofReal_injective
            ((monic_X_sub_C z.re).pow m)).mp (by simpa [pC] using hd)
        · intro hd
          simpa [pC] using Polynomial.map_dvd Complex.ofRealHom hd
      exact le_antisymm
        ((Polynomial.le_rootMultiplicity_iff hpC_ne).mpr
          ((hmap_dvd _).mpr (Polynomial.pow_rootMultiplicity_dvd p z.re)))
        ((Polynomial.le_rootMultiplicity_iff hp_mon.ne_zero).mpr
          ((hmap_dvd _).mp (Polynomial.pow_rootMultiplicity_dvd pC (z.re : ℂ))))
    · have h1 : (p.roots.map Complex.ofRealHom).count z = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hmem
        exact hz (by simp)
      have h2 : pC.roots.count z = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hz (hall_real z ((mem_roots hpC_ne).mp hmem))
      rw [h1, h2]
  rw [← Multiset.card_map Complex.ofRealHom, hmap_roots, hcardC]

private lemma mixedPoly_eq_avg {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (B : Matrix V V ℝ) (e : Fin r → V × V) (wt : Fin r → ℝ),
      mixedPoly r B e wt =
        ∑ t : Fin r → Fin 2,
          (∏ j : Fin r, if t j = 0 then 1 - wt j else wt j) •
            (-(B - ∑ j : Fin r, edgeRank1 (e j).1 (e j).2 (if t j = 0 then 1 else -1))).charpoly := by
  intro r
  induction r with
  | zero =>
    intro B e wt
    simp [mixedPoly]
  | succ r ih =>
    intro B e wt
    rw [mixedPoly, ih, ih, Finset.smul_sum, Finset.smul_sum]
    have hsplit : (∑ t : Fin (r + 1) → Fin 2,
        (∏ j : Fin (r + 1), if t j = 0 then 1 - wt j else wt j) •
          (-(B - ∑ j : Fin (r + 1),
            edgeRank1 (e j).1 (e j).2 (if t j = 0 then 1 else -1))).charpoly) =
      (∑ t' : Fin r → Fin 2,
        ((1 - wt 0) * ∏ j : Fin r, if t' j = 0 then 1 - wt j.succ else wt j.succ) •
          (-(B - edgeRank1 (e 0).1 (e 0).2 1 - ∑ j : Fin r,
            edgeRank1 (e j.succ).1 (e j.succ).2 (if t' j = 0 then 1 else -1))).charpoly) +
      (∑ t' : Fin r → Fin 2,
        (wt 0 * ∏ j : Fin r, if t' j = 0 then 1 - wt j.succ else wt j.succ) •
          (-(B - edgeRank1 (e 0).1 (e 0).2 (-1) - ∑ j : Fin r,
            edgeRank1 (e j.succ).1 (e j.succ).2 (if t' j = 0 then 1 else -1))).charpoly) := by
      let eqv : (Fin 2 × (Fin r → Fin 2)) ≃ (Fin (r + 1) → Fin 2) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun t => (t 0, t ∘ Fin.succ)
          left_inv := fun ⟨a, t'⟩ => by ext <;> simp
          right_inv := fun t => by funext i; refine Fin.cases (by simp) (fun j => by simp) i }
      rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [eqv, Fin.prod_univ_succ, Fin.sum_univ_succ, sub_sub]
    rw [hsplit]
    congr 1 <;> refine Finset.sum_congr rfl fun t' _ => by simp [smul_smul]

private lemma exists_sign_mixedPoly {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℝ) (hB : B.IsSymm) :
    ∀ (r : ℕ) (e : Fin r → V × V) (he : ∀ j, (e j).1 ≠ (e j).2),
      ∃ t : Fin r → Fin 2,
        OMA.S_mo_215810_c2.maxRoot (-(B - ∑ j : Fin r,
          edgeRank1 (e j).1 (e j).2 (if t j = 0 then 1 else -1))).charpoly ≤
        OMA.S_mo_215810_c2.maxRoot (mixedPoly r B e (fun _ => 1 / 2)) := by
  intro r
  induction r generalizing B with
  | zero =>
    intro e _
    exact ⟨Fin.elim0, by simp [mixedPoly]⟩
  | succ r ih =>
    intro e he
    let B0 := B - edgeRank1 (e 0).1 (e 0).2 1
    let B1 := B - edgeRank1 (e 0).1 (e 0).2 (-1)
    let p0 := mixedPoly r B0 (e ∘ Fin.succ) (fun _ => 1 / 2)
    let p1 := mixedPoly r B1 (e ∘ Fin.succ) (fun _ => 1 / 2)
    have hp0_md := mixedPoly_monic_deg r B0 (e ∘ Fin.succ) (fun _ => 1 / 2)
    have hp1_md := mixedPoly_monic_deg r B1 (e ∘ Fin.succ) (fun _ => 1 / 2)
    have hsp : ∀ w ∈ Set.Icc (0 : ℝ) 1, ((1 - w) • p0 + w • p1).Splits := fun w hw => by
      have heq : (1 - w) • p0 + w • p1 =
          mixedPoly (r + 1) B e (Fin.cons w (fun _ => 1 / 2)) := by
        simp [mixedPoly, p0, p1, B0, B1, Function.comp_def]
      rw [heq]
      refine mixedPoly_splits B hB e he _ fun j => ?_
      refine Fin.cases hw (fun _ => by constructor <;> norm_num) j
    obtain ⟨b, hb⟩ := mss_lemma_4_2 (Fintype.card V) p0 p1 hp0_md.1 hp1_md.1 hp0_md.2 hp1_md.2 hsp
    have hmid : (1 / 2 : ℝ) • (p0 + p1) = mixedPoly (r + 1) B e (fun _ => 1 / 2) := by
      simp only [mixedPoly, p0, p1, B0, B1, Function.comp_def, smul_add]
      congr 1; norm_num
    rw [hmid] at hb
    have hB0s : B0.IsSymm := hB.sub (edgeRank1_symm _ _ _)
    have hB1s : B1.IsSymm := hB.sub (edgeRank1_symm _ _ _)
    cases b with
    | false =>
      obtain ⟨t', ht'⟩ := ih B0 hB0s (e ∘ Fin.succ) (fun j => he j.succ)
      refine ⟨Fin.cons 0 t', ?_⟩
      have hmat : B - ∑ j : Fin (r + 1),
          edgeRank1 (e j).1 (e j).2 (if Fin.cons (α := fun _ => Fin 2) 0 t' j = 0 then 1 else -1) =
          B0 - ∑ j : Fin r, edgeRank1 ((e ∘ Fin.succ) j).1 ((e ∘ Fin.succ) j).2
            (if t' j = 0 then 1 else -1) := by
        simp [B0, Fin.sum_univ_succ, sub_sub]
      rw [hmat]
      exact le_trans ht' hb
    | true =>
      obtain ⟨t', ht'⟩ := ih B1 hB1s (e ∘ Fin.succ) (fun j => he j.succ)
      refine ⟨Fin.cons 1 t', ?_⟩
      have hmat : B - ∑ j : Fin (r + 1),
          edgeRank1 (e j).1 (e j).2 (if Fin.cons (α := fun _ => Fin 2) 1 t' j = 0 then 1 else -1) =
          B1 - ∑ j : Fin r, edgeRank1 ((e ∘ Fin.succ) j).1 ((e ∘ Fin.succ) j).2
            (if t' j = 0 then 1 else -1) := by
        simp [B1, Fin.sum_univ_succ, sub_sub]
      rw [hmat]
      exact le_trans ht' hb

private lemma maxRoot_smul_pos {c : ℝ} (hc : 0 < c) (p : Polynomial ℝ) :
    OMA.S_mo_215810_c2.maxRoot (c • p) = OMA.S_mo_215810_c2.maxRoot p := by
  simp [OMA.S_mo_215810_c2.maxRoot, Polynomial.roots_smul_nonzero p hc.ne']

end OMA.P_mo_215810_c2

theorem OMA.solution : type_of% @OMA.S_mo_215810_c2.main := by
  intro V _ _ G _
  classical
  set m : ℕ := Fintype.card G.edgeSet
  let eqvE : Fin m ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  let endpts : G.edgeSet → V × V := fun ed =>
    let pair := (ed.1 : Sym2 V)
    (pair.out.1, pair.out.2)
  have hend_mk : ∀ ed : G.edgeSet, s((endpts ed).1, (endpts ed).2) = ed.1 := fun ed => by
    change s(ed.1.out.1, ed.1.out.2) = ed.1
    exact ed.1.out_eq
  have hend_adj : ∀ ed : G.edgeSet, G.Adj (endpts ed).1 (endpts ed).2 := fun ed => by
    have hmem : ed.1 ∈ G.edgeSet := ed.2
    rw [← hend_mk ed, SimpleGraph.mem_edgeSet] at hmem
    exact hmem
  have hend_ne : ∀ ed : G.edgeSet, (endpts ed).1 ≠ (endpts ed).2 :=
    fun ed => (hend_adj ed).ne
  let e : Fin m → V × V := fun j => endpts (eqvE j)
  let D : Matrix V V ℝ := Matrix.diagonal fun i =>
    (∑ j : Fin m, if i = (e j).1 ∨ i = (e j).2 then (1 : ℝ) else 0)
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal _
  have hmat_eq : ∀ s : G.edgeSet → Fin 2,
      -(D - ∑ j : Fin m, OMA.P_mo_215810_c2.edgeRank1 (e j).1 (e j).2
        (if s (eqvE j) = 0 then 1 else -1)) = OMA.S_mo_215810_c2.signedAdj G s := by
    intro s
    ext u v
    have hentry : ∀ j : Fin m,
        OMA.P_mo_215810_c2.edgeRank1 (e j).1 (e j).2 (if s (eqvE j) = 0 then 1 else -1) u v =
        (if u = v ∧ (u = (e j).1 ∨ u = (e j).2) then (1 : ℝ) else 0) +
        (if s(u, v) = (eqvE j).1 then (-1 : ℝ) ^ (s (eqvE j) : ℕ) else 0) := by
      intro j
      set a := (e j).1; set b := (e j).2
      have hab : a ≠ b := hend_ne (eqvE j)
      have hσ : (if s (eqvE j) = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ (s (eqvE j) : ℕ) := by
        generalize s (eqvE j) = b'; fin_cases b' <;> norm_num
      rw [hσ]
      have hs_eq : s(u, v) = (eqvE j).1 ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
        rw [← hend_mk (eqvE j), Sym2.eq_iff]
      dsimp only [OMA.P_mo_215810_c2.edgeRank1, OMA.P_mo_215810_c2.edgeVec]
      simp only [hs_eq]
      by_cases hua : u = a <;> by_cases hub : u = b <;>
        by_cases hva : v = a <;> by_cases hvb : v = b
      all_goals try exact absurd (hua.symm.trans hub) hab
      all_goals try exact absurd (hva.symm.trans hvb) hab
      all_goals simp [hua, hub, hva, hvb, hab, hab.symm]
      all_goals (try exact Ne.symm hva)
      all_goals (try exact Ne.symm hvb)
      all_goals (try ring)
      all_goals (try (generalize s (eqvE j) = b'; fin_cases b' <;> norm_num))
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.sum_apply, D, Matrix.diagonal_apply,
      hentry, Finset.sum_add_distrib, OMA.S_mo_215810_c2.signedAdj]
    have hdiag : (if u = v then ∑ j : Fin m, if u = (e j).1 ∨ u = (e j).2 then (1 : ℝ) else 0 else 0) -
        ∑ j : Fin m, (if u = v ∧ (u = (e j).1 ∨ u = (e j).2) then (1 : ℝ) else 0) = 0 := by
      by_cases huv : u = v <;> simp [huv]
    have hoff : ∑ j : Fin m, (if s(u, v) = (eqvE j).1 then (-1 : ℝ) ^ (s (eqvE j) : ℕ) else 0) =
        if h : G.Adj u v then (-1 : ℝ) ^ (s ⟨s(u, v), (G.mem_edgeSet).2 h⟩ : ℕ) else 0 := by
      by_cases h : G.Adj u v
      · rw [dif_pos h]
        set ed0 : G.edgeSet := ⟨s(u, v), (G.mem_edgeSet).2 h⟩
        rw [Finset.sum_eq_single (eqvE.symm ed0)]
        · simp [ed0]
        · intro j _ hj
          have : s(u, v) ≠ (eqvE j).1 := fun heq => hj (by
            have hsub : eqvE (eqvE.symm ed0) = eqvE j := by
              rw [Equiv.apply_symm_apply]; exact Subtype.ext heq
            exact (eqvE.injective hsub).symm)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : s(u, v) ≠ (eqvE j).1 := fun heq => h (by
          have := (eqvE j).2; rw [← heq, SimpleGraph.mem_edgeSet] at this; exact this)
        simp [this]
    linarith [hdiag, hoff]
  have havg_eq : ((Fintype.card (G.edgeSet → Fin 2) : ℝ)⁻¹ •
      ∑ s : G.edgeSet → Fin 2, (OMA.S_mo_215810_c2.signedAdj G s).charpoly) =
      OMA.P_mo_215810_c2.mixedPoly m D e (fun _ => 1 / 2) := by
    rw [OMA.P_mo_215810_c2.mixedPoly_eq_avg]
    have hcard : (Fintype.card (G.edgeSet → Fin 2) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    have hprod_wt : ∀ t : Fin m → Fin 2,
        (∏ j : Fin m, if t j = 0 then (1 : ℝ) - 1 / 2 else 1 / 2) = ((2 : ℝ) ^ m)⁻¹ := fun t => by
      have : ∀ j : Fin m, (if t j = 0 then (1 : ℝ) - 1 / 2 else 1 / 2) = (2 : ℝ)⁻¹ := fun j => by
        split_ifs <;> norm_num
      simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    simp_rw [hprod_wt, ← Finset.smul_sum, hcard]
    congr 1
    let eqvS : (G.edgeSet → Fin 2) ≃ (Fin m → Fin 2) := Equiv.arrowCongr eqvE.symm (Equiv.refl _)
    refine Fintype.sum_equiv eqvS _ _ fun s => ?_
    rw [← hmat_eq s]; rfl
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [havg_eq]
    exact OMA.P_mo_215810_c2.mixedPoly_splits D hD_symm e (fun j => hend_ne (eqvE j)) _
      (fun _ => by constructor <;> norm_num)
  · have hc_pos : (0 : ℝ) < (Fintype.card (G.edgeSet → Fin 2) : ℝ)⁻¹ := by
      positivity
    exact (OMA.P_mo_215810_c2.maxRoot_smul_pos hc_pos _).symm
  · obtain ⟨t, ht⟩ := OMA.P_mo_215810_c2.exists_sign_mixedPoly D hD_symm m e
      (fun j => hend_ne (eqvE j))
    refine ⟨t ∘ eqvE.symm, ?_⟩
    rw [havg_eq, ← hmat_eq (t ∘ eqvE.symm)]
    simpa [Function.comp_def] using ht
