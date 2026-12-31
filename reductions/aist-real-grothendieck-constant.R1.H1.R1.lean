import OMAReductions.R_aist_real_grothendieck_constant_R1

-- Reduction of the first step of the real Grothendieck constant problem.
-- Credit: @dywsy21
-- An eight-harmonic variant of Junyu Ren’s five Gaussian channels.
-- See Bo Peng, arXiv:2610.24417, for the motivating construction.
-- The local threshold, polynomial and quadrature here are different.
-- The outer map is the identity.
--
-- We isolate two one-dimensional estimates, one finite calculation,
-- and an angular mean square estimate. The main proof gives exact
-- finite sign realizations, also at the endpoints of the correlation
-- interval. The last summation uses a centered telescoping bound.

namespace OMA.R_aist_real_grothendieck_constant_R1_H1_R1

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

/- Real Gaussian projections. The index type can be a disjoint union of
   tensor powers. No choice of coordinates for its span is required. -/

variable {D : Type} [Fintype D]

lemma lin_meas (x : D → ℝ) : Measurable (dotProduct x) := by
  unfold dotProduct
  fun_prop

lemma exp_normal (t : ℝ) : (∫ x, Real.exp (t * x) ∂(gaussianReal 0 1)) = Real.exp (t ^ 2 / 2) := by
  change mgf id (gaussianReal 0 1) t = _
  simp [mgf_id_gaussianReal]

lemma exp_lin (x : D → ℝ) :
    (∫ z, Real.exp (dotProduct x z) ∂(Measure.pi (fun _ : D => gaussianReal 0 1))) = Real.exp ((∑ i, x i ^ 2) / 2) := by
  unfold dotProduct
  simp_rw [Real.exp_sum, integral_fintype_prod_eq_prod (fun i z => Real.exp (x i * z)),
    exp_normal, ← Real.exp_sum, Finset.sum_div]

lemma lin_law (x : D → ℝ) (hx : ∑ k, x k ^ 2 = 1) :
    MeasurePreserving (dotProduct x) (Measure.pi (fun _ : D => gaussianReal 0 1)) (gaussianReal 0 1) := by
  refine ⟨lin_meas x, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_apply_real, integral_map (lin_meas x).aemeasurable (by fun_prop)]
  have ht (z : D → ℝ) :
      Complex.exp (t * ((dotProduct x z : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((t * x i : ℝ) : ℂ) * z i * Complex.I) := by
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Finset.sum_mul, ← mul_assoc, Complex.exp_sum]
  simp_rw [ht, integral_fintype_prod_eq_prod
    (fun i (z : ℝ) => Complex.exp (((t * x i : ℝ) : ℂ) * z * Complex.I)),
    ← charFun_apply_real, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    Complex.ofReal_mul, mul_pow, ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    hx, mul_one]

lemma pair_exp (x y : D → ℝ) (hx : ∑ k, x k ^ 2 = 1) (hy : ∑ k, y k ^ 2 = 1)
    (s t : ℝ) :
    (∫ z, Real.exp (t * dotProduct y z) * Real.exp (s * dotProduct x z) ∂(Measure.pi (fun _ : D => gaussianReal 0 1))) =
      Real.exp (s ^ 2 / 2 + dotProduct x y * t * s + t ^ 2 / 2) := by
  have h (z : D → ℝ) : Real.exp (t * dotProduct y z) * Real.exp (s * dotProduct x z) =
      Real.exp (dotProduct (fun i => s * x i + t * y i) z) := by
    rw [← Real.exp_add, add_comm]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  simp_rw [h]
  rw [exp_lin]
  have hs : (∑ i, (s * x i + t * y i) ^ 2) =
      s ^ 2 * (∑ i, x i ^ 2) + 2 * s * t * dotProduct x y + t ^ 2 * (∑ i, y i ^ 2) := by
    unfold dotProduct
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs, hx, hy]
  congr 1
  ring

lemma simultaneous_law {ι : Type} [Fintype ι] (x : ι → D → ℝ)
    (hx : ∀ a, ∑ k, x a k ^ 2 = 1) :
    MeasurePreserving (fun z a => dotProduct (x a) (z a)) (Measure.pi fun _ : ι => (Measure.pi (fun _ : D => gaussianReal 0 1)))
      ((Measure.pi (fun _ : ι => gaussianReal 0 1))) := by
  refine ⟨measurable_pi_lambda _ fun a => (lin_meas (x a)).comp (measurable_pi_apply a), ?_⟩
  rw [Measure.pi_map_pi (f := fun a => dotProduct (x a)) (fun a => (lin_meas _).aemeasurable)]
  exact congrArg Measure.pi (funext fun a => (lin_law _ (hx a)).map_eq)

end

section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace

/- An integration-by-parts lemma obtained by differentiating exponential
   tests. It works with dependent random variables as weights. -/

lemma poly_exp_lp (p : ℝ[X]) (t : ℝ) :
    MemLp (fun x => p.eval x * Real.exp (t * x)) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have h (q : ℝ[X]) (s : ℝ) :
      Integrable (fun x => q.eval x * Real.exp (s * x)) (gaussianReal 0 1) := by
    refine Polynomial.induction_on' q ?_ ?_
    · intro f g hf hg
      simp only [eval_add, add_mul]
      exact hf.add hg
    · intro n a
      simp only [eval_monomial, mul_assoc]
      exact (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := fun x : ℝ => x) (by simp) n).const_mul a
  have hs (x : ℝ) : (p.eval x * Real.exp (t * x)) ^ 2 =
      (p * p).eval x * Real.exp (2 * t * x) := by
    rw [eval_mul, show 2*t*x = t*x + t*x by ring, Real.exp_add]
    ring
  simp_rw [hs]
  exact h (p * p) (2 * t)

lemma poly_lp (p : ℝ[X]) : MemLp (fun x => p.eval x) 2 (gaussianReal 0 1) := by
  simpa using poly_exp_lp p 0

lemma exp_lp (t : ℝ) : MemLp (fun x => Real.exp (t * x)) 2 (gaussianReal 0 1) := by
  simpa using poly_exp_lp 1 t

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A W : Ω → ℝ}

lemma test_integrable (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hW : MemLp W 2 μ)
    (p : ℝ[X]) (s : ℝ) :
    Integrable (fun z => W z * (p.eval (A z) * Real.exp (s * A z))) μ :=
  hW.integrable_mul ((poly_exp_lp p s).comp_measurePreserving hA)

lemma test_deriv (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hW : MemLp W 2 μ)
    (p : ℝ[X]) (s : ℝ) :
    HasDerivAt (fun u => ∫ z, W z * (p.eval (A z) * Real.exp (u * A z)) ∂μ)
      (∫ z, W z * ((p * X).eval (A z) * Real.exp (s * A z)) ∂μ) s := by
  let F (p : ℝ[X]) (u : ℝ) (z : Ω) := W z * (p.eval (A z) * Real.exp (u * A z))
  have hint (q : ℝ[X]) (u : ℝ) : Integrable (F q u) μ := test_integrable hA hW q u
  have hb := (hint (p * X) (s - 1)).norm.add (hint (p * X) (s + 1)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F p) (F' := F (p * X)) (Ioo_mem_nhds (sub_lt_self s zero_lt_one)
      (lt_add_of_pos_right s zero_lt_one))
    (.of_forall fun u => (hint _ u).aestronglyMeasurable) (hint _ _)
    (hint _ _).aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards with z u hu
    change ‖F _ u z‖ ≤ ‖F _ (s-1) z‖ + ‖F _ (s+1) z‖
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 (A z) with h | h
    · apply le_add_of_nonneg_of_le (by positivity)
      gcongr
      exact hu.2.le
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hu.1.le h))
          (abs_nonneg _)) (abs_nonneg _)
  · filter_upwards with z u _
    have h := (((hasDerivAt_id' u).mul_const (A z)).exp.const_mul
      (p.eval (A z))).const_mul (W z)
    convert h using 1
    · rfl
    · simp only [F, eval_mul, eval_X, one_mul]
      ring

end

section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace

/- Covariances of normalized Hermite polynomials. The moment-generating
   function identity suffices, even for degenerate pairs. -/

set_option maxHeartbeats 1600000 in
lemma hermite_facts :
    let ψ (n : ℕ) (x : ℝ) :=
      ((hermite n).map (Int.castRingHom ℝ)).eval x / Real.sqrt n.factorial
    (∀ n, MemLp (ψ n) 2 (gaussianReal 0 1)) ∧
    (∀ n, Measurable (ψ n)) ∧
    (∀ n s, (∫ x, ψ n x * Real.exp (s * x) ∂(gaussianReal 0 1)) =
      s ^ n * Real.exp (s ^ 2 / 2) / Real.sqrt n.factorial) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ} {r : ℝ},
      MeasurePreserving A μ (gaussianReal 0 1) →
      MeasurePreserving B μ (gaussianReal 0 1) →
      (∀ s t : ℝ, (∫ z, Real.exp (t * B z) * Real.exp (s * A z) ∂μ) =
        Real.exp (s ^ 2 / 2 + r * t * s + t ^ 2 / 2)) →
      ∀ n m, (∫ z, ψ n (A z) * ψ m (B z) ∂μ) = if n = m then r ^ n else 0 := by
  let he (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)
  let ψ (n : ℕ) (x : ℝ) := (he n).eval x / Real.sqrt n.factorial
  have he_zero : he 0 = 1 := by
    simp [he, hermite_zero]

  have he_succ (n : ℕ) : he (n + 1) = he n * X - derivative (he n) := by
    simp [he, hermite_succ, derivative_map, mul_comm]

  have he_diff (n : ℕ) : derivative (he (n + 1)) = C ((n : ℝ) + 1) * he n := by
    induction n with
    | zero => simp [he_succ, he_zero]
    | succ n ih =>
      rw [he_succ (n + 1), map_sub, derivative_mul, derivative_X, ih, derivative_C_mul,
        he_succ n, Nat.cast_succ]
      simp only [map_add, map_one]
      ring

  let testInt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      (A W : Ω → ℝ) (p : ℝ[X]) (s : ℝ) :=
    ∫ z, W z * (p.eval (A z) * Real.exp (s * A z)) ∂μ
  let good (G : ℝ[X] → ℝ → ℝ) : Prop :=
    (∀ p q s, G (p + q) s = G p s + G q s) ∧
    (∀ a p s, G (C a * p) s = a * G p s) ∧
    (∀ p s, HasDerivAt (G p) (G (p * X) s) s)
  have family {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A W : Ω → ℝ}
      (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hW : MemLp W 2 μ) :
      good (testInt μ A W) := by
    refine ⟨?_, ?_, test_deriv hA hW⟩
    · intro p q s
      simp only [testInt, eval_add, add_mul, mul_add]
      exact integral_add (test_integrable hA hW p s) (test_integrable hA hW q s)
    · intro a p s
      unfold testInt
      rw [← integral_const_mul]
      congr 1
      ext z
      simp only [eval_mul, eval_C]
      ring
  have shift {G} (hg : good G) : good (fun p => G (p * X)) := by
    exact ⟨fun p q s => by simp only [add_mul, hg.1], fun a p s => by simp only [mul_assoc, hg.2.1],
      fun p s => hg.2.2 _ s⟩
  have gzero {G} (hg : good G) (s : ℝ) : G 0 s = 0 := by
    simpa using hg.2.1 0 1 s
  have gsub {G} (hg : good G) (p q : ℝ[X]) (s : ℝ) :
      G (p - q) s = G p s - G q s := by
    have h := hg.1 (p - q) q s
    rw [sub_add_cancel] at h
    linarith
  have propagate {G H} (hg : good G) (hh : good H)
      {a b : ℝ} (h : ∀ s : ℝ, G 1 s = (a * s + b) * H 1 s) (p : ℝ[X]) :
      ∀ s : ℝ, G p s = (a * s + b) * H p s + a * H (derivative p) s := by
    refine Polynomial.induction_on p ?_ ?_ ?_
    · intro r s
      have gr := hg.2.1 r 1 s
      have hr := hh.2.1 r 1 s
      rw [mul_one] at gr hr
      rw [derivative_C, gzero hh, gr, hr, h]
      ring
    · intro f g hf hg' s
      rw [hg.1, hf, hg', hh.1, map_add, hh.1]
      ring
    · intro n r ih s
      rw [pow_succ, ← mul_assoc]
      let q := C r * X ^ n
      change G (q * X) s = (a * s + b) * H (q * X) s + a * H (derivative (q * X)) s
      have hd := ((((hasDerivAt_id' s).const_mul a).add_const b).mul
        (hh.2.2 q s)).add ((hh.2.2 (derivative q) s).const_mul a)
      have he : ((fun x => a * x + b) * H q + fun y => a * H (derivative q) y) = G q := (funext ih).symm
      rw [he] at hd
      rw [(hg.2.2 q s).unique hd, derivative_mul (f := q) (g := X), derivative_X, mul_one, hh.1]
      ring_nf

  let joint {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A B : Ω → ℝ) (r : ℝ) : Prop :=
    ∀ s t : ℝ, (∫ z, Real.exp (t * B z) * Real.exp (s * A z) ∂μ) =
      Real.exp (s ^ 2 / 2 + r * t * s + t ^ 2 / 2)
  have flipJoint {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
      {r : ℝ} (h : joint μ A B r) : joint μ B A r := by
    intro s t
    simp_rw [mul_comm (Real.exp (t * A _)) _, h t s]
    congr 1
    ring

  have diag_joint : joint (gaussianReal 0 1) id id 1 := by
    intro s t
    simp_rw [id_eq, ← Real.exp_add, ← add_mul, exp_normal]
    congr 1
    ring

  have he_exp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
      (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hB : MeasurePreserving B μ (gaussianReal 0 1))
      {r : ℝ} (h : joint μ A B r) (n : ℕ) (t : ℝ) :
      (∫ z, (he n).eval (A z) * Real.exp (t * B z) ∂μ) =
        (r * t) ^ n * Real.exp (t ^ 2 / 2) := by
    let G := testInt μ A (fun z => Real.exp (t * B z))
    have hg : good G := family hA ((exp_lp t).comp_measurePreserving hB)
    have hg1 : G 1 = fun s => Real.exp (s ^ 2 / 2 + r * t * s + t ^ 2 / 2) := by
      funext s
      simpa only [G, testInt, eval_one, one_mul] using h s t
    have hd (s : ℝ) : G (1 * X) s = (1 * s + r * t) * G 1 s := by
      have hs := hg.2.2 1 s
      rw [hg1] at hs ⊢
      have he' := (((((hasDerivAt_pow 2 s).div_const 2).add
        ((hasDerivAt_id' s).const_mul (r * t))).add_const (t ^ 2 / 2)).exp)
      rw [hs.unique he']
      norm_num
      ring
    have hrec (k : ℕ) : G (he (k + 1)) 0 = r * t * G (he k) 0 := by
      have hstep := propagate (G := fun p => G (p * X)) (a := 1) (b := r * t) (shift hg) hg hd (he k) 0
      rw [he_succ, gsub hg, hstep]
      ring
    have hpow : G (he n) 0 = (r * t) ^ n * Real.exp (t ^ 2 / 2) := by
      induction n with
      | zero => simp [he_zero, hg1]
      | succ n ih => rw [hrec, ih, pow_succ]; ring
    simpa only [G, testInt, zero_mul, Real.exp_zero, mul_one,
      mul_comm (Real.exp (t * B _)) _] using hpow

  have he_cov_step {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
      (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hB : MeasurePreserving B μ (gaussianReal 0 1))
      {r : ℝ} (h : joint μ A B r) (n : ℕ) (p : ℝ[X]) :
      (∫ z, (he (n + 1)).eval (A z) * p.eval (B z) ∂μ) =
      r * (∫ z, (he n).eval (A z) * (derivative p).eval (B z) ∂μ) := by
    let H := fun k : ℕ => testInt μ B (fun z => (he k).eval (A z))
    have hh (k : ℕ) : good (H k) :=
      family hB ((poly_lp (he k)).comp_measurePreserving hA)
    have h1 (s : ℝ) : H (n + 1) 1 s = (r * s + 0) * H n 1 s := by
      simp only [H, testInt, eval_one, one_mul, he_exp hA hB h]
      rw [pow_succ]
      ring
    have h2 := propagate (hh (n + 1)) (hh n) h1 p 0
    simpa only [H, testInt, mul_zero, zero_mul, add_zero, zero_add, Real.exp_zero, mul_one]
      using h2

  have he_cov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
      (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hB : MeasurePreserving B μ (gaussianReal 0 1))
      {r : ℝ} (h : joint μ A B r) (n m : ℕ) :
      (∫ z, (he n).eval (A z) * (he m).eval (B z) ∂μ) =
        if n = m then (n.factorial : ℝ) * r ^ n else 0 := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero =>
        have h0 := h 0 0
        simpa [he_zero] using h0
      | succ m =>
        have hm := he_cov_step hB hA (flipJoint h) m (he 0)
        simpa [he_zero] using hm
    | succ n ih =>
      rw [he_cov_step hA hB h n (he m)]
      cases m with
      | zero => simp [he_zero]
      | succ m =>
        simp only [he_diff, eval_mul, eval_C, mul_left_comm ((he n).eval (A _))
          ((m : ℝ) + 1) _, integral_const_mul, ih, Nat.succ.injEq]
        split_ifs with hnm
        · subst m
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
          ring
        · ring

  have psi_lp (n : ℕ) : MemLp (ψ n) 2 (gaussianReal 0 1) := by
    unfold ψ
    simpa only [div_eq_inv_mul] using
      (poly_lp (he n)).const_mul (Real.sqrt n.factorial)⁻¹

  have psi_meas (n : ℕ) : Measurable (ψ n) :=
    ((he n).continuous.measurable).div_const _

  have psi_cov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
      (hA : MeasurePreserving A μ (gaussianReal 0 1)) (hB : MeasurePreserving B μ (gaussianReal 0 1))
      {r : ℝ} (h : joint μ A B r) (n m : ℕ) :
      (∫ z, ψ n (A z) * ψ m (B z) ∂μ) = if n = m then r ^ n else 0 := by
    simp only [ψ, div_mul_div_comm, integral_div, he_cov hA hB h]
    split_ifs with hnm
    · subst m
      rw [Real.mul_self_sqrt (by positivity)]
      exact mul_div_cancel_left₀ _ (by positivity)
    · simp

  have psi_exp (n : ℕ) (s : ℝ) :
      (∫ x, ψ n x * Real.exp (s * x) ∂(gaussianReal 0 1)) =
        s ^ n * Real.exp (s ^ 2 / 2) / Real.sqrt n.factorial := by
    have h := he_exp (MeasurePreserving.id (gaussianReal 0 1)) (MeasurePreserving.id (gaussianReal 0 1)) diag_joint n s
    simp only [id_eq, one_mul] at h
    simp only [ψ, div_mul_eq_mul_div, integral_div, h]

  exact ⟨psi_lp, psi_meas, psi_exp, fun hA hB h => psi_cov hA hB h⟩

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace ENNReal

/- Real exponential functions separate square-integrable functions for every
   finite Gaussian product. Use the two parts of a density and uniqueness
   of the characteristic function of a finite measure. -/

variable {D : Type} [Fintype D]

lemma prod_lp (f : D → ℝ → ℝ) (hf : ∀ i, MemLp (f i) 2 (gaussianReal 0 1))
    (hm : ∀ i, Measurable (f i)) :
    MemLp (fun x => ∏ i, f i (x i)) 2 (Measure.pi (fun _ : D => gaussianReal 0 1)) := by
  have hm' : Measurable (fun x : D → ℝ => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ (fun i _ => (hm i).comp (measurable_pi_apply i))
  apply (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mpr
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun i x => f i x ^ 2) (fun i => (hf i).integrable_sq)

lemma exp_lin_lp (s : D → ℝ) :
    MemLp (fun x => Real.exp (dotProduct s x)) 2 (Measure.pi (fun _ : D => gaussianReal 0 1)) := by
  simp only [dotProduct, Real.exp_sum]
  exact prod_lp (fun i x => Real.exp (s i * x)) (fun i => exp_lp _) (by fun_prop)

lemma dual_lin (L : StrongDual ℝ (D → ℝ)) (t : ℝ) :
    ∃ s : D → ℝ, ∀ x, t * L x = dotProduct s x := by
  classical
  refine ⟨fun i => t * L (Pi.single i 1), fun x => ?_⟩
  have h (i : D) : L (Pi.single i (x i)) = x i * L (Pi.single i 1) := by
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : D => ℝ) L x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change t * L (Pi.single i (x i)) = _
  rw [h]
  ring

lemma measure_eq_of_mgf (ν ν' : Measure (D → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    (hi : ∀ (L : StrongDual ℝ (D → ℝ)), integrableExpSet L ν = Set.univ)
    (h : ∀ (L : StrongDual ℝ (D → ℝ)), mgf L ν = mgf L ν') :
    ν = ν' := by
  apply Measure.ext_of_charFunDual
  funext L
  have hz : ν = 0 ↔ ν' = 0 := by
    have hu := congrFun (h L) 0
    rw [mgf_zero', mgf_zero'] at hu
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, hu]
  have hc := eqOn_complexMGF_of_mgf' (h L) hz (show Complex.I ∈
    {z : ℂ | z.re ∈ interior (integrableExpSet L ν)} by simp [hi])
  simpa only [complexMGF, charFunDual_apply, mul_comm Complex.I _] using hc

lemma laplace_separates (g : Lp ℝ 2 (Measure.pi (fun _ : D => gaussianReal 0 1)))
    (h : ∀ s : D → ℝ, (∫ x, g x * Real.exp (dotProduct s x) ∂(Measure.pi (fun _ : D => gaussianReal 0 1))) = 0) :
    g = 0 := by
  let p (x : D → ℝ) := max (g x) 0
  let q (x : D → ℝ) := max (-g x) 0
  have hp : MemLp p 2 (Measure.pi (fun _ : D => gaussianReal 0 1)) := (Lp.memLp g).pos_part
  have hq : MemLp q 2 (Measure.pi (fun _ : D => gaussianReal 0 1)) := (Lp.memLp g).neg.pos_part
  have hp0 (x) : 0 ≤ p x := le_max_right _ _
  have hq0 (x) : 0 ≤ q x := le_max_right _ _
  have hpq (x) : p x - q x = g x := by
    unfold p q
    rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hgp : Measurable p := (Lp.stronglyMeasurable g).measurable.max measurable_const
  have hgq : Measurable q := (Lp.stronglyMeasurable g).measurable.neg.max measurable_const
  let ν := (Measure.pi (fun _ : D => gaussianReal 0 1)).withDensity fun x => ENNReal.ofReal (p x)
  let ν' := (Measure.pi (fun _ : D => gaussianReal 0 1)).withDensity fun x => ENNReal.ofReal (q x)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (hp.integrable (by norm_num)).2
  have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal (hq.integrable (by norm_num)).2
  have he : ν = ν' := by
    apply measure_eq_of_mgf
    · intro L
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨s, hs⟩ := dual_lin L t
      change Integrable (fun x => Real.exp (t * L x)) ν
      rw [integrable_withDensity_iff hgp.ennreal_ofReal (by simp)]
      simp_rw [hs, ENNReal.toReal_ofReal (hp0 _)]
      exact (exp_lin_lp s).integrable_mul hp
    · intro L
      funext t
      obtain ⟨s, hs⟩ := dual_lin L t
      unfold mgf ν ν'
      rw [integral_withDensity_eq_integral_toReal_smul hgp.ennreal_ofReal (by simp),
        integral_withDensity_eq_integral_toReal_smul hgq.ennreal_ofReal (by simp)]
      simp only [hs, ENNReal.toReal_ofReal (hp0 _), ENNReal.toReal_ofReal (hq0 _), smul_eq_mul]
      apply sub_eq_zero.mp
      rw [← integral_sub (f := fun x => p x * Real.exp (dotProduct s x))
        (g := fun x => q x * Real.exp (dotProduct s x))
        (hp.integrable_mul (exp_lin_lp s)) (hq.integrable_mul (exp_lin_lp s))]
      simp_rw [← sub_mul, hpq]
      exact h s
  have hfg := (withDensity_eq_iff_of_sigmaFinite hgp.ennreal_ofReal.aemeasurable
    hgq.ennreal_ofReal.aemeasurable).mp he
  apply Lp.ext
  filter_upwards [hfg, Lp.coeFn_zero ℝ 2 (Measure.pi (fun _ : D => gaussianReal 0 1))] with x hx hx0
  have h' : p x = q x := (ENNReal.ofReal_eq_ofReal_iff (hp0 x) (hq0 x)).mp hx
  rw [hx0, ← hpq x, h', sub_self]
  rfl

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

variable {D : Type} [Fintype D]

lemma inner_toLp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

lemma prod_delta [DecidableEq D] (n m : D → ℕ) (a : D → ℝ) :
    (∏ i, if n i = m i then a i else 0) = if n = m then ∏ i, a i else 0 := by
  by_cases h : n = m
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/- Completeness of the tensor Hermite system. Exponentials attain
   equality in Bessel's inequality by their explicit coefficients.
   Their totality then gives a Hilbert basis. -/

set_option maxHeartbeats 1400000 in
lemma product_hermite_basis (D : Type) [Fintype D] [DecidableEq D] :
    let μ := Measure.pi (fun _ : D => gaussianReal 0 1)
    let ψ (n : ℕ) (x : ℝ) :=
      ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x / Real.sqrt n.factorial
    let many (n : D → ℕ) (x : D → ℝ) := ∏ i, ψ (n i) (x i)
    ∃ (h : ∀ n, MemLp (many n) 2 μ) (b : HilbertBasis (D → ℕ) ℝ (Lp ℝ 2 μ)),
      ∀ n, b n = (h n).toLp (many n) := by
  intro μ ψ many
  obtain ⟨psi_lp, psi_meas, psi_exp, psi_cov⟩ := hermite_facts
  have diag_joint : ∀ s t : ℝ,
      (∫ z, Real.exp (t * id z) * Real.exp (s * id z) ∂(gaussianReal 0 1)) =
        Real.exp (s ^ 2 / 2 + 1 * t * s + t ^ 2 / 2) := by
    intro s t
    simp_rw [id_eq, ← Real.exp_add, ← add_mul, exp_normal]
    congr 1
    ring
  have many_lp (n : D → ℕ) : MemLp (many n) 2 μ :=
    prod_lp (fun i => ψ (n i)) (fun _ => psi_lp _) (fun _ => psi_meas _)

  let vec (n : D → ℕ) : Lp ℝ 2 μ := (many_lp n).toLp (many n)

  let expo (t : D → ℝ) : Lp ℝ 2 μ := (exp_lin_lp t).toLp _

  have many_orthonormal : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro n m
    unfold vec
    rw [inner_toLp]
    simp only [many, ← Finset.prod_mul_distrib, μ]
    rw [integral_fintype_prod_eq_prod (fun i x => ψ (n i) x * ψ (m i) x)]
    have h (i : D) : (∫ x, ψ (n i) x * ψ (m i) x ∂(gaussianReal 0 1)) =
        if n i = m i then (1 : ℝ) else 0 := by
      simpa using psi_cov (MeasurePreserving.id (gaussianReal 0 1)) (MeasurePreserving.id (gaussianReal 0 1))
        diag_joint (n i) (m i)
    simp_rw [h]
    simpa using prod_delta n m (fun _ => (1 : ℝ))

  let exCoeff (s : ℝ) (n : ℕ) :=
    s ^ n * Real.exp (s ^ 2 / 2) / Real.sqrt n.factorial

  have inner_expo (n : D → ℕ) (s : D → ℝ) :
      ⟪vec n, expo s⟫ = ∏ i, exCoeff (s i) (n i) := by
    unfold vec expo
    rw [inner_toLp]
    simp only [many, dotProduct, Real.exp_sum, ← Finset.prod_mul_distrib, μ]
    rw [integral_fintype_prod_eq_prod (fun i x => ψ (n i) x * Real.exp (s i * x))]
    exact Finset.prod_congr rfl fun i _ => psi_exp _ _

  have norm_expo (s : D → ℝ) :
      ‖expo s‖ ^ 2 = ∏ i, Real.exp ((s i + s i) ^ 2 / 2) := by
    unfold expo
    rw [← real_inner_self_eq_norm_sq, inner_toLp]
    have h (x : D → ℝ) : dotProduct s x + dotProduct s x = dotProduct (fun i => s i + s i) x := by
      simp [dotProduct, add_mul, Finset.sum_add_distrib]
    simp_rw [← Real.exp_add, h, exp_lin, Finset.sum_div, Real.exp_sum]

  have exCoeff_sq (s : ℝ) : HasSum (fun n => exCoeff s n ^ 2)
      (Real.exp ((s + s) ^ 2 / 2)) := by
    have h : HasSum (fun n : ℕ => (s ^ 2) ^ n / (n.factorial : ℝ)) (Real.exp (s ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).hasSum
    have ha (n : ℕ) : exCoeff s n ^ 2 =
        (s ^ 2) ^ n / (n.factorial : ℝ) * Real.exp (s ^ 2) := by
      unfold exCoeff
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), pow_right_comm s n,
        sq (Real.exp _), ← Real.exp_add, add_halves]
      ring
    have hb : Real.exp ((s + s) ^ 2 / 2) = Real.exp (s ^ 2) * Real.exp (s ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [ha, hb]
    exact h.mul_right _

  have expo_bessel_eq (s : D → ℝ) :
      Tendsto (fun N : ℕ => ∑ n ∈ Fintype.piFinset (fun _ : D => Finset.range N),
          ‖⟪vec n, expo s⟫‖ ^ 2) atTop (𝓝 (‖expo s‖ ^ 2)) := by
    simp only [norm_expo, Real.norm_eq_abs, sq_abs, inner_expo, ← Finset.prod_pow]
    have h := tendsto_finsetProd (Finset.univ : Finset D)
      (fun i _ => (exCoeff_sq (s i)).tendsto_sum_nat)
    simp_rw [Finset.prod_univ_sum (fun _ : D => Finset.range _)
      (fun i n => exCoeff (s i) n ^ 2)] at h
    exact h

  have ortho_expo (g : Lp ℝ 2 μ) (hg : ∀ n, ⟪vec n, g⟫ = 0)
      (s : D → ℝ) : ⟪expo s, g⟫ = 0 := by
    classical
    have h (a : ℝ) : ‖expo s‖ ^ 2 ≤ ‖expo s - a • g‖ ^ 2 := by
      apply le_of_tendsto' (expo_bessel_eq s)
      intro N
      simpa only [inner_sub_right, real_inner_smul_right, hg, mul_zero, sub_zero] using
        many_orthonormal.sum_inner_products_le (expo s - a • g)
          (s := Fintype.piFinset (fun _ : D => Finset.range N))
    by_cases hg0 : g = 0
    · simp [hg0]
    have hpos : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg0) _
    specialize h (⟪expo s, g⟫ / ‖g‖ ^ 2)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    have hr : (⟪expo s, g⟫ / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 =
        (⟪expo s, g⟫ / ‖g‖ ^ 2) * ⟪expo s, g⟫ := by
      rw [sq (_ / _), mul_assoc, div_mul_cancel₀ _ hpos.ne']
    rw [hr, div_mul_eq_mul_div, ← sq] at h
    by_contra hn
    linarith [div_pos (sq_pos_of_ne_zero hn) hpos]

  have many_complete :
      (Submodule.span ℝ (Set.range vec))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have ho (n) : ⟪vec n, g⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨n, rfl⟩)
    change g = 0
    apply laplace_separates
    intro s
    refine Eq.trans ?_ (ortho_expo g ho s)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(exp_lin_lp s).coeFn_toLp] with x hx
    change g x * _ = ⟪(expo s) x, g x⟫
    unfold expo
    rw [Real.inner_apply, hx, mul_comm]

  refine ⟨many_lp, HilbertBasis.mkOfOrthogonalEqBot many_orthonormal many_complete, ?_⟩
  intro n
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

/- Evaluate a Gaussian rounding rule for an arbitrary finite number of
   independent channels. Each channel can have a different correlation. -/

set_option maxHeartbeats 1200000 in
lemma gaussian_expansion {ι : Type} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : ι => gaussianReal 0 1)) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let ψ (n : ℕ) (x : ℝ) :=
      ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x / Real.sqrt n.factorial
    let many (n : ι → ℕ) (x : ι → ℝ) := ∏ i, ψ (n i) (x i)
    let A (n : ι → ℕ) := ∫ x, many n x * f x ∂μ
    HasSum (fun n => A n ^ 2) (∫ x, f x ^ 2 ∂μ) ∧
    ∀ {D : Type} [Fintype D] (x y : ι → D → ℝ), (∀ a, ∑ k, x a k ^ 2 = 1) →
      (∀ a, ∑ k, y a k ^ 2 = 1) →
      HasSum (fun n => A n ^ 2 * ∏ a, dotProduct (x a) (y a) ^ n a)
        (∫ z, f (fun a => dotProduct (x a) (z a)) * f (fun a => dotProduct (y a) (z a))
          ∂Measure.pi fun _ : ι => Measure.pi (fun _ : D => gaussianReal 0 1)) := by
  classical
  intro μ ψ many A
  obtain ⟨hm, b, hb⟩ := product_hermite_basis ι
  let v (n : ι → ℕ) : Lp ℝ 2 μ := (hm n).toLp (many n)
  have hb' (n) : b n = v n := hb n
  have hA (n) : ⟪v n, hf.toLp f⟫ = A n := inner_toLp (hm n) hf
  constructor
  · have h := b.hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
    rw [inner_toLp] at h
    simpa only [hb', real_inner_comm (v _) (hf.toLp f), hA, sq] using h
  intro D inst x y hx hy
  let ν := Measure.pi fun _ : ι => Measure.pi (fun _ : D => gaussianReal 0 1)
  let proj (u z : ι → D → ℝ) := fun a => dotProduct (u a) (z a)
  let pull (u : ι → D → ℝ) (hu : ∀ a, ∑ k, u a k ^ 2 = 1) :
      Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
    (Lp.compMeasurePreservingₗᵢ ℝ (proj u) (simultaneous_law u hu)).toContinuousLinearMap
  have hp {g h : (ι → ℝ) → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
      ⟪pull x hx (hg.toLp g), pull y hy (hh.toLp h)⟫ =
        ∫ z, g (proj x z) * h (proj y z) ∂ν :=
    inner_toLp (hg.comp_measurePreserving (simultaneous_law x hx))
      (hh.comp_measurePreserving (simultaneous_law y hy))
  obtain ⟨_, _, _, hcov⟩ := hermite_facts
  have hxy (n m : ι → ℕ) :
      ⟪pull x hx (v n), pull y hy (v m)⟫ =
        if n = m then ∏ a, dotProduct (x a) (y a) ^ n a else 0 := by
    have h := hp (g := many n) (h := many m) (hm n) (hm m)
    refine h.trans ?_
    simp only [many, proj, ← Finset.prod_mul_distrib, ν]
    rw [integral_fintype_prod_eq_prod
      (fun i z => ψ (n i) (dotProduct (x i) z) * ψ (m i) (dotProduct (y i) z)),
      ← prod_delta n m (fun a => dotProduct (x a) (y a) ^ n a)]
    exact Finset.prod_congr rfl fun i _ =>
      hcov (lin_law _ (hx i)) (lin_law _ (hy i)) (pair_exp _ _ (hx i) (hy i)) (n i) (m i)
  have hex (u : ι → D → ℝ) (hu : ∀ a, ∑ k, u a k ^ 2 = 1) :
      HasSum (fun n => A n • pull u hu (v n)) (pull u hu (hf.toLp f)) := by
    have h := (b.hasSum_repr (hf.toLp f)).mapL (pull u hu)
    simpa only [HilbertBasis.repr_apply_apply, hb', hA, map_smul] using h
  have ht := Tendsto.inner (𝕜 := ℝ) (hex x hx) (hex y hy)
  rw [hp] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [sum_inner]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem n hn]
  · rw [real_inner_smul_left, real_inner_smul_right, hxy, if_pos rfl, sq, mul_assoc]
  · intro m _ hmn
    rw [real_inner_smul_left, real_inner_smul_right, hxy, if_neg (Ne.symm hmn),
      mul_zero, mul_zero]

end

section
open scoped BigOperators

/- Polynomial preprocessing by unit vectors on a direct sum of tensor
   powers. The two slack coordinates are orthogonal to one another. -/

lemma tensor_embeddings {J : Type} [Fintype J] (k : J → ℕ) (d : ℕ) :
    let D := ((r : J) × (Fin (k r) → Fin d)) ⊕ Bool
    ∃ left right : (J → ℝ) → (Fin d → ℝ) → D → ℝ,
      (∀ (p : J → ℝ) (x : Fin d → ℝ), ∑ r, |p r| ≤ 1 → ∑ i, x i ^ 2 = 1 →
        (∑ i, left p x i ^ 2 = 1) ∧ (∑ i, right p x i ^ 2 = 1)) ∧
      ∀ p x y, dotProduct (left p x) (right p y) = ∑ r, p r * dotProduct x y ^ k r := by
  intro D
  let embed (p : J → ℝ) (u v : ℝ) (x : Fin d → ℝ) : D → ℝ :=
    Sum.elim (fun z => p z.1 * ∏ i, x (z.2 i)) (fun b => if b then v else u)
  have tensor_sum (m : ℕ) (x y : Fin d → ℝ) :
      (∑ f : Fin m → Fin d, (∏ i, x (f i)) * ∏ i, y (f i)) = dotProduct x y ^ m := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin m) i => x i * y i)]
    simp [dotProduct]
  have embed_dot (p q : J → ℝ) (u v a b : ℝ) (x y : Fin d → ℝ) :
      dotProduct (embed p u v x) (embed q a b y) =
        (∑ r, p r * q r * dotProduct x y ^ k r) + (v * b + u * a) := by
    unfold dotProduct D
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← show _ = (∑ i, x i * y i) ^ k r from tensor_sum (k r) x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [embed, Sum.elim_inl]
    ring
  let root (p : J → ℝ) (r : J) := Real.sqrt |p r|
  let signed (p : J → ℝ) (r : J) := if p r < 0 then -root p r else root p r
  let slack (p : J → ℝ) := Real.sqrt (1 - ∑ r, |p r|)
  have root_sq (p : J → ℝ) (r : J) : root p r * root p r = |p r| :=
    Real.mul_self_sqrt (abs_nonneg _)
  have signed_sq (p : J → ℝ) (r : J) : signed p r * signed p r = |p r| := by
    unfold signed
    split <;> simp only [neg_mul_neg, root_sq]
  have root_pair (p : J → ℝ) (r : J) : root p r * signed p r = p r := by
    unfold signed
    split_ifs with h
    · rw [mul_neg, root_sq, abs_of_neg h, neg_neg]
    · rw [root_sq, abs_of_nonneg (le_of_not_gt h)]
  have lin_self {E : Type} [Fintype E] (x : E → ℝ) :
      dotProduct x x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  refine ⟨fun p => embed (root p) (slack p) 0, fun p => embed (signed p) 0 (slack p), ?_, ?_⟩
  · intro p x hp hx
    constructor
    · rw [← lin_self, embed_dot, lin_self, hx]
      simp [root_sq, slack, Real.mul_self_sqrt (sub_nonneg.mpr hp)]
    · rw [← lin_self, embed_dot, lin_self, hx]
      simp [signed_sq, slack, Real.mul_self_sqrt (sub_nonneg.mpr hp)]
  · intro p x y
    rw [embed_dot]
    simp [root_pair]

end

section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

lemma finite_mixture {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → S) (hF : Measurable F) :
    ∃ (L : ℕ) (w : Fin L → ℝ) (z : Fin L → S),
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      ∀ g : S → ℝ, (∫ x, g (F x) ∂μ) = ∑ l, w l * g (z l) := by
  let z := (Fintype.equivFin S).symm
  let ν := μ.map F
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hF.aemeasurable
  let w (l : Fin (Fintype.card S)) := ν.real {z l}
  have h (g : S → ℝ) : (∫ x, g (F x) ∂μ) = ∑ l, w l * g (z l) := by
    rw [← integral_map hF.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    exact (Equiv.sum_comp z (fun i => ν.real {i} * g i)).symm
  exact ⟨_, w, z, fun _ => measureReal_nonneg, by simpa using (h (fun _ => 1)).symm, h⟩

/- Joint sign patterns are a finite probability space. Using both y and
   -y in that same space realizes the odd part of the kernel exactly. -/

set_option maxHeartbeats 1200000 in
lemma correlated_signs {ι J : Type} [Fintype ι] [Fintype J] (k : J → ℕ)
    {p : ι → J → ℝ} (hp : ∀ a, ∑ r, |p a r| ≤ 1)
    {tag : (ι → ℝ) → Bool} (ht : Measurable tag) :
    let f (z : ι → ℝ) : ℝ := if tag z then 1 else -1
    let ψ (n : ℕ) (x : ℝ) :=
      ((Polynomial.hermite n).map (Int.castRingHom ℝ)).eval x / Real.sqrt n.factorial
    let A (n : ι → ℕ) := ∫ z, (∏ i, ψ (n i) (z i)) * f z
      ∂Measure.pi fun _ : ι => gaussianReal 0 1
    let K (t : ℝ) := ∑' n, A n ^ 2 * ∏ a, (∑ r, p a r * t ^ k r) ^ n a
    HasSum (fun n => A n ^ 2) 1 ∧
    ∀ (m n d : ℕ) (X : Fin m → Fin d → ℝ) (Y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, X i k ^ 2 = 1) → (∀ j, ∑ k, Y j k ^ 2 = 1) →
      ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℝ) (v : Fin L → Fin n → ℝ),
        (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
        (∀ l i, |u l i| ≤ 1) ∧ (∀ l j, |v l j| ≤ 1) ∧
        ∀ i j, (K (dotProduct (X i) (Y j)) - K (-dotProduct (X i) (Y j))) / 2 =
          ∑ l, w l * u l i * v l j := by
  intro f ψ A K
  let bit (b : Bool) : ℝ := if b then 1 else -1
  have bit_abs (b : Bool) : |bit b| = 1 := by cases b <;> norm_num [bit]
  have bit_diff (a b : Bool) : |(bit a - bit b) / 2| ≤ 1 := by
    cases a <;> cases b <;> norm_num [bit]
  have hf : MemLp f 2 (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    have hm : Measurable f := (measurable_of_finite bit).comp ht
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (bit_abs (tag x)).le
  obtain ⟨ha, hg⟩ := gaussian_expansion hf
  constructor
  · have hsq (z) : f z ^ 2 = 1 := by simp [f, apply_ite (· ^ (2 : ℕ))]
    simp_rw [hsq, integral_const, probReal_univ, one_smul] at ha
    exact ha
  intro m n d X Y hX hY
  let D := ((r : J) × (Fin (k r) → Fin d)) ⊕ Bool
  obtain ⟨left, right, hunit, hpair⟩ := tensor_embeddings k d
  let Ω := ι → D → ℝ
  let ν := Measure.pi fun _ : ι => Measure.pi (fun _ : D => gaussianReal 0 1)
  let S := (Fin m → Bool) × (Fin n → Bool) × (Fin n → Bool)
  let T (x : Fin d → ℝ) (z : Ω) := fun a => dotProduct (left (p a) x) (z a)
  let B (y : Fin d → ℝ) (z : Ω) := fun a => dotProduct (right (p a) y) (z a)
  have hK {x y : Fin d → ℝ} (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1) :
      K (dotProduct x y) = ∫ z, f (T x z) * f (B y z) ∂ν := by
    have h := hg (fun a => left (p a) x) (fun a => right (p a) y)
      (fun a => (hunit _ _ (hp a) hx).1) (fun a => (hunit _ _ (hp a) hy).2)
    simp_rw [hpair] at h
    exact h.tsum_eq
  let F (z : Ω) : S := (fun i => tag (T (X i) z), fun j => tag (B (Y j) z),
    fun j => tag (B (-Y j) z))
  have ma (i) : Measurable (T (X i)) := measurable_pi_lambda _ fun a =>
    (lin_meas _).comp (measurable_pi_apply a)
  have mb (y) : Measurable (B y) := measurable_pi_lambda _ fun a =>
    (lin_meas _).comp (measurable_pi_apply a)
  have hm : Measurable F :=
    (measurable_pi_lambda _ (fun i => ht.comp (ma i))).prodMk
      ((measurable_pi_lambda _ (fun j => ht.comp (mb (Y j)))).prodMk
        (measurable_pi_lambda _ (fun j => ht.comp (mb (-Y j)))))
  obtain ⟨L, w, z, hw, hw1, he⟩ := finite_mixture ν F hm
  refine ⟨L, w, fun l i => bit ((z l).1 i),
    fun l j => (bit ((z l).2.1 j) - bit ((z l).2.2 j)) / 2, hw, hw1,
    fun _ _ => (bit_abs _).le, fun _ _ => bit_diff _ _, ?_⟩
  intro i j
  have hn : ∑ k, (-Y j) k ^ 2 = 1 := by simpa using hY j
  have hd : -dotProduct (X i) (Y j) = dotProduct (X i) (-Y j) := by simp [dotProduct]
  have h1 := he (fun a => bit (a.1 i) * bit (a.2.1 j))
  have h2 := he (fun a => bit (a.1 i) * bit (a.2.2 j))
  rw [hd, hK (hX i) (hY j), hK (hX i) hn]
  change ((∫ ω, bit ((F ω).1 i) * bit ((F ω).2.1 j) ∂ν) -
    (∫ ω, bit ((F ω).1 i) * bit ((F ω).2.2 j) ∂ν)) / 2 = _
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

section
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology RealInnerProductSpace

/- The coefficient absolute sum is submultiplicative. It will let us
   rearrange the Hermite series even on the closed unit disk. -/

lemma sum_coeff_abs (p : ℝ[X]) : Summable fun n => |p.coeff n| := by
  exact summable_of_ne_finset_zero (s := p.support) fun n hn =>
    by rw [notMem_support_iff.mp hn, abs_zero]

lemma sum_coeff_eval (p : ℝ[X]) (t : ℝ) : HasSum (fun n => p.coeff n * t ^ n) (p.eval t) := by
  rw [eval_eq_sum, sum_def]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [notMem_support_iff.mp hn, zero_mul]

set_option maxHeartbeats 850000 in
lemma channel_poly {ι J : Type} [Fintype ι] [Fintype J] (k : J → ℕ)
    (hk : ∀ r, 0 < k r) {p : ι → J → ℝ} (hp : ∀ i, ∑ r, |p i r| ≤ 1) :
    let T (n : ι → ℕ) : ℝ[X] := ∏ i, (∑ r, monomial (k r) (p i r)) ^ n i
    (∀ n, (∑' d, |(T n).coeff d|) ≤ 1) ∧
    (∀ n t, (T n).eval t = ∏ i, (∑ r, p i r * t ^ k r) ^ n i) ∧
    (∀ n d, d < ∑ i, n i → (T n).coeff d = 0) := by
  intro T
  let cost (q : ℝ[X]) := ∑' n, |q.coeff n|
  have cost_nonneg (p : ℝ[X]) : 0 ≤ cost p := tsum_nonneg (fun _ => abs_nonneg _)

  have cost_add (p q : ℝ[X]) : cost (p + q) ≤ cost p + cost q := by
    unfold cost
    rw [← (sum_coeff_abs p).tsum_add (sum_coeff_abs q)]
    exact (sum_coeff_abs _).tsum_le_tsum (fun i => by rw [coeff_add]; exact abs_add_le _ _)
      ((sum_coeff_abs p).add (sum_coeff_abs q))

  have cost_sum {ι : Type} (s : Finset ι) (f : ι → ℝ[X]) :
      cost (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [cost]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (cost_add _ _).trans (add_le_add le_rfl ih)

  have cost_mul_mono (p : ℝ[X]) (r : ℕ) (a : ℝ) :
      cost (p * monomial r a) = cost p * |a| := by
    have hz : ∑ n ∈ Finset.range r, |(p * monomial r a).coeff n| = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have h : (X : ℝ[X]) ^ r ∣ p * monomial r a := by
        rw [← C_mul_X_pow_eq_monomial, ← mul_assoc]
        exact dvd_mul_left _ _
      rw [X_pow_dvd_iff.mp h n (Finset.mem_range.mp hn), abs_zero]
    unfold cost
    rw [← (sum_coeff_abs (p * monomial r a)).sum_add_tsum_nat_add r, hz, zero_add]
    simp_rw [coeff_mul_monomial, abs_mul, tsum_mul_right]

  have cost_mul (p q : ℝ[X]) : cost (p * q) ≤ cost p * cost q := by
    have hq : q = ∑ r ∈ q.support, monomial r (q.coeff r) := (sum_monomial_eq _).symm
    have hc : cost q = ∑ r ∈ q.support, |q.coeff r| :=
      tsum_eq_sum fun i hi => by rw [notMem_support_iff.mp hi, abs_zero]
    calc
      cost (p * q) = cost (∑ r ∈ q.support, p * monomial r (q.coeff r)) := by
        rw [← Finset.mul_sum, ← hq]
      _ ≤ ∑ r ∈ q.support, cost (p * monomial r (q.coeff r)) := cost_sum _ _
      _ = cost p * cost q := by simp_rw [cost_mul_mono, ← Finset.mul_sum, hc]

  have cost_monomial (r : ℕ) (a : ℝ) : cost (monomial r a) = |a| := by
    unfold cost
    rw [tsum_eq_single r]
    · rw [coeff_monomial_same]
    · intro b hb
      rw [coeff_monomial_of_ne _ hb, abs_zero]

  have cost_one : cost 1 = 1 := by simpa using cost_monomial 0 1

  have cost_pow {p : ℝ[X]} (hp : cost p ≤ 1) (n : ℕ) : cost (p ^ n) ≤ 1 := by
    induction n with
    | zero => rw [pow_zero, cost_one]
    | succ n ih =>
      rw [pow_succ]
      exact (cost_mul _ _).trans (mul_le_one₀ ih (cost_nonneg p) hp)

  have cost_prod {ι : Type} (s : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i, cost (f i) ≤ 1) :
      cost (∏ i ∈ s, f i) ≤ 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, cost_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (cost_mul _ _).trans (mul_le_one₀ (hf i) (cost_nonneg _) ih)

  constructor
  · have hc (i : ι) : cost (∑ r, monomial (k r) (p i r)) ≤ 1 := by
      apply (cost_sum _ _).trans
      simpa only [cost_monomial] using hp i
    exact fun n => cost_prod _ _ fun i => cost_pow (hc i) _
  constructor
  · intro n t
    simp only [T, eval_prod, eval_pow, eval_finsetSum, eval_monomial]
  · intro n d hd
    have h (i : ι) : (X : ℝ[X]) ∣ ∑ r, monomial (k r) (p i r) := by
      rw [X_dvd_iff]
      simp [coeff_monomial, (hk _).ne']
    suffices (X : ℝ[X]) ^ (∑ i, n i) ∣ T n from (X_pow_dvd_iff.mp this) d hd
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (h i) (n i))

end

section
open MeasureTheory Filter Polynomial
open scoped BigOperators Topology

/- Contractivity of substitution in the coefficient absolute sum and the
   finite formula for each coefficient. No limit exchange at the endpoints
   is required beyond absolute summability. -/

lemma polynomial_kernel {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℕ) → ℝ) (ha : Summable fun n => A n ^ 2)
    (T : (ι → ℕ) → ℝ[X]) (ht : ∀ n, (∑' d, |(T n).coeff d|) ≤ 1)
    (hl : ∀ n d, d < ∑ i, n i → (T n).coeff d = 0) :
    let K (t : ℝ) := ∑' n, A n ^ 2 * (T n).eval t
    let c (d : ℕ) := if Odd d then ∑' n, A n ^ 2 * (T n).coeff d else 0
    (Summable fun d => |c d|) ∧
    (∀ d, c d = if Odd d then
      ∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.range (d+1)),
        A n ^ 2 * (T n).coeff d else 0) ∧
    ∀ t : ℝ, |t| ≤ 1 → HasSum (fun d => c d * t ^ d) ((K t - K (-t)) / 2) := by
  intro K c
  let piece (n : ι → ℕ) (d : ℕ) := A n ^ 2 * (T n).coeff d
  let raw (d : ℕ) := ∑' n, piece n d
  have hs : Summable (fun q : (ι → ℕ) × ℕ => ‖piece q.1 q.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    constructor
    · intro n
      simp only [piece, Real.norm_eq_abs, abs_mul]
      exact (sum_coeff_abs _).mul_left _
    · refine ha.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) ?_
      intro n
      simp only [piece, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (A n)), tsum_mul_left]
      exact mul_le_of_le_one_right (sq_nonneg _) (ht n)
  constructor
  · have h := hs.prod_symm
    refine h.prod.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
    unfold c
    split
    · rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm (h.prod_factor d)
    · rw [abs_zero]
      exact tsum_nonneg fun _ => norm_nonneg _
  constructor
  · intro d
    unfold c
    split
    · apply tsum_eq_sum
      intro n hn
      have hlt : d < ∑ i, n i := by
        by_contra! hc
        apply hn
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := n)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hc)
      rw [hl n d hlt, mul_zero]
    · rfl
  have heval {t : ℝ} (ht' : |t| ≤ 1) :
      HasSum (fun d => raw d * t ^ d) (K t) := by
    let g (n : ι → ℕ) (d : ℕ) := piece n d * t ^ d
    have hg : Summable (Function.uncurry g) := by
      refine Summable.of_norm_bounded hs ?_
      rintro ⟨n, d⟩
      change ‖piece n d * t ^ d‖ ≤ ‖piece n d‖
      rw [norm_mul, norm_pow, Real.norm_eq_abs t]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht')
    have h1 (n : ι → ℕ) : (∑' d, g n d) = A n ^ 2 * (T n).eval t := by
      simp only [g, piece, mul_assoc, tsum_mul_left, (sum_coeff_eval _ _).tsum_eq]
    have h2 (d : ℕ) : (∑' n, g n d) = raw d * t ^ d := by
      simp only [g, raw, tsum_mul_right]
    have h : HasSum (fun d => ∑' n, g n d) (∑' n, ∑' d, g n d) := by
      rw [← hg.tsum_comm]
      exact hg.prod_symm.prod.hasSum
    simpa only [h1, h2, K] using h
  intro t ht'
  refine (((heval ht').sub (heval (t := -t) (by rwa [abs_neg]))).div_const 2).congr_fun fun d => ?_
  change (if Odd d then raw d else 0) * t ^ d =
    (raw d * t ^ d - raw d * (-t) ^ d) / 2
  by_cases ho : Odd d
  · rw [if_pos ho, ho.neg_pow]
    ring
  · rw [if_neg ho, (Nat.not_odd_iff_even.mp ho).neg_pow]
    ring

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology
section

/- One primary channel P and four reflected auxiliary channels. -/

set_option maxHeartbeats 1250000 in
lemma grid_channels (b : Fin 25 → ℝ) (hb : ∑ j, |b j| ≤ 1)
    (tag : (Fin 5 → ℝ) → Bool) (ht : Measurable tag) :
    let P : ℝ[X] := ∑ j : Fin 25, monomial (2 * j.val + 1) (b j)
    let ψ (n : ℕ) (x : ℝ) :=
      ((hermite n).map (Int.castRingHom ℝ)).eval x / Real.sqrt n.factorial
    let A (n : Fin 5 → ℕ) := ∫ z : Fin 5 → ℝ, (∏ i, ψ (n i) (z i)) *
      (if tag z then 1 else -1) ∂Measure.pi (fun _ => gaussianReal 0 1)
    let R (i : Fin 5) := if i = 0 then P else -X
    let T (n : Fin 5 → ℕ) := ∏ i, R i ^ n i
    let a (d : ℕ) := if Odd d then ∑' n, A n ^ 2 * (T n).coeff d else 0
    HasSum (fun n => A n ^ 2) 1 ∧
    (∀ n, (∑' d, |(T n).coeff d|) ≤ 1) ∧
    (∀ n d, d < ∑ i, n i → (T n).coeff d = 0) ∧
    (Summable fun d => |a d|) ∧
    ∃ Φ : ℝ → ℝ, (∀ t, |t| ≤ 1 → HasSum (fun d => a d * t ^ d) (Φ t)) ∧
      ∀ (m n d : ℕ) (X : Fin m → Fin d → ℝ) (Y : Fin n → Fin d → ℝ),
        (∀ i, ∑ k, X i k ^ 2 = 1) → (∀ j, ∑ k, Y j k ^ 2 = 1) →
        ∃ (L : ℕ) (w : Fin L → ℝ) (u : Fin L → Fin m → ℝ) (v : Fin L → Fin n → ℝ),
          (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
          (∀ l i, |u l i| ≤ 1) ∧ (∀ l j, |v l j| ≤ 1) ∧
          ∀ i j, Φ (dotProduct (X i) (Y j)) = ∑ l, w l * u l i * v l j := by
  intro P ψ A R T a
  let k (j : Fin 25) := 2 * j.val + 1
  let p (i : Fin 5) (j : Fin 25) := if i = 0 then b j else if j = 0 then -1 else 0
  have hp (i) : ∑ j, |p i j| ≤ 1 := by
    by_cases h : i = 0
    · simpa only [p, if_pos h] using hb
    · simp [p, h, apply_ite abs]
  have hk (j) : 0 < k j := by unfold k; omega
  let Q (i : Fin 5) : ℝ[X] := ∑ j, monomial (k j) (p i j)
  have h0 : Q 0 = P := by simp [Q, P, k, p]
  have hi (i : Fin 4) : Q i.succ = -X := by
    unfold Q
    rw [Finset.sum_eq_single 0]
    · simp [k, p, ← C_mul_X_pow_eq_monomial]
    · intro j _ hj
      simp [p, hj]
    · simp
  have he : (fun n : Fin 5 → ℕ => ∏ i, Q i ^ n i) = T := by
    funext n
    apply Finset.prod_congr rfl
    intro i _
    cases i using Fin.cases with
    | zero => simp [h0, R]
    | succ i => simp [hi, R]
  have hq := channel_poly k hk hp
  change (∀ n : Fin 5 → ℕ, (∑' d, |((fun n : Fin 5 → ℕ => ∏ i, Q i ^ n i) n).coeff d|) ≤ 1) ∧
    (∀ n t, ((fun n : Fin 5 → ℕ => ∏ i, Q i ^ n i) n).eval t =
      ∏ i, (∑ r, p i r * t ^ k r) ^ n i) ∧
    (∀ n d, d < ∑ i, n i → ((fun n : Fin 5 → ℕ => ∏ i, Q i ^ n i) n).coeff d = 0) at hq
  rw [he] at hq
  obtain ⟨hc, hv, hl⟩ := hq
  obtain ⟨ha, hsign⟩ := correlated_signs k hp ht
  change HasSum (fun n => A n ^ 2) 1 at ha
  obtain ⟨hs, _, hr⟩ := polynomial_kernel A ha.summable T hc hl
  let K (t : ℝ) := ∑' n, A n ^ 2 * (T n).eval t
  refine ⟨ha, hc, hl, hs, fun t => (K t - K (-t)) / 2, hr, ?_⟩
  unfold K
  simp_rw [hv]
  exact hsign

end

section
open MeasureTheory Filter Set AddCircle
open scoped BigOperators Topology Real ComplexConjugate

/- Real coefficients on odd frequencies give fourfold symmetry.
   After Bessel's inequality it suffices to control one quadrant. -/

set_option maxHeartbeats 900000 in
lemma quarter_bessel {a : ℕ → ℝ} (ha : Summable fun n => |a n|)
    (ho : ∀ n, ¬Odd n → a n = 0) :
    let wave (θ : ℝ) : ℂ := ∑' n : ℕ, (a n : ℂ) * Complex.exp (n * (θ : ℂ) * Complex.I)
    Continuous wave ∧
    ∀ (s : Finset ℕ) (B : ℝ),
      (∫ θ : ℝ in 0..π / 2, ‖wave θ‖ ^ 2) ≤ π / 2 * B →
      ∑ n ∈ s, a n ^ 2 ≤ B := by
  intro wave
  let uniformWave (T : ℝ) : C(AddCircle T, ℂ) :=
    ∑' n : ℕ, (a n : ℂ) • fourier (n : ℤ)
  have wave_sum (T : ℝ) [Fact (0 < T)] :
      HasSum (fun n : ℕ => (a n : ℂ) • fourier (n : ℤ)) (uniformWave T) := by
    refine (Summable.of_norm_bounded ha fun n => ?_).hasSum
    simp only [norm_smul, fourier_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl]

  have wave_fourier {T : ℝ} [Fact (0 < T)] (n : ℕ) :
      fourierCoeff (uniformWave T) (n : ℤ) = (a n : ℂ) := by
    rw [← fourierCoeff_toLp, ← fourierBasis_repr, HilbertBasis.repr_apply_apply,
      coe_fourierBasis]
    have h := ((wave_sum T).mapL
      (ContinuousMap.toLp 2 haarAddCircle ℂ)).mapL (innerSL ℂ (fourierLp 2 (n : ℤ)))
    refine h.unique ?_
    refine (hasSum_ite_eq n (a n : ℂ)).congr_fun fun k => ?_
    rw [innerSL_apply_apply, map_smul, inner_smul_right]
    change (a k : ℂ) * inner ℂ (fourierLp (T := T) 2 (n : ℤ)) (fourierLp 2 (k : ℤ)) = _
    rw [orthonormal_iff_ite.mp orthonormal_fourier]
    by_cases hk : n = k
    · simp [hk]
    · simp [hk, Ne.symm hk]

  have circleWave_eq (θ : ℝ) :
      wave θ = uniformWave (2 * π) (θ : AddCircle (2 * π)) := by
    let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    have hs := (wave_sum (2 * π)).mapL
      (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * π)))
    unfold wave
    rw [← show (∑' n : ℕ, (a n : ℂ) *
        fourier (n : ℤ) (θ : AddCircle (2 * π))) = uniformWave (2 * π) θ from hs.tsum_eq]
    apply tsum_congr
    intro n
    rw [fourier_coe_apply]
    congr 2
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp

  have circleWave_cont : Continuous (wave) := by
    rw [funext (circleWave_eq)]
    exact (uniformWave (2 * π)).continuous.comp (AddCircle.continuous_mk' _)

  have circleWave_coeff (n : ℕ) :
      fourierCoeffOn Real.two_pi_pos (wave) (n : ℤ) = (a n : ℂ) := by
    let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    rw [← wave_fourier (T := 2 * π) n, fourierCoeff_eq_intervalIntegral _ _ 0,
      fourierCoeffOn_eq_integral, sub_zero, zero_add]
    simp_rw [circleWave_eq]

  have wave_bessel (s : Finset ℕ) :
      ∑ n ∈ s, a n ^ 2 ≤ (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖wave θ‖ ^ 2 := by
    have h := circleWave_cont
    have hs : MemLp (wave) 2 (volume.restrict (Ioc 0 (2 * π))) := by
      rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
      exact ((h.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hp := hasSum_sq_fourierCoeffOn Real.two_pi_pos hs
    rw [sub_zero, smul_eq_mul] at hp
    have hb := hp.summable.sum_le_tsum (s.image (Nat.cast : ℕ → ℤ)) (fun _ _ => sq_nonneg _)
    rw [hp.tsum_eq, Finset.sum_image Nat.cast_injective.injOn] at hb
    simpa only [circleWave_coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hb
  have circleWave_neg (θ : ℝ) : wave (-θ) = conj (wave θ) := by
    simp only [wave, Complex.conj_tsum, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_natCast, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

  have circleWave_shift (θ : ℝ) :
      wave (θ + π) = -wave θ := by
    unfold wave
    rw [← tsum_neg]
    apply tsum_congr
    intro n
    by_cases hn : Odd n
    · rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add,
        mul_assoc (n : ℂ) (π : ℂ), Complex.exp_nat_mul, Complex.exp_pi_mul_I,
        hn.neg_one_pow]
      ring
    · simp [ho n hn]

  have wave_quadrant :
      (∫ θ : ℝ in 0..2 * π, ‖wave θ‖ ^ 2) =
        4 * ∫ θ : ℝ in 0..π / 2, ‖wave θ‖ ^ 2 := by
    let g (θ : ℝ) := ‖wave θ‖ ^ 2
    have hg : Continuous g := (circleWave_cont).norm.pow 2
    have hadd (θ : ℝ) : g (θ + π) = g θ := by
      simp only [g, circleWave_shift, norm_neg]
    have hsub (θ : ℝ) : g (π - θ) = g θ := by
      rw [sub_eq_neg_add, hadd]
      simp only [g, circleWave_neg, Complex.norm_conj]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := π) g π
    simp_rw [hadd, zero_add, ← two_mul] at h1
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) g π
    simp_rw [hsub, sub_zero, show π - π / 2 = π / 2 by ring] at h2
    change (∫ θ : ℝ in 0..2 * π, g θ) = 4 * ∫ θ : ℝ in 0..π / 2, g θ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π)
      (hg.intervalIntegrable π (2 * π)), ← h1, ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 (π / 2)) (hg.intervalIntegrable (π / 2) π), ← h2]
    ring

  refine ⟨circleWave_cont, ?_⟩
  intro s B hb
  have h := wave_bessel s
  rw [wave_quadrant] at h
  refine h.trans ?_
  rw [inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

/- Abel damping keeps the frequency series absolutely summable at every
   radius used. We pass to the boundary only in a finite sum. -/

lemma abel_energy {c : ℕ → ℝ} (hc : Summable fun n => |c n|)
    (ho : ∀ n, ¬Odd n → c n = 0) {B : ℝ}
    (hb : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (∫ θ : ℝ in 0..π / 2,
        ‖∑' n : ℕ, ((n : ℝ) ^ 4 * r ^ n * c n : ℝ) *
          Complex.exp (n * (θ : ℂ) * Complex.I)‖ ^ 2) ≤ π / 2 * B)
    (s : Finset ℕ) : (∑ n ∈ s, (n : ℝ) ^ 8 * c n ^ 2) ≤ B := by
  let damp (r : ℝ) (n : ℕ) := (n : ℝ) ^ 4 * r ^ n * c n
  let g (r : ℝ) := ∑ n ∈ s, damp r n ^ 2
  have hg : Continuous g := by unfold g damp; fun_prop
  have h1 : g 1 = ∑ n ∈ s, (n : ℝ) ^ 8 * c n ^ 2 := by
    simp only [g, damp, one_pow, mul_one, mul_pow, ← pow_mul]
  rw [← h1]
  have ht : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [hb, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr hi
  have hd : Summable fun n => |damp r n| := by
    have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hi.1]; exact hi.2
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 4 hrn).mul_right (∑' n, |c n|)
    refine hs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    have hp : 0 ≤ (n : ℝ) ^ 4 * r ^ n := mul_nonneg (by positivity) (pow_nonneg hi.1.le _)
    unfold damp
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hc.le_tsum n (fun _ _ => abs_nonneg _)) hp
  exact (quarter_bessel hd (fun n hn => by simp [damp, ho n hn])).2 s _ hr

end

open MeasureTheory Filter
open scoped BigOperators Topology Real

section

/- Centering the comparison at x + 1 saves a full unit at the initial
   endpoint. The extra room permits rounding up and grouping circle bounds. -/
lemma inverse_step (x : ℝ) (hx : 0 < x) :
    (1 / (x + 1) ^ 4) ^ 2 ≤ 1 / (14 * x ^ 7) - 1 / (14 * (x + 2) ^ 7) := by
  have ha : x * (x + 2) ≤ (x + 1) ^ 2 := by linarith
  have hb : 14 * (x + 1) ^ 6 ≤ (x + 2) ^ 7 - x ^ 7 := by
    rw [show (x + 2) ^ 7 - x ^ 7 = 14 * (x + 1) ^ 6 +
      (70 * (x + 1) ^ 4 + 42 * (x + 1) ^ 2 + 2) by ring]
    exact le_add_of_nonneg_right (by positivity)
  have hc : 14 * (x * (x + 2)) ^ 7 ≤ ((x + 2) ^ 7 - x ^ 7) * (x + 1) ^ 8 := by
    calc
      _ ≤ 14 * ((x + 1) ^ 2) ^ 7 := by gcongr
      _ = 14 * (x + 1) ^ 6 * (x + 1) ^ 8 := by ring
      _ ≤ _ := by gcongr
  field_simp
  linarith

lemma gain_bound {c : ℕ → ℝ} (hc : Summable fun n => |c n|)
    (hhead : 88259200 / 100000000 ≤ c 1 - ∑ k ∈ Finset.range 249, |c (2 * k + 3)|)
    (hen : ∀ s : Finset ℕ, (∑ n ∈ s, (n : ℝ) ^ 8 * c n ^ 2) ≤ 600000 ^ 2) :
    88253349 / 100000000 ≤ c 1 - ∑' k : ℕ, |c (2 * k + 3)| := by
  let freq (k : ℕ) : ℕ := 2 * k + 501
  have sum_inverse (N : ℕ) :
      (∑ k ∈ Finset.range N, (1 / (freq k : ℝ) ^ 4) ^ 2) ≤ 1 / (14 * 500 ^ 7) := by
    let F (i : ℕ) : ℝ := 1 / (14 * (2 * (i : ℝ) + 500) ^ 7)
    calc
      _ ≤ ∑ k ∈ Finset.range N, (F k - F (k + 1)) := by
        apply Finset.sum_le_sum
        intro k _
        have h := inverse_step (2 * (k : ℝ) + 500) (by positivity)
        unfold F freq
        push_cast
        rw [show 2 * ((k : ℝ) + 1) + 500 = 2 * k + 500 + 2 by ring]
        rw [show 2 * (k : ℝ) + 500 + 1 = 2 * k + 501 by ring] at h
        exact h
      _ = F 0 - F N := Finset.sum_range_sub' F N
      _ ≤ _ := by
        apply le_trans (sub_le_self _ (show 0 ≤ F N by unfold F; positivity))
        norm_num [F]

  have freq_inj : Function.Injective freq := by
    intro a b h
    unfold freq at h
    omega

  have coefficient_tail_finite (N : ℕ) :
      (∑ k ∈ Finset.range N, |c (freq k)|) < 5800 / 100000000 := by
    let u (k : ℕ) := (freq k : ℝ) ^ 4 * |c (freq k)|
    let v (k : ℕ) := 1 / (freq k : ℝ) ^ 4
    have hu : (∑ k ∈ Finset.range N, u k ^ 2) ≤ 600000 ^ 2 := by
      have hs := hen ((Finset.range N).image freq)
      rw [Finset.sum_image freq_inj.injOn] at hs
      simpa only [u, mul_pow, sq_abs, ← pow_mul, show 4 * 2 = (8 : ℕ) by decide] using hs
    have huv (k) : u k * v k = |c (freq k)| := by
      have hpos : (0 : ℝ) < freq k := by unfold freq; positivity
      unfold u v
      field_simp
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v
    simp_rw [huv] at hs
    apply (sq_lt_sq₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)).mp
    refine lt_of_le_of_lt (hs.trans (mul_le_mul hu (sum_inverse N)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))) ?_
    norm_num

  have hs : Summable (fun k => |c (2 * k + 3)|) :=
    hc.comp_injective (i := fun k => 2 * k + 3) (by intro i j h; dsimp at h; omega)
  have ht : Summable (fun k => |c (freq k)|) := hc.comp_injective freq_inj
  have htail : ∑' k, |c (freq k)| ≤ 5800 / 100000000 :=
    le_of_tendsto' ht.hasSum.tendsto_sum_nat (fun N => (coefficient_tail_finite N).le)
  rw [← hs.sum_add_tsum_nat_add 249]
  simp_rw [show ∀ k : ℕ, 2 * (k + 249) + 3 = freq k by intro k; unfold freq; omega]
  linarith

lemma numerical_gap (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (ho : ∀ n, ¬Odd n → a n = 0) :
    let c (d : ℕ) := π / 2 * a d
    let e (d : ℕ) := if d = 1 then 0 else a d
    88259200 / 100000000 ≤ c 1 - ∑ k ∈ Finset.range 249, |c (2 * k + 3)| →
    (∀ᶠ r in 𝓝[<] (1 : ℝ),
      (∫ θ : ℝ in 0..π / 2, ‖∑' n : ℕ, ((n : ℝ) ^ 4 * r ^ n * c n : ℝ) *
        Complex.exp (n * (θ : ℂ) * Complex.I)‖ ^ 2) ≤ π / 2 * 600000 ^ 2) →
    (Summable fun d => |e d|) ∧
    100000000 / 177987164 < a 1 - ∑' d, |e d| := by
  intro c e hhead hint
  have hc : Summable (fun n => |c n|) := by
    simp only [c, abs_mul]
    exact ha.mul_left _
  have he : Summable fun d => |e d| := by
    refine ha.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
    unfold e
    split <;> simp
  have heq : ∑' d, |e d| = ∑' k : ℕ, |a (2 * k + 3)| := by
    have hi : Function.Injective (fun k : ℕ => 2 * k + 3) := by
      intro i j h
      dsimp at h
      omega
    have hs : Function.support (fun d => |e d|) ⊆ Set.range (fun k : ℕ => 2 * k + 3) := by
      intro d hd
      change |e d| ≠ 0 at hd
      have h1 : d ≠ 1 := by rintro rfl; simp [e] at hd
      have hodd : Odd d := by
        by_contra hn
        simp [e, ho d hn] at hd
      rw [Nat.odd_iff] at hodd
      exact ⟨d / 2 - 1, by dsimp; omega⟩
    rw [← hi.tsum_eq hs]
    refine tsum_congr fun k => ?_
    simp only [e, if_neg (show 2 * k + 3 ≠ 1 by omega)]
  have hen := abel_energy hc (fun n hn => by simp [c, ho n hn]) hint
  have h := gain_bound hc hhead hen
  have hpi : 0 < π / 2 := half_pos Real.pi_pos
  simp only [c, abs_mul, abs_of_pos hpi, tsum_mul_left, ← mul_sub] at h
  refine ⟨he, ?_⟩
  rw [heq]
  apply lt_of_mul_lt_mul_left _ hpi.le
  exact lt_of_lt_of_le (by linarith [Real.pi_lt_d20]) h

end

open MeasureTheory Filter Polynomial
open scoped BigOperators Topology Real
section

/- Multiply the one-dimensional profile sums before summing over the
   pair of frequencies. This avoids enumerating the five-dimensional box. -/
lemma grid_coeff {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U]
    (P : ι → ℝ[X]) (Z : U → ι → ℕ → ℝ) (M : ℕ) :
    let box := Fintype.piFinset (fun _ : ι => Finset.range M)
    let B (n : ι → ℕ) := ∑ u, ∏ i, Z u i (n i)
    let D := ∑ u, ∑ v, ∏ i, ∑ k ∈ Finset.range M, C (Z u i k * Z v i k) * P i ^ k
    ∀ d, D.coeff d = ∑ n ∈ box, B n ^ 2 * (∏ i, P i ^ n i).coeff d := by
  intro box B D d
  have hpair (u v : U) : (∏ i, ∑ k ∈ Finset.range M, C (Z u i k * Z v i k) * P i ^ k) =
      ∑ n ∈ box, C ((∏ i, Z u i (n i)) * (∏ i, Z v i (n i))) * ∏ i, P i ^ n i := by
    unfold box
    rw [Finset.prod_univ_sum (fun _ : ι => Finset.range M)
      (fun i k => C (Z u i k * Z v i k) * P i ^ k)]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib]
  have hd : D = ∑ n ∈ box, C (B n ^ 2) * ∏ i, P i ^ n i := by
    unfold D
    simp_rw [hpair]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext v
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    simp_rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum, B, sq]
  simp only [hd, finsetSum_coeff, coeff_C_mul]

variable {κ : Type}

lemma square_perturb (x y : ℝ) :
    |x ^ 2 - y ^ 2| ≤ 2 * |x| * |(|x| - |y|)| + (|x| - |y|) ^ 2 := by
  have h : x ^ 2 - y ^ 2 = 2 * |x| * (|x| - |y|) - (|x| - |y|) ^ 2 := by
    rw [← sq_abs x, ← sq_abs y]
    ring
  rw [h]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * |x| by positivity),
    abs_of_nonneg (sq_nonneg (|x| - |y|))]

lemma squares_l1 {s : Finset κ} {A B : κ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∑ n ∈ s, A n ^ 2 ≤ 1)
    (he : ∑ n ∈ s, (|A n| - |B n|) ^ 2 ≤ δ ^ 2) :
    ∑ n ∈ s, |A n ^ 2 - B n ^ 2| ≤ δ * (2 + δ) := by
  let u (n : κ) := |A n|
  let v (n : κ) := |(|A n| - |B n|)|
  have hu : ∑ n ∈ s, u n ^ 2 ≤ 1 := by simpa only [u, sq_abs] using ha
  have hv : ∑ n ∈ s, v n ^ 2 ≤ δ ^ 2 := by simpa only [v, sq_abs] using he
  have hc : ∑ n ∈ s, u n * v n ≤ δ := by
    apply le_of_sq_le_sq _ hδ
    apply (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
    simpa only [one_mul] using mul_le_mul hu hv
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  calc
    _ ≤ ∑ n ∈ s, (2 * (u n * v n) + (|A n| - |B n|) ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      simpa only [u, v, mul_assoc] using square_perturb (A n) (B n)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith

/- A Euclidean error in the Hermite amplitudes controls the total
   error over all the odd degrees together. Each polynomial column
   has absolute coefficient sum at most one. -/
lemma grid_gain (s : Finset κ) (A B : κ → ℝ) {T : κ → ℝ[X]}
    (ht : ∀ n, (∑' d, |(T n).coeff d|) ≤ 1)
    (ha : ∑ n ∈ s, A n ^ 2 ≤ 1)
    (he : ∑ n ∈ s, (|A n| - |B n|) ^ 2 ≤ (1 / 20000000) ^ 2)
    (a b : ℕ → ℝ) (m : ℕ)
    (hA : ∀ d, Odd d → d ≤ 2 * m + 1 → a d = π / 2 * ∑ n ∈ s, A n ^ 2 * (T n).coeff d)
    (hB : ∀ d, b d = π / 2 * ∑ n ∈ s, B n ^ 2 * (T n).coeff d) :
    (b 1 - ∑ k ∈ Finset.range m, |b (2 * k + 3)|) -
    (a 1 - ∑ k ∈ Finset.range m, |a (2 * k + 3)|) ≤ 21 / 100000000 := by
  let D := insert 1 ((Finset.range m).image (fun k => 2 * k + 3))
  have hpi : 0 ≤ π / 2 := by positivity
  have hD {d : ℕ} (hd : d ∈ D) : Odd d ∧ d ≤ 2 * m + 1 := by
    rcases Finset.mem_insert.mp hd with heq | him
    · subst d
      exact ⟨odd_one, by omega⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp him
    rw [Finset.mem_range] at hk
    exact ⟨Nat.odd_iff.mpr (by omega), by omega⟩
  calc
    _ ≤ ∑ d ∈ D, |a d - b d| := by
      have hi : Function.Injective (fun k : ℕ => 2 * k + 3) := by
        intro k j h
        dsimp at h
        omega
      have hn : 1 ∉ (Finset.range m).image (fun k => 2 * k + 3) := by
        intro h
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        omega
      unfold D
      rw [Finset.sum_insert hn, Finset.sum_image hi.injOn]
      have hs := Finset.sum_le_sum (s := Finset.range m) (fun k _ =>
        abs_sub_abs_le_abs_sub (a (2 * k + 3)) (b (2 * k + 3)))
      rw [Finset.sum_sub_distrib] at hs
      linarith [neg_le_abs (a 1 - b 1)]
    _ ≤ ∑ d ∈ D, π / 2 * ∑ n ∈ s, |A n ^ 2 - B n ^ 2| * |(T n).coeff d| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hA d (hD hd).1 (hD hd).2, hB, ← mul_sub, abs_mul, abs_of_nonneg hpi,
        ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hpi
      simp_rw [← sub_mul, ← abs_mul]
      exact Finset.abs_sum_le_sum_abs
        (fun n => (A n ^ 2 - B n ^ 2) * (T n).coeff d) s
    _ ≤ π / 2 * ∑ n ∈ s, |A n ^ 2 - B n ^ 2| := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hpi
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (abs_nonneg _) (((sum_coeff_abs (T n)).sum_le_tsum D
        (fun _ _ => abs_nonneg _)).trans (ht n))
    _ ≤ π / 2 * (1 / 20000000 * (2 + 1 / 20000000)) :=
      mul_le_mul_of_nonneg_left (squares_l1 (by norm_num) ha he) hpi
    _ ≤ _ := by linarith [Real.pi_lt_four]

set_option maxHeartbeats 1500000 in
lemma grid_head {U : Type} [Fintype U] (M : ℕ) (hM : M = 500)
    (Q : Fin 5 → ℝ[X]) (A : (Fin 5 → ℕ) → ℝ) (Z : U → Fin 5 → ℕ → ℝ) :
    let T (n : Fin 5 → ℕ) := ∏ i, Q i ^ n i
    let a (d : ℕ) := if Odd d then ∑' n, A n ^ 2 * (T n).coeff d else 0
    let D := ∑ u, ∑ v, ∏ i, ∑ k ∈ Finset.range M, C (Z u i k * Z v i k) * Q i ^ k
    let b (d : ℕ) := π / 2 * D.coeff d
    HasSum (fun n => A n ^ 2) 1 →
    (∀ n, (∑' d, |(T n).coeff d|) ≤ 1) →
    (∀ n d, d < ∑ i, n i → (T n).coeff d = 0) →
    (∀ n : Fin 5 → ℕ, (∀ i, n i < M) →
      |(|A n| - |∑ u, ∏ i, Z u i (n i)|)| ≤ 8 / 10 ^ 15) →
    88259221 / 100000000 ≤ b 1 - ∑ k ∈ Finset.range 249, |b (2 * k + 3)| →
    88259200 / 100000000 ≤ π / 2 * a 1 - ∑ k ∈ Finset.range 249, |π / 2 * a (2 * k + 3)| := by
  intro T a D b ha ht hl herr hg
  let S := Fintype.piFinset (fun _ : Fin 5 => Finset.range M)
  let B (n : Fin 5 → ℕ) := ∑ u, ∏ i, Z u i (n i)
  have hS (n : Fin 5 → ℕ) : n ∈ S ↔ ∀ i, n i < M := by
    simp [S, Fintype.mem_piFinset]
  have he : ∑ n ∈ S, (|A n| - |B n|) ^ 2 ≤ (1 / 20000000) ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ S, (8 / 10 ^ 15 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (herr n ((hS n).mp hn)) 2
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [show S.card = M ^ 5 by simp [S, Fintype.card_piFinset, Finset.prod_const], hM]
        norm_num
  have hA (d : ℕ) (ho : Odd d) (hd : d ≤ 2 * 249 + 1) :
      π / 2 * a d = π / 2 * ∑ n ∈ S, A n ^ 2 * (T n).coeff d := by
    unfold a
    rw [if_pos ho]
    refine congrArg ((π / 2 : ℝ) * ·) (tsum_eq_sum fun n hn => ?_)
    have hx : d < ∑ i, n i := by
      by_contra! h
      apply hn
      apply (hS n).mpr
      intro i
      have hi := Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hl n d hx, mul_zero]
  have hB (d : ℕ) : b d = π / 2 * ∑ n ∈ S, B n ^ 2 * (T n).coeff d :=
    congrArg ((π / 2 : ℝ) * ·) (grid_coeff Q Z M d)
  have hs := (ha.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans ha.tsum_eq.le
  have h := grid_gain S A B ht hs he (fun d => π / 2 * a d) b 249 hA hB
  linarith

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology Real
open Real (sin cos exp)
section

/- The Fourier rule for the threshold has an error that may grow
   with the shift. The two exponential weights used below have
   unit Gaussian second moment. -/
lemma tilted_square (t : ℝ) :
    let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
    let E (z : Fin 4 → ℝ) := exp (t * (∑ i, z i) - 4 * t ^ 2)
    Integrable (fun z => E z ^ 2) μ ∧ (∫ z, E z ^ 2 ∂μ) = 1 := by
  intro μ E
  let v := fun _ : Fin 4 => 2 * t
  have he (z : Fin 4 → ℝ) : E z ^ 2 = exp (dotProduct v z) * exp (-(8 * t ^ 2)) := by
    unfold E
    rw [← Real.exp_add, sq, ← Real.exp_add]
    simp only [dotProduct, v, ← Finset.mul_sum]
    congr 1
    ring
  simp_rw [he]
  refine ⟨((exp_lin_lp v).integrable (by norm_num)).mul_const _, ?_⟩
  unfold μ
  rw [integral_mul_const, exp_lin, ← Real.exp_add]
  simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  convert Real.exp_zero using 2
  push_cast
  ring

lemma weighted_error (F : (Fin 4 → ℝ) → ℝ) (L R : (Fin 4 → ℝ) → ℂ) :
    let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
    let E (t : ℝ) (z : Fin 4 → ℝ) := exp (t * (∑ i, z i) - 4 * t ^ 2)
    Integrable (fun z => F z ^ 2) μ → (∫ z, F z ^ 2 ∂μ) = 1 →
    Integrable (fun z => (F z : ℂ) * L z) μ →
    Integrable (fun z => (F z : ℂ) * R z) μ →
    (∀ z, ‖L z - R z‖ ≤ (1 + E (13/5) z + E (-(13/5)) z) / 10 ^ 15) →
    ‖(∫ z, (F z : ℂ) * L z ∂μ) - ∫ z, (F z : ℂ) * R z ∂μ‖ ≤ 3 / 10 ^ 15 := by
  intro μ E hF h1 hL hR he
  have hp (t : ℝ) : Integrable (fun z => E t z ^ 2) μ ∧ (∫ z, E t z ^ 2 ∂μ) = 1 :=
    tilted_square t
  let a : ℝ := 13 / 5
  let G (z) := (3 * F z ^ 2 + 1 + E a z ^ 2 + E (-a) z ^ 2) / (2 * 10 ^ 15)
  have h0 : Integrable (fun _ : Fin 4 → ℝ => (1 : ℝ)) μ := integrable_const _
  have h2 := hF.const_mul (3 : ℝ)
  have h3 : Integrable (fun z => 3 * F z ^ 2 + 1) μ := h2.add h0
  have h4 : Integrable (fun z => 3 * F z ^ 2 + 1 + E a z ^ 2) μ := h3.add (hp a).1
  have hG : Integrable G μ := (h4.add (hp (-a)).1).div_const _
  rw [← integral_sub hL hR]
  refine (norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (he z) (abs_nonneg _)).trans
    unfold G a
    nlinarith [sq_abs (F z), sq_nonneg (|F z| - 1),
      sq_nonneg (|F z| - E (13/5) z), sq_nonneg (|F z| - E (-(13/5)) z)]
  · unfold G
    rw [integral_div, integral_add h4 (hp (-a)).1, integral_add h3 (hp a).1,
      integral_add h2 h0, integral_const_mul, h1, (hp a).2, (hp (-a)).2, integral_const,
      probReal_univ, one_smul]
    norm_num

lemma four_factors (a b : Fin 4 → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 2) (hb : ∀ i, ‖b i‖ ≤ 2)
    (he : ∀ i, ‖a i - b i‖ ≤ 1 / 10 ^ 20) :
    ‖(∏ i, a i) - ∏ i, b i‖ ≤ 64 / 10 ^ 20 := by
  have step (s : Finset (Fin 4)) :
      ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ s.card * 2 ^ s.card / 10 ^ 20 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_succ, pow_succ]
      have hp : ‖∏ j ∈ s, b j‖ ≤ 2 ^ s.card := by
        rw [norm_prod]
        exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j)).trans_eq
          (Finset.prod_const _)
      rw [show a i * (∏ j ∈ s, a j) - b i * ∏ j ∈ s, b j =
        a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      apply (add_le_add (mul_le_mul (ha i) ih (norm_nonneg _) (by norm_num))
        (mul_le_mul (he i) hp (norm_nonneg _) (by norm_num))).trans
      have hpos : 0 ≤ (2 : ℝ) ^ s.card := by positivity
      linarith
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    show (4 : ℝ) * 2 ^ (4 : ℕ) = 64 by norm_num] using step Finset.univ

lemma split_primary (ψ : ℕ → ℝ → ℝ) (B : ℝ → ℝ) (hB : Continuous B)
    (hψ : ∀ k, Integrable (ψ k) (gaussianReal 0 1)) (n : Fin 5 → ℕ) :
    let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
    let S (y : Fin 4 → ℝ) := ∑ i, B (y i)
    let F (y : Fin 4 → ℝ) := ∏ i, ψ (n i.succ) (y i)
    let L (y : Fin 4 → ℝ) := ∫ x : ℝ, ψ (n 0) x * (if 0 ≤ x + S y then 1 else -1)
      ∂gaussianReal 0 1
    let A := ∫ z : Fin 5 → ℝ, (∏ i, ψ (n i) (z i)) *
      (if 0 ≤ z 0 + ∑ i : Fin 4, B (z i.succ) then 1 else -1)
      ∂Measure.pi (fun _ => gaussianReal 0 1)
    Integrable (fun y => (F y : ℂ) * (L y : ℂ)) μ ∧
    (A : ℂ) = ∫ y, (F y : ℂ) * (L y : ℂ) ∂μ := by
  intro μ S F L A
  let f (w : ℝ × (Fin 4 → ℝ)) :=
    (ψ (n 0) w.1 * F w.2) * (if 0 ≤ w.1 + S w.2 then 1 else -1)
  have hF : Integrable F μ := Integrable.fintype_prod (f := fun i : Fin 4 => ψ (n i.succ))
    (fun _ => hψ _)
  have hf : Integrable f ((gaussianReal 0 1).prod μ) := by
    have hs : Continuous S := by unfold S; fun_prop
    refine ((hψ (n 0)).mul_prod hF).mul_bdd (c := 1) ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_const
        (measurable_fst.add (hs.measurable.comp measurable_snd)))
        measurable_const measurable_const).aestronglyMeasurable
    · filter_upwards with w
      split <;> norm_num
  have hf' (y : Fin 4 → ℝ) : (∫ x, f (x,y) ∂gaussianReal 0 1) = F y * L y := by
    unfold L
    rw [← integral_const_mul]
    congr 1
    funext x
    unfold f
    dsimp
    ring
  have h := hf.integral_prod_right
  simp_rw [hf'] at h
  constructor
  · simp_rw [← Complex.ofReal_mul]
    exact h.ofReal
  · simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    refine congrArg Complex.ofReal ?_
    suffices A = ∫ w, f w ∂(gaussianReal 0 1).prod μ by
      rw [this, integral_prod_symm f hf]
      simp_rw [hf']
    unfold A
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin 5 => gaussianReal 0 1) 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.cons_zero]
    rfl

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology Real
open Real (sin cos exp)
section

lemma four_moments (g : Fin 4 → ℝ → ℝ) (B : ℝ → ℝ) (hB : Continuous B)
    (hg : ∀ i, Integrable (g i) (gaussianReal 0 1)) (v : ℝ) :
    let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
    let q (x : ℝ) := Complex.exp ((v * B x : ℝ) * Complex.I)
    let G (y : Fin 4 → ℝ) :=
      ((∏ i, g i (y i) : ℝ) : ℂ) * Complex.exp ((v * ∑ i, B (y i) : ℝ) * Complex.I)
    Integrable G μ ∧
    (∫ y, G y ∂μ) = ∏ i, ∫ x : ℝ, (g i x : ℂ) * q x ∂gaussianReal 0 1 := by
  intro μ q G
  have he (y : Fin 4 → ℝ) : G y = ∏ i, (g i (y i) : ℂ) * q (y i) := by
    simp only [G, q, Finset.prod_mul_distrib, Complex.ofReal_prod, Finset.mul_sum,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [funext he]
  constructor
  · apply Integrable.fintype_prod (f := fun i : Fin 4 => fun x => (g i x : ℂ) * q x)
    intro i
    apply ((hg i).ofReal (𝕜 := ℂ)).mul_bdd (c := 1)
    · unfold q
      fun_prop
    · filter_upwards with x
      exact (Complex.norm_exp_ofReal_mul_I (v * B x)).le
  · exact integral_fintype_prod_eq_prod (fun i : Fin 4 => fun x => (g i x : ℂ) * q x)

lemma combine_moments {U : Type} [Fintype U] (hU : Fintype.card U = 360) (g : Fin 4 → ℝ → ℝ) (B : ℝ → ℝ) (hB : Continuous B)
    (hg : ∀ i, Integrable (g i) (gaussianReal 0 1)) (u w : U → ℝ)
    (z : U → Fin 4 → ℝ) (p : ℂ) (q : Fin 4 → ℂ)
    (hp : ‖p‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hw : ∀ j, |w j| ≤ 1) (hz : ∀ j i, |z j i| ≤ 3 / 2)
    (he : ∀ j i, ‖(∫ x : ℝ, (g i x : ℂ) * Complex.exp ((u j * B x : ℝ) * Complex.I)
      ∂gaussianReal 0 1) - q i * z j i‖ ≤ 1 / 10 ^ 20) :
    let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
    let F (y : Fin 4 → ℝ) := ∏ i, g i (y i)
    let R (y : Fin 4 → ℝ) := ∑ j, p * w j * Complex.exp ((u j * ∑ i, B (y i) : ℝ) * Complex.I)
    Integrable (fun y => (F y : ℂ) * R y) μ ∧
    ‖(∫ y, (F y : ℂ) * R y ∂μ) - (p * ∏ i, q i) * ((∑ j, w j * ∏ i, z j i : ℝ) : ℂ)‖
      ≤ 1 / 10 ^ 15 := by
  intro μ F R
  let G (j : U) (y : Fin 4 → ℝ) := (F y : ℂ) *
    Complex.exp ((u j * ∑ i, B (y i) : ℝ) * Complex.I)
  let M (j : U) (i : Fin 4) := ∫ x : ℝ, (g i x : ℂ) *
    Complex.exp ((u j * B x : ℝ) * Complex.I) ∂gaussianReal 0 1
  have hG (j) : Integrable (G j) μ ∧ (∫ y, G j y ∂μ) = ∏ i, M j i :=
    four_moments g B hB hg (u j)
  have hr (y : Fin 4 → ℝ) : (F y : ℂ) * R y = ∑ j, p * w j * G j y := by
    unfold R
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold G
    ring
  have hI (j) (_ : j ∈ Finset.univ) : Integrable (fun y => p * (w j : ℂ) * G j y) μ :=
    (hG j).1.const_mul _
  simp_rw [hr]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : U, (64 / 10 ^ 20 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [integral_const_mul, (hG j).2, Complex.ofReal_mul, Complex.ofReal_prod]
      let T (i : Fin 4) := q i * (z j i : ℂ)
      have ht (i) : ‖T i‖ ≤ 3 / 2 := by
        rw [show T i = q i * (z j i : ℂ) by rfl, norm_mul, hq, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact hz _ _
      have hm (i) : ‖M j i‖ ≤ 2 := by
        have h : ‖M j i - T i‖ ≤ 1 / 10 ^ 20 := he j i
        linarith [norm_le_norm_sub_add (M j i) (T i), ht i]
      have hc := four_factors (M j) T hm (fun i => by linarith [ht i]) (he j)
      have hw' : ‖p * (w j : ℂ)‖ ≤ 1 := by
        rw [norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hw _
      have heq : p * (w j : ℂ) * (∏ i, M j i) -
          (p * ∏ i, q i) * ((w j : ℂ) * ∏ i, (z j i : ℂ)) =
          p * (w j : ℂ) * ((∏ i, M j i) - ∏ i, T i) := by
        unfold T
        rw [Finset.prod_mul_distrib]
        ring
      rw [heq, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hc
    _ ≤ _ := by rw [Finset.sum_const, Finset.card_univ, hU, nsmul_eq_mul]; norm_num

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology Real
open Real (sin cos exp)
section

lemma primary_weight (j : Fin 360) (k : ℕ) :
    let v := (2 * (j : ℝ) - 359) / 10
    |exp (-(v ^ 2) / 2) * v ^ k / (5 * π * v * √(k.factorial : ℝ))| ≤ 1 := by
  intro v
  have hv : 1 / 10 ≤ |v| := by
    rcases le_or_gt j.val 179 with h | h
    · have hx : (j : ℝ) ≤ 179 := by exact_mod_cast h
      apply le_trans _ (neg_le_abs v)
      unfold v
      linarith
    · have hx : 180 ≤ (j : ℝ) := by exact_mod_cast (show 180 ≤ j.val by omega)
      apply le_trans _ (le_abs_self v)
      unfold v
      linarith
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hnum : |exp (-(v ^ 2) / 2) * v ^ k| ≤ √(k.factorial : ℝ) := by
    apply (Real.le_sqrt (abs_nonneg _) hf.le).mpr
    rw [sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq, ← Real.exp_add,
      show -(v ^ 2) / 2 + -(v ^ 2) / 2 = -(v ^ 2) by ring, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (sq_nonneg v) k)
  have hden : 1 ≤ |5 * π * v| := by
    rw [abs_mul, abs_of_pos (show 0 < 5 * π by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (show 0 ≤ 5 * π by positivity))
    linarith [Real.pi_gt_three]
  rw [abs_div, abs_mul (5 * π * v), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp : 0 < |5 * π * v| := zero_lt_one.trans_le hden
  exact (div_le_one (mul_pos hp (Real.sqrt_pos.mpr hf))).mpr
    (hnum.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hden))

lemma secondary_weight (f : ℝ → ℝ) (h : Integrable (fun x => f x ^ 2) (gaussianReal 0 1))
    (h1 : (∫ x, f x ^ 2 ∂gaussianReal 0 1) = 1) (s : ℝ → ℝ) (k : ℕ) (v : ℝ)
    (he : ‖(∫ x : ℝ, (f x : ℂ) * Complex.exp ((s x : ℝ) * Complex.I)
      ∂gaussianReal 0 1) - Complex.I ^ k * v‖ ≤ 1 / 10 ^ 20) : |v| ≤ 3 / 2 := by
  let M := ∫ x : ℝ, (f x : ℂ) * Complex.exp ((s x : ℝ) * Complex.I) ∂gaussianReal 0 1
  have hm : ‖M‖ ≤ 1 := by
    have hi : Integrable (fun x => (f x ^ 2 + 1) / 2) (gaussianReal 0 1) :=
      (h.add (integrable_const (1 : ℝ))).div_const _
    unfold M
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun x => ?_)).trans ?_
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
    · rw [integral_div, integral_add h (integrable_const _), h1, integral_const, probReal_univ,
        one_smul]
      norm_num
  have hl := norm_le_norm_sub_add (Complex.I ^ k * (v : ℂ)) M
  rw [norm_sub_rev, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at hl
  exact hl.trans ((add_le_add he hm).trans (by norm_num))

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology Real
open Real (sin cos exp)
section

/- The phase of the product is common to every node. Thus a bound in
   complex norm also controls the error in the real magnitudes. -/
set_option maxHeartbeats 1100000 in
lemma one_dimensional {U : Type} [Fintype U] (hU : Fintype.card U = 360)
    (B : ℝ → ℝ) (hB : Continuous B) (u : U → ℝ) (W V : U → ℕ → ℝ) :
    let ψ (k : ℕ) (x : ℝ) :=
      ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
    let E (t : ℝ) (y : Fin 4 → ℝ) := exp (t * (∑ i, y i) - 4 * t ^ 2)
    let S (y : Fin 4 → ℝ) := ∑ i, B (y i)
    let L (k : ℕ) (s : ℝ) := ∫ x : ℝ, ψ k x * (if 0 ≤ x + s then 1 else -1)
      ∂gaussianReal 0 1
    let R (k : ℕ) (s : ℝ) := ∑ j, (-Complex.I * Complex.I ^ k) * W j k *
      Complex.exp ((u j * s : ℝ) * Complex.I)
    let A (n : Fin 5 → ℕ) := ∫ z : Fin 5 → ℝ, (∏ i, ψ (n i) (z i)) *
      (if 0 ≤ z 0 + ∑ i : Fin 4, B (z i.succ) then 1 else -1)
      ∂Measure.pi (fun _ => gaussianReal 0 1)
    let Z (j : U) (i : Fin 5) (k : ℕ) := if i = 0 then W j k else V j k
    (∀ k : ℕ, k < 500 → (∀ j, |W j k| ≤ 1) ∧
      ∀ y, ‖(L k (S y) : ℂ) - R k (S y)‖ ≤
        (1 + E (13/5) y + E (-(13/5)) y) / 10 ^ 15) →
    (∀ j k, k < 500 →
      ‖(∫ x : ℝ, (ψ k x : ℂ) * Complex.exp ((u j * B x : ℝ) * Complex.I)
        ∂gaussianReal 0 1) - Complex.I ^ k * V j k‖ ≤ 1 / 10 ^ 20) →
    ∀ n : Fin 5 → ℕ, (∀ i, n i < 500) →
      |(|A n| - |∑ j, ∏ i, Z j i (n i)|)| ≤ 8 / 10 ^ 15 := by
  intro ψ E S L R A Z hpri haux n hn
  obtain ⟨hlp, _, _, hcov⟩ := hermite_facts
  have hψ (k) : MemLp (ψ k) 2 (gaussianReal 0 1) := hlp k
  have hi (k) : Integrable (ψ k) (gaussianReal 0 1) := (hψ k).integrable (by norm_num)
  have hd : ∀ s t : ℝ,
      (∫ z, exp (t * id z) * exp (s * id z) ∂gaussianReal 0 1) =
        exp (s ^ 2 / 2 + 1 * t * s + t ^ 2 / 2) := by
    intro s t
    simp_rw [id_eq, ← Real.exp_add, ← add_mul, exp_normal]
    congr 1
    ring
  have hs (k) : (∫ x, ψ k x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := hcov (MeasurePreserving.id _) (MeasurePreserving.id _) hd k k
    simpa only [id_eq, if_true, one_pow, sq, ψ] using h
  let g (i : Fin 4) := ψ (n i.succ)
  let μ := Measure.pi (fun _ : Fin 4 => gaussianReal 0 1)
  let F (y : Fin 4 → ℝ) := ∏ i, g i (y i)
  have hF : Integrable (fun y => F y ^ 2) μ := by
    simp only [F, ← Finset.prod_pow]
    exact Integrable.fintype_prod (f := fun i : Fin 4 => fun x => g i x ^ 2)
      (fun i => (hψ (n i.succ)).integrable_sq)
  have hF' : (∫ y, F y ^ 2 ∂μ) = 1 := by
    simp only [F, ← Finset.prod_pow, μ]
    rw [integral_fintype_prod_eq_prod (fun i : Fin 4 => fun x => g i x ^ 2)]
    simp only [g, hs, Finset.prod_const_one]
  let p : ℂ := -Complex.I * Complex.I ^ n 0
  let q (i : Fin 4) := Complex.I ^ n i.succ
  have hp : ‖p‖ = 1 := by simp [p]
  have hq (i) : ‖q i‖ = 1 := by simp [q]
  have hw := hpri (n 0) (hn 0)
  have hv (j) (i : Fin 4) := haux j (n i.succ) (hn i.succ)
  have hv' (j) (i : Fin 4) : |V j (n i.succ)| ≤ 3 / 2 :=
    secondary_weight (g i) (hψ _).integrable_sq (hs _) (fun x => u j * B x)
      (n i.succ) _ (hv j i)
  have hL := split_primary ψ B hB hi n
  have hR := combine_moments hU g B hB (fun _ => hi _) u (fun j => W j (n 0))
    (fun j i => V j (n i.succ)) p q hp hq hw.1
    hv' hv
  let a (y) := (L (n 0) (S y) : ℂ)
  let b (y) := R (n 0) (S y)
  have ha := weighted_error F a b hF hF' hL.1 hR.1 hw.2
  let phase := p * ∏ i, q i
  have hphase : ‖phase‖ = 1 := by simp [phase, norm_prod, hp, hq]
  let m := ∑ j, ∏ i, Z j i (n i)
  have hm : m = ∑ j, W j (n 0) * ∏ i : Fin 4, V j (n i.succ) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.prod_univ_succ]
    simp [Z]
  have h1 : (A n : ℂ) = ∫ y, (F y : ℂ) * a y ∂μ := hL.2
  have h2 : ‖(∫ y, (F y : ℂ) * b y ∂μ) - phase * (m : ℂ)‖ ≤ 1 / 10 ^ 15 := by
    rw [hm]
    exact hR.2
  have hr : ‖(A n : ℂ) - phase * m‖ ≤ 8 / 10 ^ 15 := by
    rw [h1]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ y, (F y : ℂ) * b y ∂μ) _).trans
      ((add_le_add ha h2).trans (by norm_num))
  have hf := (abs_norm_sub_norm_le (A n : ℂ) (phase * m)).trans hr
  rw [norm_mul, hphase, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hf
  exact hf

end

open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology Real
open Real (sin cos exp)

/- A shifted one-dimensional threshold. The frequencies are the
   odd harmonics of 1/10. Periodizing the threshold as the sign of
   sin ((x + s) / 10) suggests the formula R. The two exponential
   weights allow for large shifts, including the error of periodization.
   The first omitted positive frequency is 36.1. For the difference
   between the two signs one can use Cauchy-Schwarz on |x+s| ≥ 10π
   and exponential Markov bounds with tilt 2 * (13/5) / 0.74732295. -/

def H1 : Prop :=
  let ψ (k : ℕ) (x : ℝ) :=
    ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
  let u (j : Fin 360) := (2 * (j : ℝ) - 359) / 10
  let W (j : Fin 360) (k : ℕ) :=
    exp (-(u j ^ 2) / 2) * u j ^ k / (5 * π * u j * √(k.factorial : ℝ))
  let E (t x : ℝ) := exp (t * x - 4 * t ^ 2)
  let L (k : ℕ) (s : ℝ) := ∫ x : ℝ, ψ k x * (if 0 ≤ x + s then 1 else -1)
    ∂gaussianReal 0 1
  let R (k : ℕ) (s : ℝ) := ∑ j, (-Complex.I * Complex.I ^ k) * W j k *
    Complex.exp ((u j * s : ℝ) * Complex.I)
  ∀ k : ℕ, k < 500 →
    ∀ s t : ℝ, |s - 74732295 / 100000000 * t| ≤ 9 →
      ‖(L k s : ℂ) - R k s‖ ≤ (1 + E (13/5) t + E (-(13/5)) t) / 10 ^ 15

/- A one-dimensional quadrature for a Gaussian times a Hermite
   polynomial and an oscillatory phase. Reflection accounts for the
   factor I ^ k. The grid covers the interval from -16 to 16.
   A possible approach is Poisson summation on the mesh 1/100, with
   a vertical contour shift to control the omitted frequencies. -/

def H2 : Prop :=
  let b : List ℤ := [-149104308, 5085440, 16999454, -19558742,
    14916749, -8354631, 3186705, -659201]
  let B (x : ℝ) := (74732295 * x +
    ∑ k : Fin 8, (b.get k : ℝ) * sin (17 * ((k : ℝ) + 1) * x / 25)) / 100000000
  let ψ (k : ℕ) (x : ℝ) :=
    ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
  let u (j : Fin 360) := (2 * (j : ℝ) - 359) / 10
  let f (v : ℝ) (k : ℕ) (x : ℝ) :=
    exp (-(x ^ 2) / 2) * ψ k x * cos (v * B x - k * π / 2)
  let V (j : Fin 360) (k : ℕ) :=
    (∑ l : Fin 3201, f (u j) k ((l : ℝ) / 100 - 16)) / (100 * √(2 * π))
  ∀ j k, k < 500 →
    ‖(∫ x : ℝ, (ψ k x : ℂ) * Complex.exp ((u j * B x : ℝ) * Complex.I)
      ∂gaussianReal 0 1) - Complex.I ^ k * V j k‖ ≤ 1 / 10 ^ 20

/- This finite calculation involves no integrals. Only coefficients
   below degree 500 matter. For each frequency pair, one can use a
   single fourth power for the identical auxiliary polynomials.
   Floating point experiments suggest d 1 near 0.88259329572 and
   a net finite gain near 0.88259296357. The inequality below still
   requires a rigorous enclosure. -/

def H3 : Prop :=
  let b : List ℤ := [-149104308, 5085440, 16999454, -19558742,
    14916749, -8354631, 3186705, -659201]
  let B (x : ℝ) := (74732295 * x +
    ∑ k : Fin 8, (b.get k : ℝ) * sin (17 * ((k : ℝ) + 1) * x / 25)) / 100000000
  let ψ (k : ℕ) (x : ℝ) :=
    ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
  let p : List ℤ :=
    [905696365632, -94110172327, -85817, -100679552,
     -2096875, 27626765, -28543723, 7459599,
     6644093, -6601011, -1744185, 4040827,
     1992005, -1318331, -1435345, 151435,
     1003706, 638709, -80631, -390349,
     -216453, 97674, 260638, 230680,
     123637]
  let primary (k : Fin 25) := (p.get k : ℝ) / 1000000000000
  let P : ℝ[X] := ∑ k : Fin 25, monomial (2 * k.val + 1) (primary k)
  let Q (i : Fin 5) := if i = 0 then P else -X
  let u (j : Fin 360) := (2 * (j : ℝ) - 359) / 10
  let W (j : Fin 360) (k : ℕ) :=
    exp (-(u j ^ 2) / 2) * u j ^ k / (5 * π * u j * √(k.factorial : ℝ))
  let f (v : ℝ) (k : ℕ) (x : ℝ) :=
    exp (-(x ^ 2) / 2) * ψ k x * cos (v * B x - k * π / 2)
  let V (j : Fin 360) (k : ℕ) :=
    (∑ l : Fin 3201, f (u j) k ((l : ℝ) / 100 - 16)) / (100 * √(2 * π))
  let Z (j : Fin 360) (i : Fin 5) (k : ℕ) := if i = 0 then W j k else V j k
  let D := ∑ j, ∑ l, ∏ i, ∑ k ∈ Finset.range 500, C (Z j i k * Z l i k) * Q i ^ k
  let d (m : ℕ) := π / 2 * D.coeff m
  88259221 / 100000000 ≤ d 1 - ∑ k ∈ Finset.range 249, |d (2 * k + 3)|

/- A mean square estimate for the fourth angular derivative of the
   scalar series. It uses the exact Gaussian law, independently of the
   quadrature. Only radii strictly less than one occur.

   One possible approach is to Fourier transform the shifted sign
   in the primary variable. After squaring, the primary Hermite sum
   gives exp (u v P(z)) for two real frequencies u,v. Its modulus
   then depends on the real part of P. For the linear and cubic terms
   use cos (3θ) = 4 cos (θ)^3 - 3 cos (θ), and for the rest use the
   absolute coefficient sum. This suggests a uniform bound of 0.813
   on the absolute real part. The auxiliary factors can be estimated
   through Gaussian square integrals of derivatives of exp (i u B). -/

def H4 : Prop :=
  let b : List ℤ := [-149104308, 5085440, 16999454, -19558742,
    14916749, -8354631, 3186705, -659201]
  let B (x : ℝ) := (74732295 * x +
    ∑ k : Fin 8, (b.get k : ℝ) * sin (17 * ((k : ℝ) + 1) * x / 25)) / 100000000
  let ψ (k : ℕ) (x : ℝ) :=
    ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
  let p : List ℤ :=
    [905696365632, -94110172327, -85817, -100679552,
     -2096875, 27626765, -28543723, 7459599,
     6644093, -6601011, -1744185, 4040827,
     1992005, -1318331, -1435345, 151435,
     1003706, 638709, -80631, -390349,
     -216453, 97674, 260638, 230680,
     123637]
  let primary (k : Fin 25) := (p.get k : ℝ) / 1000000000000
  let P : ℝ[X] := ∑ k : Fin 25, monomial (2 * k.val + 1) (primary k)
  let Q (i : Fin 5) := if i = 0 then P else -X
  let score (z : Fin 5 → ℝ) := z 0 + ∑ i : Fin 4, B (z i.succ)
  let A (n : Fin 5 → ℕ) := ∫ z : Fin 5 → ℝ,
    (∏ i, ψ (n i) (z i)) * (if 0 ≤ score z then 1 else -1)
    ∂Measure.pi (fun _ => gaussianReal 0 1)
  let T (n : Fin 5 → ℕ) := ∏ i, Q i ^ n i
  let a (m : ℕ) := if Odd m then ∑' n, A n ^ 2 * (T n).coeff m else 0
  let c (m : ℕ) := π / 2 * a m
  ∀ᶠ r in 𝓝[<] (1 : ℝ), (∫ θ : ℝ in 0..π / 2,
    ‖∑' m : ℕ, ((m : ℝ) ^ 4 * r ^ m * c m : ℝ) *
      Complex.exp (m * (θ : ℂ) * Complex.I)‖ ^ 2) ≤ π / 2 * 600000 ^ 2

lemma list_abs_sum (l : List ℤ) :
    (∑ i : Fin l.length, |(l.get i : ℝ)|) = ((l.map Int.natAbs).sum : ℕ) := by
  have h : (∑ i : Fin l.length, (l.get i).natAbs) = (l.map Int.natAbs).sum := by
    rw [← Fin.sum_ofFn]
    change (List.ofFn (Int.natAbs ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← h, Nat.cast_sum]
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_real_grothendieck_constant_R1.H1 := by
  intro hpri haux hfinite he
  let b : List ℤ := [-149104308, 5085440, 16999454, -19558742,
    14916749, -8354631, 3186705, -659201]
  let B (x : ℝ) := (74732295 * x +
    ∑ k : Fin 8, (b.get k : ℝ) * sin (17 * ((k : ℝ) + 1) * x / 25)) / 100000000
  let ψ (k : ℕ) (x : ℝ) :=
    ((hermite k).map (Int.castRingHom ℝ)).eval x / √(k.factorial : ℝ)
  let p : List ℤ :=
    [905696365632, -94110172327, -85817, -100679552,
     -2096875, 27626765, -28543723, 7459599,
     6644093, -6601011, -1744185, 4040827,
     1992005, -1318331, -1435345, 151435,
     1003706, 638709, -80631, -390349,
     -216453, 97674, 260638, 230680,
     123637]
  let primary (k : Fin 25) := (p.get k : ℝ) / 1000000000000
  let P : ℝ[X] := ∑ k : Fin 25, monomial (2 * k.val + 1) (primary k)
  let Q (i : Fin 5) := if i = 0 then P else -X
  let score (z : Fin 5 → ℝ) := z 0 + ∑ i : Fin 4, B (z i.succ)
  let A (n : Fin 5 → ℕ) := ∫ z : Fin 5 → ℝ,
    (∏ i, ψ (n i) (z i)) * (if 0 ≤ score z then 1 else -1)
    ∂Measure.pi (fun _ => gaussianReal 0 1)
  let u (j : Fin 360) := (2 * (j : ℝ) - 359) / 10
  let W (j : Fin 360) (k : ℕ) :=
    exp (-(u j ^ 2) / 2) * u j ^ k / (5 * π * u j * √(k.factorial : ℝ))
  let f (v : ℝ) (k : ℕ) (x : ℝ) :=
    exp (-(x ^ 2) / 2) * ψ k x * cos (v * B x - k * π / 2)
  let V (j : Fin 360) (k : ℕ) :=
    (∑ l : Fin 3201, f (u j) k ((l : ℝ) / 100 - 16)) / (100 * √(2 * π))
  let Z (j : Fin 360) (i : Fin 5) (k : ℕ) := if i = 0 then W j k else V j k
  let E (t x : ℝ) := exp (t * x - 4 * t ^ 2)
  let L (k : ℕ) (s : ℝ) := ∫ x : ℝ, ψ k x * (if 0 ≤ x + s then 1 else -1)
    ∂gaussianReal 0 1
  let R (k : ℕ) (s : ℝ) := ∑ j, (-Complex.I * Complex.I ^ k) * W j k *
    Complex.exp ((u j * s : ℝ) * Complex.I)
  let D := ∑ j, ∑ l, ∏ i, ∑ k ∈ Finset.range 500, C (Z j i k * Z l i k) * Q i ^ k
  let d (m : ℕ) := π / 2 * D.coeff m
  let T (n : Fin 5 → ℕ) := ∏ i, Q i ^ n i
  let a (m : ℕ) := if Odd m then ∑' n, A n ^ 2 * (T n).coeff m else 0
  let c (m : ℕ) := π / 2 * a m
  change ∀ k : ℕ, k < 500 →
    ∀ s t : ℝ, |s - 74732295 / 100000000 * t| ≤ 9 →
      ‖(L k s : ℂ) - R k s‖ ≤ (1 + E (13/5) t + E (-(13/5)) t) / 10 ^ 15 at hpri
  change ∀ j k, k < 500 →
    ‖(∫ x : ℝ, (ψ k x : ℂ) * Complex.exp ((u j * B x : ℝ) * Complex.I)
      ∂gaussianReal 0 1) - Complex.I ^ k * V j k‖ ≤ 1 / 10 ^ 20 at haux
  change 88259221 / 100000000 ≤ d 1 - ∑ k ∈ Finset.range 249, |d (2 * k + 3)| at hfinite
  change ∀ᶠ r in 𝓝[<] (1 : ℝ), (∫ θ : ℝ in 0..π / 2,
    ‖∑' m : ℕ, ((m : ℝ) ^ 4 * r ^ m * c m : ℝ) *
      Complex.exp (m * (θ : ℂ) * Complex.I)‖ ^ 2) ≤ π / 2 * 600000 ^ 2 at he
  have hB : Continuous B := by unfold B; fun_prop
  have hlocal (x : ℝ) : |B x - 74732295 / 100000000 * x| ≤ 9 / 4 := by
    let f' (k : Fin 8) := (b.get k : ℝ) * sin (17 * ((k : ℝ) + 1) * x / 25)
    have ht : |∑ k, f' k| ≤ 217865230 := by
      apply (Finset.abs_sum_le_sum_abs f' Finset.univ).trans
      have hb : (∑ k : Fin 8, |(b.get k : ℝ)|) = ((b.map Int.natAbs).sum : ℕ) :=
        list_abs_sum b
      rw [show (b.map Int.natAbs).sum = 217865230 by rfl] at hb
      apply le_trans _ (hb.trans (by norm_num : (↑(217865230 : ℕ) : ℝ) = 217865230)).le
      refine Finset.sum_le_sum fun k _ => ?_
      unfold f'
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    change |(74732295 * x + ∑ k, f' k) / 100000000 - _| ≤ _
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  have hshift (y : Fin 4 → ℝ) :
      |(∑ i, B (y i)) - 74732295 / 100000000 * (∑ i, y i)| ≤ 9 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hlocal (y i))).trans
    norm_num
  have hgrid := one_dimensional (Fintype.card_fin 360) B hB u W V
    (fun k hk => ⟨fun j => primary_weight j k, fun y => hpri k hk _ _ (hshift y)⟩) haux
  have hcost : ∑ k, |primary k| = 999999999999 / 1000000000000 := by
    have hs : (p.map Int.natAbs).sum = 999999999999 := by rfl
    have ha : (∑ k : Fin 25, |(p.get k : ℝ)|) = ((p.map Int.natAbs).sum : ℕ) :=
      list_abs_sum p
    simp only [primary, abs_div, ← Finset.sum_div]
    rw [ha, hs]
    norm_num
  let tag (z : Fin 5 → ℝ) : Bool := decide (0 ≤ score z)
  have ht : Measurable tag := by
    have hs : Continuous score := by
      unfold score
      fun_prop
    have h (z) : tag z = if 0 ≤ score z then true else false := by simp [tag]
    rw [funext h]
    exact Measurable.ite (measurableSet_le measurable_const hs.measurable)
      measurable_const measurable_const
  have hr := grid_channels primary (by rw [hcost]; norm_num) tag ht
  simp only [tag, decide_eq_true_eq] at hr
  obtain ⟨ha, ht', hl, hs, Φ, hΦ, hsign⟩ := hr
  change HasSum (fun n => A n ^ 2) 1 at ha
  change (∀ n, (∑' m, |(T n).coeff m|) ≤ 1) at ht'
  change (∀ n m, m < ∑ i, n i → (T n).coeff m = 0) at hl
  change Summable (fun m => |a m|) at hs
  change (∀ t, |t| ≤ 1 → HasSum (fun m => a m * t ^ m) (Φ t)) at hΦ
  have hh := grid_head 500 rfl Q A Z ha ht' hl hgrid hfinite
  have ho (d) (hd : ¬Odd d) : a d = 0 := by simp [a, hd]
  obtain ⟨hse, hg⟩ := numerical_gap a hs ho hh he
  let e (d : ℕ) := if d = 1 then 0 else a d
  change 100000000 / 177987164 < a 1 - ∑' d, |e d| at hg
  have hu : 0 < a 1 := by
    have h0 : 0 ≤ ∑' d, |e d| := tsum_nonneg fun _ => abs_nonneg _
    linarith
  refine ⟨Φ, 1, ![0, 1], a 1, e, ?_, hu, hse, hg, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
  · intro m n d X Y hX hY ε hε
    obtain ⟨L, w, x, y, hw, hw1, hx, hy, hxy⟩ := hsign m n d X Y hX hY
    refine ⟨L, w, x, y, hw, hw1, hx, hy, fun i j => ?_⟩
    change |Φ (dotProduct (X i) (Y j)) - _| ≤ ε
    rw [hxy, sub_self, abs_zero]
    exact hε.le
  · intro t ht'
    have h : HasSum (fun d => e d * t ^ d) (Φ t - a 1 * t) := by
      refine ((hΦ t ht').sub (hasSum_ite_eq 1 (a 1 * t))).congr_fun fun d => ?_
      by_cases hd : d = 1 <;> simp [hd, e]
    have h' : Φ t = a 1 * t + ∑' d, e d * t ^ d := by rw [h.tsum_eq]; ring
    simpa [Fin.sum_univ_two] using h'

end OMA.R_aist_real_grothendieck_constant_R1_H1_R1
