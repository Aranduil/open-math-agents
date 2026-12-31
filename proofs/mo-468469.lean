import OMAStatements.S_mo_468469

-- Problem: Estimating the Hausdorff dimension of the discontinuity set of a function
-- Upstream: formal-conjectures statements/mo-468469.lean:0 (declaration OMA.S_mo_468469.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The hypotheses force `F` to be continuous (Bourgain 1996, Ash-Wang 2000), so the discontinuity set
is empty.  The published proofs use harmonic measure and Brownian motion; here everything is done
with the heat semigroup `P t` on the torus.

* `link` (Fourier side): `(P t F - F) / t` tends to one constant at every point (Abel) and
  `‖P t F - F‖₂² = o(t)` (Parseval), for `F` replaced by `Re (c * F)`.
* `cmp`, `LB`: a parabolic comparison principle and the interior sup bound it gives.
* `pkg`: the potentials `SS F J` of the dyadic differences are almost supersolutions, tend to zero
  where `P t F - F = O(t)` locally uniformly, and control the oscillation of `P t F` at scale `√t`.
* `mat`: Baire category gives a point of the bad set near which `P t F - F = O(t)` on the bad set;
  the comparison principle with the potentials as barriers extends this to a full neighbourhood.
-/

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MO468

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

/-! ### The one-dimensional periodic heat kernel -/

/-- 1D periodic heat kernel, Fourier coefficients `exp (-π n² t)`. -/
noncomputable def q (t : ℝ) (a : UnitAddCircle) : ℝ := HurwitzZeta.cosKernel a t

lemma q_eq (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => √(1 / t) * rexp (-π * (n + a) ^ 2 * (1 / t))) (q t a) := by
  have h := HurwitzZeta.evenKernel_functional_equation (a : UnitAddCircle) (1 / t)
  have h1 := (HurwitzZeta.hasSum_int_evenKernel a (one_div_pos.mpr ht)).mul_left (√(1 / t))
  have h2 : √(1 / t) * HurwitzZeta.evenKernel a (1 / t) = q t a := by
    rw [h, one_div_one_div, q, ← Real.sqrt_eq_rpow, ← mul_assoc,
      mul_one_div_cancel (Real.sqrt_pos.mpr (one_div_pos.mpr ht)).ne', one_mul]
  rwa [h2] at h1

lemma exists_rep (h : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = h ∧ |r| = ‖h‖ := by
  induction h using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨x - round x, ?_, ?_⟩
    · have : ((round x : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨round x, by simp⟩
      rw [AddCircle.coe_sub, this, sub_zero]
    · exact (UnitAddCircle.norm_eq (x := x)).symm

lemma q_pos (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) : 0 < q t a := by
  obtain ⟨b, rfl, -⟩ := exists_rep a
  have h := q_eq b ht
  have hs : 0 < √(1 / t) := Real.sqrt_pos.mpr (one_div_pos.mpr ht)
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun n => by positivity) 0 (by positivity)

lemma sqrt_two_mul_sqrt {t : ℝ} (ht : 0 < t) : √2 * √(1 / (2 * t)) = √(1 / t) := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  field_simp

/-- Harnack-type shift bound. -/
lemma q_shift (a h : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    q t (a + h) ≤ √2 * rexp (π * ‖h‖ ^ 2 / t) * q (2 * t) a := by
  obtain ⟨r, rfl, hr⟩ := exists_rep h
  obtain ⟨b, rfl, -⟩ := exists_rep a
  rw [← hr, ← AddCircle.coe_add]
  refine hasSum_le (fun n => ?_) (q_eq (b + r) ht)
    ((q_eq b (by positivity : 0 < 2 * t)).mul_left _)
  have e : √2 * rexp (π * |r| ^ 2 / t) * (√(1 / (2 * t)) * rexp (-π * (n + b) ^ 2 * (1 / (2 * t))))
      = √(1 / t) * rexp (π * |r| ^ 2 / t + -π * (n + b) ^ 2 * (1 / (2 * t))) := by
    rw [Real.exp_add, ← sqrt_two_mul_sqrt ht]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  rw [sq_abs, ← sub_nonneg]
  have : π * r ^ 2 / t + -π * (n + b) ^ 2 * (1 / (2 * t)) - -π * (n + (b + r)) ^ 2 * (1 / t)
      = π / (2 * t) * ((n + b) + 2 * r) ^ 2 := by
    field_simp; ring
  rw [this]; positivity

/-- Gaussian tail bound. -/
lemma q_tail (a : UnitAddCircle) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (ha : r ≤ ‖a‖) :
    q t a ≤ √2 * rexp (-π * r ^ 2 / (2 * t)) * q (2 * t) a := by
  obtain ⟨b, rfl, -⟩ := exists_rep a
  refine hasSum_le (fun n => ?_) (q_eq b ht)
    ((q_eq b (by positivity : 0 < 2 * t)).mul_left _)
  have e : √2 * rexp (-π * r ^ 2 / (2 * t)) *
      (√(1 / (2 * t)) * rexp (-π * (n + b) ^ 2 * (1 / (2 * t))))
      = √(1 / t) * rexp (-π * r ^ 2 / (2 * t) + -π * (n + b) ^ 2 * (1 / (2 * t))) := by
    rw [Real.exp_add, ← sqrt_two_mul_sqrt ht]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have h1 : r ≤ |(n : ℝ) + b| := by
    refine ha.trans ?_
    rw [UnitAddCircle.norm_eq]
    have := round_le b (-n)
    push_cast at this
    rwa [sub_neg_eq_add, add_comm b] at this
  have h2 : r ^ 2 ≤ ((n : ℝ) + b) ^ 2 := by
    rw [← sq_abs ((n : ℝ) + b)]; exact pow_le_pow_left₀ hr h1 2
  rw [← sub_nonneg]
  have : -π * r ^ 2 / (2 * t) + -π * (n + b) ^ 2 * (1 / (2 * t)) - -π * (n + b) ^ 2 * (1 / t)
      = π / (2 * t) * ((n + b) ^ 2 - r ^ 2) := by
    field_simp; ring
  rw [this]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h2)

/-- Time comparison. -/
lemma q_time (a : UnitAddCircle) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    q s a ≤ √(t / s) * q t a := by
  obtain ⟨b, rfl, -⟩ := exists_rep a
  have ht := hs.trans_le hst
  refine hasSum_le (fun n => ?_) (q_eq b hs) ((q_eq b ht).mul_left _)
  have e : √(t / s) * √(1 / t) = √(1 / s) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [← mul_assoc, e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have h1 : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs hst
  have h2 : 0 ≤ π * ((n : ℝ) + b) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- Lower bound near the diagonal. -/
lemma q_lower (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    √(1 / t) * rexp (-π * ‖a‖ ^ 2 / t) ≤ q t a := by
  obtain ⟨b, rfl, hb⟩ := exists_rep a
  have h := le_hasSum (q_eq b ht) 0 (fun n _ => by positivity)
  refine le_trans (le_of_eq ?_) h
  rw [← hb, sq_abs]; congr 2; push_cast; ring

/-- Termwise gradient bound. -/
lemma exp_grad (Y R : ℝ) (hR : R ^ 2 ≤ 4) :
    |rexp (-π * (Y + R) ^ 2) - rexp (-π * Y ^ 2)|
      ≤ 6 * π * rexp (12 * π) * |R| * rexp (-π * Y ^ 2 / 2) := by
  have key : ∀ A B : ℝ, |rexp (-A) - rexp (-B)| ≤ |A - B| * (rexp (-A) + rexp (-B)) := by
    intro A B
    have h1 : rexp (-A) - rexp (-B) ≤ (B - A) * rexp (-A) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (A - B)) (Real.exp_pos (-A)).le
      rw [← Real.exp_add, show -A + (A - B) = -B by ring] at this
      linarith
    have h2 : rexp (-B) - rexp (-A) ≤ (A - B) * rexp (-B) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B - A)) (Real.exp_pos (-B)).le
      rw [← Real.exp_add, show -B + (B - A) = -A by ring] at this
      linarith
    have pA := Real.exp_pos (-A)
    have pB := Real.exp_pos (-B)
    have a1 := le_abs_self (A - B)
    have a2 := neg_abs_le (A - B)
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (A - B)]
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have h1 := key (π * (Y + R) ^ 2) (π * Y ^ 2)
  rw [← neg_mul, ← neg_mul] at h1
  have hR2 : |R| ≤ 2 := abs_le_of_sq_le_sq (by norm_num; exact hR) (by norm_num)
  have h2 : |π * (Y + R) ^ 2 - π * Y ^ 2| ≤ π * |R| * (3 + Y ^ 2) := by
    have : π * (Y + R) ^ 2 - π * Y ^ 2 = π * R * (2 * Y + R) := by ring
    rw [this, abs_mul, abs_mul, abs_of_pos hpi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := abs_add_le (2 * Y) R
    rw [abs_mul, abs_two] at this
    nlinarith [sq_nonneg (|Y| - 1), sq_abs Y]
  have h3 : rexp (-π * (Y + R) ^ 2) ≤ rexp (12 * π) * rexp (-(3 * π * Y ^ 2 / 4)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hpi.le (sq_nonneg (Y / 2 + 2 * R)), mul_le_mul_of_nonneg_left hR hpi.le]
  have h4 : rexp (-π * Y ^ 2) ≤ rexp (12 * π) * rexp (-(3 * π * Y ^ 2 / 4)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg hpi.le (sq_nonneg Y)]
  have h5 : 3 + Y ^ 2 ≤ 3 * rexp (π * Y ^ 2 / 4) := by
    have := Real.add_one_le_exp (π * Y ^ 2 / 4)
    nlinarith [sq_nonneg Y]
  have h6 : rexp (π * Y ^ 2 / 4) * rexp (-(3 * π * Y ^ 2 / 4)) = rexp (-π * Y ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ _ := h1
    _ ≤ (π * |R| * (3 + Y ^ 2)) *
        (2 * (rexp (12 * π) * rexp (-(3 * π * Y ^ 2 / 4)))) := by
        refine mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    _ ≤ (π * |R| * (3 * rexp (π * Y ^ 2 / 4))) *
        (2 * (rexp (12 * π) * rexp (-(3 * π * Y ^ 2 / 4)))) := by
        gcongr
    _ = 6 * π * rexp (12 * π) * |R| *
        (rexp (π * Y ^ 2 / 4) * rexp (-(3 * π * Y ^ 2 / 4))) := by ring
    _ = _ := by rw [h6]

/-- Constant in the gradient bound. -/
noncomputable def Kg : ℝ := √2 * (6 * π * rexp (12 * π))

/-- Gradient bound for the 1D kernel. -/
lemma q_grad (a h : UnitAddCircle) {t : ℝ} (ht : 0 < t) (hh : ‖h‖ ^ 2 ≤ 4 * t) :
    |q t (a + h) - q t a| ≤ Kg * (‖h‖ / √t) * q (2 * t) a := by
  obtain ⟨r, rfl, hr⟩ := exists_rep h
  obtain ⟨b, rfl, -⟩ := exists_rep a
  rw [← hr] at hh ⊢
  rw [← AddCircle.coe_add, ← Real.norm_eq_abs]
  refine ((q_eq (b + r) ht).sub (q_eq b ht)).norm_le_of_bounded
    ((q_eq b (by positivity : 0 < 2 * t)).mul_left _) (fun n => ?_)
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hR : (r / √t) ^ 2 ≤ 4 := by
    rw [div_pow, hsq, div_le_iff₀ ht, ← sq_abs]; exact hh
  have hg := exp_grad ((n + b) / √t) (r / √t) hR
  have e1 : -π * (((n : ℝ) + b) / √t + r / √t) ^ 2 = -π * (n + (b + r)) ^ 2 * (1 / t) := by
    rw [← add_div, div_pow, hsq]; ring
  have e2 : -π * (((n : ℝ) + b) / √t) ^ 2 = -π * (n + b) ^ 2 * (1 / t) := by
    rw [div_pow, hsq]; ring
  have e3 : -π * (((n : ℝ) + b) / √t) ^ 2 / 2 = -π * (n + b) ^ 2 * (1 / (2 * t)) := by
    rw [div_pow, hsq]; field_simp
  rw [e3, e1, e2, abs_div, abs_of_pos hst] at hg
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [← sqrt_two_mul_sqrt ht, Kg]; ring

/-! ### The torus heat semigroup -/

abbrev X (d : ℕ) := Fin d → UnitAddCircle

/-- Heat kernel on the torus, Fourier coefficients `exp (-π |ξ|² t)`. -/
noncomputable def p {d : ℕ} (t : ℝ) (x : X d) : ℝ := ∏ j, q t (x j)

noncomputable def P {d : ℕ} (t : ℝ) (f : X d → ℝ) (x : X d) : ℝ := ∫ y, p t (x - y) * f y

lemma p_pos {d : ℕ} (x : X d) {t : ℝ} (ht : 0 < t) : 0 < p t x :=
  Finset.prod_pos fun j _ => q_pos (x j) ht

lemma p_time {d : ℕ} (x : X d) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    p s x ≤ √(t / s) ^ d * p t x := by
  have := Finset.prod_le_prod (s := Finset.univ) (fun j _ => (q_pos (x j) hs).le)
    (fun j _ => q_time (x j) hs hst)
  simpa [p, Finset.prod_mul_distrib] using this

lemma p_shift {d : ℕ} (x h : X d) {t : ℝ} (ht : 0 < t) :
    p t (x + h) ≤ (√2 * rexp (π * ‖h‖ ^ 2 / t)) ^ d * p (2 * t) x := by
  have := Finset.prod_le_prod (s := Finset.univ) (fun j _ => (q_pos ((x + h) j) ht).le)
    (g := fun j => √2 * rexp (π * ‖h‖ ^ 2 / t) * q (2 * t) (x j)) (fun j _ => by
      refine (q_shift (x j) (h j) ht).trans ?_
      have := norm_le_pi_norm h j
      have := (q_pos (x j) (by positivity : 0 < 2 * t)).le
      gcongr)
  simpa [p, Finset.prod_mul_distrib] using this

lemma p_tail {d : ℕ} (x : X d) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hx : r ≤ ‖x‖) :
    p t x ≤ √2 ^ d * rexp (-π * r ^ 2 / (2 * t)) * p (2 * t) x := by
  obtain ⟨i, hi⟩ : ∃ i, r ≤ ‖x i‖ := by
    by_contra hcon
    push Not at hcon
    exact absurd ((pi_norm_lt_iff hr).mpr hcon) (not_lt.mpr hx)
  have := Finset.prod_le_prod (s := Finset.univ) (fun j _ => (q_pos (x j) ht).le)
    (g := fun j => √2 * (if j = i then rexp (-π * r ^ 2 / (2 * t)) else 1) * q (2 * t) (x j))
    (fun j _ => by
      split_ifs with hj
      · subst hj; exact q_tail _ ht hr.le hi
      · simpa using q_tail (x j) ht le_rfl (norm_nonneg _))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma p_lower {d : ℕ} (x : X d) {t : ℝ} (ht : 0 < t) :
    (√(1 / t) * rexp (-π * ‖x‖ ^ 2 / t)) ^ d ≤ p t x := by
  have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ => √(1 / t) * rexp (-π * ‖x‖ ^ 2 / t)) (g := fun j => q t (x j))
    (fun j _ => by positivity) (fun j _ => by
      refine le_trans ?_ (q_lower (x j) ht)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2
      rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      gcongr)
  simpa [p] using this

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g c : ι → ℝ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hf : ∀ i, |f i| ≤ C * c i) (hg : ∀ i, |g i| ≤ C * c i)
    (hfg : ∀ i, |f i - g i| ≤ C * δ * c i) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * C ^ s.card * δ * ∏ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi]
    have hG : |∏ j ∈ s, g j| ≤ C ^ s.card * ∏ j ∈ s, c j := by
      rw [Finset.abs_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => hg j
    have hP : 0 ≤ ∏ j ∈ s, c j := Finset.prod_nonneg fun j _ => hc j
    have e : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j
        = f i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hf i) ih (abs_nonneg _) (mul_nonneg hC (hc i))
    have h2 := mul_le_mul (hfg i) hG (abs_nonneg _) (by have := hc i; positivity)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast; ring

/-- Gradient bound for the torus kernel. -/
lemma p_grad (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x h : X d) (t : ℝ), 0 < t → ‖h‖ ^ 2 ≤ 4 * t →
    |p t (x + h) - p t x| ≤ C * (‖h‖ / √t) * p (2 * t) x := by
  set C : ℝ := max Kg (√2 * rexp (4 * π)) with hCdef
  have hC2 : √2 * rexp (4 * π) ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hC2
  refine ⟨(d + 1) * C ^ d, by positivity, fun x h t ht hh => ?_⟩
  have h2t : 0 < 2 * t := by positivity
  have hj : ∀ j, ‖h j‖ ^ 2 ≤ 4 * t := fun j =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h j) 2).trans hh
  have key := abs_prod_sub_prod_le Finset.univ (fun j => q t ((x + h) j)) (fun j => q t (x j))
    (fun j => q (2 * t) (x j)) (δ := ‖h‖ / √t) hC.le (by positivity)
    (fun j => (q_pos _ h2t).le)
    (fun j => by
      rw [abs_of_pos (q_pos _ ht)]
      refine (q_shift (x j) (h j) ht).trans ?_
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hC2) (q_pos _ h2t).le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      rw [div_le_iff₀ ht]
      nlinarith [hj j, Real.pi_pos])
    (fun j => by
      rw [abs_of_pos (q_pos _ ht)]
      have := q_tail (x j) ht le_rfl (norm_nonneg _)
      refine this.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hC2) (q_pos _ h2t).le)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
      have := Real.pi_pos
      simp; positivity)
    (fun j => by
      refine (q_grad (x j) (h j) ht (hj j)).trans ?_
      have h1 := norm_le_pi_norm h j
      have h3 := (q_pos (x j) h2t).le
      have h4 : Kg ≤ C := le_max_left _ _
      have h5 : 0 ≤ Kg := by unfold Kg; positivity
      gcongr)
  rw [Finset.card_univ, Fintype.card_fin] at key
  refine key.trans ?_
  have h6 : 0 ≤ ∏ j, q (2 * t) (x j) := Finset.prod_nonneg fun j _ => (q_pos _ h2t).le
  have h7 : (d : ℝ) ≤ d + 1 := by linarith
  unfold p
  gcongr

/-- Joint continuity of the 1D kernel at positive times. -/
lemma q_continuousAt {t : ℝ} (ht : 0 < t) (a : UnitAddCircle) :
    ContinuousAt (fun z : ℝ × UnitAddCircle => q z.1 z.2) (t, a) := by
  obtain ⟨b, rfl, -⟩ := exists_rep a
  have hπ : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have h := hπ.continuousAt_comp_iff (g := fun z : ℝ × UnitAddCircle => q z.1 z.2) (x := (t, b))
  refine h.mp ?_
  have h1 : ContinuousAt (fun z : ℝ × ℝ => jacobiTheta₂ (z.2 : ℂ) (Complex.I * z.1)) (t, b) := by
    have h2 := continuousAt_jacobiTheta₂ (b : ℂ) (τ := Complex.I * t) (by simpa using ht)
    exact ContinuousAt.comp (f := fun z : ℝ × ℝ => ((z.2 : ℂ), Complex.I * (z.1 : ℂ)))
      (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) h2 (by fun_prop)
  have h3 := Complex.continuous_re.continuousAt.comp h1
  refine h3.congr (Eventually.of_forall fun z => ?_)
  simp [q, ← HurwitzZeta.cosKernel_def]

/-- Joint continuity of the torus kernel at positive times. -/
lemma p_continuousAt {d : ℕ} {t : ℝ} (ht : 0 < t) (x : X d) :
    ContinuousAt (fun z : ℝ × X d => p z.1 z.2) (t, x) := by
  unfold p
  refine tendsto_finsetProd _ fun j _ => ?_
  exact ContinuousAt.comp (f := fun z : ℝ × X d => (z.1, z.2 j))
    (g := fun z : ℝ × UnitAddCircle => q z.1 z.2) (q_continuousAt ht (x j)) (by fun_prop)

lemma p_continuous {d : ℕ} {t : ℝ} (ht : 0 < t) : Continuous (p t : X d → ℝ) :=
  continuous_iff_continuousAt.mpr fun x =>
    (p_continuousAt ht x).comp (f := fun y : X d => (t, y)) (by fun_prop)

lemma q_continuous {t : ℝ} (ht : 0 < t) : Continuous (q t) :=
  continuous_iff_continuousAt.mpr fun a =>
    (q_continuousAt ht a).comp (f := fun y : UnitAddCircle => (t, y)) (by fun_prop)

/-- Fourier expansion of the 1D kernel. -/
lemma q_hasSum (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (rexp (-π * n ^ 2 * t) : ℂ) * fourier n a) (q t a : ℂ) := by
  obtain ⟨b, rfl, -⟩ := exists_rep a
  refine (HurwitzZeta.hasSum_int_cosKernel b ht).congr_fun fun n => ?_
  rw [fourier_coe_apply, mul_comm]
  congr 2
  push_cast; ring

lemma summable_exp {t : ℝ} (ht : 0 < t) : Summable fun n : ℤ => rexp (-π * n ^ 2 * t) := by
  have := (HurwitzZeta.hasSum_int_evenKernel 0 ht).summable
  simpa using this

/-- The 1D kernel acts diagonally on characters. -/
lemma q_fourier (n : ℤ) (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    ∫ b, (q t (a - b) : ℂ) * fourier n b = rexp (-π * n ^ 2 * t) * fourier n a := by
  have h1 : ∀ b : UnitAddCircle, HasSum (fun m : ℤ => (rexp (-π * m ^ 2 * t) : ℂ) *
      fourier m (a - b) * fourier n b) ((q t (a - b) : ℂ) * fourier n b) :=
    fun b => (q_hasSum (a - b) ht).mul_right _
  have hnorm : ∀ (m : ℤ) (b : UnitAddCircle),
      ‖(rexp (-π * m ^ 2 * t) : ℂ) * fourier m (a - b) * fourier n b‖ = rexp (-π * m ^ 2 * t) := by
    intro m b
    rw [norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hcont : ∀ m : ℤ, Continuous fun b : UnitAddCircle =>
      (rexp (-π * m ^ 2 * t) : ℂ) * fourier m (a - b) * fourier n b := by
    intro m; fun_prop
  have h2 := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure UnitAddCircle))
    (F := fun (m : ℤ) b => (rexp (-π * m ^ 2 * t) : ℂ) * fourier m (a - b) * fourier n b)
    (fun m => (hcont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      convert summable_exp ht using 2 with m
      rw [integral_congr_ae (Eventually.of_forall (hnorm m))]
      simp)
  rw [integral_congr_ae (Eventually.of_forall fun b => (h1 b).tsum_eq)] at h2
  have h3 : ∀ m : ℤ, ∫ b, (rexp (-π * m ^ 2 * t) : ℂ) * fourier m (a - b) * fourier n b
      = if m = n then (rexp (-π * n ^ 2 * t) : ℂ) * fourier n a else 0 := by
    intro m
    have e : ∀ b : UnitAddCircle, (rexp (-π * m ^ 2 * t) : ℂ) * fourier m (a - b) * fourier n b
        = (rexp (-π * m ^ 2 * t) : ℂ) * fourier m a * fourier (n - m) b := by
      intro b
      have e0 : fourier m (a - b) = fourier m a * fourier (-m) b := by
        simp only [fourier_apply]
        rw [← Circle.coe_mul, ← AddCircle.toCircle_add, zsmul_sub, neg_zsmul, sub_eq_add_neg]
      rw [e0, sub_eq_add_neg n m, fourier_add]; ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul]
    split_ifs with hmn
    · subst hmn; simp
    · have hk : n - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
      rw [integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk one_pos), mul_zero]
  simp_rw [h3] at h2
  exact h2.unique (hasSum_ite_eq n _)

/-- The torus kernel acts diagonally on characters. -/
lemma p_fourier {d : ℕ} (ξ : Fin d → ℤ) (x : X d) {t : ℝ} (ht : 0 < t) :
    ∫ y : X d, (p t (x - y) : ℂ) * ∏ j, fourier (ξ j) (y j)
      = rexp (-π * (∑ j, (ξ j : ℝ) ^ 2) * t) * ∏ j, fourier (ξ j) (x j) := by
  have e : ∀ y : X d, (p t (x - y) : ℂ) * ∏ j, fourier (ξ j) (y j)
      = ∏ j, ((q t (x j - y j) : ℂ) * fourier (ξ j) (y j)) := by
    intro y; simp only [p, Pi.sub_apply]; push_cast; rw [Finset.prod_mul_distrib]
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_fintype_prod_volume_eq_prod
      (fun j (b : UnitAddCircle) => (q t (x j - b) : ℂ) * fourier (ξ j) b)]
  simp_rw [q_fourier _ _ ht]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 4
  rw [Finset.mul_sum, Finset.sum_mul]

lemma p_integral {d : ℕ} (x : X d) {t : ℝ} (ht : 0 < t) : ∫ y : X d, p t (x - y) = 1 := by
  have := p_fourier (0 : Fin d → ℤ) x ht
  simp only [Pi.zero_apply, fourier_zero, Finset.prod_const_one, mul_one] at this
  rw [integral_complex_ofReal] at this
  simpa using this

lemma q_conv (a : UnitAddCircle) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫ b, q t (a - b) * q s b = q (t + s) a := by
  have hq : Continuous fun b : UnitAddCircle => q t (a - b) :=
    (q_continuous ht).comp (continuous_const.sub continuous_id)
  have h1 : ∀ b : UnitAddCircle, HasSum (fun m : ℤ => (rexp (-π * m ^ 2 * s) : ℂ) *
      ((q t (a - b) : ℂ) * fourier m b)) ((q t (a - b) : ℂ) * (q s b : ℂ)) := fun b => by
    refine ((q_hasSum b hs).mul_left (q t (a - b) : ℂ)).congr_fun fun m => ?_
    ring
  have hnorm : ∀ (m : ℤ) (b : UnitAddCircle), ‖(rexp (-π * m ^ 2 * s) : ℂ) *
      ((q t (a - b) : ℂ) * fourier m b)‖ = rexp (-π * m ^ 2 * s) * q t (a - b) := by
    intro m b
    rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
      abs_of_pos (q_pos _ ht)]
  have hcont : ∀ m : ℤ, Continuous fun b : UnitAddCircle =>
      (rexp (-π * m ^ 2 * s) : ℂ) * ((q t (a - b) : ℂ) * fourier m b) := by
    intro m; fun_prop
  have h2 := hasSum_integral_of_summable_integral_norm (μ := (volume : Measure UnitAddCircle))
    (F := fun (m : ℤ) b => (rexp (-π * m ^ 2 * s) : ℂ) * ((q t (a - b) : ℂ) * fourier m b))
    (fun m => (hcont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      refine ((summable_exp hs).mul_right (∫ b, q t (a - b))).congr fun m => ?_
      rw [integral_congr_ae (Eventually.of_forall (hnorm m)), integral_const_mul])
  rw [integral_congr_ae (Eventually.of_forall fun b => (h1 b).tsum_eq)] at h2
  simp_rw [integral_const_mul, q_fourier _ _ ht] at h2
  have h3 := h2.unique ((q_hasSum a (add_pos ht hs)).congr_fun fun m => by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring)
  have h4 : ∫ b, ((q t (a - b) * q s b : ℝ) : ℂ) = (q (t + s) a : ℂ) := by
    rw [← h3]; exact integral_congr_ae (Eventually.of_forall fun b => by push_cast; ring)
  rw [integral_complex_ofReal] at h4
  exact_mod_cast h4

/-- Semigroup law. -/
lemma p_conv {d : ℕ} (x : X d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∫ z : X d, p t (x - z) * p s z = p (t + s) x := by
  have e : ∀ z : X d, p t (x - z) * p s z = ∏ j, (q t (x j - z j) * q s (z j)) := by
    intro z; simp only [p, Pi.sub_apply]; rw [Finset.prod_mul_distrib]
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_fintype_prod_volume_eq_prod
      (fun j (b : UnitAddCircle) => q t (x j - b) * q s b)]
  simp_rw [q_conv _ ht hs]; rfl

/-! ### The operators `P t` -/

lemma p_bdd {d : ℕ} {t : ℝ} (ht : 0 < t) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X d, ‖p t x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (p_continuous (d := d) ht).continuousOn
  exact ⟨M, (norm_nonneg _).trans (hM 0 trivial), fun x => hM x trivial⟩

lemma p_sub_continuous {d : ℕ} (x : X d) {t : ℝ} (ht : 0 < t) :
    Continuous fun y : X d => p t (x - y) :=
  (p_continuous ht).comp (continuous_const.sub continuous_id)

lemma integrable_p_mul {d : ℕ} {f : X d → ℝ} (hf : Integrable f) (x : X d) {t : ℝ}
    (ht : 0 < t) : Integrable fun y => p t (x - y) * f y := by
  obtain ⟨M, -, hM⟩ := p_bdd (d := d) ht
  exact hf.bdd_mul (c := M) (p_sub_continuous x ht).aestronglyMeasurable
    (Eventually.of_forall fun y => hM _)

lemma P_mono {d : ℕ} {f g : X d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ y, f y ≤ g y) (x : X d) {t : ℝ} (ht : 0 < t) : P t f x ≤ P t g x :=
  integral_mono (integrable_p_mul hf x ht) (integrable_p_mul hg x ht) fun y =>
    mul_le_mul_of_nonneg_left (h y) (p_pos _ ht).le

lemma P_add {d : ℕ} {f g : X d → ℝ} (hf : Integrable f) (hg : Integrable g) (x : X d) {t : ℝ}
    (ht : 0 < t) : P t (fun y => f y + g y) x = P t f x + P t g x := by
  unfold P
  rw [← integral_add (integrable_p_mul hf x ht) (integrable_p_mul hg x ht)]
  simp only [mul_add]

lemma P_const_mul {d : ℕ} (c : ℝ) (f : X d → ℝ) (x : X d) (t : ℝ) :
    P t (fun y => c * f y) x = c * P t f x := by
  unfold P; rw [← integral_const_mul]; congr 1; ext y; ring

lemma P_const {d : ℕ} (c : ℝ) (x : X d) {t : ℝ} (ht : 0 < t) :
    P t (fun _ => c) x = c := by
  unfold P; rw [integral_mul_const, p_integral x ht, one_mul]

lemma P_P {d : ℕ} {f : X d → ℝ} (hf : Integrable f) (x : X d) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) : P t (P s f) x = P (t + s) f x := by
  obtain ⟨M, hM0, hM⟩ := p_bdd (d := d) ht
  obtain ⟨N, hN0, hN⟩ := p_bdd (d := d) hs
  have hint : Integrable (fun z : X d × X d => p t (x - z.1) * p s (z.1 - z.2) * f z.2)
      ((volume : Measure (X d)).prod volume) := by
    refine (hf.comp_snd volume).bdd_mul (c := M * N) ?_ (Eventually.of_forall fun z => ?_)
    · exact (((p_continuous ht).comp (by fun_prop : Continuous fun z : X d × X d => x - z.1)).mul
        ((p_continuous hs).comp
          (by fun_prop : Continuous fun z : X d × X d => z.1 - z.2))).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul (hM _) (hN _) (norm_nonneg _) hM0
  have h1 : P t (P s f) x = ∫ y : X d, ∫ z : X d, p t (x - y) * p s (y - z) * f z := by
    unfold P
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← integral_const_mul]; congr 1; ext z; ring
  rw [h1, integral_integral_swap hint]
  unfold P
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_mul_const, ← p_conv (x - z) ht hs,
    ← integral_add_right_eq_self (fun y : X d => p t (x - y) * p s (y - z)) z]
  congr 2; ext w; congr 2 <;> abel

/-- Joint continuity of `(t, x) ↦ P t f x` at positive times. -/
lemma P_continuousAt {d : ℕ} {f : X d → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) (x : X d) :
    ContinuousAt (fun z : ℝ × X d => P z.1 f z.2) (t, x) := by
  have hK : IsCompact (Icc (t / 2) (2 * t) ×ˢ (univ : Set (X d))) := isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × X d => p z.1 z.2)
    (fun z hz => (p_continuousAt (by have := hz.1.1; linarith) z.2).continuousWithinAt)
  have hnear : ∀ᶠ z : ℝ × X d in 𝓝 (t, x), z.1 ∈ Icc (t / 2) (2 * t) :=
    continuousAt_fst.eventually (Icc_mem_nhds (by simp; linarith) (by simp; linarith))
  unfold P
  refine continuousAt_of_dominated (bound := fun y => M * ‖f y‖) ?_ ?_ (hf.norm.const_mul M) ?_
  · filter_upwards [hnear] with z hz
    exact (integrable_p_mul hf z.2 (by have := hz.1; linarith)).aestronglyMeasurable
  · filter_upwards [hnear] with z hz
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (z.1, z.2 - y) ⟨hz, trivial⟩) (norm_nonneg _)
  · refine Eventually.of_forall fun y => ContinuousAt.mul ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun z : ℝ × X d => (z.1, z.2 - y))
      (g := fun z : ℝ × X d => p z.1 z.2) (p_continuousAt ht (x - y)) (by fun_prop)

lemma P_sub {d : ℕ} {f g : X d → ℝ} (hf : Integrable f) (hg : Integrable g) (x : X d) {t : ℝ}
    (ht : 0 < t) : P t (fun y => f y - g y) x = P t f x - P t g x := by
  unfold P
  rw [← integral_sub (integrable_p_mul hf x ht) (integrable_p_mul hg x ht)]
  simp only [mul_sub]

lemma abs_P_le {d : ℕ} {f : X d → ℝ} (x : X d) {t : ℝ} (ht : 0 < t) :
    |P t f x| ≤ P t (fun y => |f y|) x := by
  unfold P
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [abs_mul, abs_of_pos (p_pos (x - y) ht)]

/-- Jensen's inequality for the square. -/
lemma P_sq_le {d : ℕ} {f : X d → ℝ} (hf : MemLp f 2 volume) (x : X d) {t : ℝ} (ht : 0 < t) :
    (P t f x) ^ 2 ≤ P t (fun y => f y ^ 2) x := by
  have hi : Integrable f := hf.integrable (by norm_num)
  have hi2 : Integrable fun y => f y ^ 2 := hf.integrable_sq
  set m := P t f x with hm
  have h0 : 0 ≤ P t (fun y => (f y - m) ^ 2) x :=
    integral_nonneg fun y => mul_nonneg (p_pos _ ht).le (sq_nonneg _)
  have e : P t (fun y => (f y - m) ^ 2) x = P t (fun y => f y ^ 2) x - m ^ 2 := by
    have e1 : (fun y => (f y - m) ^ 2) = fun y => (f y ^ 2 - 2 * m * f y) + m ^ 2 := by
      ext y; ring
    rw [e1, P_add (f := fun y => f y ^ 2 - 2 * m * f y) (g := fun _ => m ^ 2)
        (hi2.sub (hi.const_mul _)) (integrable_const _) x ht,
      P_sub (f := fun y => f y ^ 2) (g := fun y => 2 * m * f y) hi2 (hi.const_mul _) x ht,
      P_const_mul, P_const _ x ht, ← hm]
    ring
  linarith

/-- Sup bound for the 1D kernel. -/
lemma q_sup : ∃ C : ℝ, 0 < C ∧ ∀ (a : UnitAddCircle) (s : ℝ), 0 < s → s ≤ 4 →
    q s a ≤ C * √(1 / s) := by
  refine ⟨2 * q 4 0, by have := q_pos 0 (show (0 : ℝ) < 4 by norm_num); positivity,
    fun a s hs hs4 => ?_⟩
  have h1 : HasSum (fun n : ℤ => rexp (-π * n ^ 2 * s)) (q s 0) := by
    have := q_hasSum 0 hs
    simp only [fourier_eval_zero, mul_one] at this
    exact_mod_cast this
  have h2 : q s a ≤ q s 0 := by
    have := (q_hasSum a hs).norm_le_of_bounded h1 fun n => by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.abs_exp]
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine h2.trans ?_
  have h3 := q_eq 0 hs
  have h4 := (q_eq 0 (show (0 : ℝ) < 4 by norm_num)).mul_left (2 * √(1 / s))
  have e4 : √(1 / (4 : ℝ)) = 1 / 2 := by
    rw [show (1 / (4 : ℝ)) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h5 := hasSum_le (fun n : ℤ => by
    have hle : 1 / (4 : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs hs4
    have h0 : 0 ≤ π * ((n : ℝ) + 0) ^ 2 := by positivity
    calc √(1 / s) * rexp (-π * ((n : ℝ) + 0) ^ 2 * (1 / s))
        ≤ √(1 / s) * rexp (-π * ((n : ℝ) + 0) ^ 2 * (1 / 4)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hle h0]
      _ = 2 * √(1 / s) * (√(1 / 4) * rexp (-π * ((n : ℝ) + 0) ^ 2 * (1 / 4))) := by
          rw [e4]; ring) h3 h4
  have e0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [e0] at h5
  linarith

/-- Sup bound for the torus kernel. -/
lemma p_sup (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x : X d) (s : ℝ), 0 < s → s ≤ 4 →
    p s x ≤ C * √(1 / s) ^ d := by
  obtain ⟨C, hC, h⟩ := q_sup
  refine ⟨C ^ d, by positivity, fun x s hs hs4 => ?_⟩
  have := Finset.prod_le_prod (s := Finset.univ) (fun j _ => (q_pos (x j) hs).le)
    (fun j _ => h (x j) s hs hs4)
  simpa [p, mul_pow] using this

/-- Off a ball the kernel is `O(t²)`. -/
lemma p_off_ball (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X d) (t : ℝ), 0 < t →
    t ≤ 1 → r ≤ ‖x‖ → p t x ≤ C * t ^ 2 := by
  obtain ⟨C, hC, h⟩ := p_sup d
  set c : ℝ := π * r ^ 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨√2 ^ d * C * ((d + 2).factorial / c ^ (d + 2)), by positivity,
    fun x t ht ht1 hx => ?_⟩
  have hu : 0 < 1 / t := by positivity
  have h1 := p_tail x ht hr hx
  have h2 := h x (2 * t) (by positivity) (by linarith)
  have h3 : √(1 / (2 * t)) ≤ 1 / t := by
    rw [Real.sqrt_le_left hu.le, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : (1 / t) ^ (d + 2) * rexp (-(c * (1 / t))) ≤ (d + 2).factorial / c ^ (d + 2) := by
    have := Real.pow_div_factorial_le_exp (c * (1 / t)) (by positivity) (d + 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at this
    linarith
  have e : -π * r ^ 2 / (2 * t) = -(c * (1 / t)) := by rw [hc]; field_simp
  rw [e] at h1
  calc p t x ≤ √2 ^ d * rexp (-(c * (1 / t))) * (C * (1 / t) ^ d) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
        gcongr
    _ = √2 ^ d * C * ((1 / t) ^ (d + 2) * rexp (-(c * (1 / t)))) * t ^ 2 := by
        rw [pow_add]; field_simp
    _ ≤ _ := by gcongr

/-! ### Comparison principle -/

lemma P_continuous {d : ℕ} {f : X d → ℝ} (hf : Integrable f) {t : ℝ} (ht : 0 < t) :
    Continuous (P t f) :=
  continuous_iff_continuousAt.mpr fun x =>
    (P_continuousAt hf ht x).comp (f := fun y : X d => (t, y)) (by fun_prop)

lemma cont_integrable {d : ℕ} {f : X d → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Localisation: only the values near `x` matter up to `O(s²)`. -/
lemma P_loc {d : ℕ} {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : X d → ℝ) (x : X d) (s : ℝ),
    Integrable ψ → 0 < s → s ≤ 1 → (∀ y, ‖x - y‖ < r → ψ y ≤ 0) →
    P s ψ x ≤ C * s ^ 2 * ∫ y, |ψ y| := by
  obtain ⟨C, hC, h⟩ := p_off_ball d hr
  refine ⟨C, hC, fun ψ x s hψ hs hs1 hneg => ?_⟩
  unfold P
  rw [← integral_const_mul]
  refine integral_mono (integrable_p_mul hψ x hs) (hψ.abs.const_mul _) fun y => ?_
  have hp := (p_pos (x - y) hs).le
  rcases lt_or_ge ‖x - y‖ r with hy | hy
  · exact (mul_nonpos_of_nonneg_of_nonpos hp (hneg y hy)).trans (by positivity)
  · refine (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans ?_
    exact mul_le_mul_of_nonneg_right (h _ s hs hs1 hy) (abs_nonneg _)

/-- Parabolic comparison with `P t g + e t + S`, where `S` is almost a supersolution. -/
lemma cmp {d : ℕ} {f g S : X d → ℝ} {K O : Set (X d)} {t0 T e ε : ℝ} (ht0 : 0 < t0)
    (hf : Integrable f) (hg : Integrable g) (hS : Continuous S)
    (hSs : ∀ s, 0 < s → ∀ x, P s S x ≤ S x + ε * s)
    (hK : IsCompact K) (hfK : ContinuousOn f K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hlat : ∀ x ∈ K, x ∉ O → ∀ t ∈ Icc t0 T, f x ≤ P t g x + e * t + S x)
    (hini : ∀ x ∈ K, f x ≤ P t0 g x + e * t0 + S x)
    (hsub : ∀ x ∈ O, ∀ t ∈ Icc t0 T, P t g x + e * t + S x < f x →
      ∃ E' < e - ε, ∃ᶠ s in 𝓝[>] (0 : ℝ), -E' * s ≤ P s f x - f x) :
    ∀ x ∈ K, ∀ t ∈ Icc t0 T, f x ≤ P t g x + e * t + S x := by
  by_contra! hcon
  obtain ⟨x, hx, t, ht, hlt⟩ := hcon
  have hcQ : ContinuousOn (fun z : ℝ × X d => P z.1 g z.2) (Icc t0 T ×ˢ univ) := fun z hz =>
    (P_continuousAt hg (ht0.trans_le hz.1.1) z.2).continuousWithinAt
  have hv : ContinuousOn (fun z : ℝ × X d => f z.2 - (P z.1 g z.2 + e * z.1 + S z.2))
      (Icc t0 T ×ˢ K) := by
    refine ContinuousOn.sub ?_ (((hcQ.mono (prod_mono le_rfl (subset_univ _))).add
      (by fun_prop)).add (by fun_prop))
    exact hfK.comp continuousOn_snd fun z hz => hz.2
  obtain ⟨⟨t2, x2⟩, ⟨ht2, hx2⟩, hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(t, x), ht, hx⟩ hv
  simp only at ht2 hx2
  set m := f x2 - (P t2 g x2 + e * t2 + S x2) with hm
  have hmax' : ∀ u ∈ Icc t0 T, ∀ y ∈ K, f y - (P u g y + e * u + S y) ≤ m := fun u hu y hy =>
    hmax (show ((u, y) : ℝ × X d) ∈ Icc t0 T ×ˢ K from ⟨hu, hy⟩)
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) (hmax' t ht x hx)
  have hxO : x2 ∈ O := by
    by_contra hno
    have := hlat x2 hx2 hno t2 ht2
    linarith
  have htt : t0 < t2 := by
    refine lt_of_le_of_ne ht2.1 fun h => ?_
    have := hini x2 hx2
    rw [h] at this
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x2 hxO
  obtain ⟨E', hE', hfreq⟩ := hsub x2 hxO t2 ht2 (by linarith)
  obtain ⟨C, hC, hloc⟩ := P_loc (d := d) hr
  obtain ⟨H, hH⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcQ
  obtain ⟨H', hH'⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have hT0 : 0 < T := ht0.trans_le (ht2.1.trans ht2.2)
  set A : ℝ := (∫ y, |f y|) + (H + |e| * T + H' + m) with hA
  have hSi := cont_integrable hS
  have key : ∀ s, 0 < s → s ≤ 1 → s < t2 - t0 →
      P s f x2 - f x2 ≤ -(e - ε) * s + C * s ^ 2 * A := by
    intro s hs hs1 hst
    have hu : t2 - s ∈ Icc t0 T := ⟨by linarith, by linarith [ht2.2]⟩
    have hu0 : 0 < t2 - s := by linarith
    set φ : X d → ℝ := fun y => (P (t2 - s) g y + S y) + (e * (t2 - s) + m) with hφ
    have hPg : Integrable (P (t2 - s) g) := cont_integrable (P_continuous hg hu0)
    have hφi : Integrable φ := (hPg.add hSi).add (integrable_const _)
    have h1 := hloc (fun y => f y - φ y) x2 s (hf.sub hφi) hs hs1 fun y hy => by
      have := hmax' _ hu y (hOK (hball (by rwa [Metric.mem_ball, dist_comm, dist_eq_norm])))
      simp only [hφ]; linarith
    have h0 : P s φ x2 = P t2 g x2 + P s S x2 + (e * (t2 - s) + m) := by
      rw [hφ, P_add (f := fun y => P (t2 - s) g y + S y) (g := fun _ => e * (t2 - s) + m)
        (hPg.add hSi) (integrable_const _) x2 hs, P_add hPg hSi x2 hs, P_const _ x2 hs,
        P_P hg x2 hs hu0, add_sub_cancel]
    rw [P_sub hf hφi x2 hs, h0] at h1
    have h2 : ∫ y, |f y - φ y| ≤ A := by
      have h3 : ∀ y, |f y - φ y| ≤ |f y| + (H + |e| * T + H' + m) := fun y => by
        have a1 := hH (t2 - s, y) ⟨hu, trivial⟩
        have a2 := hH' y trivial
        rw [Real.norm_eq_abs] at a1 a2
        have a3 : |e * (t2 - s)| ≤ |e| * T := by
          rw [abs_mul, abs_of_pos hu0]
          exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
        have b1 := abs_le.mp a1
        have b2 := abs_le.mp a2
        have b3 := abs_le.mp a3
        have b4 := neg_abs_le (f y)
        have b5 := le_abs_self (f y)
        simp only at b1
        rw [abs_le]
        simp only [hφ]
        constructor <;> linarith
      refine (integral_mono (hf.sub hφi).abs (hf.abs.add (integrable_const _)) h3).trans ?_
      rw [integral_add' hf.abs (integrable_const _)]
      simp [hA]
    have h4 := hSs s hs x2
    have h5 : C * s ^ 2 * ∫ y, |f y - φ y| ≤ C * s ^ 2 * A :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hA0 : 0 ≤ C * A := by
    have h1 : 0 ≤ ∫ y, |f y| := integral_nonneg fun y => abs_nonneg _
    have h2 := (norm_nonneg _).trans (hH (t2, x2) ⟨ht2, trivial⟩)
    have h3 := (norm_nonneg _).trans (hH' x2 trivial)
    positivity
  have hδ : 0 < min (min 1 (t2 - t0)) ((e - ε - E') / (C * A + 1)) := by
    refine lt_min (lt_min one_pos (by linarith)) (div_pos (by linarith) (by linarith))
  obtain ⟨s, hs, hsI⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have a1 := hsI.2.trans_le (min_le_left _ _)
  have a2 := hsI.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at a2
  have a3 := key s hsI.1 (a1.le.trans (min_le_left _ _)) (a1.trans_le (min_le_right _ _))
  have a4 : 0 < s := hsI.1
  nlinarith [mul_pos a4 a4, mul_lt_mul_of_pos_left a2 a4]

/-! ### Local bound -/

/-- Mass far from the centre is exponentially small. -/
lemma P_far {d : ℕ} (x : X d) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {l : X d → ℝ}
    (hl : Integrable l) (h1 : ∀ y, l y ≤ 1) (hz : ∀ y, ‖x - y‖ < r → l y = 0) :
    P t l x ≤ √2 ^ d * rexp (-π * r ^ 2 / (2 * t)) := by
  have h2t : 0 < 2 * t := by positivity
  have e : √2 ^ d * rexp (-π * r ^ 2 / (2 * t))
      = ∫ y : X d, √2 ^ d * rexp (-π * r ^ 2 / (2 * t)) * p (2 * t) (x - y) := by
    rw [integral_const_mul, p_integral x h2t, mul_one]
  rw [e]
  refine integral_mono (integrable_p_mul hl x ht)
    ((cont_integrable (p_sub_continuous x h2t)).const_mul _) fun y => ?_
  have hp := (p_pos (x - y) ht).le
  have hp2 := (p_pos (x - y) h2t).le
  rcases lt_or_ge ‖x - y‖ r with hy | hy
  · simp only [hz y hy, mul_zero]; positivity
  · exact (mul_le_of_le_one_right hp (h1 y)).trans (p_tail _ ht hr hy)

/-- Lower uniform approximation on compact sets of continuity points. -/
lemma P_unif {d : ℕ} {f : X d → ℝ} (hf : Integrable f) {K : Set (X d)} (hK : IsCompact K)
    (hc : ∀ x ∈ K, ContinuousAt f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ → ∀ x ∈ K, f x ≤ P t f x + ε := by
  refine hK.induction_on (p := fun s => ∃ δ > 0, ∀ t, 0 < t → t < δ → ∀ x ∈ s, f x ≤ P t f x + ε)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun u h1 h2 x hx => h u h1 h2 x (hst hx)⟩)
    (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun u h1 h2 x hx =>
      hx.elim (h u h1 (h2.trans_le (min_le_left _ _)) x)
        (h' u h1 (h2.trans_le (min_le_right _ _)) x)⟩) fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hc x hx) (ε / 4) (by positivity)
  obtain ⟨C, hC, hloc⟩ := P_loc (d := d) (half_pos hr)
  set A : ℝ := |f x| + ε + ∫ y, |f y| with hA
  have hA0 : 0 < A := by
    have h1 : 0 ≤ ∫ y, |f y| := integral_nonneg fun y => abs_nonneg _
    have := abs_nonneg (f x)
    linarith
  refine ⟨Metric.ball x (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)),
    min 1 (ε / 2 / (C * A + 1)), lt_min one_pos (by positivity), fun t ht htδ y hy => ?_⟩
  have ht1 : t ≤ 1 := (htδ.trans_le (min_le_left _ _)).le
  have ht2 := htδ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at ht2
  rw [Metric.mem_ball] at hy
  have hfy := hball (hy.trans (by linarith))
  rw [Real.dist_eq] at hfy
  have h1 := hloc (fun z => (f y - ε / 2) - f z) y t ((integrable_const _).sub hf) ht ht1
    fun z hz => by
      have hz' : dist z x < r := by
        have : dist z y < r / 2 := by rwa [dist_comm, dist_eq_norm]
        linarith [dist_triangle z y x]
      have := hball hz'
      rw [Real.dist_eq] at this
      have a1 := abs_lt.mp this
      have a2 := abs_lt.mp hfy
      linarith
  rw [P_sub (integrable_const _) hf y ht, P_const _ y ht] at h1
  have h2 : ∫ z, |(f y - ε / 2) - f z| ≤ A := by
    have h3 : ∀ z, |(f y - ε / 2) - f z| ≤ (|f x| + ε) + |f z| := fun z => by
      have a2 := abs_lt.mp hfy
      have b1 := neg_abs_le (f x)
      have b2 := le_abs_self (f x)
      have b3 := neg_abs_le (f z)
      have b4 := le_abs_self (f z)
      rw [abs_le]; constructor <;> linarith
    refine (integral_mono ((integrable_const _).sub hf).abs
      ((integrable_const _).add hf.abs) h3).trans ?_
    rw [integral_add' (integrable_const _) hf.abs]
    simp [hA]
  have h4 : C * t ^ 2 * ∫ z, |(f y - ε / 2) - f z| ≤ C * t ^ 2 * A :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : C * t ^ 2 * A ≤ t * (C * A + 1) := by
    have h6 : 0 ≤ C * A := by positivity
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 ht.le) h6
    nlinarith
  linarith

/-- Core of the local bound: comparison on a ball where `g` is controlled by its central value. -/
lemma LB_core (d : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (x1 : X d) (ρ E : ℝ) (g : X d → ℝ), 0 < ρ →
    ρ ≤ 1 → 0 ≤ E → Integrable g → (∀ y, 0 ≤ g y) →
    (∀ y, ‖y - x1‖ ≤ ρ → g y ≤ 2 * 2 ^ d * g x1) → 0 < g x1 →
    (∀ y, ‖y - x1‖ ≤ ρ → ContinuousAt g y) →
    (∀ y, ‖y - x1‖ ≤ ρ → 0 < g y → ∀ E' > E, ∃ᶠ s in 𝓝[>] (0 : ℝ), -E' * s ≤ P s g y - g y) →
    g x1 ≤ 2 * P (c * ρ ^ 2) g x1 + 2 * E * (c * ρ ^ 2) := by
  set B : ℝ := 8 * 2 ^ d * √2 ^ d with hB
  have hs2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hd1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hB8 : 8 ≤ B := by
    have h2 : (1 : ℝ) ≤ √2 ^ d := one_le_pow₀ hs2
    nlinarith [mul_le_mul hd1 h2 zero_le_one (by positivity)]
  set c : ℝ := π / (32 * B) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith [Real.pi_lt_four]
  have hexp : √2 ^ d * rexp (-B) ≤ 1 / (8 * 2 ^ d) := by
    have h1 : B * rexp (-B) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp B]
    rw [le_div_iff₀ (by positivity)]
    calc _ = B * rexp (-B) := by rw [hB]; ring
      _ ≤ 1 := h1
  refine ⟨c, hc0, hc1, fun x1 ρ E g hρ0 hρ1 hE hg hg0 hgG hgx1 hcont hsub => ?_⟩
  set G : ℝ := 2 * 2 ^ d * g x1 with hG
  have hG0 : 0 < G := by positivity
  set l : X d → ℝ := Set.indicator {y | ρ / 2 ≤ ‖y - x1‖} (fun _ => 1) with hl
  have hlm : MeasurableSet {y : X d | ρ / 2 ≤ ‖y - x1‖} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hli : Integrable l := (integrable_const _).indicator hlm
  have hl0 : ∀ y, 0 ≤ l y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hl1 : ∀ y, l y ≤ 1 := fun y => Set.indicator_le_self' (fun _ _ => zero_le_one) y
  set t1 : ℝ := c * ρ ^ 2 with ht1
  have ht10 : 0 < t1 := by positivity
  have ht1le : t1 ≤ 1 := by
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
    calc c * ρ ^ 2 ≤ 1 * 1 := mul_le_mul hc1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hfar : ∀ t, 0 < t → t ≤ t1 → √2 ^ d * rexp (-π * (ρ / 4) ^ 2 / (2 * t)) ≤ 1 / (8 * 2 ^ d) := by
    intro t ht htt
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hexp
    rw [div_le_iff₀ (by positivity)]
    have h1 : B * t1 = π * ρ ^ 2 / 32 := by rw [ht1, hc]; field_simp
    have h2 : B * t ≤ B * t1 := mul_le_mul_of_nonneg_left htt (by linarith)
    linarith
  have hl8 : (1 : ℝ) / (8 * 2 ^ d) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hPl0 : ∀ x t, 0 < t → 0 ≤ P t l x := fun x t ht =>
    integral_nonneg fun y => mul_nonneg (p_pos _ ht).le (hl0 y)
  have hPg0 : ∀ x t, 0 < t → 0 ≤ P t g x := fun x t ht =>
    integral_nonneg fun y => mul_nonneg (p_pos _ ht).le (hg0 y)
  have hPl1 : P t1 l x1 ≤ 1 / (8 * 2 ^ d) := by
    refine (P_far x1 ht10 (by positivity : 0 < ρ / 4) hli hl1 fun y hy => ?_).trans
      (hfar t1 ht10 le_rfl)
    refine Set.indicator_of_notMem (fun h => ?_) _
    have h' : ρ / 2 ≤ ‖y - x1‖ := h
    rw [norm_sub_rev] at h'; linarith
  have hPl2 : ∀ x, 3 * ρ / 4 ≤ ‖x - x1‖ → ∀ t, 0 < t → t ≤ t1 → 1 / 2 ≤ P t l x := by
    intro x hx t ht htt
    have h1 := (P_far x ht (by positivity : 0 < ρ / 4) (l := fun y => 1 - l y)
      ((integrable_const _).sub hli) (fun y => by linarith [hl0 y]) fun y hy => by
        have h2 := norm_sub_le_norm_sub_add_norm_sub x y x1
        have h4 : y ∈ {y : X d | ρ / 2 ≤ ‖y - x1‖} := by
          simp only [Set.mem_ofPred_eq]; linarith
        have h3 : l y = 1 := Set.indicator_of_mem h4 _
        rw [h3, sub_self]).trans (hfar t ht htt)
    rw [P_sub (integrable_const _) hli x ht, P_const _ x ht] at h1
    linarith
  have hgi : Integrable fun y => g y + 2 * G * l y := hg.add (hli.const_mul _)
  have hPh : ∀ x t, 0 < t → P t (fun y => g y + 2 * G * l y) x = P t g x + 2 * G * P t l x :=
    fun x t ht => by rw [P_add hg (hli.const_mul _) x ht, P_const_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hclosed : IsClosed {y : X d | ‖y - x1‖ ≤ 3 * ρ / 4} :=
    isClosed_le (by fun_prop) continuous_const
  have hin : ∀ y ∈ {y : X d | ‖y - x1‖ ≤ 3 * ρ / 4}, ‖y - x1‖ ≤ ρ := fun y hy => by
    have : ‖y - x1‖ ≤ 3 * ρ / 4 := hy
    linarith
  obtain ⟨δ, hδ, hunif⟩ := P_unif hg hclosed.isCompact
    (fun x hx => hcont x (hin x hx)) (by positivity : 0 < ε / 4)
  have ht0 : 0 < min (δ / 2) t1 := lt_min (by positivity) ht10
  have hE4 : 0 ≤ E + ε / 4 := by positivity
  have hcmp := cmp (f := g) (g := fun y => g y + 2 * G * l y) (S := fun _ => ε / 4)
    (K := {y : X d | ‖y - x1‖ ≤ 3 * ρ / 4}) (O := {y : X d | ‖y - x1‖ < 3 * ρ / 4})
    (t0 := min (δ / 2) t1) (T := t1) (e := E + ε / 4) (ε := 0) ht0 hg hgi continuous_const
    (fun s hs x => by rw [P_const _ x hs]; linarith) hclosed.isCompact
    (fun x hx => (hcont x (hin x hx)).continuousWithinAt)
    (isOpen_lt (by fun_prop) continuous_const) (fun x (hx : ‖x - x1‖ < 3 * ρ / 4) => show ‖x - x1‖ ≤ 3 * ρ / 4 from hx.le)
    (fun x hx hxO t ht => by
      have htp : 0 < t := ht0.trans_le ht.1
      have h1 := hgG x (hin x hx)
      have h2 := mul_le_mul_of_nonneg_left (hPl2 x (not_lt.mp hxO) t htp ht.2)
        (by positivity : 0 ≤ 2 * G)
      have h3 := hPg0 x t htp
      have h4 := mul_nonneg hE4 htp.le
      rw [hPh x t htp]
      linarith)
    (fun x hx => by
      have h1 := hunif _ ht0 (lt_of_le_of_lt (min_le_left _ _) (by linarith)) x hx
      have h2 := mul_nonneg (by positivity : 0 ≤ 2 * G) (hPl0 x _ ht0)
      have h4 := mul_nonneg hE4 ht0.le
      rw [hPh x _ ht0]
      linarith)
    (fun x hx t ht hlt => by
      have htp : 0 < t := ht0.trans_le ht.1
      have hx' : ‖x - x1‖ < 3 * ρ / 4 := hx
      have hgx : 0 < g x := by
        refine lt_of_le_of_lt ?_ hlt
        have h2 := mul_nonneg (by positivity : 0 ≤ 2 * G) (hPl0 x _ htp)
        have h3 := hPg0 x t htp
        have h4 := mul_nonneg hE4 htp.le
        rw [hPh x _ htp]
        linarith
      exact ⟨E + ε / 8, by linarith, hsub x (hin x hx'.le) hgx _ (by linarith)⟩)
    x1 (by simp only [Set.mem_ofPred_eq, sub_self, norm_zero]; positivity) t1 ⟨min_le_right _ _, le_rfl⟩
  rw [hPh x1 _ ht10] at hcmp
  have h2 : 2 * G * P t1 l x1 ≤ g x1 / 2 := by
    calc 2 * G * P t1 l x1 ≤ 2 * G * (1 / (8 * 2 ^ d)) :=
          mul_le_mul_of_nonneg_left hPl1 (by positivity)
      _ = g x1 / 2 := by rw [hG]; field_simp; norm_num
  have h3 := mul_le_mul_of_nonneg_left ht1le (by positivity : 0 ≤ ε / 4)
  linarith

/-- Interior sup bound for local subsolutions by the `L¹` norm. -/
lemma LB (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x0 : X d) (r E M : ℝ) (g : X d → ℝ), 0 < r → r ≤ 1 →
    0 ≤ E → Integrable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ M) →
    (∀ y, ‖y - x0‖ < r → ContinuousAt g y) →
    (∀ y, ‖y - x0‖ < r → 0 < g y → ∀ E' > E, ∃ᶠ s in 𝓝[>] (0 : ℝ), -E' * s ≤ P s g y - g y) →
    g x0 ≤ C * ((1 / r) ^ d * (∫ y, g y) + E * r ^ 2) := by
  obtain ⟨C0, hC0, hsup⟩ := p_sup d
  obtain ⟨c, hc0, hc1, hcore⟩ := LB_core d
  refine ⟨4 * 2 ^ d * (C0 * (1 / √c) ^ d + 1), by positivity,
    fun x0 r E M g hr hr1 hE hg hg0 hgM hcont hsub => ?_⟩
  have hI : 0 ≤ ∫ y, g y := integral_nonneg hg0
  rcases (hg0 x0).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  set Φ : X d → ℝ := fun y => (r - ‖y - x0‖) ^ d * g y with hΦ
  have hbdd : BddAbove (Φ '' {y | ‖y - x0‖ < r}) := by
    refine ⟨r ^ d * M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y - x0‖ < r := hy
    have h1 := norm_nonneg (y - x0)
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (hgM y) (hg0 y) (by positivity)
  have hx0m : Φ x0 ∈ Φ '' {y | ‖y - x0‖ < r} := ⟨x0, by simpa using hr, rfl⟩
  set m := sSup (Φ '' {y | ‖y - x0‖ < r}) with hm
  have hm1 : r ^ d * g x0 ≤ m := by
    have := le_csSup hbdd hx0m
    simpa [hΦ] using this
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  obtain ⟨_, ⟨x1, hx1, rfl⟩, hx1m⟩ := exists_lt_of_lt_csSup ⟨_, hx0m⟩ (half_lt_self hm0)
  have hx1' : ‖x1 - x0‖ < r := hx1
  set ρ : ℝ := (r - ‖x1 - x0‖) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρr : ρ ≤ r := by rw [hρ]; linarith [norm_nonneg (x1 - x0)]
  have hx1m' : m < 2 * 2 ^ d * ρ ^ d * g x1 := by
    have : r - ‖x1 - x0‖ = 2 * ρ := by rw [hρ]; ring
    simp only [hΦ, this, mul_pow] at hx1m
    linarith
  have hgx1 : 0 < g x1 := by
    rcases (hg0 x1).eq_or_lt with h | h
    · rw [← h] at hx1m'; simp at hx1m'; linarith
    · exact h
  set G : ℝ := 2 * 2 ^ d * g x1 with hG
  have hG0 : 0 < G := by positivity
  have hin : ∀ y, ‖y - x1‖ ≤ ρ → ‖y - x0‖ < r := fun y hy => by
    have := norm_sub_le_norm_sub_add_norm_sub y x1 x0
    have h2 : ‖x1 - x0‖ = r - 2 * ρ := by rw [hρ]; ring
    linarith
  have hgG : ∀ y, ‖y - x1‖ ≤ ρ → g y ≤ G := fun y hy => by
    have h1 := norm_sub_le_norm_sub_add_norm_sub y x1 x0
    have h2 : ‖x1 - x0‖ = r - 2 * ρ := by rw [hρ]; ring
    have h3 : ρ ≤ r - ‖y - x0‖ := by linarith
    have h4 : Φ y ≤ m := le_csSup hbdd ⟨y, hin y hy, rfl⟩
    have h5 : ρ ^ d * g y ≤ Φ y :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0.le h3 _) (hg0 y)
    have h6 : ρ ^ d * g y ≤ ρ ^ d * G := by rw [hG]; linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  set t1 : ℝ := c * ρ ^ 2 with ht1
  have ht10 : 0 < t1 := by positivity
  have ht1le : t1 ≤ 1 := by
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le (hρr.trans hr1)
    calc c * ρ ^ 2 ≤ 1 * 1 := mul_le_mul hc1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have main' : g x1 ≤ 2 * P t1 g x1 + 2 * E * t1 := hcore x1 ρ E g hρ0 (hρr.trans hr1) hE hg hg0 hgG
    hgx1 (fun y hy => hcont y (hin y hy)) fun y hy => hsub y (hin y hy)
  have hPt : P t1 g x1 ≤ C0 * √(1 / t1) ^ d * ∫ y, g y := by
    unfold P
    rw [← integral_const_mul]
    exact integral_mono (integrable_p_mul hg x1 ht10) (hg.const_mul _) fun y =>
      mul_le_mul_of_nonneg_right (hsup _ t1 ht10 (by linarith)) (hg0 y)
  have hsq : √(1 / t1) = 1 / √c * (1 / ρ) := by
    rw [ht1, ← one_div_mul_one_div, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one, ← one_div_pow, Real.sqrt_sq (by positivity)]
  rw [hsq, mul_pow] at hPt
  have hρd : ρ ^ d * (1 / ρ) ^ d = 1 := by rw [← mul_pow, mul_one_div_cancel hρ0.ne', one_pow]
  have hrd : r ^ d * (1 / r) ^ d = 1 := by rw [← mul_pow, mul_one_div_cancel hr.ne', one_pow]
  have fin1 : r ^ d * g x0 ≤ 4 * 2 ^ d * (C0 * (1 / √c) ^ d * (∫ y, g y) + E * (r ^ d * r ^ 2)) := by
    calc r ^ d * g x0 ≤ 2 * 2 ^ d * ρ ^ d * g x1 := hm1.trans hx1m'.le
      _ ≤ 2 * 2 ^ d * ρ ^ d * (2 * (C0 * ((1 / √c) ^ d * (1 / ρ) ^ d) * ∫ y, g y) + 2 * E * t1) := by
          refine mul_le_mul_of_nonneg_left (main'.trans ?_) (by positivity)
          linarith
      _ = 4 * 2 ^ d * (C0 * (1 / √c) ^ d * (∫ y, g y) * (ρ ^ d * (1 / ρ) ^ d)
            + E * (ρ ^ d * (c * ρ ^ 2))) := by rw [ht1]; ring
      _ ≤ _ := by
          rw [hρd, mul_one]
          have : ρ ^ d * (c * ρ ^ 2) ≤ r ^ d * r ^ 2 := by
            refine mul_le_mul (pow_le_pow_left₀ hρ0.le hρr _) ?_ (by positivity) (by positivity)
            calc c * ρ ^ 2 ≤ 1 * r ^ 2 :=
                  mul_le_mul hc1 (pow_le_pow_left₀ hρ0.le hρr _) (by positivity) zero_le_one
              _ = r ^ 2 := one_mul _
          gcongr
  have hrdp : 0 < r ^ d := by positivity
  refine le_of_mul_le_mul_left (fin1.trans ?_) hrdp
  have e1 : r ^ d * (4 * 2 ^ d * (C0 * (1 / √c) ^ d + 1) * ((1 / r) ^ d * (∫ y, g y) + E * r ^ 2))
      = 4 * 2 ^ d * (C0 * (1 / √c) ^ d + 1) * ((∫ y, g y) * (r ^ d * (1 / r) ^ d)
        + E * (r ^ d * r ^ 2)) := by ring
  rw [e1, hrd, mul_one]
  have a1 : 0 ≤ C0 * (1 / √c) ^ d := by positivity
  have a2 : 0 ≤ E * (r ^ d * r ^ 2) := by positivity
  have : C0 * (1 / √c) ^ d * (∫ y, g y) + E * (r ^ d * r ^ 2)
      ≤ (C0 * (1 / √c) ^ d + 1) * ((∫ y, g y) + E * (r ^ d * r ^ 2)) := by
    nlinarith [mul_nonneg a1 a2]
  calc _ ≤ 4 * 2 ^ d * ((C0 * (1 / √c) ^ d + 1) * ((∫ y, g y) + E * (r ^ d * r ^ 2))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-! ### Potentials -/

/-- `∫_a^4 P_u w du`; the `max` only makes the integrand continuous for all `u`. -/
noncomputable def pot {d : ℕ} (a : ℝ) (w : X d → ℝ) (x : X d) : ℝ :=
  ∫ u in a..4, P (max u a) w x

lemma P_nonneg {d : ℕ} {w : X d → ℝ} (h0 : ∀ y, 0 ≤ w y) (x : X d) {t : ℝ} (ht : 0 < t) :
    0 ≤ P t w x :=
  integral_nonneg fun y => mul_nonneg (p_pos _ ht).le (h0 y)

lemma P_max_continuous {d : ℕ} {w : X d → ℝ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Continuous fun z : X d × ℝ => P (max z.2 a) w z.1 := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ContinuousAt.comp (f := fun z : X d × ℝ => (max z.2 a, z.1))
    (g := fun z : ℝ × X d => P z.1 w z.2) (P_continuousAt hw (lt_max_of_lt_right ha) z.1)
    (by fun_prop)

/-- Bounds propagate forward in time. -/
lemma P_le_later {d : ℕ} {w : X d → ℝ} (hw : Integrable w) {a M : ℝ} (ha : 0 < a)
    (hM : ∀ y, P a w y ≤ M) {u : ℝ} (hu : a ≤ u) (x : X d) : P u w x ≤ M := by
  rcases hu.eq_or_lt with rfl | hu
  · exact hM x
  · have h := P_mono (cont_integrable (P_continuous hw ha)) (integrable_const M) hM x
      (sub_pos.mpr hu)
    rwa [P_const _ x (sub_pos.mpr hu), P_P hw x (sub_pos.mpr hu) ha, sub_add_cancel] at h

lemma pot_continuous {d : ℕ} {w : X d → ℝ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) :
    Continuous (pot a w) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : X d) (u : ℝ) => P (max u a) w x) (P_max_continuous hw ha) a 4

lemma P_max_slice {d : ℕ} {w : X d → ℝ} (hw : Integrable w) {a : ℝ} (ha : 0 < a) (x : X d) :
    Continuous fun u : ℝ => P (max u a) w x :=
  (P_max_continuous hw ha).comp (by fun_prop : Continuous fun u : ℝ => (x, u))

lemma pot_nonneg {d : ℕ} {w : X d → ℝ} (h0 : ∀ y, 0 ≤ w y) {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 4)
    (x : X d) : 0 ≤ pot a w x :=
  intervalIntegral.integral_nonneg ha4 fun _ _ => P_nonneg h0 x (lt_max_of_lt_right ha)

/-- Fubini: `P s` acts under the integral sign. -/
lemma P_pot {d : ℕ} {w : X d → ℝ} (hw : Integrable w) (h0 : ∀ y, 0 ≤ w y) {a : ℝ} (ha : 0 < a)
    (ha4 : a ≤ 4) (x : X d) {s : ℝ} (hs : 0 < s) :
    P s (pot a w) x = ∫ u in a..4, P (max u a + s) w x := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (P_continuous hw ha).continuousOn
  obtain ⟨N, hN0, hN⟩ := p_bdd (d := d) hs
  have hb : ∀ (u : ℝ) (y : X d), ‖P (max u a) w y‖ ≤ M := fun u y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (P_nonneg h0 y (lt_max_of_lt_right ha))]
    exact P_le_later hw ha (fun y => (le_abs_self _).trans (hM y trivial)) (le_max_right _ _) y
  have hc : Continuous (Function.uncurry fun (u : ℝ) (y : X d) =>
      p s (x - y) * P (max u a) w y) :=
    ((p_continuous hs).comp (by fun_prop : Continuous fun z : ℝ × X d => x - z.2)).mul
      ((P_max_continuous hw ha).comp (by fun_prop : Continuous fun z : ℝ × X d => (z.2, z.1)))
  have hi : Integrable (Function.uncurry fun (u : ℝ) (y : X d) => p s (x - y) * P (max u a) w y)
      ((volume.restrict (Set.uIoc a 4)).prod volume) := by
    rw [uIoc_of_le ha4]
    refine Integrable.of_bound hc.aestronglyMeasurable (N * M) (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul (hN _) (hb _ _) (norm_nonneg _) hN0
  have h1 := intervalIntegral_integral_swap hi
  have h2 : P s (pot a w) x = ∫ y : X d, ∫ u in a..4, p s (x - y) * P (max u a) w y := by
    unfold P pot
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← intervalIntegral.integral_const_mul]; rfl
  rw [h2, ← h1]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [add_comm (max u a) s, ← P_P hw x hs (lt_max_of_lt_right ha)]
  rfl

/-- The potential is a supersolution up to an error `O(‖w‖₁ s)`. -/
lemma pot_super (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (w : X d → ℝ) (a : ℝ), Integrable w →
    (∀ y, 0 ≤ w y) → 0 < a → a ≤ 4 → ∀ s, 0 < s → ∀ x,
      P s (pot a w) x ≤ pot a w x + C * (∫ y, w y) * s := by
  obtain ⟨C, hC, hsup⟩ := p_sup d
  refine ⟨C * √(1 / 4) ^ d, by positivity, fun w a hw h0 ha ha4 s hs x => ?_⟩
  set M : ℝ := C * √(1 / 4) ^ d * ∫ y, w y with hM
  have h4 : ∀ y, P 4 w y ≤ M := fun y => by
    unfold P
    rw [hM, ← integral_const_mul]
    exact integral_mono (integrable_p_mul hw y (by norm_num)) (hw.const_mul _) fun z =>
      mul_le_mul_of_nonneg_right (hsup _ 4 (by norm_num) le_rfl) (h0 z)
  have hc := P_max_slice hw ha x
  have hii : ∀ b c : ℝ, IntervalIntegrable (fun u : ℝ => P (max u a) w x) volume b c :=
    fun b c => hc.intervalIntegrable b c
  have h1 : P s (pot a w) x = ∫ u in (a + s)..(4 + s), P (max u a) w x := by
    rw [P_pot hw h0 ha ha4 x hs,
      ← intervalIntegral.integral_comp_add_right (fun u => P (max u a) w x) s]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha4] at hu
    rw [max_eq_left hu.1, max_eq_left (by linarith [hu.1])]
  have h2 : 0 ≤ ∫ u in a..(a + s), P (max u a) w x :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => P_nonneg h0 x (lt_max_of_lt_right ha)
  have h3 : ∫ u in (4 : ℝ)..(4 + s), P (max u a) w x ≤ M * s := by
    have := intervalIntegral.integral_mono_on (by linarith : (4 : ℝ) ≤ 4 + s) (hii 4 (4 + s))
      (intervalIntegrable_const (c := M)) fun u hu => by
        exact P_le_later hw (by norm_num) h4 (le_max_of_le_left hu.1) x
    refine this.trans (le_of_eq ?_)
    simp [mul_comm]
  have h5 : (∫ u in a..(a + s), P (max u a) w x) + ∫ u in (a + s)..(4 + s), P (max u a) w x
      = ∫ u in a..(4 + s), P (max u a) w x :=
    intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)
  have h6 : pot a w x + ∫ u in (4 : ℝ)..(4 + s), P (max u a) w x
      = ∫ u in a..(4 + s), P (max u a) w x :=
    intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)
  linarith

/-- The kernel is bounded off a ball, uniformly for times in `(0, 4]`. -/
lemma p_off (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X d) (t : ℝ), 0 < t → t ≤ 4 →
    r ≤ ‖x‖ → p t x ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := p_off_ball d hr
  obtain ⟨C2, hC2, h2⟩ := p_sup d
  refine ⟨C1 + C2, by positivity, fun x t ht ht4 hx => ?_⟩
  rcases le_total t 1 with h | h
  · have := h1 x t ht h hx
    have h3 : C1 * t ^ 2 ≤ C1 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le h) hC1
    linarith
  · have := h2 x t ht ht4
    have h3 : √(1 / t) ^ d ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr ((div_le_one ht).mpr h))
    have h4 := mul_le_mul_of_nonneg_left h3 hC2.le
    linarith

/-- The potential is small where `w` is locally small. -/
lemma pot_small (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : X d → ℝ) (a κ : ℝ)
    (x : X d), Integrable w → (∀ y, 0 ≤ w y) → 0 < a → a ≤ 4 → 0 ≤ κ →
    (∀ y, ‖x - y‖ < r → w y ≤ κ) → pot a w x ≤ 4 * (κ + C * ∫ y, w y) := by
  obtain ⟨C, hC, h⟩ := p_off d hr
  refine ⟨C, hC, fun w a κ x hw h0 ha ha4 hκ hloc => ?_⟩
  have hI : 0 ≤ ∫ y, w y := integral_nonneg h0
  have h1 : ∀ u, 0 < u → u ≤ 4 → P u w x ≤ κ + C * ∫ y, w y := fun u hu hu4 => by
    have h2 : κ + C * ∫ y, w y = ∫ y : X d, (p u (x - y) * κ + C * w y) := by
      rw [integral_add ((cont_integrable (p_sub_continuous x hu)).mul_const _) (hw.const_mul _),
        integral_mul_const, p_integral x hu, one_mul, integral_const_mul]
    rw [h2]
    refine integral_mono (integrable_p_mul hw x hu)
      (((cont_integrable (p_sub_continuous x hu)).mul_const _).add (hw.const_mul _)) fun y => ?_
    have hp := (p_pos (x - y) hu).le
    have hwy := h0 y
    rcases lt_or_ge ‖x - y‖ r with hy | hy
    · have := mul_le_mul_of_nonneg_left (hloc y hy) hp
      have h3 : 0 ≤ C * w y := by positivity
      simp only; linarith
    · have := mul_le_mul_of_nonneg_right (h _ u hu hu4 hy) hwy
      have h3 : 0 ≤ p u (x - y) * κ := by positivity
      simp only; linarith
  have hii : IntervalIntegrable (fun u : ℝ => P (max u a) w x) volume a 4 :=
    (P_max_slice hw ha x).intervalIntegrable a 4
  have h2 := intervalIntegral.integral_mono_on ha4 hii
    (intervalIntegrable_const (c := κ + C * ∫ y, w y)) fun u hu => by
      exact h1 _ (lt_max_of_lt_right ha) (max_le hu.2 ha4)
  refine h2.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : 0 ≤ κ + C * ∫ y, w y := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) this

/-- Lower bound of one dyadic block of the potential. -/
lemma pot_block {d : ℕ} {w : X d → ℝ} (hw : Integrable w) (h0 : ∀ y, 0 ≤ w y) {a s : ℝ}
    (ha : 0 < a) (has : a ≤ s) (x : X d) :
    s * P s w x ≤ √2 ^ d * ∫ u in s..(2 * s), P (max u a) w x := by
  have hs := ha.trans_le has
  rw [← intervalIntegral.integral_const_mul]
  have hii : IntervalIntegrable (fun u : ℝ => √2 ^ d * P (max u a) w x) volume s (2 * s) :=
    (continuous_const.mul (P_max_slice hw ha x)).intervalIntegrable s (2 * s)
  have h1 := intervalIntegral.integral_mono_on (by linarith : s ≤ 2 * s)
    (intervalIntegrable_const (c := P s w x)) hii fun u hu => by
      have hu0 : 0 < u := hs.trans_le hu.1
      rw [max_eq_left (has.trans hu.1), ← P_const_mul]
      unfold P
      refine integral_mono (integrable_p_mul hw x hs)
        (integrable_p_mul (hw.const_mul _) x hu0) fun y => ?_
      have h2 := p_time (x - y) hs hu.1
      have h3 : √(u / s) ^ d ≤ √2 ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt ((div_le_iff₀ hs).mpr hu.2)) _
      have h4 := (p_pos (x - y) hu0).le
      have h5 := h2.trans (mul_le_mul_of_nonneg_right h3 h4)
      calc p s (x - y) * w y ≤ √2 ^ d * p u (x - y) * w y := mul_le_mul_of_nonneg_right h5 (h0 y)
        _ = _ := by ring
  refine le_trans (le_of_eq ?_) h1
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Interface between the dyadic estimates and the comparison argument -/

noncomputable def th : ℝ := √(1 / 2)

lemma th_pos : 0 < th := Real.sqrt_pos.mpr (by norm_num)
lemma th_sq : th ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
lemma th_lt : th < 3 / 4 := by nlinarith [th_sq, th_pos]
lemma th_pow_sq (J : ℕ) : (th ^ J) ^ 2 = (1 / 2) ^ J := by rw [← pow_mul, mul_comm, pow_mul, th_sq]
lemma th_pow_pos (J : ℕ) : 0 < th ^ J := pow_pos th_pos J
lemma th_pow_le (J : ℕ) : th ^ J ≤ 1 := pow_le_one₀ th_pos.le (by linarith [th_lt])
lemma th_tendsto : Tendsto (fun J => th ^ J) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one th_pos.le (by linarith [th_lt])

/-- `P t F - F = O(t)` uniformly near `x`. -/
def Good {d : ℕ} (F : X d → ℝ) (x : X d) : Prop :=
  ∃ r > 0, ∃ C, ∀ y, ‖x - y‖ < r → ∀ t, 0 < t → t ≤ 1 → |P t F y - F y| ≤ C * t

lemma Good.eventually {d : ℕ} {F : X d → ℝ} {x : X d} (h : Good F x) : ∀ᶠ y in 𝓝 x, Good F y := by
  obtain ⟨r, hr, C, hC⟩ := h
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  refine ⟨r / 2, half_pos hr, C, fun z hz => hC z ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  linarith [norm_sub_le_norm_sub_add_norm_sub x y z]

lemma Good.continuousAt {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {x : X d} (h : Good F x) :
    ContinuousAt F x := by
  obtain ⟨r, hr, C, hC⟩ := h
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  have ht : 0 < min 1 (ε / (2 * (|C| + 1))) := lt_min one_pos (by positivity)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, P (min 1 (ε / (2 * (|C| + 1)))) F,
    (P_continuous hF ht).continuousAt, fun y hy => hεu ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  have h1 := hC y hy _ ht (min_le_left _ _)
  have h2 := min_le_right (1 : ℝ) (ε / (2 * (|C| + 1)))
  rw [le_div_iff₀ (by positivity)] at h2
  rw [Real.dist_eq, abs_sub_comm]
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) ht.le
  nlinarith [abs_nonneg C]

/-- Transfer of the pointwise heat inequality to a function touching from above. -/
lemma sub_of_ge {d : ℕ} {f g : X d → ℝ} (hf : Integrable f) (hg : Integrable g) {y : X d}
    (hge : ∀ᶠ z in 𝓝 y, f z ≤ g z) (heq : g y = f y) {E0 : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), -E0 * s ≤ P s f y - f y) :
    ∀ E' > E0, ∀ᶠ s in 𝓝[>] (0 : ℝ), -E' * s ≤ P s g y - g y := by
  intro E' hE'
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hge
  obtain ⟨C, hC, hloc⟩ := P_loc (d := d) hr
  set A : ℝ := ∫ z, |f z - g z| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun z => abs_nonneg _
  have hδ : 0 < min 1 ((E' - E0) / (C * A + 1)) := lt_min one_pos (div_pos (by linarith) (by positivity))
  filter_upwards [h, Ioo_mem_nhdsGT hδ] with s hs hsI
  have hs0 : 0 < s := hsI.1
  have h1 := hloc (fun z => f z - g z) y s (hf.sub hg) hs0 (hsI.2.le.trans (min_le_left _ _))
    fun z hz => by
      have := hball (show dist z y < r by rwa [dist_comm, dist_eq_norm])
      linarith
  rw [P_sub hf hg y hs0] at h1
  have h2 := hsI.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 := mul_lt_mul_of_pos_left h2 hs0
  nlinarith

/-- Everything the comparison argument needs to know about the dyadic potentials `S J`. -/
structure Pkg {d : ℕ} (F : X d → ℝ) (Cc : ℝ) (S : ℕ → X d → ℝ) (ε : ℕ → ℝ) : Prop where
  Cc_pos : 0 < Cc
  cont : ∀ J, Continuous (S J)
  nonneg : ∀ J x, 0 ≤ S J x
  eps : Tendsto ε atTop (𝓝 0)
  eps_nonneg : ∀ J, 0 ≤ ε J
  super : ∀ J s x, 0 < s → P s (S J) x ≤ S J x + ε J * s
  small : ∀ x, Good F x → Tendsto (fun J => S J x) atTop (𝓝 0)
  osc : ∀ (J : ℕ) (η t : ℝ) (x h : X d), 0 < η → (1 / 2) ^ J ≤ t → ‖h‖ ≤ 2 * th ^ J →
    |P t F (x + h) - P t F x| ≤ Cc * (th ^ J + η + (S J x + ε J * t) / η)
  near : ∀ (J : ℕ) (η M : ℝ) (x : X d), 0 < η →
    (∀ y, ‖y - x‖ < th ^ J / 4 → ContinuousAt F y) → (∀ y, ‖y - x‖ < th ^ J / 4 → |F y| ≤ M) →
    |F x - P ((1 / 2) ^ J) F x| ≤ Cc * (th ^ J + η + S J x / η)

/-- `Pkg.near` at distance at least `th ^ J / 2` from the bad set. -/
lemma Pkg.near' {d : ℕ} {F : X d → ℝ} {Cc : ℝ} {S : ℕ → X d → ℝ} {ε : ℕ → ℝ}
    (pk : Pkg F Cc S ε) (hF : Integrable F) {W : Set (X d)}
    (hU : ∀ x ∉ W, Good F x) (J : ℕ) {η : ℝ} (hη : 0 < η) {x : X d}
    (hx : th ^ J / 2 ≤ Metric.infDist x W) :
    |F x - P ((1 / 2) ^ J) F x| ≤ Cc * (th ^ J + η + S J x / η) := by
  have hJ := th_pow_pos J
  have hout : ∀ y, ‖y - x‖ ≤ th ^ J / 4 → y ∉ W := fun y hy hyW => by
    have h1 := Metric.infDist_le_dist_of_mem (x := x) hyW
    rw [dist_comm, dist_eq_norm] at h1
    linarith
  obtain ⟨M, hM⟩ := (Metric.isClosed_closedBall (x := x) (ε := th ^ J / 4)).isCompact.exists_bound_of_continuousOn
    (f := F) fun y hy => ((hU y (hout y (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy))).continuousAt
      hF).continuousWithinAt
  exact pk.near J η M x hη (fun y hy => (hU y (hout y hy.le)).continuousAt hF) fun y hy =>
    hM y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.le)

/-- A nearest point of the bad set. -/
lemma exists_near {d : ℕ} {W : Set (X d)} (hW : IsClosed W) (hne : W.Nonempty) (x : X d) :
    ∃ y ∈ W, ‖x - y‖ = Metric.infDist x W := by
  obtain ⟨y, hy, h⟩ := hW.isCompact.exists_infDist_eq_dist hne x
  exact ⟨y, hy, by rw [h, dist_eq_norm]⟩

/-! ### Dyadic estimates -/

noncomputable def Dd {d : ℕ} (F : X d → ℝ) (i : ℕ) (y : X d) : ℝ := F y - P ((1 / 2) ^ i) F y

noncomputable def ww {d : ℕ} (F : X d → ℝ) (J : ℕ) (y : X d) : ℝ :=
  ∑ i ∈ Finset.range (J + 1), th ^ (J - i) * (2 ^ i * Dd F i y ^ 2)

noncomputable def SS {d : ℕ} (F : X d → ℝ) (J : ℕ) : X d → ℝ := pot (2 * (1 / 2) ^ J) (ww F J)

lemma hpow (i : ℕ) : (0 : ℝ) < (1 / 2) ^ i := by positivity

lemma memLp_integrable {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) : Integrable F :=
  hF.integrable (by norm_num)

lemma Dd_memLp {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) (i : ℕ) :
    MemLp (Dd F i) 2 volume :=
  hF.sub ((P_continuous (memLp_integrable hF) (hpow i)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

lemma Dd_sq_int {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) (i : ℕ) :
    Integrable fun y => Dd F i y ^ 2 := (Dd_memLp hF i).integrable_sq

lemma ww_int {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) (J : ℕ) : Integrable (ww F J) :=
  integrable_finsetSum _ fun i _ => ((Dd_sq_int hF i).const_mul _).const_mul _

lemma ww_term_nonneg {d : ℕ} (F : X d → ℝ) (J i : ℕ) (y : X d) :
    0 ≤ th ^ (J - i) * (2 ^ i * Dd F i y ^ 2) := by
  have := th_pos
  positivity

lemma ww_nonneg {d : ℕ} (F : X d → ℝ) (J : ℕ) (y : X d) : 0 ≤ ww F J y :=
  Finset.sum_nonneg fun i _ => ww_term_nonneg F J i y

lemma ww_ge {d : ℕ} (F : X d → ℝ) {J i : ℕ} (hi : i ∈ Finset.range (J + 1)) (y : X d) :
    th ^ (J - i) * (2 ^ i * Dd F i y ^ 2) ≤ ww F J y :=
  Finset.single_le_sum (f := fun i => th ^ (J - i) * (2 ^ i * Dd F i y ^ 2))
    (fun i _ => ww_term_nonneg F J i y) hi

/-- Discounted sums of a null sequence tend to zero. -/
lemma conv_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun J => ∑ i ∈ Finset.range (J + 1), th ^ (J - i) * a i) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto a ha).exists_norm_le
  have hM' : ∀ n, |a n| ≤ M := fun n => hM _ ⟨n, rfl⟩
  have hsum : Summable fun k : ℕ => th ^ k * M :=
    (summable_geometric_of_lt_one th_pos.le (by linarith [th_lt])).mul_right M
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (J k : ℕ) => if k ∈ Finset.range (J + 1) then th ^ k * a (J - k) else 0)
    (g := fun _ => (0 : ℝ)) hsum (fun k => by
      have h1 : Tendsto (fun J => th ^ k * a (J - k)) atTop (𝓝 0) := by
        simpa using (ha.comp (tendsto_sub_atTop_nat k)).const_mul (th ^ k)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop k] with J hJ
      rw [if_pos (Finset.mem_range.mpr (by omega))]) (Eventually.of_forall fun J k => by
      have h2 := th_pow_pos k
      have h3 := (abs_nonneg _).trans (hM' 0)
      split_ifs
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2]
        exact mul_le_mul_of_nonneg_left (hM' _) h2.le
      · rw [norm_zero]; positivity)
  rw [tsum_zero] at h
  refine h.congr fun J => ?_
  rw [tsum_eq_sum (s := Finset.range (J + 1)) fun k hk => if_neg hk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ J := by have := Finset.mem_range.mp hk; omega
  rw [if_pos (Finset.mem_range.mpr (by omega))]
  congr 2 <;> congr 1 <;> omega

lemma ww_integral_tendsto {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume)
    (h2 : Tendsto (fun t => (∫ x, (P t F x - F x) ^ 2) / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun J => ∫ y, ww F J y) atTop (𝓝 0) := by
  have h3 : Tendsto (fun i : ℕ => ((1 / 2 : ℝ)) ^ i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall hpow⟩
  refine (conv_tendsto (h2.comp h3)).congr fun J => ?_
  unfold ww
  rw [integral_finsetSum _ fun i _ => ((Dd_sq_int hF i).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have e : ∀ x, (P ((1 / 2) ^ i) F x - F x) ^ 2 = Dd F i x ^ 2 := fun x => by unfold Dd; ring
  simp only [Function.comp, e]
  rw [div_eq_mul_inv, ← inv_pow, mul_comm]; norm_num

lemma SS_tendsto {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume)
    (h2 : Tendsto (fun t => (∫ x, (P t F x - F x) ^ 2) / t) (𝓝[>] 0) (𝓝 0)) {x : X d}
    (hx : Good F x) : Tendsto (fun J => SS F J x) atTop (𝓝 0) := by
  obtain ⟨r, hr, C, hC⟩ := hx
  obtain ⟨C', hC', hs⟩ := pot_small d hr
  have ha : Tendsto (fun i : ℕ => C ^ 2 * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (C ^ 2)
  have hlim := (((conv_tendsto ha).add ((ww_integral_tendsto hF h2).const_mul C')).const_mul 4)
  simp only [mul_zero, add_zero] at hlim
  have ha4 : ∀ J : ℕ, 2 * (1 / 2 : ℝ) ^ J ≤ 4 := fun J => by
    have : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun J => pot_nonneg (ww_nonneg F J) (by positivity) (ha4 J) x) fun J => ?_
  refine hs (ww F J) _ _ x (ww_int hF J) (ww_nonneg F J) (by positivity) (ha4 J)
    (Finset.sum_nonneg fun i _ => by have := th_pos; positivity) fun y hy => ?_
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg th_pos.le _)
  have h3 := hC y hy _ (hpow i) (pow_le_one₀ (by norm_num) (by norm_num))
  have h4 : Dd F i y ^ 2 ≤ (C * (1 / 2) ^ i) ^ 2 := by
    rw [← sq_abs, show |Dd F i y| = |P ((1 / 2) ^ i) F y - F y| from abs_sub_comm _ _]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  calc 2 ^ i * Dd F i y ^ 2 ≤ 2 ^ i * (C * (1 / 2) ^ i) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = C ^ 2 * (1 / 2) ^ i * (2 * (1 / 2)) ^ i := by rw [mul_pow (2 : ℝ)]; ring
    _ = _ := by norm_num

lemma tele {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∫ u in (2 * (1 / 2) ^ i : ℝ)..(2 * (2 * (1 / 2) ^ i)), f u
      = ∫ u in (2 * (1 / 2) ^ n : ℝ)..4, f u := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm,
      show (2 * (2 * (1 / 2) ^ (n + 1)) : ℝ) = 2 * (1 / 2) ^ n by rw [pow_succ]; ring]
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)

/-- The potential controls the discounted sum of the averaged squares. -/
lemma SS_lower {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) (J : ℕ) (x : X d) :
    ∑ i ∈ Finset.range (J + 1), th ^ (J - i) * P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x
      ≤ √2 ^ d * SS F J x := by
  have ha : (0 : ℝ) < 2 * (1 / 2) ^ J := by positivity
  unfold SS pot
  rw [← tele (P_max_slice (ww_int hF J) ha x) J, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiJ : i ≤ J := by have := Finset.mem_range.mp hi; omega
  have hs : (0 : ℝ) < 2 * (1 / 2) ^ i := by positivity
  refine le_trans ?_ (pot_block (ww_int hF J) (ww_nonneg F J) ha
    (by have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hiJ
        linarith) x)
  have h1 := P_mono (((Dd_sq_int hF i).const_mul (2 ^ i)).const_mul (th ^ (J - i))) (ww_int hF J)
    (ww_ge F hi) x hs
  rw [P_const_mul, P_const_mul] at h1
  have h3 : 0 ≤ th ^ (J - i) * P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x :=
    mul_nonneg (pow_nonneg th_pos.le _) (P_nonneg (fun y => sq_nonneg _) x hs)
  have h4 : (2 * (1 / 2) ^ i : ℝ) * (th ^ (J - i) *
      (2 ^ i * P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x))
      = 2 * (th ^ (J - i) * P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x) := by
    have : ((1 / 2) ^ i * 2 ^ i : ℝ) = 1 := by rw [← mul_pow]; norm_num
    calc _ = 2 * (th ^ (J - i) * P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x)
          * ((1 / 2) ^ i * 2 ^ i : ℝ) := by ring
      _ = _ := by rw [this, mul_one]
  have h5 := mul_le_mul_of_nonneg_left h1 hs.le
  linarith

/-! ### Oscillation of `P t F` at scale `√t` -/

lemma P_grad (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (f : X d → ℝ) (x h : X d) (t : ℝ), Integrable f → 0 < t →
    ‖h‖ ^ 2 ≤ 4 * t →
    |P t f (x + h) - P t f x| ≤ C * (‖h‖ / √t) * P (2 * t) (fun y => |f y|) x := by
  obtain ⟨C, hC, hg⟩ := p_grad d
  refine ⟨C, hC, fun f x h t hf ht hh => ?_⟩
  unfold P
  rw [← integral_sub (integrable_p_mul hf _ ht) (integrable_p_mul hf _ ht), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrable_p_mul hf _ ht).sub (integrable_p_mul hf _ ht)).abs
    ((integrable_p_mul hf.abs x (by positivity)).const_mul _) fun y => ?_)
  have h1 := hg (x - y) h t ht hh
  rw [show x - y + h = x + h - y by abel] at h1
  simp only
  rw [← sub_mul, abs_mul]
  calc _ ≤ C * (‖h‖ / √t) * p (2 * t) (x - y) * |f y| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = _ := by ring

/-- Telescoping over dyadic times. -/
lemma tele_P {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) (J : ℕ) (x : X d) :
    P ((1 / 2) ^ J) F x
      = P 2 F x + ∑ i ∈ Finset.range (J + 1), P ((1 / 2) ^ i) (Dd F i) x := by
  have hi := memLp_integrable hF
  have e : ∀ i : ℕ, P ((1 / 2) ^ i) (Dd F i) x = P ((1 / 2) ^ i) F x - P (2 * (1 / 2) ^ i) F x :=
    fun i => by
      unfold Dd
      rw [P_sub hi (cont_integrable (P_continuous hi (hpow i))) x (hpow i),
        P_P hi x (hpow i) (hpow i), two_mul]
  induction J with
  | zero => rw [Finset.sum_range_one, e]; norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, e,
      show (2 * (1 / 2) ^ (J + 1) : ℝ) = (1 / 2) ^ J by rw [pow_succ]; ring]
    ring

lemma th_geom (J : ℕ) : ∑ i ∈ Finset.range (J + 1), th ^ (J - i) ≤ 4 := by
  have h1 : ∑ i ∈ Finset.range (J + 1), th ^ (J - i) = ∑ i ∈ Finset.range (J + 1), th ^ i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    congr 1; omega
  rw [h1]
  have h2 := (summable_geometric_of_lt_one th_pos.le (by linarith [th_lt])).sum_le_tsum
    (Finset.range (J + 1)) fun i _ => (th_pow_pos i).le
  rw [tsum_geometric_of_lt_one th_pos.le (by linarith [th_lt])] at h2
  refine h2.trans ?_
  rw [inv_le_comm₀ (by linarith [th_lt]) (by norm_num)]
  linarith [th_lt]

/-- `|f| ≤ η + f² / η` after averaging. -/
lemma P_abs_le {d : ℕ} {f : X d → ℝ} (hf : MemLp f 2 volume) (x : X d) {t η : ℝ} (ht : 0 < t)
    (hη : 0 < η) : P t (fun y => |f y|) x ≤ η + P t (fun y => f y ^ 2) x / η := by
  have hi := memLp_integrable hf
  have h1 : ∀ y, |f y| ≤ η + η⁻¹ * f y ^ 2 := fun y => by
    have h2 : 0 ≤ η⁻¹ * (|f y| - η) ^ 2 := by positivity
    have h3 : η⁻¹ * (|f y| - η) ^ 2 = η⁻¹ * f y ^ 2 - 2 * |f y| * (η⁻¹ * η) + η * (η⁻¹ * η) := by
      rw [← sq_abs (f y)]; ring
    rw [h3, inv_mul_cancel₀ hη.ne'] at h2
    linarith [abs_nonneg (f y)]
  have h4 := P_mono hi.abs ((integrable_const η).add (hf.integrable_sq.const_mul η⁻¹)) h1 x ht
  refine h4.trans (le_of_eq ?_)
  have := P_add (integrable_const η) (hf.integrable_sq.const_mul η⁻¹) x ht
  rw [P_const _ x ht, P_const_mul] at this
  rw [div_eq_inv_mul]; exact this

lemma osc0 {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (η : ℝ) (x h : X d), 0 < η → ‖h‖ ≤ 2 * th ^ J →
      |P ((1 / 2) ^ J) F (x + h) - P ((1 / 2) ^ J) F x| ≤ C * (th ^ J + η + SS F J x / η) := by
  have hi := memLp_integrable hF
  obtain ⟨C, hC, hg⟩ := P_grad d
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (P_continuous hi.abs (by norm_num : (0 : ℝ) < 2 * 2)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 trivial)
  refine ⟨2 * C * (B + 4 + √2 ^ d), by positivity, fun J η x h hη hh => ?_⟩
  have hJ := th_pow_pos J
  have hh2 : ‖h‖ ^ 2 ≤ 4 * (1 / 2) ^ J := by
    rw [← th_pow_sq]
    calc ‖h‖ ^ 2 ≤ (2 * th ^ J) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = _ := by ring
  have hS : 0 ≤ SS F J x := pot_nonneg (ww_nonneg F J) (by positivity) (by
    have : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) x
  have a0 : |P 2 F (x + h) - P 2 F x| ≤ 2 * C * B * th ^ J := by
    have hJ1 : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (hg F x h 2 hi (by norm_num) (by linarith)).trans ?_
    have h1 := hB x trivial
    have h2 : ‖h‖ / √2 ≤ 2 * th ^ J := (div_le_self (norm_nonneg _)
      (Real.one_le_sqrt.mpr (by norm_num))).trans hh
    calc _ ≤ C * (2 * th ^ J) * B := mul_le_mul (mul_le_mul_of_nonneg_left h2 hC.le)
          ((le_abs_self _).trans h1) (P_nonneg (fun y => abs_nonneg _) x (by norm_num))
          (by positivity)
      _ = _ := by ring
  have ai : ∀ i ∈ Finset.range (J + 1),
      |P ((1 / 2) ^ i) (Dd F i) (x + h) - P ((1 / 2) ^ i) (Dd F i) x| ≤
        2 * C * (η * th ^ (J - i) + η⁻¹ * (th ^ (J - i) *
          P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x)) := by
    intro i hiJ
    have hiJ' : i ≤ J := by have := Finset.mem_range.mp hiJ; omega
    have h1 := hg (Dd F i) x h ((1 / 2) ^ i) (memLp_integrable (Dd_memLp hF i)) (hpow i)
      (hh2.trans (by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hiJ'
        linarith))
    have h2 := P_abs_le (Dd_memLp hF i) x (by positivity : (0 : ℝ) < 2 * (1 / 2) ^ i) hη
    have h3 : √((1 / 2 : ℝ) ^ i) = th ^ i := by
      rw [← th_pow_sq, Real.sqrt_sq (th_pow_pos i).le]
    have h4 : ‖h‖ / √((1 / 2 : ℝ) ^ i) ≤ 2 * th ^ (J - i) := by
      rw [h3, div_le_iff₀ (th_pow_pos i), mul_assoc, ← pow_add, Nat.sub_add_cancel hiJ']
      exact hh
    refine h1.trans ?_
    have h5 := (th_pow_pos (J - i)).le
    calc _ ≤ C * (2 * th ^ (J - i)) * (η + P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x / η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le) h2
            (P_nonneg (fun y => abs_nonneg _) x (by positivity)) (by positivity)
      _ = _ := by rw [div_eq_inv_mul]; ring
  rw [tele_P hF J (x + h), tele_P hF J x, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add a0 ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum ai))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have b1 := mul_le_mul_of_nonneg_left (th_geom J) hη.le
  have b2 := mul_le_mul_of_nonneg_left (SS_lower hF J x) (inv_pos.mpr hη).le
  have b3 : 0 ≤ η⁻¹ * SS F J x := by positivity
  have b4 : (0 : ℝ) ≤ √2 ^ d := by positivity
  rw [div_eq_inv_mul (SS F J x) η]
  have b5 : 2 * C * B * th ^ J + 2 * C * (η * ∑ i ∈ Finset.range (J + 1), th ^ (J - i) +
      η⁻¹ * ∑ i ∈ Finset.range (J + 1), th ^ (J - i) *
        P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x)
      ≤ 2 * C * (B * th ^ J + η * 4 + √2 ^ d * (η⁻¹ * SS F J x)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity : 0 ≤ 2 * C)
    linarith
  refine b5.trans ?_
  rw [mul_assoc (2 * C)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg hB0 hη.le, mul_nonneg hB0 b3, mul_nonneg b4 hJ.le, mul_nonneg b4 hη.le]

/-! ### `F` versus `P t F` away from the bad set -/

lemma P_shift {d : ℕ} (f : X d → ℝ) (x h : X d) (s : ℝ) :
    P s f (x + h) = P s (fun y => f (y + h)) x := by
  unfold P
  rw [← integral_add_right_eq_self (fun y : X d => p s (x + h - y) * f y) h]
  simp only [add_sub_add_right_eq_sub]

/-- The oscillation estimate for later times. -/
lemma osc1 {d : ℕ} {F S : X d → ℝ} (hF : Integrable F) (hS : Continuous S) {C m η τ ε : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hSs : ∀ s, 0 < s → ∀ x, P s S x ≤ S x + ε * s) {h : X d}
    (h0 : ∀ x, |P τ F (x + h) - P τ F x| ≤ C * (m + η + S x / η)) {t : ℝ} (ht : τ ≤ t) (x : X d) :
    |P t F (x + h) - P t F x| ≤ C * (m + η + (S x + ε * t) / η) := by
  have htp := hτ.trans_le ht
  rcases ht.eq_or_lt with rfl | hlt
  · refine (h0 x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have : S x / η ≤ (S x + ε * τ) / η :=
      div_le_div_of_nonneg_right (by have := mul_nonneg hε hτ.le; linarith) hη.le
    linarith
  · have hs : 0 < t - τ := sub_pos.mpr hlt
    have e : ∀ z, P t F z = P (t - τ) (P τ F) z := fun z => by
      rw [P_P hF z hs hτ, sub_add_cancel]
    have hG : Continuous (P τ F) := P_continuous hF hτ
    have hG' : Continuous fun y => P τ F (y + h) := hG.comp (by fun_prop)
    rw [e, e, P_shift, ← P_sub (cont_integrable hG') (cont_integrable hG) x hs]
    refine (abs_P_le x hs).trans ?_
    have hSi := cont_integrable hS
    have h2 := P_mono (g := fun y => C * (m + η) + C * η⁻¹ * S y)
      (cont_integrable (hG'.sub hG)).abs
      ((integrable_const _).add (hSi.const_mul _)) (fun y => (h0 y).trans (le_of_eq (by
        rw [div_eq_inv_mul]; ring))) x hs
    refine h2.trans ?_
    rw [P_add (integrable_const _) (hSi.const_mul _) x hs, P_const _ x hs, P_const_mul]
    have h3 : P (t - τ) S x ≤ S x + ε * t := (hSs _ hs x).trans (by
      have := mul_le_mul_of_nonneg_left (by linarith : t - τ ≤ t) hε
      linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * η⁻¹)
    rw [div_eq_inv_mul]
    linarith

lemma ball_kernel {d : ℕ} (J : ℕ) (z : X d) (hz : ‖z‖ ≤ th ^ J / 4) :
    (1 / (th ^ J / 4)) ^ d ≤ (8 * rexp π) ^ d * p (2 * (1 / 2) ^ J) z := by
  have hJ := th_pow_pos J
  have h2t : (0 : ℝ) < 2 * (1 / 2) ^ J := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p_lower z h2t) (by positivity))
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h1 : √(1 / (2 * (1 / 2) ^ J)) = th / th ^ J := by
    rw [← th_pow_sq, ← one_div_mul_one_div, Real.sqrt_mul (by norm_num), ← one_div_pow,
      Real.sqrt_sq (by positivity)]
    change th * (1 / th ^ J) = _
    ring
  have h2 : rexp (-π) ≤ rexp (-π * ‖z‖ ^ 2 / (2 * (1 / 2) ^ J)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [le_div_iff₀ h2t, neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    rw [← th_pow_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith
  have h3 : 1 / 2 ≤ th := by nlinarith [th_sq, th_pos]
  rw [h1]
  calc 1 / (th ^ J / 4) = 8 * (1 / 2) * (rexp π * rexp (-π)) / th ^ J := by
        rw [← Real.exp_add]; simp; ring
    _ ≤ 8 * th * (rexp π * rexp (-π * ‖z‖ ^ 2 / (2 * (1 / 2) ^ J))) / th ^ J := by gcongr
    _ = _ := by ring

lemma heat_abs_eventually {d : ℕ} {F : X d → ℝ} {b : ℝ} {y : X d}
    (h1 : Tendsto (fun t => (P t F y - F y) / t) (𝓝[>] 0) (𝓝 b)) {E : ℝ} (hE : |b| < E) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), |P s F y - F y| ≤ E * s := by
  filter_upwards [h1.abs.eventually (gt_mem_nhds hE), self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0 : ℝ) < s := hs0
  rw [abs_div, abs_of_pos hs0', div_lt_iff₀ hs0'] at hs
  exact hs.le

lemma near1 {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) {b : ℝ}
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b)) : ∃ C : ℝ, 0 < C ∧
    ∀ (σ : ℝ) (J : ℕ) (η M : ℝ) (x : X d), |σ| = 1 → 0 < η →
      (∀ y, ‖y - x‖ < th ^ J / 4 → ContinuousAt F y) → (∀ y, ‖y - x‖ < th ^ J / 4 → |F y| ≤ M) →
      σ * (F x - P ((1 / 2) ^ J) F x) ≤ C * (th ^ J + η + SS F J x / η) := by
  have hi := memLp_integrable hF
  obtain ⟨CL, hCL, hLB⟩ := LB d
  obtain ⟨C0, hC0, hosc⟩ := osc0 hF
  set K : ℝ := (8 * rexp π) ^ d with hK
  have hK0 : 0 < K := by positivity
  refine ⟨CL * (K * (1 + √2 ^ d + C0) + |b|), by positivity, fun σ J η M x hσ hη hc hM => ?_⟩
  have hJ := th_pow_pos J
  have hJ1 := th_pow_le J
  set r : ℝ := th ^ J / 4 with hr
  have hr0 : 0 < r := by positivity
  set c : ℝ := P ((1 / 2) ^ J) F x with hcdef
  set f : X d → ℝ := fun y => σ * (F y - c) with hf
  have hfi : Integrable f := (hi.sub (integrable_const _)).const_mul σ
  set g : X d → ℝ := Set.indicator {y | ‖y - x‖ < r} (fun y => max (f y) 0) with hg
  have hopen : IsOpen {y : X d | ‖y - x‖ < r} := isOpen_lt (by fun_prop) continuous_const
  have hgi : Integrable g := hfi.pos_part.indicator hopen.measurableSet
  have hgin : ∀ y, ‖y - x‖ < r → g y = max (f y) 0 := fun y hy =>
    Set.indicator_of_mem (s := {y : X d | ‖y - x‖ < r}) hy _
  have hgout : ∀ y, ¬ ‖y - x‖ < r → g y = 0 := fun y hy =>
    Set.indicator_of_notMem (s := {y : X d | ‖y - x‖ < r}) hy _
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hnear : ∀ y, ‖y - x‖ < r → ∀ᶠ z in 𝓝 y, g z = max (f z) 0 := fun y hy =>
    (hopen.eventually_mem hy).mono fun z hz => hgin z hz
  have habs : ∀ y, |f y| = |F y - c| := fun y => by rw [hf]; simp only [abs_mul, hσ, one_mul]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (by simpa using hr0))
  have hS : 0 ≤ SS F J x := pot_nonneg (ww_nonneg F J) (by positivity) (by
    have : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) x
  have hLBx := hLB x r |b| (M + |c|) g hr0 (by linarith) (abs_nonneg _) hgi hg0 (fun y => by
      by_cases hy : ‖y - x‖ < r
      · rw [hgin y hy]
        refine max_le ((le_abs_self _).trans ?_) (by positivity)
        rw [habs]
        exact (abs_sub _ _).trans (by linarith [hM y hy])
      · rw [hgout y hy]; positivity) (fun y hy => by
      have h2 : ContinuousAt (fun z => max (f z) 0) y :=
        ((continuousAt_const.mul ((hc y hy).sub continuousAt_const))).max continuousAt_const
      exact h2.congr ((hnear y hy).mono fun z hz => hz.symm)) (fun y hy hpos E' hE' => by
      have hfy : g y = f y := by
        rw [hgin y hy] at hpos ⊢
        rcases lt_max_iff.mp hpos with h | h
        · exact max_eq_left h.le
        · exact absurd h (lt_irrefl _)
      refine (sub_of_ge hfi hgi ((hnear y hy).mono fun z hz => hz ▸ le_max_left _ _) hfy
        (E0 := (|b| + E') / 2) ?_ E' (by linarith)).frequently
      filter_upwards [heat_abs_eventually (h1 y) (by linarith : |b| < (|b| + E') / 2),
        self_mem_nhdsWithin] with s hs hs0
      have e : P s f y - f y = σ * (P s F y - F y) := by
        rw [hf, P_const_mul, P_sub hi (integrable_const _) y hs0, P_const _ y hs0]; ring
      have h3 : |σ * (P s F y - F y)| ≤ (|b| + E') / 2 * s := by rw [abs_mul, hσ, one_mul]; exact hs
      rw [e]
      linarith [neg_abs_le (σ * (P s F y - F y))])
  have h2t : (0 : ℝ) < 2 * (1 / 2) ^ J := by positivity
  set m2 : ℝ := C0 * (th ^ J + η + SS F J x / η) with hm2
  have hDi := (memLp_integrable (Dd_memLp hF J)).abs
  have hint : (1 / r) ^ d * ∫ y, g y ≤ K * (P (2 * (1 / 2) ^ J) (fun y => |Dd F J y|) x + m2) := by
    have e : K * (P (2 * (1 / 2) ^ J) (fun y => |Dd F J y|) x + m2)
        = ∫ y, K * (p (2 * (1 / 2) ^ J) (x - y) * (|Dd F J y| + m2)) := by
      rw [integral_const_mul]
      congr 1
      have := P_add hDi (integrable_const m2) x h2t
      rw [P_const _ x h2t] at this
      exact this.symm
    rw [e, ← integral_const_mul]
    refine integral_mono (hgi.const_mul _)
      ((integrable_p_mul (hDi.add (integrable_const m2)) x h2t).const_mul _) fun y => ?_
    have hp := (p_pos (x - y) h2t).le
    have hm20 : 0 ≤ m2 := by positivity
    simp only
    by_cases hy : ‖y - x‖ < r
    · have h3 : g y ≤ |Dd F J y| + m2 := by
        rw [hgin y hy]
        refine max_le ((le_abs_self _).trans ?_) (by positivity)
        rw [habs]
        have h4 := hosc J η x (y - x) hη (hy.le.trans (by linarith))
        rw [add_sub_cancel] at h4
        calc |F y - c| = |(F y - P ((1 / 2) ^ J) F y) + (P ((1 / 2) ^ J) F y - c)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl h4)
      have h5 := ball_kernel J (x - y) (by rw [norm_sub_rev]; exact hy.le)
      calc (1 / r) ^ d * g y ≤ (K * p (2 * (1 / 2) ^ J) (x - y)) * (|Dd F J y| + m2) :=
            mul_le_mul h5 h3 (hg0 y) (by positivity)
        _ = _ := by ring
    · rw [hgout y hy, mul_zero]; positivity
  have h6 : P (2 * (1 / 2) ^ J) (fun y => |Dd F J y|) x ≤ η + √2 ^ d * (SS F J x / η) := by
    refine (P_abs_le (Dd_memLp hF J) x h2t hη).trans ?_
    have h7 := Finset.single_le_sum (f := fun i => th ^ (J - i) *
      P (2 * (1 / 2) ^ i) (fun y => Dd F i y ^ 2) x) (fun i _ => mul_nonneg (th_pow_pos _).le
        (P_nonneg (fun y => sq_nonneg _) x (by positivity))) (Finset.self_mem_range_succ J)
    simp only [Nat.sub_self, pow_zero, one_mul] at h7
    have h8 := div_le_div_of_nonneg_right (h7.trans (SS_lower hF J x)) hη.le
    rw [mul_div_assoc] at h8
    linarith
  have hgx : σ * (F x - c) ≤ g x := by
    rw [hgin x (by simpa using hr0)]; exact le_max_left _ _
  refine hgx.trans (hLBx.trans ?_)
  rw [mul_assoc CL]
  refine mul_le_mul_of_nonneg_left ?_ hCL.le
  have h9 : 0 ≤ SS F J x / η := by positivity
  have h10 : |b| * r ^ 2 ≤ |b| * (th ^ J + η + SS F J x / η) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have : r ^ 2 ≤ th ^ J := by rw [hr]; nlinarith
    linarith
  have h11 : P (2 * (1 / 2) ^ J) (fun y => |Dd F J y|) x + m2
      ≤ (1 + √2 ^ d + C0) * (th ^ J + η + SS F J x / η) := by
    have a1 : (0 : ℝ) ≤ √2 ^ d := by positivity
    have a2 := mul_nonneg a1 (add_nonneg hJ.le hη.le)
    rw [hm2]
    nlinarith
  have h12 := mul_le_mul_of_nonneg_left h11 hK0.le
  linarith

theorem pkg {d : ℕ} {F : X d → ℝ} (hF : MemLp F 2 volume) {b : ℝ}
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b))
    (h2 : Tendsto (fun t => (∫ x, (P t F x - F x) ^ 2) / t) (𝓝[>] 0) (𝓝 0)) :
    ∃ Cc S ε, Pkg F Cc S ε := by
  obtain ⟨C1, hC1, hnear⟩ := near1 hF h1
  obtain ⟨C0, hC0, hosc⟩ := osc0 hF
  obtain ⟨C2, hC2, hsup⟩ := pot_super d
  have ha : ∀ J : ℕ, (0 : ℝ) < 2 * (1 / 2) ^ J := fun J => by positivity
  have ha4 : ∀ J : ℕ, 2 * (1 / 2 : ℝ) ^ J ≤ 4 := fun J => by
    have : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hcont : ∀ J, Continuous (SS F J) := fun J => pot_continuous (ww_int hF J) (ha J)
  have hnn : ∀ J x, 0 ≤ SS F J x := fun J x => pot_nonneg (ww_nonneg F J) (ha J) (ha4 J) x
  have hε : ∀ J, 0 ≤ C2 * ∫ y, ww F J y := fun J =>
    mul_nonneg hC2.le (integral_nonneg (ww_nonneg F J))
  have hss : ∀ J s, 0 < s → ∀ x, P s (SS F J) x ≤ SS F J x + (C2 * ∫ y, ww F J y) * s :=
    fun J s hs x => hsup (ww F J) _ (ww_int hF J) (ww_nonneg F J) (ha J) (ha4 J) s hs x
  refine ⟨C0 + C1, SS F, fun J => C2 * ∫ y, ww F J y, by positivity, hcont, hnn, ?_, hε,
    fun J s x hs => hss J s hs x, fun x hx => SS_tendsto hF h2 hx, fun J η t x h hη ht hh => ?_,
    fun J η M x hη hc hM => ?_⟩
  · simpa using (ww_integral_tendsto hF h2).const_mul C2
  · have hJ := th_pow_pos J
    refine (osc1 (memLp_integrable hF) (hcont J) hC0 hη (hpow J) (hε J) (hss J)
      (fun x => hosc J η x h hη hh) ht x).trans ?_
    have h3 := hnn J x
    have h4 := mul_nonneg (hε J) ((hpow J).le.trans ht)
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hJ := th_pow_pos J
    have h3 := hnn J x
    have h4 := hnear 1 J η M x abs_one hη hc hM
    have h5 := hnear (-1) J η M x (by simp) hη hc hM
    have h6 : C1 * (th ^ J + η + SS F J x / η) ≤ (C0 + C1) * (th ^ J + η + SS F J x / η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [abs_le]
    constructor <;> linarith

/-! ### Upper bound near a bad point -/

/-- In the shell at distance about `th ^ J` from the bad set, `F` is controlled by the potential. -/
lemma overlap {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {Cc : ℝ} {S : ℕ → X d → ℝ} {ε : ℕ → ℝ}
    (pk : Pkg F Cc S ε) {W : Set (X d)} (hW : IsClosed W) (hU : ∀ x ∉ W, Good F x) {p0 : X d}
    (hp : p0 ∈ W) {r0 N C0 E0 r : ℝ}
    (hN : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ N * t)
    (hC0 : ∀ x ∈ W, ‖x - p0‖ < r0 → F x ≤ C0) (hE0 : ∀ J, ε J ≤ E0) (J : ℕ) (hr : r ≤ r0 / 4)
    (hJ : th ^ J ≤ r) {y : X d} (hy : ‖y - p0‖ < 2 * r) (h1 : th ^ J / 2 ≤ Metric.infDist y W)
    (h2 : Metric.infDist y W ≤ th ^ J) :
    F y ≤ (C0 + |N| + Cc * (4 + E0)) + 2 * Cc * S J y := by
  have hJ0 := th_pow_pos J
  have hJ1 := th_pow_le J
  obtain ⟨z, hz, hyz⟩ := exists_near hW ⟨p0, hp⟩ y
  have hτ : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hτ1 : ((1 : ℝ) / 2) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a1 := pk.near' hF hU J one_pos h1
  have a2 := pk.osc J 1 ((1 / 2) ^ J) y (z - y) one_pos le_rfl (by
    rw [norm_sub_rev, hyz]; linarith)
  have hzp : ‖z - p0‖ < r0 := by
    have := norm_sub_le_norm_sub_add_norm_sub z y p0
    rw [norm_sub_rev z y, hyz] at this
    linarith
  have a3 := hN z hz hzp _ hτ hτ1
  have a4 := hC0 z hz hzp
  rw [add_sub_cancel, div_one] at a2
  rw [div_one] at a1
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have b3 := abs_le.mp a3
  have c1 : N * (1 / 2) ^ J ≤ |N| :=
    (mul_le_mul_of_nonneg_right (le_abs_self N) hτ.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) hτ1)
  have c2 : ε J * (1 / 2) ^ J ≤ E0 :=
    (mul_le_of_le_one_right (pk.eps_nonneg J) hτ1).trans (hE0 J)
  have c3 : Cc * (th ^ J + 1 + S J y) ≤ Cc * (2 + S J y) :=
    mul_le_mul_of_nonneg_left (by linarith) pk.Cc_pos.le
  have c4 : Cc * (th ^ J + 1 + (S J y + ε J * (1 / 2) ^ J)) ≤ Cc * (2 + S J y + E0) :=
    mul_le_mul_of_nonneg_left (by linarith) pk.Cc_pos.le
  linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- The truncated function to which the local bound `LB` is applied. -/
lemma trunc {d : ℕ} {F L : X d → ℝ} (hF : Integrable F) (hL : Continuous L) (hL0 : ∀ y, 0 ≤ L y)
    {E : ℝ} {W : Set (X d)} (hU : ∀ x ∉ W, Good F x) {x0 : X d} {r κ : ℝ}
    (hκ : 0 < κ) (hover : ∀ y, ‖y - x0‖ < r → κ / 2 < Metric.infDist y W →
      Metric.infDist y W < κ → F y ≤ L y)
    (hsub : ∀ y ∉ W, ∀ᶠ s in 𝓝[>] (0 : ℝ), -E * s ≤ P s (fun z => F z - L z) y - (F y - L y)) :
    ∃ (g : X d → ℝ) (M : ℝ), Integrable g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ M) ∧
      (∀ y, ‖y - x0‖ < r → ContinuousAt g y) ∧
      (∀ y, ‖y - x0‖ < r → 0 < g y → ∀ E' > E, ∃ᶠ s in 𝓝[>] (0 : ℝ), -E' * s ≤ P s g y - g y) ∧
      (∫ y, g y ≤ ∫ y, |F y|) ∧
      (‖x0 - x0‖ < r → κ / 2 < Metric.infDist x0 W → F x0 - L x0 ≤ g x0) := by
  set O : Set (X d) := {y | ‖y - x0‖ < r ∧ κ / 2 < Metric.infDist y W} with hO
  have hcD : Continuous fun y : X d => Metric.infDist y W := Metric.continuous_infDist_pt W
  have hOo : IsOpen O :=
    (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const hcD)
  have hnW : ∀ y, κ / 2 ≤ Metric.infDist y W → y ∉ W := fun y hy hyW => by
    rw [Metric.infDist_zero_of_mem hyW] at hy; linarith
  set g : X d → ℝ := O.indicator (fun y => max (F y - L y) 0) with hg
  have hgO : ∀ y ∈ O, g y = max (F y - L y) 0 := fun y hy => Set.indicator_of_mem hy _
  have hgn : ∀ y ∉ O, g y = 0 := fun y hy => Set.indicator_of_notMem hy _
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hgF : ∀ y, g y ≤ |F y| := fun y => by
    by_cases hy : y ∈ O
    · rw [hgO y hy]
      exact max_le (by linarith [le_abs_self (F y), hL0 y]) (abs_nonneg _)
    · rw [hgn y hy]; exact abs_nonneg _
  have hgi : Integrable g := (hF.sub (cont_integrable hL)).pos_part.indicator hOo.measurableSet
  have hK : IsCompact ({y : X d | ‖y - x0‖ ≤ r} ∩ {y | κ / 2 ≤ Metric.infDist y W}) :=
    ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const hcD)).isCompact
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := F) fun y hy =>
    ((hU y (hnW y hy.2)).continuousAt hF).continuousWithinAt
  refine ⟨g, max M 0, hgi, hg0, fun y => ?_, fun y hy => ?_, fun y hy hgy E' hE' => ?_,
    integral_mono hgi hF.abs hgF, fun h h' => ?_⟩
  · by_cases hy : y ∈ O
    · exact (hgF y).trans ((hM y ⟨hy.1.le, hy.2.le⟩).trans (le_max_left _ _))
    · rw [hgn y hy]; exact le_max_right _ _
  · rcases lt_or_ge (κ / 2) (Metric.infDist y W) with h | h
    · have hyO : y ∈ O := ⟨hy, h⟩
      have hc : ContinuousAt (fun z => max (F z - L z) 0) y :=
        (((hU y (hnW y h.le)).continuousAt hF).sub hL.continuousAt).max continuousAt_const
      refine hc.congr ?_
      filter_upwards [hOo.mem_nhds hyO] with z hz
      exact (hgO z hz).symm
    · have h0 : ∀ᶠ z in 𝓝 y, g z = 0 := by
        have a1 : ∀ᶠ z in 𝓝 y, ‖z - x0‖ < r :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds hy
        have a2 : ∀ᶠ z in 𝓝 y, Metric.infDist z W < κ :=
          (isOpen_lt hcD continuous_const).mem_nhds (show Metric.infDist y W < κ by linarith)
        filter_upwards [a1, a2] with z hz1 hz2
        by_cases hz : z ∈ O
        · rw [hgO z hz]; exact max_eq_right (by linarith [hover z hz1 hz.2 hz2])
        · exact hgn z hz
      exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun z hz => hz.symm)
  · have hyO : y ∈ O := by
      by_contra h
      rw [hgn y h] at hgy; exact lt_irrefl _ hgy
    have hpos : 0 < F y - L y := by
      rw [hgO y hyO] at hgy
      by_contra h
      rw [max_eq_right (not_lt.mp h)] at hgy; exact lt_irrefl _ hgy
    refine (sub_of_ge (f := fun z => F z - L z) (g := g) (hF.sub (cont_integrable hL)) hgi
      (y := y) ?_ ?_ (hsub y (hnW y hyO.2.le)) E' hE').frequently
    · filter_upwards [hOo.mem_nhds hyO] with z hz
      rw [hgO z hz]; exact le_max_left _ _
    · rw [hgO y hyO]; exact max_eq_left hpos.le
  · rw [hgO x0 ⟨h, h'⟩]; exact le_max_left _ _

lemma bdd_above_near {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {b : ℝ}
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b)) {Cc : ℝ}
    {S : ℕ → X d → ℝ} {ε : ℕ → ℝ} (pk : Pkg F Cc S ε) {W : Set (X d)} (hW : IsClosed W)
    (hU : ∀ x ∉ W, Good F x) {p0 : X d} (hp : p0 ∈ W) {r0 N : ℝ} (hr0 : 0 < r0)
    (hN : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ N * t) :
    ∃ r > 0, ∃ K, ∀ x, ‖x - p0‖ < r → F x ≤ K := by
  obtain ⟨C, hC, hLB⟩ := LB d
  obtain ⟨M1, hM1⟩ := isCompact_univ.exists_bound_of_continuousOn
    (P_continuous hF one_pos).continuousOn
  obtain ⟨E0, hE0'⟩ := pk.eps.bddAbove_range
  have hE0 : ∀ J, ε J ≤ E0 := fun J => hE0' ⟨J, rfl⟩
  have hE00 : 0 ≤ E0 := (pk.eps_nonneg 0).trans (hE0 0)
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 p0 trivial)
  have hN0 := abs_nonneg N
  have hCc := pk.Cc_pos
  have hC0 : ∀ x ∈ W, ‖x - p0‖ < r0 → F x ≤ M1 + |N| := fun x hx hxr => by
    have a := abs_le.mp (hN x hx hxr 1 one_pos le_rfl)
    have b1 := hM1 x trivial
    rw [Real.norm_eq_abs] at b1
    linarith [(abs_le.mp b1).2, le_abs_self N, a.1]
  set C1 : ℝ := M1 + |N| + |N| + Cc * (4 + E0) with hC1
  have hC1' : M1 + |N| ≤ C1 := by
    have : 0 ≤ Cc * (4 + E0) := by positivity
    linarith
  have hC10 : 0 ≤ C1 := by linarith
  set r : ℝ := min (r0 / 4) 1 with hr
  have hr' : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr4 : r ≤ r0 / 4 := min_le_left _ _
  set E : ℝ := |b| + 2 * Cc * E0 + 1 with hE
  have hE1 : 0 ≤ E := by positivity
  set I : ℝ := ∫ y, |F y| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => abs_nonneg _
  set K1 : ℝ := C * ((1 / r) ^ d * I + E * r ^ 2) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨r, hr', K1 + C1, fun x0 hx0 => ?_⟩
  by_cases hxW : x0 ∈ W
  · linarith [hC0 x0 hxW (by linarith)]
  have hδ : 0 < Metric.infDist x0 W := (hW.notMem_iff_infDist_pos ⟨p0, hp⟩).mp hxW
  have hlim : Tendsto (fun J => K1 + (C1 + 2 * Cc * S J x0)) atTop
      (𝓝 (K1 + (C1 + 2 * Cc * 0))) :=
    (((pk.small x0 (hU x0 hxW)).const_mul _).const_add _).const_add _
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [th_tendsto.eventually_lt_const hr', th_tendsto.eventually_lt_const hδ]
    with J hJ1 hJ2
  have hSi := cont_integrable (pk.cont J)
  obtain ⟨g, M, hgi, hg0, hgM, hgc, hgs, hgI, hgx⟩ := trunc (F := F)
    (L := fun y => C1 + 2 * Cc * S J y) hF (by have := pk.cont J; fun_prop)
    (fun y => by have := pk.nonneg J y; positivity) (E := E) hU (x0 := x0) (r := r) (κ := th ^ J)
    (th_pow_pos J)
    (fun y hy h2 h3 => overlap hF pk hW hU hp hN hC0 hE0 J hr4 hJ1.le
      (by linarith [norm_sub_le_norm_sub_add_norm_sub y x0 p0]) h2.le h3.le)
    (fun y _ => by
      have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), b - 1 < (P s F y - F y) / s :=
        (h1 y).eventually_const_lt (by linarith)
      filter_upwards [hb, self_mem_nhdsWithin] with s hs hs0
      have hs0 : 0 < s := hs0
      rw [lt_div_iff₀ hs0] at hs
      have e : P s (fun z => F z - (C1 + 2 * Cc * S J z)) y
          = P s F y - (C1 + 2 * Cc * P s (S J) y) := by
        rw [P_sub (g := fun z => C1 + 2 * Cc * S J z) hF
            ((integrable_const _).add (hSi.const_mul _)) y hs0,
          P_add (f := fun _ => C1) (g := fun z => 2 * Cc * S J z) (integrable_const _)
            (hSi.const_mul _) y hs0, P_const _ y hs0, P_const_mul]
      rw [e]
      have h3 : 2 * Cc * P s (S J) y ≤ 2 * Cc * (S J y + ε J * s) :=
        mul_le_mul_of_nonneg_left (pk.super J s y hs0) (by positivity)
      have h4 : 2 * Cc * (ε J * s) ≤ 2 * Cc * (E0 * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hE0 J) hs0.le) (by positivity)
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le b) hs0.le
      rw [hE]
      linarith)
  have h := hLB x0 r E M g hr' hr1 hE1 hgi hg0 hgM hgc hgs
  have h2 : C * ((1 / r) ^ d * (∫ y, g y) + E * r ^ 2) ≤ K1 := by
    rw [hK1]
    have := mul_le_mul_of_nonneg_left hgI (by positivity : 0 ≤ (1 / r) ^ d)
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have h3 := hgx (by simpa using hr') (by linarith [th_pow_pos J])
  linarith

/-! ### Step 5: comparison near a bad point -/

/-- Barrier for the lateral boundary of a small ball. -/
lemma barrier {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {p0 : X d} {r1 K : ℝ} (hr1 : 0 < r1)
    (hK : ∀ x, ‖x - p0‖ < r1 → |F x| ≤ K) :
    ∃ (lam : X d → ℝ) (T Cl : ℝ), Integrable lam ∧ (∀ y, 0 ≤ lam y) ∧ 0 < T ∧ T ≤ 1 ∧ 0 ≤ Cl ∧
      (∀ x, r1 / 2 ≤ ‖x - p0‖ → ∀ t, 0 < t → t ≤ T → 1 / 2 ≤ P t lam x) ∧
      (∀ x, ‖x - p0‖ ≤ r1 / 2 → ∀ t, 0 < t → t ≤ T → -(K + 1) ≤ P t F x) ∧
      (∀ x, ‖x - p0‖ ≤ r1 / 8 → ∀ t, 0 < t → t ≤ 1 → P t lam x ≤ Cl * t) := by
  obtain ⟨C, hC, hloc⟩ := P_loc (d := d) (by positivity : 0 < r1 / 8)
  set lam : X d → ℝ := Set.indicator {y | r1 / 4 ≤ ‖y - p0‖} (fun _ => 1) with hlam
  have hlm : MeasurableSet {y : X d | r1 / 4 ≤ ‖y - p0‖} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hli : Integrable lam := (integrable_const _).indicator hlm
  have hl0 : ∀ y, 0 ≤ lam y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  set A1 : ℝ := ∫ y, |1 - lam y| with hA1
  set A2 : ℝ := ∫ y, |-K - F y| with hA2
  set A3 : ℝ := ∫ y, |lam y| with hA3
  have a1 : 0 ≤ A1 := integral_nonneg fun y => abs_nonneg _
  have a2 : 0 ≤ A2 := integral_nonneg fun y => abs_nonneg _
  have a3 : 0 ≤ A3 := integral_nonneg fun y => abs_nonneg _
  have b1 : 0 ≤ C * A1 := mul_nonneg hC a1
  have b2 : 0 ≤ C * A2 := mul_nonneg hC a2
  have b3 : 0 ≤ C * A3 := mul_nonneg hC a3
  set T : ℝ := min 1 (1 / (2 * (C * A1 + C * A2 + 1))) with hT
  have hT0 : 0 < T := lt_min one_pos (by positivity)
  have hsmall : ∀ t, 0 < t → t ≤ T → C * t ^ 2 * A1 ≤ 1 / 2 ∧ C * t ^ 2 * A2 ≤ 1 / 2 := by
    intro t ht htT
    have h1 : t ≤ 1 := htT.trans (min_le_left _ _)
    have h2 := htT.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left h1 ht.le
    have h4 := mul_le_mul_of_nonneg_left h3 b1
    have h5 := mul_le_mul_of_nonneg_left h3 b2
    have h6 := mul_nonneg b1 ht.le
    have h7 := mul_nonneg b2 ht.le
    constructor <;> nlinarith
  refine ⟨lam, T, C * A3, hli, hl0, hT0, min_le_left _ _, b3, fun x hx t ht htT => ?_,
    fun x hx t ht htT => ?_, fun x hx t ht ht1 => ?_⟩
  · have h1 := hloc (fun y => 1 - lam y) x t ((integrable_const _).sub hli) ht
      (htT.trans (min_le_left _ _)) fun y hy => by
        have h2 := norm_sub_le_norm_sub_add_norm_sub x y p0
        have h4 : y ∈ {y : X d | r1 / 4 ≤ ‖y - p0‖} := by
          simp only [Set.mem_ofPred_eq]; linarith
        have h3 : lam y = 1 := Set.indicator_of_mem h4 _
        rw [h3, sub_self]
    rw [P_sub (integrable_const _) hli x ht, P_const _ x ht] at h1
    linarith [(hsmall t ht htT).1]
  · have h1 := hloc (fun y => -K - F y) x t ((integrable_const _).sub hF) ht
      (htT.trans (min_le_left _ _)) fun y hy => by
        have h2 := norm_sub_le_norm_sub_add_norm_sub y x p0
        rw [norm_sub_rev y x] at h2
        have := (abs_le.mp (hK y (by linarith))).1
        linarith
    rw [P_sub (integrable_const _) hF x ht, P_const _ x ht] at h1
    linarith [(hsmall t ht htT).2]
  · have h1 := hloc lam x t hli ht ht1 fun y hy => by
      refine (Set.indicator_of_notMem (fun h => ?_) _).le
      have h' : r1 / 4 ≤ ‖y - p0‖ := h
      have h2 := norm_sub_le_norm_sub_add_norm_sub y x p0
      rw [norm_sub_rev y x] at h2
      linarith
    have h3 : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht.le
    have h4 := mul_le_mul_of_nonneg_left h3 b3
    nlinarith

/-- The comparison for one dyadic level `J`. -/
lemma level {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {b : ℝ}
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b))
    {Cc : ℝ} {S : ℕ → X d → ℝ} {ε : ℕ → ℝ} (pk : Pkg F Cc S ε)
    {W : Set (X d)} (hW : IsClosed W) (hU : ∀ x ∉ W, Good F x) {p0 : X d} (hp : p0 ∈ W)
    {r0 N : ℝ}
    (hN : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ N * t)
    {r1 K : ℝ} (hr1 : 0 < r1) (hr10 : r1 ≤ r0) (hK : ∀ x, ‖x - p0‖ < r1 → |F x| ≤ K)
    {lam : X d → ℝ} {T : ℝ} (hli : Integrable lam) (hl0 : ∀ y, 0 ≤ lam y) (hT1 : T ≤ 1)
    (hl1 : ∀ x, r1 / 2 ≤ ‖x - p0‖ → ∀ t, 0 < t → t ≤ T → 1 / 2 ≤ P t lam x)
    (hlow : ∀ x, ‖x - p0‖ ≤ r1 / 2 → ∀ t, 0 < t → t ≤ T → -(K + 1) ≤ P t F x)
    {J : ℕ} {η : ℝ} (hη : 0 < η) (hJr : th ^ J < r1 / 2)
    (hJε : 3 * Cc / η * ε J ≤ 1 / 2) {x : X d} (hx : ‖x - p0‖ ≤ r1 / 2)
    (hxW : th ^ J / 2 ≤ Metric.infDist x W) {t : ℝ} (ht : t ∈ Icc ((1 / 2) ^ J) T) :
    F x ≤ P t F x + (4 * K + 4) * P t lam x + (|N| + |b| + 2) * t
      + ((3 * Cc * (th ^ J + η) + |N| * (1 / 2) ^ J) + 3 * Cc / η * S J x) := by
  have hne : W.Nonempty := ⟨p0, hp⟩
  have hJ := th_pow_pos J
  have hτ : (0 : ℝ) < (1 / 2) ^ J := by positivity
  have hCc := pk.Cc_pos
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK p0 (by simpa using hr1))
  have hnotW : ∀ y, th ^ J / 2 ≤ Metric.infDist y W → y ∉ W := fun y hy hyW => by
    rw [Metric.infDist_zero_of_mem hyW] at hy; linarith
  have hli' : Integrable fun y => (4 * K + 4) * lam y := hli.const_mul _
  have hPg : ∀ y s, 0 < s → P s (fun z => F z + (4 * K + 4) * lam z) y
      = P s F y + (4 * K + 4) * P s lam y := fun y s hs => by
    rw [P_add hF hli' y hs, P_const_mul]
  have hPl0 : ∀ y s, 0 < s → 0 ≤ (4 * K + 4) * P s lam y := fun y s hs =>
    mul_nonneg (by linarith) (P_nonneg hl0 y hs)
  have hE0 : ∀ s : ℝ, 0 < s → 0 ≤ (|N| + |b| + 2) * s := fun s hs => by positivity
  -- common size of the errors
  have hA0 : ∀ y, 0 ≤ Cc * (th ^ J + η + S J y / η) := fun y => by
    have := pk.nonneg J y
    positivity
  have hAe : ∀ y, 3 * (Cc * (th ^ J + η + S J y / η))
      = 3 * Cc * (th ^ J + η) + 3 * Cc / η * S J y := fun y => by ring
  have hNτ : 0 ≤ |N| * (1 / 2) ^ J := by positivity
  have hSc : Continuous fun y => (3 * Cc * (th ^ J + η) + |N| * (1 / 2) ^ J) + 3 * Cc / η * S J y :=
    continuous_const.add (continuous_const.mul (pk.cont J))
  have hc1 : Continuous fun y : X d => ‖y - p0‖ := by fun_prop
  have hc2 : Continuous fun y : X d => Metric.infDist y W := Metric.continuous_infDist_pt W
  have hcl : IsClosed {y : X d | ‖y - p0‖ ≤ r1 / 2 ∧ th ^ J / 2 ≤ Metric.infDist y W} := by
    have h := (isClosed_le hc1 (continuous_const (y := r1 / 2))).inter
      (isClosed_le (continuous_const (y := th ^ J / 2)) hc2)
    exact (Set.ext fun y => Iff.rfl : {y : X d | ‖y - p0‖ ≤ r1 / 2 ∧ th ^ J / 2 ≤ Metric.infDist y W}
      = {y | ‖y - p0‖ ≤ r1 / 2} ∩ {y | th ^ J / 2 ≤ Metric.infDist y W}) ▸ h
  have hop : IsOpen {y : X d | ‖y - p0‖ < r1 / 2 ∧ th ^ J / 2 < Metric.infDist y W} := by
    have h := (isOpen_lt hc1 (continuous_const (y := r1 / 2))).inter
      (isOpen_lt (continuous_const (y := th ^ J / 2)) hc2)
    exact (Set.ext fun y => Iff.rfl : {y : X d | ‖y - p0‖ < r1 / 2 ∧ th ^ J / 2 < Metric.infDist y W}
      = {y | ‖y - p0‖ < r1 / 2} ∩ {y | th ^ J / 2 < Metric.infDist y W}) ▸ h
  have hnear : ∀ y, th ^ J / 2 ≤ Metric.infDist y W →
      |F y - P ((1 / 2) ^ J) F y| ≤ Cc * (th ^ J + η + S J y / η) := fun y hy =>
    pk.near' hF hU J hη hy
  have hfin := cmp (f := F) (g := fun z => F z + (4 * K + 4) * lam z)
    (S := fun y => (3 * Cc * (th ^ J + η) + |N| * (1 / 2) ^ J) + 3 * Cc / η * S J y)
    (K := {y : X d | ‖y - p0‖ ≤ r1 / 2 ∧ th ^ J / 2 ≤ Metric.infDist y W})
    (O := {y : X d | ‖y - p0‖ < r1 / 2 ∧ th ^ J / 2 < Metric.infDist y W})
    (t0 := (1 / 2) ^ J) (T := T) (e := |N| + |b| + 2) (ε := 3 * Cc / η * ε J)
    hτ hF (hF.add hli') hSc
    (fun s hs y => by
      rw [P_add (f := fun _ => 3 * Cc * (th ^ J + η) + |N| * (1 / 2) ^ J)
        (g := fun y => 3 * Cc / η * S J y) (integrable_const _)
        ((cont_integrable (pk.cont J)).const_mul _) y hs, P_const _ y hs, P_const_mul]
      have h2 := mul_le_mul_of_nonneg_left (pk.super J s y hs) (by positivity : 0 ≤ 3 * Cc / η)
      linarith)
    hcl.isCompact
    (fun y hy => ((hU y (hnotW y hy.2)).continuousAt hF).continuousWithinAt)
    hop (fun y hy => ⟨hy.1.le, hy.2.le⟩)
    (fun y hy hyO s hs => by
      have hs0 : 0 < s := hτ.trans_le hs.1
      rw [hPg y s hs0]
      have hA := hA0 y
      have hAe' := hAe y
      by_cases hc : r1 / 2 ≤ ‖y - p0‖
      · have k1 := (abs_le.mp (hK y (by linarith [hy.1]))).2
        have k2 := hlow y hy.1 s hs0 hs.2
        have k3 := mul_le_mul_of_nonneg_left (hl1 y hc s hs0 hs.2) (by linarith : 0 ≤ 4 * K + 4)
        have k4 := hE0 s hs0
        linarith
      · have hd : Metric.infDist y W ≤ th ^ J / 2 := by
          by_contra hcon
          exact hyO ⟨not_le.mp hc, not_le.mp hcon⟩
        obtain ⟨z, hz, hyz⟩ := exists_near hW hne y
        have hzn : ‖z - y‖ ≤ 2 * th ^ J := by rw [norm_sub_rev, hyz]; linarith
        have hzp : ‖z - p0‖ < r0 := by
          have := norm_sub_le_norm_sub_add_norm_sub z y p0
          rw [norm_sub_rev z y, hyz] at this
          linarith [hy.1]
        have hs1 : s ≤ 1 := hs.2.trans hT1
        have e1 := (abs_le.mp (hnear y hy.2)).2
        have e2 := (abs_le.mp (pk.osc J η ((1 / 2) ^ J) y (z - y) hη le_rfl hzn)).1
        have e3 := (abs_le.mp (pk.osc J η s y (z - y) hη hs.1 hzn)).2
        rw [add_sub_cancel] at e2 e3
        have e4 := (abs_le.mp (hN z hz hzp _ hτ (hs.1.trans hs1))).2
        have e5 := (abs_le.mp (hN z hz hzp s hs0 hs1)).1
        have n1 : N * (1 / 2) ^ J ≤ |N| * (1 / 2) ^ J :=
          mul_le_mul_of_nonneg_right (le_abs_self N) hτ.le
        have n2 : N * s ≤ |N| * s := mul_le_mul_of_nonneg_right (le_abs_self N) hs0.le
        have m1 : Cc * (th ^ J + η + (S J y + ε J * (1 / 2) ^ J) / η)
            = Cc * (th ^ J + η + S J y / η) + Cc / η * ε J * (1 / 2) ^ J := by ring
        have m2 : Cc * (th ^ J + η + (S J y + ε J * s) / η)
            = Cc * (th ^ J + η + S J y / η) + Cc / η * ε J * s := by ring
        rw [m1] at e2
        rw [m2] at e3
        have q0 : 0 ≤ Cc / η * ε J := mul_nonneg (by positivity) (pk.eps_nonneg J)
        have q1 : Cc / η * ε J * (1 / 2) ^ J ≤ Cc / η * ε J * s := mul_le_mul_of_nonneg_left hs.1 q0
        have q2 : 3 * (Cc / η * ε J) ≤ 1 / 2 := by
          calc 3 * (Cc / η * ε J) = 3 * Cc / η * ε J := by ring
            _ ≤ _ := hJε
        have q3 := mul_le_mul_of_nonneg_right q2 hs0.le
        have q4 := mul_nonneg q0 hs0.le
        have q5 := hPl0 y s hs0
        have q6 : 0 ≤ |b| * s := by positivity
        linarith)
    (fun y hy => by
      rw [hPg y _ hτ]
      have e1 := (abs_le.mp (hnear y hy.2)).2
      have q5 := hPl0 y _ hτ
      have k4 := hE0 _ hτ
      linarith [hA0 y, hAe y])
    (fun y hy s hs hlt => by
      refine ⟨|b| + 1, by linarith [abs_nonneg N], Eventually.frequently ?_⟩
      have hb : -(|b| + 1) < b := by linarith [neg_abs_le b]
      filter_upwards [(h1 y).eventually_const_lt hb, self_mem_nhdsWithin] with u hu hu0
      have hu0' : (0 : ℝ) < u := hu0
      exact ((lt_div_iff₀ hu0').mp hu).le)
    x ⟨hx, hxW⟩ t ht
  rwa [hPg x t (hτ.trans_le ht.1)] at hfin

/-- One-sided `O(t)` bound near a bad point where `F` is bounded. -/
lemma upper_near {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {b : ℝ}
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b))
    {Cc : ℝ} {S : ℕ → X d → ℝ} {ε : ℕ → ℝ} (pk : Pkg F Cc S ε)
    {W : Set (X d)} (hW : IsClosed W) (hU : ∀ x ∉ W, Good F x) {p0 : X d} (hp : p0 ∈ W)
    {r0 N : ℝ} (hr0 : 0 < r0)
    (hN : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ N * t)
    {r1 K : ℝ} (hr1 : 0 < r1) (hK : ∀ x, ‖x - p0‖ < r1 → |F x| ≤ K) :
    ∃ r > 0, ∃ C, ∀ x, ‖x - p0‖ < r → ∀ t, 0 < t → t ≤ 1 → F x - P t F x ≤ C * t := by
  wlog hr10 : r1 ≤ r0 generalizing r1
  · exact this (r1 := min r1 r0) (lt_min hr1 hr0)
      (fun x hx => hK x (hx.trans_le (min_le_left _ _))) (min_le_right _ _)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK p0 (by simpa using hr1))
  obtain ⟨lam, T, Cl, hli, hl0, hT0, hT1, hCl, hl1, hlow, hl2⟩ := barrier hF hr1 hK
  have hCc := pk.Cc_pos
  -- the bound at good points for `t ≤ T`
  have hgood : ∀ x ∉ W, ‖x - p0‖ < r1 / 8 → ∀ t, 0 < t → t ≤ T →
      F x ≤ P t F x + (4 * K + 4) * P t lam x + (|N| + |b| + 2) * t := by
    intro x hxW hx t ht htT
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set η : ℝ := δ / (3 * Cc) with hη
    have hη0 : 0 < η := by positivity
    have hd : 0 < Metric.infDist x W := (hW.notMem_iff_infDist_pos ⟨p0, hp⟩).mp hxW
    have hhalf : Tendsto (fun J : ℕ => ((1 : ℝ) / 2) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have e1 : ∀ᶠ J : ℕ in atTop, ((1 : ℝ) / 2) ^ J ≤ t := hhalf.eventually_le_const ht
    have e2 : ∀ᶠ J : ℕ in atTop, th ^ J < r1 / 2 := th_tendsto.eventually_lt_const (by positivity)
    have e3 : ∀ᶠ J : ℕ in atTop, th ^ J ≤ Metric.infDist x W := th_tendsto.eventually_le_const hd
    have e4 : ∀ᶠ J : ℕ in atTop, 3 * Cc / η * ε J ≤ 1 / 2 := by
      have h := pk.eps.const_mul (3 * Cc / η)
      rw [mul_zero] at h
      exact h.eventually_le_const (by norm_num)
    have hlim : Tendsto (fun J : ℕ => P t F x + (4 * K + 4) * P t lam x + (|N| + |b| + 2) * t
        + ((3 * Cc * (th ^ J + η) + |N| * (1 / 2) ^ J) + 3 * Cc / η * S J x)) atTop
        (𝓝 (P t F x + (4 * K + 4) * P t lam x + (|N| + |b| + 2) * t
          + ((3 * Cc * (0 + η) + |N| * 0) + 3 * Cc / η * 0))) :=
      (((th_tendsto.add_const η).const_mul (3 * Cc)).add (hhalf.const_mul |N|)
        |>.add ((pk.small x (hU x hxW)).const_mul (3 * Cc / η))).const_add _
    have h2 := ge_of_tendsto hlim (by
      filter_upwards [e1, e2, e3, e4] with J j1 j2 j3 j4
      exact level hF h1 pk hW hU hp hN hr1 hr10 hK hli hl0 hT1 hl1 hlow hη0 j2 j4
        (by linarith) (by linarith [th_pow_pos J]) ⟨j1, htT⟩)
    have h3 : 3 * Cc * η = δ := by rw [hη]; field_simp
    linarith
  -- times in `[T, 1]`
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc T 1 ×ˢ (univ : Set (X d))) (f := fun z : ℝ × X d => P z.1 F z.2) fun z hz =>
      (P_continuousAt hF (hT0.trans_le hz.1.1) z.2).continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (T, p0) ⟨⟨le_rfl, hT1⟩, trivial⟩)
  refine ⟨r1 / 8, by positivity, (4 * K + 4) * Cl + (|N| + |b| + 2) + (K + M) / T,
    fun x hx t ht ht1 => ?_⟩
  have c1 : 0 ≤ (4 * K + 4) * Cl * t := by positivity
  have c2 : 0 ≤ (|N| + |b| + 2) * t := by positivity
  have c3 : 0 ≤ (K + M) / T * t := by positivity
  rcases le_total t T with htT | htT
  · by_cases hxW : x ∈ W
    · have h2 := (abs_le.mp (hN x hxW (by linarith) t ht ht1)).1
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self N) ht.le
      have h4 : 0 ≤ (|b| + 2) * t := by positivity
      linarith
    · have h2 := hgood x hxW hx t ht htT
      have h3 := mul_le_mul_of_nonneg_left (hl2 x hx.le t ht ht1) (by linarith : 0 ≤ 4 * K + 4)
      linarith
  · have h2 := (abs_le.mp (hM (t, x) ⟨⟨htT, ht1⟩, trivial⟩)).1
    have h3 := (abs_le.mp (hK x (by linarith))).2
    have h4 : K + M ≤ (K + M) / T * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
      exact mul_le_mul_of_nonneg_left htT (by linarith)
    simp only at h2
    linarith

/-! ### Baire category and the conclusion -/

lemma P_neg {d : ℕ} (f : X d → ℝ) (x : X d) (t : ℝ) : P t (fun y => -f y) x = -P t f x := by
  have := P_const_mul (-1) f x t
  simpa using this

lemma P_tendsto {d : ℕ} {F : X d → ℝ} {b : ℝ} {x : X d}
    (h1 : Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => P t F x) (𝓝[>] 0) (𝓝 (F x)) := by
  have h2 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h3 := (h1.mul h2).add_const (F x)
  rw [mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
  field_simp; ring

/-- At each point `P t F - F = O(t)` on `(0, 1]`. -/
lemma heat_bound {d : ℕ} {F : X d → ℝ} (hF : Integrable F) {b : ℝ} {x : X d}
    (h1 : Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b)) :
    ∃ n : ℕ, ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ n * t := by
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (heat_abs_eventually h1 (lt_add_one |b|))
  have hδ0 : 0 < δ := hδ
  have hc : ContinuousOn (fun t => P t F x - F x) (Icc δ 1) := fun t ht =>
    (((P_continuousAt hF (hδ0.trans_le ht.1) x).comp (f := fun t : ℝ => (t, x))
      (by fun_prop)).sub continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨n, hn⟩ := exists_nat_ge (|b| + 1 + |M| / δ)
  refine ⟨n, fun t ht ht1 => ?_⟩
  have h0 : 0 ≤ |M| / δ := by positivity
  rcases lt_or_ge t δ with h | h
  · refine (hδ' ⟨ht, h⟩).trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  · have h2 := hM t ⟨h, ht1⟩
    rw [Real.norm_eq_abs] at h2
    calc _ ≤ |M| := h2.trans (le_abs_self M)
      _ = |M| / δ * δ := (div_mul_cancel₀ _ hδ0.ne').symm
      _ ≤ n * t := mul_le_mul (by linarith [abs_nonneg b]) h hδ0.le (Nat.cast_nonneg n)

/-- Abstract uniqueness theorem. -/
theorem mat {d : ℕ} (F : X d → ℝ) (hF : MemLp F 2 volume) (b : ℝ)
    (h1 : ∀ x, Tendsto (fun t => (P t F x - F x) / t) (𝓝[>] 0) (𝓝 b))
    (h2 : Tendsto (fun t => (∫ x, (P t F x - F x) ^ 2) / t) (𝓝[>] 0) (𝓝 0)) :
    Continuous F := by
  have hi := memLp_integrable hF
  suffices hall : ∀ x, Good F x from continuous_iff_continuousAt.mpr fun x => (hall x).continuousAt hi
  by_contra! hex
  set W : Set (X d) := {x | ¬ Good F x} with hWdef
  have hW : IsClosed W := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hx' : Good F x := by by_contra h; exact hx h
    exact hx'.eventually.mono fun y hy h => h hy
  have hU : ∀ x ∉ W, Good F x := fun x hx => by by_contra h; exact hx h
  have hne : Nonempty W := ⟨⟨hex.choose, hex.choose_spec⟩⟩
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW.isCompact
  set A : ℕ → Set W := fun n => {x | ∀ s t, 0 < s → s ≤ t → t ≤ 1 →
    |P t F x - P s F x| ≤ n * t} with hA
  have hAc : ∀ n, IsClosed (A n) := fun n => by
    simp only [hA, Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun hs =>
      isClosed_iInter fun hst => isClosed_iInter fun _ => ?_
    have c1 := (P_continuous hi (hs.trans_le hst)).comp (continuous_subtype_val (p := (· ∈ W)))
    have c2 := (P_continuous hi hs).comp (continuous_subtype_val (p := (· ∈ W)))
    exact isClosed_le (c1.sub c2).abs continuous_const
  have hAU : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := heat_bound hi (h1 x)
    refine mem_iUnion.mpr ⟨2 * n, fun s t hs hst ht => ?_⟩
    have a1 := hn t (hs.trans_le hst) ht
    have a2 := hn s hs (hst.trans ht)
    have a3 : (n : ℝ) * s ≤ n * t := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
    have a4 := abs_sub_le (P t F x) (F x) (P s F x)
    rw [abs_sub_comm (F x)] at a4
    push_cast; linarith
  obtain ⟨n, p0, hp0⟩ := nonempty_interior_of_iUnion_of_closed hAc hAU
  obtain ⟨r0, hr0, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp0)
  have hN : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F x - F x| ≤ (n : ℝ) * t := by
    intro x hx hxr t ht ht1
    have hxA : (⟨x, hx⟩ : W) ∈ A n := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]; exact hxr)
    refine le_of_tendsto ((tendsto_const_nhds.sub (P_tendsto (h1 x))).abs) ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hxA s t hs.1 hs.2.le ht1
  -- the same data for `-F`
  set F' : X d → ℝ := fun x => -F x with hF'
  have hF2 : MemLp F' 2 volume := hF.neg
  have hi' := memLp_integrable hF2
  have e : ∀ t x, P t F' x - F' x = -(P t F x - F x) := fun t x => by
    rw [hF', P_neg]; ring
  have h1' : ∀ x, Tendsto (fun t => (P t F' x - F' x) / t) (𝓝[>] 0) (𝓝 (-b)) := fun x => by
    simp only [e, neg_div]; exact (h1 x).neg
  have h2' : Tendsto (fun t => (∫ x, (P t F' x - F' x) ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
    simp only [e, neg_sq]; exact h2
  have hU' : ∀ x ∉ W, Good F' x := fun x hx => by
    obtain ⟨r, hr, C, hC⟩ := hU x hx
    exact ⟨r, hr, C, fun y hy t ht ht1 => by rw [e, abs_neg]; exact hC y hy t ht ht1⟩
  have hN' : ∀ x ∈ W, ‖x - p0‖ < r0 → ∀ t, 0 < t → t ≤ 1 → |P t F' x - F' x| ≤ (n : ℝ) * t :=
    fun x hx hxr t ht ht1 => by rw [e, abs_neg]; exact hN x hx hxr t ht ht1
  obtain ⟨Cc, S, ε, pk⟩ := pkg hF h1 h2
  obtain ⟨Cc', S', ε', pk'⟩ := pkg hF2 h1' h2'
  obtain ⟨r, hr, K, hK⟩ := bdd_above_near hi h1 pk hW hU p0.2 hr0 hN
  obtain ⟨r', hr', K', hK'⟩ := bdd_above_near hi' h1' pk' hW hU' p0.2 hr0 hN'
  have hbd : ∀ x : X d, ‖x - (p0 : X d)‖ < min r r' → |F x| ≤ max K K' := fun x hx => by
    have a1 := hK x (hx.trans_le (min_le_left _ _))
    have a2 := hK' x (hx.trans_le (min_le_right _ _))
    simp only [hF'] at a2
    rw [abs_le]
    constructor <;> linarith [le_max_left K K', le_max_right K K']
  obtain ⟨ρ, hρ, C, hC⟩ := upper_near hi h1 pk hW hU p0.2 hr0 hN (lt_min hr hr') hbd
  obtain ⟨ρ', hρ', C', hC'⟩ := upper_near hi' h1' pk' hW hU' p0.2 hr0 hN' (lt_min hr hr')
    (K := max K K') fun x hx => by simp only [hF', abs_neg]; exact hbd x hx
  refine p0.2 ⟨min ρ ρ', lt_min hρ hρ', max C C', fun y hy t ht ht1 => ?_⟩
  rw [norm_sub_rev] at hy
  have a1 := hC y (hy.trans_le (min_le_left _ _)) t ht ht1
  have a2 := hC' y (hy.trans_le (min_le_right _ _)) t ht ht1
  have a3 : F' y - P t F' y = P t F y - F y := by linarith [e t y]
  rw [a3] at a2
  have a4 := mul_le_mul_of_nonneg_right (le_max_left C C') ht.le
  have a5 := mul_le_mul_of_nonneg_right (le_max_right C C') ht.le
  rw [abs_le]
  constructor <;> linarith

section LinkSums
open OMA.S_mo_468469

lemma mem_box {d R : ℕ} {ξ : Frequency d} (h : normSquared ξ ≤ R) : ξ ∈ frequencyBox d R := by
  have hj : ∀ j, (ξ j).natAbs ≤ R := fun j => by
    have h1 : (ξ j).natAbs ^ 2 ≤ normSquared ξ :=
      Finset.single_le_sum (f := fun j => (ξ j).natAbs ^ 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    exact (Nat.le_self_pow two_ne_zero _).trans (h1.trans h)
  refine Finset.mem_image.mpr ⟨fun j => ⟨(ξ j + R).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · have := hj j; omega
  · ext j; have := hj j; simp only; omega

/-- The shell of squared radius `n`. -/
def shell (d n : ℕ) : Finset (Frequency d) := (frequencyBox d n).filter fun ξ => normSquared ξ = n

lemma mem_shell {d n : ℕ} {ξ : Frequency d} : ξ ∈ shell d n ↔ normSquared ξ = n := by
  unfold shell
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box h.le, h⟩⟩

lemma sum_ball {d : ℕ} {M : Type*} [AddCommMonoid M] (g : Frequency d → M) (R : ℕ) :
    ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => normSquared ξ < R), g ξ
      = ∑ n ∈ Finset.range R, ∑ ξ ∈ shell d n, g ξ := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range R) (g := normSquared)
    (fun ξ hξ => Finset.mem_range.mpr (Finset.mem_filter.mp hξ).2)]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ fun _ _ => rfl
  ext ξ
  rw [Finset.mem_filter, Finset.mem_filter, mem_shell]
  have := Finset.mem_range.mp hn
  exact ⟨fun h => h.2, fun h => ⟨⟨mem_box (by omega), by omega⟩, h⟩⟩

/-- Shell sums of the series. -/
noncomputable def sh {d : ℕ} (a : Frequency d → ℂ) (n : ℕ) (x : X d) : ℂ :=
  ∑ ξ ∈ shell d n, a ξ * character ξ x

lemma seriesPartial_eq {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) (x : X d) :
    seriesPartial a R x = ∑ n ∈ Finset.range R, sh a n x := sum_ball _ R

lemma primitivePartial_eq' {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) (x : X d) :
    primitivePartial a R x = ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => normSquared ξ < R),
      a ξ / (normSquared ξ : ℂ) * character ξ x := by
  unfold primitivePartial
  refine Finset.sum_subset (fun ξ hξ => ?_) fun ξ h1 h2 => ?_
  · rw [Finset.mem_filter] at hξ ⊢; exact ⟨hξ.1, hξ.2.2⟩
  · rw [Finset.mem_filter] at h1 h2
    have : normSquared ξ = 0 := by
      by_contra h; exact h2 ⟨h1.1, Nat.pos_of_ne_zero h, h1.2⟩
    simp [this]

lemma primitivePartial_eq {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) (x : X d) :
    primitivePartial a R x = ∑ n ∈ Finset.range R, sh a n x / n := by
  rw [primitivePartial_eq', sum_ball]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sh, Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [mem_shell.mp hξ]; ring

lemma normSquared_cast {d : ℕ} (ξ : Frequency d) :
    ∑ j, (ξ j : ℝ) ^ 2 = (normSquared ξ : ℝ) := by
  unfold normSquared
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

lemma character_continuous {d : ℕ} (ξ : Frequency d) : Continuous (character ξ : X d → ℂ) := by
  unfold character
  exact continuous_finsetProd _ fun j _ => (fourier (ξ j)).continuous.comp (continuous_apply j)

lemma heat_character {d : ℕ} (ξ : Frequency d) (x : X d) {t : ℝ} (ht : 0 < t) :
    ∫ y : X d, (p t (x - y) : ℂ) * character ξ y
      = (rexp (-π * normSquared ξ * t) : ℂ) * character ξ x := by
  have := p_fourier ξ x ht
  rw [normSquared_cast] at this
  exact this

lemma sh_continuous {d : ℕ} (a : Frequency d → ℂ) (n : ℕ) : Continuous (sh a n) := by
  unfold sh
  exact continuous_finsetSum _ fun ξ _ => continuous_const.mul (character_continuous ξ)

lemma cont_integrableC {d : ℕ} {f : X d → ℂ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma p_ofReal_continuous {d : ℕ} (x : X d) {t : ℝ} (ht : 0 < t) :
    Continuous fun y : X d => (p t (x - y) : ℂ) :=
  Complex.continuous_ofReal.comp (p_sub_continuous x ht)

lemma heat_sh {d : ℕ} (a : Frequency d → ℂ) (n : ℕ) (x : X d) {t : ℝ} (ht : 0 < t) :
    ∫ y : X d, (p t (x - y) : ℂ) * sh a n y = (rexp (-π * n * t) : ℂ) * sh a n x := by
  unfold sh
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  swap
  · intro ξ _
    exact cont_integrableC
      ((p_ofReal_continuous x ht).mul (continuous_const.mul (character_continuous ξ)))
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  have e : ∀ y : X d, (p t (x - y) : ℂ) * (a ξ * character ξ y)
      = a ξ * ((p t (x - y) : ℂ) * character ξ y) := fun y => by ring
  simp_rw [e]
  rw [integral_const_mul, heat_character ξ x ht, mem_shell.mp hξ]; ring

lemma heat_partial {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) (x : X d) {t : ℝ} (ht : 0 < t) :
    ∫ y : X d, (p t (x - y) : ℂ) * primitivePartial a R y
      = ∑ n ∈ Finset.range R, (rexp (-π * n * t) : ℂ) * (sh a n x / n) := by
  simp_rw [primitivePartial_eq, Finset.mul_sum]
  rw [integral_finsetSum]
  swap
  · intro n _
    exact cont_integrableC ((p_ofReal_continuous x ht).mul ((sh_continuous a n).div_const _))
  refine Finset.sum_congr rfl fun n _ => ?_
  simp_rw [← mul_div_assoc]
  rw [integral_div, heat_sh a n x ht]

lemma primitivePartial_continuous {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) :
    Continuous (primitivePartial a R : X d → ℂ) := by
  have : (primitivePartial a R : X d → ℂ) = fun x => ∑ n ∈ Finset.range R, sh a n x / n :=
    funext fun x => primitivePartial_eq a R x
  rw [this]
  exact continuous_finsetSum _ fun n _ => (sh_continuous a n).div_const _

/-- The heat semigroup applied to `F`, as the limit of the damped partial sums. -/
lemma heat_lim {d : ℕ} (a : Frequency d → ℂ) (F : X d → ℂ) (hF : MemLp F 2 volume)
    (hL : Tendsto (fun R => eLpNorm (fun x => primitivePartial a R x - F x) 2 volume)
      atTop (𝓝 0)) (x : X d) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R => ∑ n ∈ Finset.range R, (rexp (-π * n * t) : ℂ) * (sh a n x / n)) atTop
      (𝓝 (∫ y : X d, (p t (x - y) : ℂ) * F y)) := by
  simp_rw [← heat_partial a _ x ht]
  obtain ⟨M, hM0, hM⟩ := p_bdd (d := d) ht
  have hFi : Integrable F := hF.integrable (by norm_num)
  have hm : ∀ {f : X d → ℂ}, Integrable f → Integrable fun y => (p t (x - y) : ℂ) * f y :=
    fun hf => hf.bdd_mul (c := M) (p_ofReal_continuous x ht).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Complex.norm_real]; exact hM _)
  refine tendsto_integral_of_L1' _ (hm hFi).aestronglyMeasurable
    (Eventually.of_forall fun R => hm (cont_integrableC (primitivePartial_continuous a R))) ?_
  have hlim : Tendsto (fun R => ENNReal.ofReal M *
      eLpNorm (fun x => primitivePartial a R x - F x) 2 volume) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hL (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun R => ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M)
    (g := fun x => primitivePartial a R x - F x) (Eventually.of_forall fun y => ?_) 1).trans ?_
  · simp only [Pi.sub_apply]
    rw [← mul_sub, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · gcongr
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      ((primitivePartial_continuous a R).aestronglyMeasurable.sub hF.1)

lemma P_re {d : ℕ} (c : ℂ) {F : X d → ℂ} (hF : Integrable F) (x : X d) {t : ℝ} (ht : 0 < t) :
    P t (fun y => (c * F y).re) x = (c * ∫ y : X d, (p t (x - y) : ℂ) * F y).re := by
  obtain ⟨M, hM0, hM⟩ := p_bdd (d := d) ht
  have hi : Integrable fun y => (p t (x - y) : ℂ) * F y :=
    hF.bdd_mul (c := M) (p_ofReal_continuous x ht).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Complex.norm_real]; exact hM _)
  rw [← integral_const_mul]
  have := integral_re (hi.const_mul c)
  simp only [RCLike.re_eq_complex_re] at this
  rw [← this]
  unfold P
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [show c * ((p t (x - y) : ℂ) * F y) = (p t (x - y) : ℂ) * (c * F y) by ring,
    Complex.re_ofReal_mul]

end LinkSums

/-- One-sided derivative at `t = 0` of a Dirichlet-type series, via Abel's limit theorem. -/
lemma abel_deriv {f : ℕ → ℂ} {l : ℂ}
    (h0 : Tendsto (fun R => ∑ n ∈ Finset.range R, f n) atTop (𝓝 0))
    (h1 : Tendsto (fun R => ∑ n ∈ Finset.range R, f n / n) atTop (𝓝 l)) {G : ℝ → ℂ}
    (hG : ∀ t, 0 < t → Tendsto
      (fun R => ∑ n ∈ Finset.range R, (rexp (-π * n * t) : ℂ) * (f n / n)) atTop (𝓝 (G t))) :
    Tendsto (fun t : ℝ => (G t - l) / t) (𝓝[>] 0) (𝓝 (π * f 0)) := by
  have hf0 : Tendsto f atTop (𝓝 0) := by
    have := (h0.comp (tendsto_add_atTop_nat 1)).sub h0
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    simp [Finset.sum_range_succ]
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto f hf0).exists_norm_le
  have hM : ∀ n, ‖f n‖ ≤ M := fun n => hM _ (mem_range_self n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- `m n = n * (f n / n)`
  have hm1 : ∀ n : ℕ, ‖f n / n‖ ≤ M := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hM0
    · rw [norm_div, Complex.norm_natCast]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_self (norm_nonneg _) this).trans (hM n)
  have hm2 : ∀ n : ℕ, ‖(n : ℂ) * (f n / n)‖ ≤ M := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hM0
    · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [mul_div_cancel₀ _ this]; exact hM n
  have hpow : ∀ (n : ℕ) (t : ℝ), (rexp (-π * n * t) : ℂ) = (rexp (-π * t) : ℂ) ^ n := fun n t => by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hsum : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => rexp (-π * n * t) := fun t ht => by
    have := summable_geometric_of_lt_one (Real.exp_pos (-π * t)).le
      ((Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])).trans_eq Real.exp_zero)
    refine this.congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hnorm : ∀ (n : ℕ) (t : ℝ) (z : ℂ), ‖z‖ ≤ M →
      ‖(rexp (-π * n * t) : ℂ) * z‖ ≤ M * rexp (-π * n * t) := fun n t z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
  have hS : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => (rexp (-π * n * t) : ℂ) * (f n / n) :=
    fun t ht => Summable.of_norm_bounded ((hsum t ht).mul_left M) fun n => hnorm n t _ (hm1 n)
  have hGt : ∀ t : ℝ, 0 < t → G t = ∑' n : ℕ, (rexp (-π * n * t) : ℂ) * (f n / n) := fun t ht =>
    tendsto_nhds_unique (hG t ht) (hS t ht).hasSum.tendsto_sum_nat
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s : ℝ => ∑' n : ℕ, (rexp (-π * n * s) : ℂ) * (f n / n))
      (∑' n : ℕ, (-π : ℂ) * ((rexp (-π * n * t) : ℂ) * (n * (f n / n)))) t := fun t ht => by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (t / 2)) (y₀ := t)
      (g' := fun (n : ℕ) (s : ℝ) => (-π : ℂ) * ((rexp (-π * n * s) : ℂ) * (n * (f n / n))))
      (u := fun n : ℕ => π * (M * rexp (-π * n * (t / 2))))
      (((hsum _ (half_pos ht)).mul_left M).mul_left π) isOpen_Ioi isPreconnected_Ioi
      (fun n s _ => ?_) (fun n s hs => ?_) (mem_Ioi.mpr (half_lt_self ht)) (hS t ht)
      (mem_Ioi.mpr (half_lt_self ht))
    · have e1 : HasDerivAt (fun s : ℝ => rexp (-π * n * s)) (rexp (-π * n * s) * (-π * n)) s := by
        have := ((hasDerivAt_id s).const_mul (-π * n)).exp
        simpa using this
      have e2 := (e1.ofReal_comp).mul_const (f n / n)
      refine e2.congr_deriv ?_
      push_cast; ring
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      refine mul_le_mul_of_nonneg_left ((hnorm n s _ (hm2 n)).trans ?_) Real.pi_pos.le
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0
      have h2 : t / 2 ≤ s := (mem_Ioi.mp hs).le
      have h3 : 0 ≤ π * (n : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hz : Tendsto (fun t : ℝ => rexp (-π * t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => rexp (-π * t)) (𝓝 0) (𝓝 (rexp (-π * 0))) :=
        (by fun_prop : Continuous fun t : ℝ => rexp (-π * t)).tendsto 0
      rw [mul_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, mem_Ioi.mp ht])).trans_eq Real.exp_zero
  have abel : ∀ {g : ℕ → ℂ} {L : ℂ}, Tendsto (fun R => ∑ n ∈ Finset.range R, g n) atTop (𝓝 L) →
      Tendsto (fun t : ℝ => ∑' n : ℕ, (rexp (-π * n * t) : ℂ) * g n) (𝓝[>] 0) (𝓝 L) := by
    intro g L hg
    have := (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hg).comp (tendsto_map.comp hz)
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    refine tsum_congr fun n => ?_
    rw [hpow, mul_comm]
  set H : ℝ → ℂ := fun t => if 0 < t then G t else l with hH
  have hHt : ∀ t : ℝ, 0 < t → H t = G t := fun t ht => if_pos ht
  have hH0 : H 0 = l := if_neg (lt_irrefl 0)
  have hEq : ∀ t : ℝ, 0 < t →
      H =ᶠ[𝓝 t] fun s : ℝ => ∑' n : ℕ, (rexp (-π * n * s) : ℂ) * (f n / n) := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hHt s hs, hGt s hs]
  have hHd : ∀ t : ℝ, 0 < t → HasDerivAt H
      (∑' n : ℕ, (-π : ℂ) * ((rexp (-π * n * t) : ℂ) * (n * (f n / n)))) t := fun t ht =>
    (hder t ht).congr_of_eventuallyEq (hEq t ht)
  have hfin : Tendsto (fun R => ∑ n ∈ Finset.range R, (n : ℂ) * (f n / n)) atTop
      (𝓝 (0 - f 0)) := by
    refine (h0.sub_const (f 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hR
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_div_cancel₀ _ this]
  have hmain : HasDerivWithinAt H (π * f 0) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun t ht => (hHd t ht).differentiableAt.differentiableWithinAt) ?_ self_mem_nhdsWithin ?_
    · rw [ContinuousWithinAt, hH0]
      refine (abel h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hHt t ht, hGt t ht]
    · have := (abel hfin).const_mul (-π : ℂ)
      rw [show (-π : ℂ) * (0 - f 0) = π * f 0 by ring] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [(hHd t ht).deriv, tsum_mul_left]
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)).mp
    (hmain.mono Ioi_subset_Ici_self)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, hHt t ht, hH0, sub_zero, Complex.real_smul, div_eq_inv_mul]
  push_cast; rfl

section LinkF2
open OMA.S_mo_468469

lemma integral_fourier_mul_conj (m n : ℤ) :
    ∫ b : UnitAddCircle, (fourier m b : ℂ) * (starRingEnd ℂ) (fourier n b)
      = if m = n then 1 else 0 := by
  have e : ∀ b : UnitAddCircle, (fourier m b : ℂ) * (starRingEnd ℂ) (fourier n b)
      = fourier (m - n) b := by
    intro b; rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
  simp_rw [e]
  split_ifs with h
  · subst h; simp
  · exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index (sub_ne_zero.mpr h) one_pos)

lemma integral_character_mul_conj {d : ℕ} (ξ η : Frequency d) :
    ∫ x : X d, character ξ x * (starRingEnd ℂ) (character η x) = if ξ = η then 1 else 0 := by
  have e : ∀ x : X d, character ξ x * (starRingEnd ℂ) (character η x)
      = ∏ j, ((fourier (ξ j) (x j) : ℂ) * (starRingEnd ℂ) (fourier (η j) (x j))) := by
    intro x; rw [character, character, map_prod, Finset.prod_mul_distrib]
  rw [integral_congr_ae (Eventually.of_forall e), integral_fintype_prod_volume_eq_prod
    (fun j (b : UnitAddCircle) => (fourier (ξ j) b : ℂ) * (starRingEnd ℂ) (fourier (η j) b))]
  simp_rw [integral_fourier_mul_conj]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma parseval {d : ℕ} (S : Finset (Frequency d)) (c : Frequency d → ℂ) :
    ∫ x : X d, ‖∑ ξ ∈ S, c ξ * character ξ x‖ ^ 2 = ∑ ξ ∈ S, ‖c ξ‖ ^ 2 := by
  have h2 : (∫ x : X d, ((‖∑ ξ ∈ S, c ξ * character ξ x‖ ^ 2 : ℝ) : ℂ))
      = ((∑ ξ ∈ S, ‖c ξ‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ x : X d, ((‖∑ ξ ∈ S, c ξ * character ξ x‖ ^ 2 : ℝ) : ℂ)
        = ∑ ξ ∈ S, ∑ η ∈ S, (c ξ * (starRingEnd ℂ) (c η)) *
          (character ξ x * (starRingEnd ℂ) (character η x)) := by
      intro x
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun η _ => ?_
      rw [map_mul]; ring
    have hcont : ∀ ξ η : Frequency d, Continuous fun x : X d =>
        (c ξ * (starRingEnd ℂ) (c η)) * (character ξ x * (starRingEnd ℂ) (character η x)) :=
      fun ξ η => continuous_const.mul
        ((character_continuous ξ).mul (Complex.continuous_conj.comp (character_continuous η)))
    rw [integral_congr_ae (Eventually.of_forall e), integral_finsetSum]
    swap
    · intro ξ _; exact cont_integrableC (continuous_finsetSum _ fun η _ => hcont ξ η)
    push_cast
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [integral_finsetSum]
    swap
    · intro η _; exact cont_integrableC (hcont ξ η)
    simp_rw [integral_const_mul, integral_character_mul_conj]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos hξ, Complex.mul_conj']
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

lemma energy {d : ℕ} (a : Frequency d → ℂ) (w : ℕ → ℝ) (R : ℕ) :
    ∫ x : X d, ‖∑ n ∈ Finset.range R, (w n : ℂ) * (sh a n x / n)‖ ^ 2
      = ∑ n ∈ Finset.range R, (w n / n) ^ 2 * shellEnergy a n := by
  have e : ∀ x : X d, ∑ n ∈ Finset.range R, (w n : ℂ) * (sh a n x / n)
      = ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => normSquared ξ < R),
        (((w (normSquared ξ) / normSquared ξ : ℝ) : ℂ) * a ξ) * character ξ x := by
    intro x
    rw [sum_ball]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [sh, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [mem_shell.mp hξ]; push_cast; ring
  simp_rw [e]
  rw [parseval, sum_ball]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show shellEnergy a n = ∑ ξ ∈ shell d n, ‖a ξ‖ ^ 2 from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [mem_shell.mp hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma weight_abs_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |(rexp (-π * n * t) - 1) / n| ≤ (π + 1) * t / (1 + n * t) := by
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.add_one_le_exp (-π * n * t)
  have h2 := Real.exp_pos (-π * n * t)
  have h3 : rexp (-π * n * t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hn' ht])
  rw [abs_div, abs_of_pos hn', abs_of_nonpos (by linarith), div_le_div_iff₀ hn' (by positivity)]
  nlinarith [mul_pos (mul_pos hn' ht) h2]

lemma energy_le {E : ℕ → ℝ} (hE0 : ∀ n, 0 ≤ E n) (hE : Tendsto E atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R : ℕ,
      ∑ n ∈ Finset.range R, ((rexp (-π * n * t) - 1) / n) ^ 2 * E n ≤ ε * t := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto E hE).exists_norm_le
  have hM : ∀ n, E n ≤ M := fun n => (le_abs_self _).trans (hM _ (mem_range_self n))
  have hM0 : 0 ≤ M := (hE0 0).trans (hM 0)
  set K : ℝ := (π + 1) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := ε / (4 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (gt_mem_nhds hδ0))
  have hη : 0 < min 1 (ε / (2 * (N * K * M + 1))) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hη] with t ht R
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := (ht.2.trans_le (min_le_left _ _)).le
  have ht2 : t * (N * K * M + 1) ≤ ε / 2 := by
    have := (ht.2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hw : ∀ n : ℕ, ((rexp (-π * n * t) - 1) / n) ^ 2 ≤ K * t ^ 2 / (1 + n * t) ^ 2 := fun n => by
    have := pow_le_pow_left₀ (abs_nonneg _) (weight_abs_le n ht0) 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [div_pow, mul_pow]
  have hw1 : ∀ n : ℕ, ((rexp (-π * n * t) - 1) / n) ^ 2 ≤ K * t ^ 2 := fun n =>
    (hw n).trans (div_le_self (by positivity)
      (one_le_pow₀ (by have : 0 ≤ (n : ℝ) * t := by positivity
                       linarith)))
  have hw2 : ∀ n : ℕ, ((rexp (-π * n * t) - 1) / n) ^ 2
      ≤ 2 * K * t * (1 / (1 + (n : ℕ) * t) - 1 / (1 + ((n + 1 : ℕ) : ℝ) * t)) := fun n => by
    refine (hw n).trans ?_
    have h0 : 0 ≤ (n : ℝ) * t := by positivity
    push_cast
    have e : 1 / (1 + (n : ℝ) * t) - 1 / (1 + ((n : ℝ) + 1) * t)
        = t / ((1 + n * t) * (1 + (n + 1) * t)) := by
      have h1 : 1 + (n : ℝ) * t ≠ 0 := by positivity
      have h2 : 1 + ((n : ℝ) + 1) * t ≠ 0 := by positivity
      field_simp; ring
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 + ((n : ℝ) + 1) * t ≤ 2 * (1 + n * t) := by nlinarith
    have h4 : 0 ≤ K * t ^ 2 * (1 + n * t) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have hsplit : ∀ n : ℕ, ((rexp (-π * n * t) - 1) / n) ^ 2 * E n
      ≤ (if n < N then K * t ^ 2 * M else 0)
        + δ * (2 * K * t * (1 / (1 + (n : ℕ) * t) - 1 / (1 + ((n + 1 : ℕ) : ℝ) * t))) := fun n => by
    have hw0 := sq_nonneg ((rexp (-π * n * t) - 1) / n)
    split_ifs with hn
    · have h1 := mul_le_mul (hw1 n) (hM n) (hE0 n) (by positivity)
      have h2 := mul_nonneg hδ0.le (hw0.trans (hw2 n))
      linarith
    · have h1 := mul_le_mul (hw2 n) (hN n (not_lt.mp hn)).le (hE0 n) (hw0.trans (hw2 n))
      linarith
  refine (Finset.sum_le_sum fun n _ => hsplit n).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun n : ℕ => 1 / (1 + (n : ℝ) * t)), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.range R).filter (· < N)).card : ℝ) ≤ N := by
    have : (Finset.range R).filter (· < N) ⊆ Finset.range N := fun n hn =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range N).le
  have h1 : (((Finset.range R).filter (· < N)).card : ℝ) * (K * t ^ 2 * M) ≤ N * (K * t ^ 2 * M) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have h2 : 1 / (1 + ((0 : ℕ) : ℝ) * t) - 1 / (1 + (R : ℝ) * t) ≤ 1 := by
    have : 0 ≤ 1 / (1 + (R : ℝ) * t) := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero, div_one]; linarith
  have h3 : δ * (2 * K * t * (1 / (1 + ((0 : ℕ) : ℝ) * t) - 1 / (1 + (R : ℝ) * t)))
      ≤ δ * (2 * K * t * 1) := by gcongr
  have h4 : δ * (2 * K * t * 1) = ε / 2 * t := by rw [hδ]; field_simp; ring
  have h5 : N * (K * t ^ 2 * M) ≤ ε / 2 * t := by
    have := mul_le_mul_of_nonneg_right ht2 ht0.le
    nlinarith
  linarith

lemma fatou_sq {d : ℕ} {f : ℕ → X d → ℝ} {g : X d → ℝ} (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n, ∫ x, f n x ^ 2 ≤ B) : ∫ x, g x ^ 2 ≤ B := by
  have hg : Measurable g :=
    measurable_of_tendsto_metrizable (fun n => (hf n).measurable) (tendsto_pi_nhds.mpr hlim)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hg.pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hB0 ?_
  calc ∫⁻ x, ENNReal.ofReal (g x ^ 2)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x ^ 2)) atTop :=
        lintegral_congr fun x =>
          (((ENNReal.continuous_ofReal.tendsto _).comp ((hlim x).pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x ^ 2)) atTop :=
        lintegral_liminf_le fun n => ((hf n).measurable.pow_const 2).ennreal_ofReal
    _ ≤ ENNReal.ofReal B := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
        rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => f n x ^ 2)
          (((hf n).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun x => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hB n)

end LinkF2

open OMA.S_mo_468469 in
/-- Fourier side: the hypotheses of the problem give those of `mat` for `Re (c * F)`. -/
theorem link {d : ℕ} (c : ℂ) (a : Frequency d → ℂ) (F : Torus d → ℂ)
    (h0 : ∀ x, Tendsto (fun R => seriesPartial a R x) atTop (𝓝 0))
    (hs : Tendsto (shellEnergy a) atTop (𝓝 0))
    (hp : ∀ x, Tendsto (fun R => primitivePartial a R x) atTop (𝓝 (F x)))
    (hF : MemLp F 2 volume)
    (hL : Tendsto (fun R => eLpNorm (fun x => primitivePartial a R x - F x) 2 volume)
      atTop (𝓝 0)) :
    ∃ b : ℝ, (∀ x, Tendsto (fun t => (P t (fun y => (c * F y).re) x - (c * F x).re) / t)
        (𝓝[>] 0) (𝓝 b)) ∧
      Tendsto (fun t => (∫ x, (P t (fun y => (c * F y).re) x - (c * F x).re) ^ 2) / t)
        (𝓝[>] 0) (𝓝 0) := by
  have hFi : Integrable F := hF.integrable (by norm_num)
  have hsh0 : ∀ x : X d, sh a 0 x = a 0 := fun x => by
    have : shell d 0 = {0} := by
      ext ξ
      rw [mem_shell, Finset.mem_singleton]
      constructor
      · intro h
        ext j
        have h1 := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ _)
        simpa using h1
      · rintro rfl; simp [normSquared]
    rw [sh, this, Finset.sum_singleton]
    simp [character]
  refine ⟨(c * (π * a 0)).re, fun x => ?_, ?_⟩
  · have h := abel_deriv (f := fun n => sh a n x) (l := F x)
      (G := fun t => ∫ y : X d, (p t (x - y) : ℂ) * F y)
      ((h0 x).congr fun R => seriesPartial_eq a R x)
      ((hp x).congr fun R => primitivePartial_eq a R x) (fun t ht => heat_lim a F hF hL x ht)
    have h2 := (Complex.continuous_re.tendsto _).comp (h.const_mul c)
    simp only [hsh0] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [P_re c hFi x ht]
    simp only [Function.comp_apply]
    rw [← mul_div_assoc, Complex.div_ofReal_re, mul_sub, Complex.sub_re]
  · have hE0 : ∀ n, 0 ≤ shellEnergy a n := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [energy_le hE0 hs (ε := ε / (2 * (‖c‖ ^ 2 + 1))) (by positivity),
      self_mem_nhdsWithin] with t hE ht
    have ht : 0 < t := ht
    have hB : ∫ x, (P t (fun y => (c * F y).re) x - (c * F x).re) ^ 2
        ≤ ‖c‖ ^ 2 * (ε / (2 * (‖c‖ ^ 2 + 1)) * t) := by
      refine fatou_sq (f := fun R x => (c * ∑ n ∈ Finset.range R,
        ((rexp (-π * n * t) - 1 : ℝ) : ℂ) * (sh a n x / n)).re) (fun R => ?_) (fun x => ?_)
        (by positivity) fun R => ?_
      · exact Complex.continuous_re.comp (continuous_const.mul (continuous_finsetSum _ fun n _ =>
          continuous_const.mul ((sh_continuous a n).div_const _)))
      · have h1 := (heat_lim a F hF hL x ht).sub
          ((hp x).congr fun R => primitivePartial_eq a R x)
        have h2 := (Complex.continuous_re.tendsto _).comp (h1.const_mul c)
        rw [mul_sub, Complex.sub_re, ← P_re c hFi x ht] at h2
        refine h2.congr fun R => ?_
        simp only [Function.comp_apply]
        rw [← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast; ring
      · have hc : Continuous fun x : X d => ∑ n ∈ Finset.range R,
            ((rexp (-π * n * t) - 1 : ℝ) : ℂ) * (sh a n x / n) :=
          continuous_finsetSum _ fun n _ =>
            continuous_const.mul ((sh_continuous a n).div_const _)
        have hen := energy a (fun n => rexp (-π * n * t) - 1) R
        set D : X d → ℂ := fun x => ∑ n ∈ Finset.range R,
          ((rexp (-π * n * t) - 1 : ℝ) : ℂ) * (sh a n x / n) with hD
        have hci : ∀ {g : X d → ℝ}, Continuous g → Integrable g := fun hg =>
          hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi1 : Integrable fun x : X d => (c * D x).re ^ 2 :=
          hci ((Complex.continuous_re.comp (continuous_const.mul hc)).pow 2)
        have hi2 : Integrable fun x : X d => ‖c‖ ^ 2 * ‖D x‖ ^ 2 :=
          hci (continuous_const.mul (hc.norm.pow 2))
        refine (integral_mono hi1 hi2 fun x => ?_).trans ?_
        · simp only
          rw [← mul_pow, ← norm_mul]
          exact sq_le_sq' (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (Complex.re_le_norm _)
        · rw [integral_const_mul, show ∫ x : X d, ‖D x‖ ^ 2 = _ from hen]
          exact mul_le_mul_of_nonneg_left (hE R) (by positivity)
    have h0 : 0 ≤ ∫ x, (P t (fun y => (c * F y).re) x - (c * F x).re) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ ht]
    refine hB.trans_lt ?_
    have : ‖c‖ ^ 2 * (ε / (2 * (‖c‖ ^ 2 + 1)) * t)
        = (‖c‖ ^ 2 / (‖c‖ ^ 2 + 1)) * (ε * t) / 2 := by field_simp
    rw [this]
    have h1 : ‖c‖ ^ 2 / (‖c‖ ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : 0 < ε * t := by positivity
    nlinarith

end MO468

open OMA.S_mo_468469 in
theorem OMA.solution : type_of% @OMA.S_mo_468469.main := by
  intro d _ a F h0 hs hp hF hL
  have key : ∀ c : ℂ, Continuous fun x => (c * F x).re := fun c => by
    obtain ⟨b, h1, h2⟩ := MO468.link c a F h0 hs hp hF hL
    exact MO468.mat _ (hF.const_mul c).re b h1 h2
  have hc : Continuous F := by
    have hre : Continuous fun x => (F x).re := by simpa using key 1
    have him : Continuous fun x => (F x).im := by simpa using key (-Complex.I)
    have := (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := Complex.I)))
    exact this.congr fun x => Complex.re_add_im (F x)
  have : {x | ¬ ContinuousAt F x} = ∅ := by
    ext x; simp [hc.continuousAt]
  rw [this, dimH_empty]
  exact zero_le
