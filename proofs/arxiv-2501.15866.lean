import OMAStatements.S_arxiv_2501_15866

namespace Proof_S_arxiv_2501_15866

open scoped BigOperators
open Filter Complex

private theorem triangle_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem triangle_twice (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [triangle_succ, Nat.mul_add, ih]
      ring

private noncomputable def term (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (q : ℂ) ^ (n * (n + 1) / 2) * z ^ n

private theorem term_zero (q : ℝ) (z : ℂ) : term q z 0 = 1 := by
  simp [term]

private theorem term_succ (q : ℝ) (z : ℂ) (n : ℕ) :
    term q z (n + 1) = term q z n * ((q : ℂ) ^ (n + 1) * z) := by
  simp only [term, triangle_succ, pow_add, pow_one]
  ring

private theorem norm_term_succ {q : ℝ} (hq : 0 ≤ q) (z : ℂ) (n : ℕ) :
    ‖term q z (n + 1)‖ = ‖term q z n‖ * (q ^ (n + 1) * ‖z‖) := by
  rw [term_succ]
  simp [norm_pow, abs_of_nonneg hq]

private theorem tendsto_term_ratio {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ q ^ (n + 1) * ‖z‖) atTop (nhds 0) := by
  simpa [pow_succ, mul_assoc] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (q * ‖z‖)

private theorem summable_term {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Summable (term q z) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(tendsto_term_ratio hq hq' z).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  rw [norm_term_succ hq.le, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)

private theorem geometric_bound {f : ℕ → ℂ} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, ‖f n‖ ≤ C * r ^ n) :
    Summable f ∧ ‖∑' n, f n‖ ≤ C * (1 - r)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hr hr').mul_left C
  have hf := hg.of_norm_bounded h
  refine ⟨hf, (norm_tsum_le_tsum_norm hf.norm).trans ?_⟩
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hr hr'] using hf.norm.tsum_mono hg h

open OMA.S_arxiv_2501_15866

-- The same terms majorize their first differences after scaling by qz.
private lemma disk {q : ℝ} (hq : 0 < q) (h : q < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (he : partialTheta q z = 0) : False := by
  let f := term q z
  have hs : Summable f := summable_term hq h z
  have ht := (summable_nat_add_iff 1).mpr hs
  change ∑' n, f n = 0 at he
  have e := hs.tsum_eq_zero_add
  rw [he,show f 0=1 from term_zero ..] at e
  have b (n : ℕ) : ‖q*z*f n - f (n+1)‖ ≤ q*(‖f n‖-‖f (n+1)‖) := by
    have hp : q^(n+1) ≤ q := by
      simpa using (pow_le_pow_of_le_one hq.le h.le (by omega : 1 ≤ n+1))
    dsimp [f]
    rw [norm_term_succ hq.le,term_succ,mul_comm _ (term q z n),← mul_sub,← sub_mul,
      ← Complex.ofReal_pow,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp)]
    have t : (q-q^(n+1))*‖z‖ ≤ q*(1-q^(n+1)*‖z‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hz hq.le,
        mul_le_mul_of_nonneg_right h.le (show 0 ≤ q^(n+1)*‖z‖ by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left t (norm_nonneg (term q z n))]
  have t := (norm_tsum_le_tsum_norm ((hs.mul_left (q*z)).sub ht).norm).trans
    (((hs.mul_left (q*z)).sub ht).norm.tsum_mono ((hs.norm.sub ht.norm).mul_left q) b)
  rw [(hs.mul_left (q*z)).tsum_sub ht,tsum_mul_left,he,eq_neg_of_add_eq_zero_right e.symm,
    tsum_mul_left,hs.norm.tsum_sub ht.norm,hs.norm.tsum_eq_zero_add] at t
  simp [f,term_zero] at t
  linarith

private lemma functional {q : ℝ} (hq : 0 < q) (h : q < 1) (z : ℂ) :
    partialTheta q z = 1 + q*z*partialTheta q (q*z) := by
  change ∑' n,term q z n = 1+q*z*∑' n,term q (q*z) n
  rw [(summable_term hq h z).tsum_eq_zero_add,term_zero,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [term_succ]
  simp only [term,mul_pow,pow_succ]
  ring

-- At a point w of norm at most three, the series differs from 1 by at most 1/2.
private lemma nearOne {q : ℝ} (hq : 0 < q) (h : q ≤ 1/9) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖partialTheta q w - 1‖ ≤ 1/2 := by
  have t (n : ℕ) : ‖term q w n‖ ≤ (1/3 : ℝ)^n := by
    induction n with
    | zero => simp [term_zero]
    | succ n ih =>
      rw [norm_term_succ hq.le,pow_succ (1/3:ℝ)]
      have hh : q^(n+1) ≤ 1/9 := le_trans (by
        simpa using pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith) (by omega : 1 ≤ n+1)) h
      gcongr
      exact (mul_le_mul hh hw (norm_nonneg _) (by norm_num)).trans (by norm_num)
  change ‖(∑' n,term q w n) - 1‖ ≤ _
  rw [(summable_term hq (by linarith) w).tsum_eq_zero_add,term_zero,add_sub_cancel_left]
  refine (geometric_bound (C:=1/3) (r:=1/3) (by norm_num) (by norm_num)
    (fun n => by rw [← pow_succ'];exact t (n+1))).2.trans (by norm_num)

private lemma small {q : ℝ} (hq : 0 < q) (h : q ≤ 1/9) (z : ℂ) (hz : 0 ≤ z.re) :
    1/2 ≤ ‖partialTheta q z‖ := by
  have hq' : q < 1 := by linarith
  obtain ⟨n,hn⟩ := ((tendsto_term_ratio hq hq' z).eventually_le_const
    (show (0:ℝ) < 3 by norm_num)).exists
  induction n generalizing z
  all_goals
    let w := (q:ℂ)*z
    have hw : ‖w‖=q*‖z‖ := by simp [w,abs_of_pos hq]
    have hr : 0 ≤ w.re := by simpa [w] using mul_nonneg hq.le hz
    rw [functional hq hq']
    change 1/2 ≤ ‖1 + w * partialTheta q w‖
    by_cases hc : ‖w‖ ≤ 3
    · have h₁ : 1 ≤ ‖1+w‖ := by
        simpa using (show 1 ≤ (1+w).re from by simp [hr]).trans (re_le_norm _)
      have h₂ : ‖w‖ ≤ ‖1+w‖ := by
        apply Real.sqrt_le_sqrt
        simp [normSq_add]
        linarith
      have t := norm_add_le (1+w*partialTheta q w) (-(w*(partialTheta q w-1)))
      rw [show 1+w*partialTheta q w+ -(w*(partialTheta q w-1))=1+w by ring,
        norm_neg,norm_mul w] at t
      linarith [mul_le_mul_of_nonneg_left (nearOne hq h hc) (norm_nonneg w)]
    first
    | rw [hw] at hc
      simp at hn
      exact (hc hn).elim
    | rename_i n ih
      have b := ih w hr (by rw [hw,← mul_assoc,← pow_succ]; exact hn)
      have t := norm_sub_le (1+w*partialTheta q w) 1
      rw [add_sub_cancel_left,norm_one,norm_mul] at t
      nlinarith

private noncomputable def bilateralTerm (a : ℝ) (u : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (-(a : ℂ) / 2 * (n : ℂ)^2 + u * n)

private theorem bilateral_term_nonneg {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0)
    (n : ℕ) :
    bilateralTerm (-Real.log q) (Complex.log z - ((-Real.log q : ℝ) : ℂ) / 2) n =
      term q z n := by
  have ht : (2 : ℂ) * (↑(n * (n + 1) / 2) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast triangle_twice n
  have h : (-(↑(-Real.log q) : ℂ) / 2 * ((n : ℂ)^2) +
      (Complex.log z - (↑(-Real.log q) : ℂ) / 2) * n) =
      (↑(n * (n + 1) / 2) : ℂ) * (↑(Real.log q) : ℂ) + (n : ℂ) * Complex.log z := by
    push_cast
    linear_combination (-(↑(Real.log q) : ℂ) / 2) * ht
  rw [bilateralTerm, Int.cast_natCast, h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    ← Complex.ofReal_exp, Real.exp_log hq, Complex.exp_log hz]
  rfl

-- The negative-index terms form a tail dominated by a geometric series.
private theorem bilateral_negative_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 5 ≤ ‖z‖) :
    Summable (fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ∧
      ‖∑' n : ℕ, bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))‖ ≤ 1 / 4 := by
  have hR : 0 < ‖z‖ := by linarith
  have hpow : Real.exp (-Real.log ‖z‖) ≤ 1 / 5 := by
    rw [Real.exp_neg, Real.exp_log hR]
    exact inv_le_comm₀ hR (by norm_num) |>.2 (by simpa using hz)
  have h := geometric_bound (C := 1 / 5) (r := 1 / 5) (by norm_num) (by norm_num) (f :=
    fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ?_
  · have hc : (1 / 5 : ℝ) * (1 - 1 / 5)⁻¹ = 1 / 4 := by norm_num
    rwa [hc] at h
  · intro n
    have hcalc : ‖bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(↑n + 1))‖ =
        Real.exp (-a / 2 * ((n : ℝ) + 1) * n - ((n : ℝ) + 1) * Real.log ‖z‖) := by
      rw [bilateralTerm, Complex.norm_exp]
      push_cast
      simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.log_re]
      ring
    rw [hcalc, ← pow_succ']
    calc
      _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log ‖z‖)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hp := mul_nonneg (mul_nonneg ha.le (show 0 ≤ (n : ℝ) + 1 by positivity))
          (show 0 ≤ (n : ℝ) by positivity)
        nlinarith
      _ = Real.exp (-Real.log ‖z‖) ^ (n + 1) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hpow _

private noncomputable def transformed (t v d : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((-Real.pi / t : ℝ) : ℂ) * ((n : ℂ) - (v : ℂ) + (d : ℂ) * I)^2)

private theorem transformed_norm (t v d : ℝ) (n : ℤ) :
    ‖transformed t v d n‖ = Real.exp ((Real.pi / t) * (d^2 - ((n : ℝ) - v)^2)) := by
  rw [transformed, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem exp_neg_four_bound : Real.exp (-4) ≤ 1 / 16 := by
  rw [Real.exp_neg]
  have h : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
  rw [h]
  have he : 2 ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 4
  exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by norm_num at hp ⊢; exact hp)

private theorem transformed_term_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 8)
    (hv : |v| ≤ 1 / 4) {n : ℤ} (hn : 1 ≤ |(n : ℝ)|) :
    ‖transformed t v d n‖ ≤ ‖transformed t v d 0‖ * Real.exp (-4 * |(n : ℝ)|) := by
  rw [transformed_norm, transformed_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Int.cast_zero, zero_sub, neg_sq]
  have hp : 8 ≤ Real.pi / t := (le_div_iff₀ ht).2 (by linarith [Real.pi_gt_three])
  have hm : (n : ℝ) * v ≤ |(n : ℝ)| * (1 / 4) := calc
    _ ≤ |(n : ℝ) * v| := le_abs_self _
    _ = |(n : ℝ)| * |v| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hx : |(n : ℝ)| / 2 ≤ ((n : ℝ) - v)^2 - v^2 := by
    have ha := mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr hn)
    nlinarith only [ha, hm, sq_abs (n : ℝ)]
  have hy := mul_le_mul hp hx (by positivity : 0 ≤ |(n : ℝ)| / 2)
    (le_trans (by norm_num : (0 : ℝ) ≤ 8) hp)
  nlinarith only [hy]

private theorem transformed_sum_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 8)
    (hv : |v| ≤ 1 / 4) :
    ‖transformed t v d 0‖ * (13 / 15) ≤ ‖∑' n : ℤ, transformed t v d n‖ := by
  let C := ‖transformed t v d 0‖
  have aux (g : ℕ → ℤ) (hg : ∀ n, |(g n:ℝ)| = n+1) :
      Summable (fun n => transformed t v d (g n)) ∧
      ‖∑' n, transformed t v d (g n)‖ ≤ C/15 := by
    rw [show C/15=C/16*(1-1/16)⁻¹ by ring]
    apply geometric_bound (by norm_num) (by norm_num)
    intro n
    have h : 1 ≤ |(g n:ℝ)| := by rw [hg]; simp
    refine (transformed_term_bound ht ht' hv h).trans ?_
    rw [hg, mul_comm (-4:ℝ),← Nat.cast_succ, Real.exp_nat_mul]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_bound _) (norm_nonneg _)).trans
        (by rw [pow_succ']; unfold C; exact le_of_eq (by ring))
  have hp := aux (fun n => (n:ℤ)+1) (by intro n;push_cast; exact abs_of_nonneg (by positivity))
  have hn := aux (fun n => -((n:ℤ)+1)) (by intro n;push_cast;rw [abs_neg,abs_of_nonneg (by positivity)])
  have hpos : Summable (fun n : ℕ ↦ transformed t v d (n : ℤ)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hp.1
  rw [tsum_of_nat_of_neg_add_one hpos hn.1,hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  have h (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
    simpa using norm_sub_norm_le a (-b)
  refine le_trans ?_ (h _ _)
  have hk := h (transformed t v d 0) (∑' n : ℕ, transformed t v d ((n:ℤ)+1))
  unfold C at hp hn
  linarith [hp.2,hn.2]

-- Apply the Gaussian transformation and bound the transformed sum by its term at zero.
private theorem bilateral_large_bound {a b φ : ℝ} (ha : 0 < a) (ha' : a ≤ 9 / 4)
    (hb : Real.log 5 ≤ b) (hφ : |φ| ≤ Real.pi / 2) :
    1 / 4 < ‖∑' n : ℤ, bilateralTerm a
      ((↑(b - a / 2) : ℂ) + (φ : ℂ) * I) n‖ := by
  let t := a / (2 * Real.pi)
  let v := φ / (2 * Real.pi)
  let d := (b - a / 2) / (2 * Real.pi)
  let u : ℂ := (↑(b - a / 2) : ℂ) + (φ : ℂ) * I
  have hπ := Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 3 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hv : |v| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith
  have hL : Real.pi / 2 ≤ Real.log 5 := by
    linarith [Real.pi_lt_d2, Real.log_five_gt_d9]
  have hL' : Real.log 5 ≤ 2 := by linarith [Real.log_five_lt_d9]
  have hsq : (b - a / 2)^2 ≥ (Real.log 5 - a / 2)^2 := by
    have hpos : 0 ≤ Real.log 5 - a / 2 := by linarith [Real.log_five_gt_d9]
    exact pow_le_pow_left₀ hpos (by linarith) _
  have hφsq : φ^2 ≤ (Real.log 5)^2 := by
    rw [← sq_abs φ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ.trans hL) _
  have hExp : -1 ≤ (Real.pi / t) * (d^2 - v^2) := by
    have he : (Real.pi / t) * (d^2 - v^2) = ((b - a / 2)^2 - φ^2) / (2 * a) := by
      dsimp [t, d, v]
      field_simp [hπ.ne', ha.ne']
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).2
    nlinarith [mul_le_mul_of_nonneg_left hL' ha.le, sq_nonneg a]
  have hC : 1 / 3 < ‖transformed t v d 0‖ := by
    rw [transformed_norm]
    simp only [Int.cast_zero, zero_sub, neg_sq]
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr hExp)
    rw [Real.exp_neg]
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).2 Real.exp_one_lt_three
  have hsum := transformed_sum_bound ht ht' hv (d := d)
  have htcast : (t : ℂ) = (a : ℂ) / (2 * (Real.pi : ℂ)) := by
    simp [t, Complex.ofReal_div, Complex.ofReal_mul]
  have hleft (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (n : ℂ)^2 +
        2 * (Real.pi : ℂ) * (u / ↑(2 * Real.pi : ℝ)) * n) = bilateralTerm a u n := by
    rw [bilateralTerm, htcast]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
  have hshift : I * (u / ↑(2 * Real.pi : ℝ)) = -(v : ℂ) + (d : ℂ) * I := by
    apply Complex.ext <;> simp only [u,v,d,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im] <;> simp
  have hright (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
        ((n : ℂ) + I * (u / ↑(2 * Real.pi : ℝ)))^2) = transformed t v d n := by
    simp only [transformed,hshift,Complex.ofReal_div,Complex.ofReal_neg]
    congr 2
    ring
  have h := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht)
    (u / ↑(2 * Real.pi : ℝ))
  simp_rw [hleft, hright] at h
  change 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖
  rw [h, norm_mul, norm_div, norm_one]
  have hfactor : 1 ≤ 1 / ‖(t : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
      Complex.norm_of_nonneg ht.le]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2
      (by simpa using Real.rpow_le_one ht.le (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (norm_nonneg _) hfactor)
  linarith

private theorem large_q_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hq4 : 1 / 9 ≤ q)
    {z : ℂ} (hre : 0 ≤ z.re) (hz : 5 ≤ ‖z‖) :
    OMA.S_arxiv_2501_15866.partialTheta q z ≠ 0 := by
  let a := -Real.log q
  let u := Complex.log z - (a : ℂ) / 2
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq')
  have ha' : a ≤ 9 / 4 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 9) hq4
    rw [one_div, Real.log_inv, show (9:ℝ) = 3^2 by norm_num, Real.log_pow] at h
    dsimp [a]
    norm_num at h
    linarith [Real.log_three_lt_d9]
  have hz' : z ≠ 0 := by
    intro he
    norm_num [he] at hz
  have hu : u = (↑(Real.log ‖z‖ - a / 2) : ℂ) + (z.arg : ℂ) * I := by
    apply Complex.ext <;> simp [u, Complex.log_re, Complex.log_im, Complex.mul_re, Complex.mul_im]
  have hlarge : 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖ := by
    rw [hu]
    exact bilateral_large_bound ha ha' (Real.log_le_log (by norm_num) hz)
      (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  have hneg := bilateral_negative_bound ha hz
  have hterm (n : ℕ) : bilateralTerm a u n = term q z n :=
    bilateral_term_nonneg hq hz' n
  have hpos : Summable (fun n : ℕ ↦ bilateralTerm a u n) := by
    simp_rw [hterm]
    exact summable_term hq hq' z
  intro hzero
  change (∑' n, term q z n) = 0 at hzero
  rw [tsum_of_nat_of_neg_add_one hpos hneg.1] at hlarge
  simp_rw [hterm] at hlarge
  rw [hzero, zero_add] at hlarge
  exact (not_lt_of_ge hneg.2) hlarge

end Proof_S_arxiv_2501_15866

open Proof_S_arxiv_2501_15866

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15866.main := by
  intro q hq hq' z _ hre hzero
  refine ⟨lt_of_not_ge (fun h => disk hq hq' h hzero),?_⟩
  rcases le_total (1/9 : ℝ) q with h|h
  · exact lt_of_not_ge (fun t => large_q_bound hq hq' h hre t hzero)
  have b := small hq h z hre
  norm_num [hzero] at b
