import OMAStatements.S_mo_282319_c2
import Mathlib

namespace ACont
open Finset Filter Topology OMA.S_mo_282319_c2

lemma prod_eq_asc (s : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval s = ∏ i ∈ range n, (s + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

lemma choose_eq (s : ℂ) (n : ℕ) :
    Ring.choose (s + n - 1) n = (∏ i ∈ range n, (s + i)) / (n.factorial : ℂ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, prod_eq_asc, nsmul_eq_mul] at h
  have hc : Ring.choose (s + n - 1) n = Ring.multichoose s n := by
    unfold Ring.choose; congr 1; ring
  rw [hc, ← h]
  field_simp [Nat.cast_ne_zero.2 n.factorial_ne_zero]

lemma binom_hasSum (s x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (∏ i ∈ range n, (s + i)) / (n.factorial : ℂ) * x ^ n)
      (1 / (1 - x) ^ s) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum
    (y := x) (by simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← NNReal.coe_lt_one] using hx)
  simp only [zero_add] at h
  refine Eq.mp (congrArg (fun f => HasSum f _) (funext fun n => ?_)) h
  rw [FormalMultilinearSeries.ofScalars_apply_eq, choose_eq, smul_eq_mul]

lemma prod_bound (R : ℕ) (s : ℂ) (hs : ‖s‖ ≤ R) (n : ℕ) :
    ‖(∏ i ∈ range n, (s + i)) / (n.factorial : ℂ)‖ ≤ ((n + R).choose R : ℝ) := by
  have h1 : ‖∏ i ∈ range n, (s + i)‖ ≤ (((R + 1).ascFactorial n : ℕ) : ℝ) := by
    rw [norm_prod]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, Nat.ascFactorial_succ, mul_comm, Nat.cast_mul]
      refine mul_le_mul ?_ ih (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      calc ‖s + n‖ ≤ ‖s‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_natCast]; push_cast; linarith
  have h2 : (R + 1).ascFactorial n = n.factorial * (n + R).choose R := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, add_comm R n]
    congr 1
    rw [← Nat.choose_symm_add]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  rw [h2] at h1
  push_cast at h1
  linarith

/-- summable comparison for the tail of zeta -/
lemma tail_eq (a : ℕ) (w : ℂ) (hw : 1 < w.re) :
    HasSum (fun n : {n : ℕ // a < n} => 1 / ((n : ℕ) : ℂ) ^ w) (zetaTail a w) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.2 hw
  have h0 : (fun n : ℕ => 1 / (n : ℂ) ^ w) 0 = 0 := by
    have : w ≠ 0 := by rintro rfl; simp at hw; linarith
    simp [Complex.zero_cpow this]
  have h1 := hs.sum_add_tsum_subtype_compl (range (a + 1))
  have h2 : ∑ n ∈ range (a + 1), 1 / (n : ℂ) ^ w = ∑ n ∈ Icc 1 a, 1 / (n : ℂ) ^ w := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only at h0
    rw [h0, zero_add]
    rfl
  have h3 : ∑' x : {x // x ∉ range (a + 1)}, 1 / ((x : ℕ) : ℂ) ^ w =
      ∑' n : ({n | a < n} : Set ℕ), 1 / ((n : ℕ) : ℂ) ^ w :=
    Equiv.tsum_eq (Equiv.subtypeEquivRight fun x => by
      simp only [mem_range, Set.mem_setOf_eq]; omega)
      (fun n : ({n | a < n} : Set ℕ) => 1 / ((n : ℕ) : ℂ) ^ w)
  have h4 : zetaTail a w = ∑' n : ({n | a < n} : Set ℕ), 1 / ((n : ℕ) : ℂ) ^ w := by
    unfold zetaTail
    rw [zeta_eq_tsum_one_div_nat_cpow hw, ← h1, h2, h3]
    ring
  rw [h4]
  exact (hs.subtype {n | a < n}).hasSum

lemma tail_bound (a : ℕ) (w : ℂ) (hw : 2 ≤ w.re) :
    ‖zetaTail a w‖ ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ 2) * ((a : ℝ) + 1) ^ (2 - w.re) := by
  have h := tail_eq a w (by linarith)
  have hs2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 (by norm_num)
  have hsub : Summable (fun n : {n : ℕ // a < n} => 1 / ((n : ℕ) : ℝ) ^ 2) :=
    hs2.subtype {n | a < n}
  have hle : ∀ n : {n : ℕ // a < n}, ‖1 / ((n : ℕ) : ℂ) ^ w‖ ≤
      1 / ((n : ℕ) : ℝ) ^ 2 * ((a : ℝ) + 1) ^ (2 - w.re) := by
    rintro ⟨n, hn⟩
    have hn0 : 0 < n := by omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have h1 : (a : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hn0]
    have h2 : (n : ℝ) ^ (2 - w.re) ≤ ((a : ℝ) + 1) ^ (2 - w.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h3 : 1 / (n : ℝ) ^ w.re = 1 / (n : ℝ) ^ 2 * (n : ℝ) ^ (2 - w.re) := by
      rw [Real.rpow_sub hnr, Real.rpow_two]; field_simp
    show 1 / (n : ℝ) ^ w.re ≤ _
    rw [h3]
    gcongr
  rw [← h.tsum_eq]
  refine (tsum_of_norm_bounded (hsub.mul_right _).hasSum hle).trans ?_
  rw [tsum_mul_right]
  gcongr
  exact Summable.tsum_subtype_le (fun n : ℕ => 1 / (n : ℝ) ^ 2) {n | a < n} (fun _ => by positivity) hs2

/-- ratio -/
noncomputable def q (a : ℕ) : ℝ := ((a : ℝ) / (a + 1)) ^ 2

lemma q_nonneg (a : ℕ) : 0 ≤ q a := by unfold q; positivity

lemma q_lt (a : ℕ) : q a < 1 := by
  unfold q
  have : (a : ℝ) / (a + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  exact pow_lt_one₀ (by positivity) this (by norm_num)

lemma summable_choose (a R : ℕ) : Summable (fun j : ℕ => ((j + R).choose R : ℝ) * q a ^ j) :=
  summable_choose_mul_geometric_of_norm_lt_one R
    (by rw [Real.norm_of_nonneg (q_nonneg a)]; exact q_lt a)

noncomputable def K (a R : ℕ) : ℝ := (∑' n : ℕ, 1 / (n : ℝ) ^ 2) * ((a : ℝ) + 1) ^ (2 + 2 * (R : ℝ))

lemma K_nonneg (a R : ℕ) : 0 ≤ K a R := by
  unfold K
  exact mul_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)

lemma contTerm_bound (a R : ℕ) (s : ℂ) (hs : ‖s‖ ≤ R) (j : ℕ) (hj : R + 1 ≤ j) :
    ‖contTerm a s j‖ ≤ K a R * (((j + R).choose R : ℝ) * q a ^ j) := by
  have hre : -(R : ℝ) ≤ s.re := by
    have := (abs_le.1 (Complex.abs_re_le_norm s)).1; linarith
  have hjr : (R : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have hw : (2 * s + 2 * (j : ℂ)).re = 2 * s.re + 2 * j := by simp
  have h1 := tail_bound a (2 * s + 2 * j) (by rw [hw]; linarith)
  have hb1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb0 : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have h2 : ((a : ℝ) + 1) ^ (2 - (2 * s + 2 * (j : ℂ)).re) ≤
      ((a : ℝ) + 1) ^ (2 + 2 * (R : ℝ)) * (1 / ((a : ℝ) + 1) ^ (2 * j)) := by
    have : (1 / ((a : ℝ) + 1) ^ (2 * j)) = ((a : ℝ) + 1) ^ (-(2 * (j : ℝ))) := by
      rw [Real.rpow_neg hb0.le, one_div, ← Real.rpow_natCast]; push_cast; rfl
    rw [this, ← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    rw [hw]; linarith
  have h0 : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := tsum_nonneg fun _ => by positivity
  unfold contTerm coeff
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  calc _ ≤ (((j + R).choose R : ℝ) * (a : ℝ) ^ (2 * j)) *
        ((∑' n : ℕ, 1 / (n : ℝ) ^ 2) * (((a : ℝ) + 1) ^ (2 + 2 * (R : ℝ)) *
          (1 / ((a : ℝ) + 1) ^ (2 * j)))) := by
        refine mul_le_mul ?_ (h1.trans (by gcongr)) (norm_nonneg _) (by positivity)
        gcongr
        exact prod_bound R s hs j
    _ = _ := by
        unfold K q
        rw [← pow_mul, div_pow]; ring

lemma summable_contTerm (a : ℕ) (s : ℂ) : Summable (fun j => ‖contTerm a s j‖) := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖s‖
  rw [← summable_nat_add_iff (R + 1)]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => contTerm_bound a R s hR (j + (R + 1)) (by omega)) ?_
  exact (summable_nat_add_iff (R + 1)).2 ((summable_choose a R).mul_left _)

lemma analytic_term (a j : ℕ) (s : ℂ) (h : 2 * s + 2 * (j : ℂ) ≠ 1) :
    AnalyticAt ℂ (fun s => contTerm a s j) s := by
  have hz : AnalyticAt ℂ riemannZeta (2 * s + 2 * j) := by
    have : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun w hw =>
      (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact this.analyticAt (isOpen_compl_singleton.mem_nhds h)
  have hl : AnalyticAt ℂ (fun s : ℂ => 2 * s + 2 * (j : ℂ)) s := by fun_prop
  have hz' : AnalyticAt ℂ (fun s : ℂ => riemannZeta (2 * s + 2 * (j : ℂ))) s :=
    AnalyticAt.fun_comp (f := fun s : ℂ => 2 * s + 2 * (j : ℂ)) hz hl
  have hd : Differentiable ℂ (fun s : ℂ => ∑ n ∈ Icc 1 a, 1 / (n : ℂ) ^ (2 * s + 2 * (j : ℂ))) := by
    apply Differentiable.fun_sum
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (mem_Icc.1 hn).1
      exact_mod_cast (by omega : n ≠ 0)
    simp only [one_div, ← Complex.cpow_neg]
    intro x
    apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl hn0)
  have hc : Differentiable ℂ (fun s : ℂ => coeff a j s) := by unfold coeff; fun_prop
  unfold contTerm zetaTail
  exact (hc.analyticAt s).mul (hz'.sub (hd.analyticAt s))

lemma analytic_rest (a : ℕ) (E : Finset ℕ) (s : ℂ)
    (h : ∀ j, j ∉ E → 2 * s + 2 * (j : ℂ) ≠ 1) :
    AnalyticAt ℂ (fun s => ∑' j, if j ∈ E then 0 else contTerm a s j) s := by
  obtain ⟨R, hR⟩ := exists_nat_gt ‖s‖
  set f : ℕ → ℂ → ℂ := fun j s => if j ∈ E then 0 else contTerm a s j with hf
  have hle : ∀ j s, ‖f j s‖ ≤ ‖contTerm a s j‖ := by
    intro j s; simp only [hf]; split_ifs <;> simp
  have hsum : ∀ s, Summable (fun j => f j s) := fun s =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hle j s)
      (summable_contTerm a s))
  have hfa : ∀ j x, (j ∉ E → 2 * x + 2 * (j : ℂ) ≠ 1) → AnalyticAt ℂ (f j) x := by
    intro j x hx
    by_cases hj : j ∈ E
    · have : f j = fun _ => 0 := by ext; simp [hf, hj]
      rw [this]; exact analyticAt_const
    · have : f j = fun s => contTerm a s j := by ext; simp [hf, hj]
      rw [this]; exact analytic_term a j x (hx hj)
  have heq : (fun s => ∑' j, f j s) =
      fun s => ∑ j ∈ range (R + 1), f j s + ∑' j, f (j + (R + 1)) s := by
    ext s; exact ((hsum s).sum_add_tsum_nat_add (R + 1)).symm
  show AnalyticAt ℂ (fun s => ∑' j, f j s) s
  rw [heq]
  refine AnalyticAt.add ?_ ?_
  · exact Finset.analyticAt_fun_sum _ fun j _ => hfa j s (h j)
  · have hD : DifferentiableOn ℂ (fun s => ∑' j, f (j + (R + 1)) s) (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((summable_nat_add_iff (R + 1)).2 ((summable_choose a R).mul_left (K a R)))
        (fun j x hx => ?_) Metric.isOpen_ball (fun j x hx => ?_)
      · refine (hfa _ x fun _ hc => ?_).differentiableAt.differentiableWithinAt
        have hx' : ‖x‖ < R := by simpa using hx
        have h1 := (abs_le.1 (Complex.abs_re_le_norm x)).1
        have h2 := congrArg Complex.re hc
        simp at h2
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      · have hx' : ‖x‖ < R := by simpa using hx
        exact (hle _ x).trans (contTerm_bound a R x hx'.le _ (by omega))
    exact hD.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))

lemma ne_one_iff (s : ℂ) (j : ℕ) : 2 * s + 2 * (j : ℂ) ≠ 1 ↔ s ≠ pole j := by
  unfold pole
  constructor
  · rintro h rfl; apply h; ring
  · intro h hc; apply h; linear_combination hc / 2

lemma part2 (a : ℕ) (s : ℂ) (hs : ∀ m : ℕ, s ≠ pole m) : AnalyticAt ℂ (alphaCont a) s := by
  have := analytic_rest a ∅ s fun j _ => (ne_one_iff s j).2 (hs j)
  simp only [notMem_empty, if_false] at this
  exact this

lemma alpha_expand (a : ℕ) (s : ℂ) (n : ℕ) (hn : a < n) :
    HasSum (fun j : ℕ => coeff a j s * (1 / (n : ℂ) ^ (2 * s + 2 * (j : ℂ)))) (alphaTerm a s n) := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have har : (a : ℝ) < n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hx : ‖((a : ℂ) / n) ^ 2‖ < 1 := by
    rw [norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hnr).2 har) (by norm_num)
  have h := (binom_hasSum s _ hx).mul_right (1 / (n : ℂ) ^ (2 * s))
  have hsq : (n : ℂ) ^ (2 * s) = ((n : ℂ) ^ 2) ^ s := by
    have := Complex.natCast_mul_natCast_cpow n n s
    rw [two_mul, Complex.cpow_add _ _ hnc, ← this, sq]
  have hpos : 0 ≤ 1 - ((a : ℝ) / n) ^ 2 := by
    have : ((a : ℝ) / n) ^ 2 < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hnr).2 har) (by norm_num)
    linarith
  have hval : 1 / (1 - ((a : ℂ) / n) ^ 2) ^ s * (1 / (n : ℂ) ^ (2 * s)) = alphaTerm a s n := by
    unfold alphaTerm
    have h1 := Complex.mul_cpow_ofReal_nonneg hpos (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2) s
    push_cast at h1
    rw [hsq, one_div_mul_one_div, ← h1]
    congr 2
    field_simp
  rw [hval] at h
  refine Eq.mp (congrArg (fun f => HasSum f _) (funext fun j => ?_)) h
  have h2 : (n : ℂ) ^ (2 * s + 2 * (j : ℂ)) = (n : ℂ) ^ (2 * s) * (n : ℂ) ^ (2 * j) := by
    rw [Complex.cpow_add _ _ hnc, ← Complex.cpow_natCast (n : ℂ) (2 * j)]
    push_cast; rfl
  unfold coeff
  rw [h2, ← pow_mul, div_pow, one_div, one_div, mul_inv, div_eq_mul_inv ((a : ℂ) ^ (2 * j))]
  ring

lemma double_bound (a R : ℕ) (s : ℂ) (hs : ‖s‖ ≤ R) (n j : ℕ) (hn : a < n) :
    ‖coeff a j s * (1 / (n : ℂ) ^ (2 * s + 2 * (j : ℂ)))‖ ≤
      1 / (n : ℝ) ^ (2 * s.re) * (((j + R).choose R : ℝ) * q a ^ j) := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have har : (a : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hw : (2 * s + 2 * (j : ℂ)).re = 2 * s.re + ((2 * j : ℕ) : ℝ) := by simp
  unfold coeff
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_div (1 : ℂ), norm_one,
    Complex.norm_natCast_cpow_of_pos hn0, hw, Real.rpow_add hnr, Real.rpow_natCast]
  have h1 : (a : ℝ) ^ (2 * j) * (1 / (n : ℝ) ^ (2 * j)) ≤ q a ^ j := by
    unfold q
    rw [← pow_mul, mul_one_div, ← div_pow]
    gcongr
  calc _ = ‖(∏ i ∈ range j, (s + i)) / (j.factorial : ℂ)‖ *
        ((a : ℝ) ^ (2 * j) * (1 / (n : ℝ) ^ (2 * j))) * (1 / (n : ℝ) ^ (2 * s.re)) := by
        field_simp
    _ ≤ (((j + R).choose R : ℝ) * q a ^ j) * (1 / (n : ℝ) ^ (2 * s.re)) := by
        gcongr
        exact prod_bound R s hs j
    _ = _ := by ring

lemma part1 (a : ℕ) (s : ℂ) (hs : 1 / 2 < s.re) :
    Summable (fun n : {n : ℕ // a < n} => ‖alphaTerm a s n‖) ∧ alphaCont a s = alpha a s := by
  obtain ⟨R, hR⟩ := exists_nat_ge ‖s‖
  set T : {n : ℕ // a < n} → ℕ → ℂ :=
    fun n j => coeff a j s * (1 / ((n : ℕ) : ℂ) ^ (2 * s + 2 * (j : ℂ))) with hTdef
  have hs1 : Summable (fun n : {n : ℕ // a < n} => 1 / ((n : ℕ) : ℝ) ^ (2 * s.re)) :=
    (Real.summable_one_div_nat_rpow.2 (by linarith)).subtype {n | a < n}
  have hprod := hs1.mul_of_nonneg (summable_choose a R) (fun _ => by positivity)
    (fun j => mul_nonneg (by positivity) (pow_nonneg (q_nonneg a) j))
  have hTn : Summable (fun p : {n : ℕ // a < n} × ℕ => ‖T p.1 p.2‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => double_bound a R s hR p.1 p.2 p.1.2) hprod
  have hT : Summable (Function.uncurry T) := Summable.of_norm hTn
  have hE : ∀ n : {n : ℕ // a < n}, HasSum (T n) (alphaTerm a s n) := fun n =>
    alpha_expand a s n n.2
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hTn.prod
    rw [← (hE n).tsum_eq]
    exact norm_tsum_le_tsum_norm (hTn.prod_factor n)
  · have h1 : ∀ j, contTerm a s j = ∑' n, T n j := by
      intro j
      have hw : 1 < (2 * s + 2 * (j : ℂ)).re := by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        simp; linarith
      exact ((tail_eq a _ hw).mul_left (coeff a j s)).tsum_eq.symm
    unfold alphaCont alpha
    simp_rw [h1, ← fun n => (hE n).tsum_eq]
    exact hT.tsum_comm

lemma part3 (a : ℕ) (G : ℂ → ℂ) (hG : ∀ s : ℂ, (∀ m : ℕ, s ≠ pole m) → AnalyticAt ℂ G s)
    (hGa : ∀ s : ℂ, 1 / 2 < s.re → G s = alpha a s) (s : ℂ) (hs : ∀ m : ℕ, s ≠ pole m) :
    G s = alphaCont a s := by
  have hU : IsPreconnected (Set.range pole)ᶜ :=
    ((Set.countable_range pole).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected
  have hm : ∀ z : ℂ, z ∈ (Set.range pole)ᶜ ↔ ∀ m : ℕ, z ≠ pole m := by
    intro z; simp [eq_comm]
  have hre : ∀ z : ℂ, 1 / 2 < z.re → ∀ m : ℕ, z ≠ pole m := by
    rintro z hz m rfl
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp [pole] at hz
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 1)
    (fun z hz => hG z ((hm z).1 hz)) (fun z hz => part2 a z ((hm z).1 hz)) hU
    ((hm 1).2 (hre 1 (by norm_num))) ?_ ((hm s).2 hs)
  have : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [this] with z hz
  rw [hGa z hz, (part1 a z hz).2]

lemma pole_add_ne (m i : ℕ) (hi : i < m) : pole m + i ≠ 0 := by
  unfold pole
  intro h
  have h2 : ((1 + 2 * i : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) := by push_cast; linear_combination 2 * h
  have := Nat.cast_injective h2
  omega

lemma prod_pole (m : ℕ) :
    ∏ i ∈ range m, (pole m + i) = (-1) ^ m * (((2 * m).choose m * m.factorial : ℕ) : ℂ) / 4 ^ m := by
  have h1 : ∏ i ∈ range m, (pole m + i) = ∏ i ∈ range m, (-((i : ℂ) + 1 / 2)) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi' => ?_
    have hi := mem_range.1 hi'
    have : ((m - 1 - i : ℕ) : ℂ) = m - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; unfold pole; ring
  have h2 : ∀ m : ℕ, ∏ i ∈ range m, (-((i : ℂ) + 1 / 2)) =
      (-1) ^ m * (((2 * m).choose m * m.factorial : ℕ) : ℂ) / 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom] at h
      rw [prod_range_succ, ih]
      have h' : ((m : ℂ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℂ) =
          2 * (2 * m + 1) * ((2 * m).choose m : ℂ) := by exact_mod_cast h
      rw [Nat.factorial_succ]
      push_cast
      have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [pow_succ (-1 : ℂ), pow_succ (4 : ℂ), mul_neg, ← sub_eq_zero]
      have : -((-1 : ℂ) ^ m * (((2 * m).choose m : ℂ) * (m.factorial : ℂ)) / 4 ^ m * ((m : ℂ) + 1 / 2)) -
          (-1) ^ m * -1 * (((2 * (m + 1)).choose (m + 1) : ℂ) * (((m : ℂ) + 1) * (m.factorial : ℂ))) / (4 ^ m * 4)
          = (-1) ^ m * (m.factorial : ℂ) / (4 ^ m * 4) * (((m : ℂ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℂ)
            - 2 * (2 * m + 1) * ((2 * m).choose m : ℂ)) := by
        field_simp
        ring
      rw [this, h', sub_self, mul_zero]
  rw [h1, h2]

lemma coeff_pole (a m : ℕ) : coeff a m (pole m) = 2 * residue a m := by
  unfold coeff residue
  rw [prod_pole]
  have : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  push_cast
  field_simp

lemma residue_ne (a m : ℕ) (ha : 1 ≤ a) : residue a m ≠ 0 := by
  unfold residue
  have h1 : ((2 * m).choose m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have h2 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [h1, h2]

lemma coeff_deriv (a m : ℕ) :
    HasDerivAt (coeff a m) (2 * residue a m * ∑ i ∈ range m, 1 / (pole m + i)) (pole m) := by
  have h : HasDerivAt (fun s : ℂ => ∏ i ∈ range m, (s + i))
      ((∏ i ∈ range m, (pole m + i)) * ∑ i ∈ range m, 1 / (pole m + i)) (pole m) := by
    have := HasDerivAt.fun_finsetProd (u := range m) (f := fun (i : ℕ) (s : ℂ) => s + i)
      (f' := fun _ => 1) (x := pole m) (fun i _ => (hasDerivAt_id _).add_const _)
    refine this.congr_deriv ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase _ _ hi]
    have := pole_add_ne m i (mem_range.1 hi)
    simp only [smul_eq_mul, mul_one]
    field_simp
  have h2 := (h.div_const (m.factorial : ℂ)).mul_const ((a : ℂ) ^ (2 * m))
  refine h2.congr_deriv ?_
  rw [← coeff_pole]
  unfold coeff
  ring

lemma term_limit (a m : ℕ) :
    Tendsto (fun s => contTerm a s m - residue a m / (s - pole m)) (𝓝[≠] (pole m))
      (𝓝 (2 * residue a m * ((Real.eulerMascheroniConstant : ℂ) - ∑ n ∈ Icc 1 a, 1 / (n : ℂ))
        + residue a m * ∑ i ∈ range m, 1 / (pole m + i))) := by
  have hl : Tendsto (fun s : ℂ => 2 * s + 2 * (m : ℂ)) (𝓝[≠] (pole m)) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℂ => 2 * s + 2 * (m : ℂ)) := by fun_prop
      have := (hc.tendsto (pole m)).mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))
      have he : 2 * pole m + 2 * (m : ℂ) = 1 := by unfold pole; ring
      rwa [he] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ne_one_iff s m).2 hs
  have hz := tendsto_riemannZeta_sub_one_div.comp hl
  have hcont : Continuous (fun s : ℂ => ∑ n ∈ Icc 1 a, 1 / (n : ℂ) ^ (2 * s + 2 * (m : ℂ))) := by
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (mem_Icc.1 hn).1
      exact_mod_cast (by omega : n ≠ 0)
    simp only [one_div, ← Complex.cpow_neg]
    exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
  have hH := (hcont.tendsto (pole m)).mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))
  have hH1 : ∑ n ∈ Icc 1 a, 1 / (n : ℂ) ^ (2 * pole m + 2 * (m : ℂ)) =
      ∑ n ∈ Icc 1 a, 1 / (n : ℂ) := by
    have he : 2 * pole m + 2 * (m : ℂ) = 1 := by unfold pole; ring
    simp [he]
  rw [hH1] at hH
  have hD := coeff_deriv a m
  have hC := hD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))
  have hS := hD.tendsto_slope
  rw [coeff_pole] at hC
  have hall := (hC.mul (hz.sub hH)).add (hS.mul_const (1 / 2))
  refine (hall.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - pole m ≠ 0 := sub_ne_zero.2 hs
    have he : 2 * s + 2 * (m : ℂ) - 1 = 2 * (s - pole m) := by unfold pole; ring
    simp only [Function.comp, slope_def_field, coeff_pole, he]
    unfold contTerm zetaTail
    field_simp
    ring
  · congr 1; ring

lemma part4 (a : ℕ) (ha : 1 ≤ a) (m : ℕ) :
    residue a m ≠ 0 ∧
      Tendsto (fun s => (s - pole m) * alphaCont a s) (𝓝[≠] (pole m)) (𝓝 (residue a m)) ∧
      Tendsto (fun s => ‖alphaCont a s‖) (𝓝[≠] (pole m)) atTop ∧
      Summable (fun j : {j : ℕ // j ≠ m} => ‖contTerm a (pole m) j‖) ∧
      Tendsto (fun s => alphaCont a s - residue a m / (s - pole m))
        (𝓝[≠] (pole m)) (𝓝 (finitePart a m)) := by
  have hrest := analytic_rest a {m} (pole m) (fun j hj => (ne_one_iff _ j).2 (by
    intro h
    apply hj
    have : (m : ℂ) = j := by unfold pole at h; linear_combination -h
    exact mem_singleton.2 (Nat.cast_injective this).symm))
  have hrc := hrest.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))
  have hfp : Tendsto (fun s => alphaCont a s - residue a m / (s - pole m))
        (𝓝[≠] (pole m)) (𝓝 (finitePart a m)) := by
    have h := hrc.add (term_limit a m)
    refine (h.congr' ?_).trans (le_of_eq ?_)
    · refine Eventually.of_forall fun s => ?_
      have h1 := (Summable.of_norm (summable_contTerm a s)).tsum_eq_add_tsum_ite m
      simp only [mem_singleton]
      unfold alphaCont
      rw [h1]
      ring
    · have h1 : ∑' j, (if j ∈ ({m} : Finset ℕ) then 0 else contTerm a (pole m) j) =
          ∑' j : {j : ℕ // j ≠ m}, contTerm a (pole m) j := by
        have := tsum_subtype {j : ℕ | j ≠ m} (fun j => contTerm a (pole m) j)
        refine Eq.trans ?_ this.symm
        refine tsum_congr fun j => ?_
        by_cases hj : j = m <;> simp [hj]
      unfold finitePart
      rw [h1, add_assoc]
  have hsub : Tendsto (fun s : ℂ => s - pole m) (𝓝[≠] (pole m)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun s : ℂ => s - pole m) := by fun_prop
      have := (hc.tendsto (pole m)).mono_left (nhdsWithin_le_nhds (s := {pole m}ᶜ))
      rwa [sub_self] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.2 hs
  have hres : Tendsto (fun s => (s - pole m) * alphaCont a s) (𝓝[≠] (pole m))
      (𝓝 (residue a m)) := by
    have h := ((tendsto_nhdsWithin_iff.1 hsub).1.mul hfp).add_const (residue a m)
    rw [zero_mul, zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - pole m ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  refine ⟨residue_ne a m ha, hres, ?_,
    (summable_contTerm a (pole m)).subtype {j | j ≠ m}, hfp⟩
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hsub
  have h := hinv.atTop_mul_pos (norm_pos_iff.2 (residue_ne a m ha)) hres.norm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - pole m ≠ 0 := sub_ne_zero.2 hs
  simp only [Function.comp]
  rw [← norm_mul, inv_mul_cancel_left₀ hs']

end ACont

theorem OMA.solution : type_of% @OMA.S_mo_282319_c2.main := fun a ha =>
  ⟨ACont.part1 a, fun s hs => ⟨ACont.summable_contTerm a s, ACont.part2 a s hs⟩,
    ACont.part3 a, ACont.part4 a ha⟩
