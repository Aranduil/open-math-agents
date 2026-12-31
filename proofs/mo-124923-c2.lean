import OMAStatements.S_mo_124923_c2

namespace OMA.P_mo_124923_c2

open OMA.S_mo_124923_c2 Filter Topology

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr fun h => by simp [← h] at hz

lemma pow_lt {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : ‖q ^ (n + 1)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq n.succ_ne_zero

lemma step {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) (n : ℕ) :
    u ^ (n + 1) / qFact q (n + 1) * (1 - q ^ (n + 1)) = (1 - q) * u * (u ^ n / qFact q n) := by
  have h1 := one_sub_ne (pow_lt hq n)
  have h2 := one_sub_ne hq
  have h3 : qFact q n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    div_ne_zero (one_sub_ne (pow_lt hq k)) h2
  rw [show qFact q (n + 1) = qFact q n * ((1 - q ^ (n + 1)) / (1 - q)) from
    Finset.prod_range_succ _ _]
  field_simp
  ring

lemma tendsto_one_sub {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
    (tendsto_add_atTop_nat 1)).const_sub 1

lemma neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / (n + 1 : ℂ)) (-Complex.log (1 - z)) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)

/-- Dividing by a sequence tending to one keeps the logarithm series summable. -/
lemma summ_div {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 1)) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℂ) * d n) :=
  ((neg_log hz).summable.norm.mul_tendsto_const
    (Nat.cofinite_eq_atTop ▸ hd.inv₀ one_ne_zero)).congr fun n => by rw [← div_eq_mul_inv, div_div]

lemma summ_e {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    Summable fun n : ℕ => u ^ n / qFact q n := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hu
  apply summable_of_ratio_norm_eventually_le hr2
  filter_upwards [((tendsto_one_sub hq).norm.const_mul r).eventually
    (lt_mem_nhds (hr1.trans_eq (by simp)))] with n hn
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (one_sub_ne (pow_lt hq n)))
  rw [← norm_mul, step hq u n, norm_mul, mul_right_comm]
  gcongr

lemma small {q a u : ℂ} (hq : ‖q‖ < 1) (hu : ‖a * u‖ < 1) (N : ℕ) :
    ‖a * (u * q ^ N)‖ < 1 := by
  rw [← mul_assoc, norm_mul, norm_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu
    (pow_le_one₀ (norm_nonneg q) hq.le)

lemma e_tendsto {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    Tendsto (fun N : ℕ => qExp q (u * q ^ N)) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (summ_e hq hu).norm
    (fun n => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul u).pow n).div_const
      (qFact q n))
    (Eventually.of_forall fun N n => by
      rw [mul_pow, mul_div_right_comm, norm_mul, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)))
  simpa [zero_pow_eq, ite_div, qFact, qExp] using h

lemma e_step {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    qExp q u = (1 - (1 - q) * u)⁻¹ * qExp q (u * q) := by
  have s1 := summ_e hq hu
  have s2 := summ_e hq (u := u * q) (by simpa using small hq hu 1)
  have h : qExp q u - qExp q (u * q) = (1 - q) * u * qExp q u := by
    unfold qExp
    rw [← s1.tsum_sub s2, (s1.sub s2).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, sub_self, zero_add]
    exact tsum_congr fun n => by rw [← step hq u n, mul_pow]; ring
  rw [eq_inv_mul_iff_mul_eq₀ (one_sub_ne hu)]
  linear_combination h

/-- Exchange of the two summations. -/
lemma swap {q : ℂ} (hq : ‖q‖ < 1) {b w s : ℕ → ℂ} (hb : Summable b)
    (hw : Summable fun m : ℕ => ‖w m‖ * ‖q‖ ^ m)
    (hs : ∀ n : ℕ, HasSum (fun m : ℕ => w m * (q ^ (n + 1)) ^ m) (s n)) :
    HasSum (fun m : ℕ => ∑' n : ℕ, w m * (q ^ (n + 1)) ^ m * b n) (∑' n : ℕ, s n * b n) := by
  have hF : Summable fun p : ℕ × ℕ => w p.1 * (q ^ (p.2 + 1)) ^ p.1 * b p.2 := by
    refine .of_norm_bounded (hw.mul_of_nonneg hb.norm (fun _ => by positivity)
      (fun _ => norm_nonneg _)) fun p => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
    exact pow_le_of_le_one (norm_nonneg q) hq.le p.2.succ_ne_zero
  have h := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum).prod_fiberwise
    fun n => (hs n).mul_right (b n)
  rw [h.tsum_eq]
  exact hF.hasSum.prod_fiberwise fun m => (hF.prod_factor m).hasSum

/-- The weighted product of the factors `(1 - z q^m)⁻¹`, as an exponential. -/
lemma key {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) {k : ℕ → ℕ} {s : ℕ → ℂ}
    (hk : Summable fun m : ℕ => ‖(k m : ℂ)‖ * ‖q‖ ^ m)
    (hs : ∀ n : ℕ, HasSum (fun m : ℕ => (k m : ℂ) * (q ^ (n + 1)) ^ m) (s n)) :
    HasProd (fun m : ℕ => ((1 - z * q ^ m) ^ k m)⁻¹)
      (Complex.exp (∑' n : ℕ, s n * (z ^ (n + 1) / (n + 1 : ℂ)))) := by
  refine (swap hq (neg_log hz).summable hk hs).cexp.congr_fun fun m => ?_
  have hz' : ‖z * q ^ m‖ < 1 := by
    simpa using small (a := 1) (u := z) hq (by simpa) m
  rw [← inv_pow, ← Complex.exp_log (one_sub_ne hz'), ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← ((neg_log hz').mul_left _).tsum_eq]
  exact congrArg Complex.exp (tsum_congr fun n => by ring)

lemma e_eq {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    qExp q u = Complex.exp (∑' n : ℕ, ((1 - q) * u) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))) := by
  have h := key hq hu (k := fun _ => 1)
    (by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq)
    (fun n => by simpa using hasSum_geometric_of_norm_lt_one (pow_lt hq n))
  simp only [pow_one] at h
  have h1 : ∀ N : ℕ, qExp q u =
      (∏ i ∈ Finset.range N, (1 - (1 - q) * u * q ^ i)⁻¹) * qExp q (u * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, e_step hq (small hq hu N), Finset.prod_range_succ, pow_succ]
      simp only [mul_assoc]
  simpa only [mul_one, inv_mul_eq_div, div_div] using
    tendsto_nhds_unique (tendsto_const_nhds.congr h1) (h.tendsto_prod_nat.mul (e_tendsto hq hu))

end OMA.P_mo_124923_c2

open OMA.P_mo_124923_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_124923_c2.main := by
  intro q x hq hx
  refine ⟨fun i => summ_e hq (small hq hx i),
    summ_div hx (by simpa using (tendsto_one_sub hq).pow 2), ?_, ?_⟩
  · have h := (swap hq (w := fun _ => 1) (summ_div hx (tendsto_one_sub hq))
      (by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun n => by simpa using hasSum_geometric_of_norm_lt_one (pow_lt hq n))).cexp
    convert h using 4
    · rw [e_eq hq (small hq hx _)]
      exact congrArg Complex.exp (tsum_congr fun n => by simp only [← mul_assoc, mul_pow]; ring)
    · rw [inv_mul_eq_div, div_div, mul_assoc, ← sq]
  · have h := key hq hx (k := fun m => m + 1)
      (by simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 hq).summable.norm)
      (fun n => by simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (pow_lt hq n))
    convert h using 4
    rw [inv_mul_eq_div, div_div]
