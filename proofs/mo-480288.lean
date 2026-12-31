import OMAStatements.S_mo_480288

open Filter Finset Real
open scoped Topology

namespace OMA_mo_480288

open OMA.S_mo_480288

-- Rankin's bound from a finite Euler product.
private lemma smooth_card_le (N k : ℕ) {y s t : ℝ} (hy : 0 ≤ y)
    (hk : k = ⌊y⌋₊ + 1) (hs : 0 < s) (ht : 1 < t) (hst : s < t) :
    ((N.smoothNumbersUpTo k).card : ℝ) ≤
      (N : ℝ) ^ s * exp (((∑' n : ℕ, (n : ℝ) ^ (-t)) / (1 - 2 ^ (-s))) * y ^ (t - s)) := by
  let f (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
  let d : ℝ := 1 - 2 ^ (-s)
  have hd : 0 < d := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs))
  have hf (n : ℕ) : 0 ≤ f n := rpow_nonneg (Nat.cast_nonneg _) _
  have hprime {p : ℕ} (hp : p.Prime) : f p ≤ (2 : ℝ) ^ (-s) :=
    rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  have hpow (p n : ℕ) : f (p ^ n) = f p ^ n := by
    simp only [f, Nat.cast_pow,
      ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p), mul_comm]
  obtain ⟨hsum, heuler⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := f) (by simp [f])
      (fun {m n} _ => by simp [f, Nat.cast_mul, mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
      (fun {p} hp => by
        simp_rw [hpow, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf p) _)]
        exact summable_geometric_of_lt_one (hf p) ((hprime hp).trans_lt (sub_pos.mp hd))) k
  let A := (range (N + 1)).subtype (· ∈ k.smoothNumbers)
  have hA : A.card = (N.smoothNumbersUpTo k).card := card_subtype _ _
  have hAN (m : k.smoothNumbers) (hm : m ∈ A) : (m : ℕ) ≤ N := by
    have := mem_range.mp (mem_subtype.mp hm)
    omega
  have hsum' : Summable (fun m : k.smoothNumbers => f m) := hsum.of_norm
  have hcount : ((N.smoothNumbersUpTo k).card : ℝ) ≤
      (N : ℝ) ^ s * ∑' m : k.smoothNumbers, f m := by
    calc
      _ = ∑ _m ∈ A, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hA]
      _ ≤ ∑ m ∈ A, (N : ℝ) ^ s * f m := by
        refine sum_le_sum fun m hm => ?_
        have hm0 : 0 < ((m : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.property)
        calc
          1 = ((m : ℕ) : ℝ) ^ s * f m := by
            change 1 = ((m : ℕ) : ℝ) ^ s * ((m : ℕ) : ℝ) ^ (-s)
            rw [← rpow_add hm0, add_neg_cancel, rpow_zero]
          _ ≤ (N : ℝ) ^ s * f m :=
            mul_le_mul_of_nonneg_right
              (rpow_le_rpow hm0.le (by exact_mod_cast hAN m hm) hs.le) (hf m)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum'.sum_le_tsum A (fun m _ => hf m))
          (rpow_nonneg (Nat.cast_nonneg N) _)
  have hseries : Summable (fun n : ℕ => (n : ℝ) ^ (-t)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hps {p : ℕ} (hp : p ∈ k.primesBelow) : (p : ℝ) ≤ y := by
    have hp' := (Nat.mem_primesBelow.mp hp).1
    rw [hk] at hp'
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hp')).trans (Nat.floor_le hy)
  have hsumPrime : ∑ p ∈ k.primesBelow, f p ≤
      y ^ (t - s) * ∑' n : ℕ, (n : ℝ) ^ (-t) := by
    calc
      _ ≤ ∑ p ∈ k.primesBelow, y ^ (t - s) * (p : ℝ) ^ (-t) := by
        refine sum_le_sum fun p hp => ?_
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos
        calc
          f p = (p : ℝ) ^ (t - s) * (p : ℝ) ^ (-t) := by
            rw [← rpow_add hp0]
            rw [show t - s + -t = -s by ring]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (rpow_le_rpow hp0.le (hps hp) (sub_nonneg.mpr hst.le)) (rpow_nonneg hp0.le _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (hseries.sum_le_tsum _ (fun n _ => rpow_nonneg (Nat.cast_nonneg n) _))
          (rpow_nonneg hy _)
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg N) _))
  rw [heuler.tsum_eq]
  calc
    _ ≤ ∏ p ∈ k.primesBelow, exp (f p / d) := by
      refine prod_le_prod (fun p _ => tsum_nonneg (fun n => hf (p ^ n))) fun p hp => ?_
      have hp' := hprime (Nat.mem_primesBelow.mp hp).2
      have hden : 0 < 1 - f p := by linarith [show d = 1 - 2 ^ (-s) from rfl]
      rw [show (∑' n : ℕ, f (p ^ n)) = (1 - f p)⁻¹ by
        simpa only [hpow] using tsum_geometric_of_lt_one (hf p) (sub_pos.mp hden)]
      calc
        (1 - f p)⁻¹ = f p / (1 - f p) + 1 := by field_simp; ring
        _ ≤ f p / d + 1 := by
          gcongr
          exact sub_le_sub_left hp' 1
        _ ≤ _ := add_one_le_exp _
    _ = exp ((∑ p ∈ k.primesBelow, f p) / d) := by rw [sum_div, exp_sum]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      rw [div_mul_eq_mul_div, mul_comm (∑' n : ℕ, (n : ℝ) ^ (-t))]
      exact div_le_div_of_nonneg_right hsumPrime hd.le

-- The covered integers lie in the union of the neighborhoods of smooth centers up to 3x.
private lemma covered_le (x : ℕ) {y : ℝ} (hx : 0 < x) :
    coveredProportion x y ≤
      ((3 * x).smoothNumbersUpTo (⌊y⌋₊ + 1)).card *
        (5 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
  classical
  let r : ℝ := (x : ℝ) ^ (99 / 100 : ℝ)
  let R : ℕ := ⌈r⌉₊
  let A := (3 * x).smoothNumbersUpTo (⌊y⌋₊ + 1)
  let B (m : ℕ) := Finset.Icc (m - R) (m + R)
  have hx1 : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hr1 : 1 ≤ r := one_le_rpow hx1 (by norm_num)
  have hrx : r ≤ x := rpow_le_self_of_one_le hx1 (by norm_num)
  have hrR : r ≤ (R : ℝ) := Nat.le_ceil r
  have hR : (R : ℝ) < r + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hr1)
  let U : Finset ℕ := (Ioc x (2 * x)).filter fun n : ℕ =>
    ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ r
  have hU : U ⊆ A.biUnion B := by
    intro n hn
    obtain ⟨hn, m, hm, hdist⟩ := mem_filter.mp hn
    have hn' : (n : ℝ) ≤ 2 * x := by exact_mod_cast (mem_Ioc.mp hn).2
    have hdist' := abs_le.mp hdist
    apply mem_biUnion.mpr
    refine ⟨m, Nat.mem_smoothNumbersUpTo.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact_mod_cast (show (m : ℝ) ≤ 3 * x by linarith [hdist'.2])
    · exact Nat.mem_smoothNumbers'.mpr fun p hp hpm =>
        Nat.lt_succ_of_le (Nat.le_floor (hm.2 p hp hpm))
    · have h : m ≤ n + R := by
        exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) + R by linarith [hdist'.2])
      omega
    · exact_mod_cast (show (n : ℝ) ≤ (m : ℝ) + R by linarith [hdist'.1])
  have hcard : U.card ≤ A.card * (2 * R + 1) := by
    calc
      U.card ≤ (A.biUnion B).card := card_le_card hU
      _ ≤ ∑ m ∈ A, (B m).card := card_biUnion_le
      _ ≤ ∑ _m ∈ A, (2 * R + 1) := by
        refine sum_le_sum fun m _ => ?_
        change (Icc (m - R) (m + R)).card ≤ 2 * R + 1
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  let V : Finset ℝ := ((Ioc x (2 * x) : Finset ℕ) : Finset ℝ).filter fun n =>
    ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ r
  have hV : V ⊆ U.image (fun n : ℕ => (n : ℝ)) := by
    intro z hz
    obtain ⟨hz, hnear⟩ := mem_filter.mp hz
    change z ∈ (Ioc x (2 * x)).sup (fun n : ℕ => {(n : ℝ)}) at hz
    rw [sup_singleton_apply] at hz
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, hnear⟩, rfl⟩
  have hVU : V.card ≤ U.card := (card_le_card hV).trans card_image_le
  change (V.card : ℝ) / x ≤ (A.card : ℝ) * (5 * r) / x
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
  calc
    (V.card : ℝ) ≤ (A.card : ℝ) * (2 * (R : ℝ) + 1) := by
      exact_mod_cast hVU.trans hcard
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma log_nat_tendsto : Tendsto (fun x : ℕ => log x) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_covered (a : ℝ) (ha : 1 < a) (ha' : a < 100 / 99) :
    Tendsto (fun x : ℕ => coveredProportion x (log x ^ a)) atTop (nhds 0) := by
  have ha0 : 0 < a := by linarith
  have ha_inv : 99 / 100 < 1 / a := (lt_div_iff₀ ha0).mpr (by linarith)
  obtain ⟨s, hslo, hshi⟩ : ∃ s : ℝ, 1 - 1 / a < s ∧ s < 1 / 100 :=
    exists_between (by linarith)
  have hs : 0 < s := by linarith [(div_lt_one ha0).mpr ha]
  obtain ⟨t, ht, hthi⟩ : ∃ t : ℝ, 1 < t ∧ t < s + 1 / a :=
    exists_between (by linarith)
  have hst : s < t := by linarith
  obtain ⟨b, hsb, hb⟩ := exists_between hshi
  let C : ℝ := (∑' n : ℕ, (n : ℝ) ^ (-t)) / (1 - 2 ^ (-s))
  let d := a * (t - s)
  have hd : d < 1 := by
    have h := (lt_div_iff₀ ha0).mp (show t - s < 1 / a by linarith)
    simpa only [d, mul_comm a] using h
  have hlim : Tendsto (fun x : ℕ => C * log x ^ (d - 1)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp log_nat_tendsto
    simpa only [Function.comp_def, neg_sub, mul_zero] using tendsto_const_nhds.mul h
  have hsmall : ∀ᶠ x : ℕ in atTop, C * log x ^ (d - 1) < b - s :=
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hsb))
  have hpow : Tendsto (fun x : ℕ => (5 * (3 : ℝ) ^ s) * (x : ℝ) ^ (b - 1 / 100))
      atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_sub, mul_zero] using tendsto_const_nhds.mul h
  refine squeeze_zero' (Eventually.of_forall fun x => ?_) ?_ hpow
  · unfold coveredProportion
    positivity
  filter_upwards [hsmall, log_nat_tendsto.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
    with x hsmallx hlog hx
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hy : 0 ≤ log x ^ a := rpow_nonneg hlog.le _
  have hExp : exp (C * (log x ^ a) ^ (t - s)) ≤ (x : ℝ) ^ (b - s) := by
    rw [← rpow_mul hlog.le, rpow_def_of_pos hx0, exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hsmallx.le hlog.le
    have hId : log x ^ (d - 1) * log x = log x ^ d := by
      conv_rhs => rw [← sub_add_cancel d 1, rpow_add hlog, rpow_one]
    rw [mul_assoc, hId] at h
    simpa only [d, mul_comm (b - s)] using h
  have hcount : (((3 * x).smoothNumbersUpTo (⌊log x ^ a⌋₊ + 1)).card : ℝ) ≤
      (3 : ℝ) ^ s * (x : ℝ) ^ b := by
    have h := smooth_card_le (3 * x) _ hy rfl hs ht hst
    push_cast at h
    calc
      _ ≤ (3 * (x : ℝ)) ^ s * exp (C * (log x ^ a) ^ (t - s)) := h
      _ ≤ (3 * (x : ℝ)) ^ s * (x : ℝ) ^ (b - s) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by
        rw [mul_rpow (by norm_num) hx0.le, mul_assoc, ← rpow_add hx0,
          add_sub_cancel]
  have heq : (x : ℝ) ^ (b - 1 / 100) = (x : ℝ) ^ (b + 99 / 100) / x := by
    rw [show b - 1 / 100 = b + 99 / 100 - 1 by ring, rpow_sub hx0, rpow_one]
  calc
    _ ≤ _ := covered_le x hx
    _ ≤ ((3 : ℝ) ^ s * (x : ℝ) ^ b) * (5 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
      gcongr
    _ = _ := by
      rw [heq, rpow_add hx0]
      ring

end OMA_mo_480288

open OMA.S_mo_480288 OMA_mo_480288 in
theorem OMA.solution : type_of% @OMA.S_mo_480288.main := by
  refine ⟨tendsto_covered, ?_⟩
  intro ε hε hε'
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 1 + ε < a ∧ a < 100 / 99 :=
    exists_between (by linarith)
  have ha1 : 1 < a := by linarith
  refine ⟨fun x => log x ^ a, ?_, tendsto_covered a ha1 ha'⟩
  have ha0 : 0 < a := by linarith
  have hlog : ∀ᶠ u : ℝ in atTop, ‖log u‖ ≤ 1 / (2 * a) * ‖u ^ (2 / 3 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).bound (by positivity)
  filter_upwards [log_nat_tendsto.eventually_gt_atTop 1, log_nat_tendsto.eventually hlog]
    with x hx h
  refine ⟨rpow_lt_rpow_of_exponent_lt hx ha, ?_⟩
  have hL : 0 < log x := by linarith
  have hLL : 0 < log (log x) := log_pos hx
  change ‖log (log x)‖ ≤ 1 / (2 * a) * ‖log x ^ (2 / 3 : ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLL,
    abs_of_nonneg (rpow_nonneg hL.le _)] at h
  rw [rpow_def_of_pos hL, exp_lt_exp]
  have h' := (le_div_iff₀ (by positivity : 0 < 2 * a)).mp
    (by simpa only [one_div, inv_mul_eq_div] using h)
  nlinarith
