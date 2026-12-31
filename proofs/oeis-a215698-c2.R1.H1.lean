import OMAReductions.R_oeis_a215698_c2_R1

-- Step oeis-a215698-c2.R1.H1
-- Credit: @charlesbreeze
-- Credit: GPT-6 for the character-sum argument and Lean proof
-- Credit: @stoyanov-x for the corrected statement
-- Credit: @MonMothma1ABY for the reduction and the signed prime weight
-- Source: https://oeis.org/A215698
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420628
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4214bf9e9f73859b260fa4236e7d70f20c16e266/reductions/oeis-a215698-c2.R1.lean

/-!
For each nonprincipal character, convolve χ(n)/n with χ(n) Λ(n)/n.
The resulting logarithmic sum is bounded by periodic cancellation. Replacing
the inner sum by L(1,χ) costs O(1) by Chebyshev's bound. Nonvanishing, removal
of higher prime powers and Dirichlet's test then give convergence in prime order.
-/

noncomputable section

open Filter Topology Finset ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace PrimeBias

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private lemma char_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ n‖ ≤ (q : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < q
    · calc
        _ ≤ ∑ _n ∈ range N, (1 : ℝ) :=
          norm_sum_le_of_le _ (fun n _ => χ.norm_le_one _)
        _ ≤ (q : ℝ) := by simpa using (show (N : ℝ) ≤ q by exact_mod_cast h.le)
    have hq : 0 < q := NeZero.pos q
    let k := N - q
    have hk : k < N := by unfold k; omega
    have hsum : ∑ n ∈ range q, χ n = 0 := by
      rw [← MulChar.sum_eq_zero_of_ne_one hχ]
      refine sum_bij (fun i _ => (i : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i hi j hj hij
        simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
          ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val hij
      · intro a _
        exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    rw [show N = q + k by unfold k; omega, sum_range_add, hsum, zero_add]
    simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih k hk

/- A uniform remainder estimate for any decreasing nonnegative real weight. -/
private lemma tail_bound (hχ : χ ≠ 1) (f : ℕ → ℝ) {m n : ℕ} (hmn : m < n)
    (hf : ∀ i, m ≤ i → 0 ≤ f i)
    (hd : ∀ i, m ≤ i → f (i+1) ≤ f i) :
    ‖∑ i ∈ Ico m n, f i • χ i‖ ≤ 2 * q * f m := by
  have hB (i j : ℕ) (hi : m ≤ i) :
      ‖f i • (∑ k ∈ range j, χ k)‖ ≤ f i * q := by
    rw [norm_smul, Real.norm_of_nonneg (hf i hi)]
    exact mul_le_mul_of_nonneg_left (char_bound hχ j) (hf i hi)
  have hm : m ≤ n - 1 := by omega
  rw [sum_Ico_by_parts f (fun i => χ i) hmn]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (hB _ _ hm) (hB _ _ le_rfl))) ((norm_sum_le ..).trans
      (sum_le_sum (g := fun i => (f i - f (i+1)) * q) ?_)) |>.trans ?_)
  · intro i hi
    have h := hd i (mem_Ico.mp hi).1
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_left (char_bound hχ _) (sub_nonneg.mpr h)
  · rw [← sum_mul, sum_sub_distrib, ← neg_sub, ← sum_sub_distrib, sum_Ico_sub f hm]
    exact le_of_eq (by ring)

private def term (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  ((n : ℝ) ^ s)⁻¹ • χ n

private lemma ltail (hχ : χ ≠ 1) (m : ℕ) (hm : 0 < m) :
    ‖χ.LFunction 1 - ∑ n ∈ range m, χ n / (n : ℂ)‖ ≤ 2 * q * (m : ℝ)⁻¹ := by
  have haux (s : ℝ) (hs : 1 < s) :
      ‖χ.LFunction s - ∑ n ∈ range m, term χ s n‖ ≤ 2 * q * (m : ℝ)⁻¹ := by
    have hr : 1 < (s : ℂ).re := hs
    have hh : HasSum (term χ s) (χ.LFunction s) := by
      rw [χ.LFunction_eq_LSeries hr]
      have he : term χ s = LSeries.term (fun n => χ n) s := by
        funext n
        rw [LSeries.term_of_ne_zero' (show (s : ℂ) ≠ 0 by exact_mod_cast (by linarith : s ≠ 0))]
        simp [term, Complex.real_smul, Complex.ofReal_cpow (Nat.cast_nonneg n),
          div_eq_mul_inv, mul_comm]
      rw [he]
      exact (χ.LSeriesSummable_of_one_lt_re hr).hasSum
    refine le_of_tendsto ((hh.tendsto_sum_nat.sub_const _).norm) ?_
    filter_upwards [eventually_gt_atTop m] with N hN
    rw [← sum_Ico_eq_sub _ hN.le]
    refine (tail_bound hχ (fun n => ((n : ℝ) ^ s)⁻¹) hN
      (fun _ _ => by positivity) (fun i hi => ?_)).trans ?_
    · have hi0 : 0 < i := lt_of_lt_of_le hm hi
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ i) (by linarith))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine inv_anti₀ (by positivity) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ m by exact_mod_cast hm) hs.le
  have hlim : Tendsto (fun s : ℝ => χ.LFunction s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have hc : Continuous (fun s : ℝ => χ.LFunction s) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
    simpa using (hc.continuousWithinAt (s := Set.Ioi 1) (x := 1)).tendsto
  have hterm (n : ℕ) : Tendsto (fun s : ℝ => term χ s n) (𝓝[>] 1) (𝓝 (χ n / (n : ℂ))) := by
    by_cases hn : n = 0
    · subst n
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h : 1 < s := hs
      simp [term, Real.zero_rpow (show s ≠ 0 by linarith)]
    have hc : ContinuousAt (fun s : ℝ => term χ s n) 1 := by
      unfold term
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      fun_prop (disch := positivity)
    simpa [term, Complex.real_smul, div_eq_mul_inv, mul_comm] using
      (hc.continuousWithinAt (s := Set.Ioi 1)).tendsto
  exact le_of_tendsto (hlim.sub (tendsto_finsetSum (range m) (fun i _ => hterm i))).norm
    (eventually_mem_nhdsWithin.mono (fun s hs => haux s hs))

private def rat (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ n / n

private def weight (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * rat χ n

private lemma ioc_range (f : ℕ → ℂ) (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ range (N + 1), f n := by
  rw [sum_range_eq_add_Ico f (Nat.succ_pos _), hf, zero_add]
  congr 1

omit [NeZero q] in
private lemma convolution (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, weight χ d * (∑ i ∈ range (N/d + 1), rat χ i) =
    ∑ n ∈ range (N+1), (Real.log n / (n : ℝ)) • χ n := by
  have eq (n : ℕ) :
      (Real.log n / (n : ℝ)) • χ n =
        ∑ d ∈ n.divisors, weight χ d * rat χ (n/d) := by
    calc
      _ = ((∑ d ∈ n.divisors, (vonMangoldt d : ℂ))) * rat χ n := by
        rw [← Complex.ofReal_sum, vonMangoldt_sum, Complex.real_smul]
        simp only [rat, Complex.ofReal_div, Complex.ofReal_natCast]
        ring
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun d hd => ?_
        have hmul : rat χ n = rat χ d * rat χ (n/d) := by
          have h (a b : ℕ) : rat χ (a*b) = rat χ a * rat χ b := by
            simp [rat, map_mul, div_mul_div_comm]
          exact (congrArg (rat χ) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))).symm.trans (h _ _)
        rw [hmul, weight, mul_assoc]
  have h0 : rat χ 0 = 0 := by simp [rat]
  rw [← ioc_range _ (by simp) N]
  simp_rw [eq, ← ioc_range (rat χ) h0, mul_sum]
  rw [sum_sigma' _ (fun d => Ioc 0 (N/d)) (fun d i => weight χ d * rat χ i),
    sum_sigma' _ Nat.divisors (fun n d => weight χ d * rat χ (n / d))]
  refine sum_bij (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,i⟩ hx
    simp only [mem_sigma, mem_Ioc] at hx
    have hp := Nat.mul_pos hx.1.1 hx.2.1
    have hle := (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2
    rw [mul_comm] at hle
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hp, hle⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hp.ne'⟩⟩
  · rintro ⟨d,i⟩ hx ⟨e,j⟩ _ heq
    simp only [mem_sigma, mem_Ioc] at hx
    have h : d = e := congrArg Sigma.snd heq
    subst e
    have h' : d*i = d*j := congrArg Sigma.fst heq
    rw [Nat.eq_of_mul_eq_mul_left hx.1.1 h']
  · rintro ⟨n,d⟩ hn
    simp only [mem_sigma, mem_Ioc] at hn
    have hd := Nat.pos_of_mem_divisors hn.2
    have hv := Nat.dvd_of_mem_divisors hn.2
    have hdn := Nat.le_of_dvd hn.1.1 hv
    refine ⟨⟨d,n/d⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd, hdn.trans hn.1.2⟩,
        mem_Ioc.mpr ⟨Nat.div_pos hdn hd, Nat.div_le_div_right hn.1.2⟩⟩, ?_⟩
    simp only [Nat.mul_div_cancel' hv]
  · rintro ⟨d,i⟩ hx
    simp only [mem_sigma, mem_Ioc] at hx
    simp only [Nat.mul_div_cancel_left i hx.1.1]

private lemma log_bound (hχ : χ ≠ 1) :
    ∃ A : ℝ, ∀ N : ℕ, 3 ≤ N →
      ‖∑ n ∈ range (N+1), (Real.log n / (n : ℝ)) • χ n‖ ≤ A := by
  let f := fun n : ℕ => Real.log n / (n : ℝ)
  refine ⟨‖∑ n ∈ range 3, f n • χ n‖ + 2 * q * f 3, fun N hN => ?_⟩
  rw [← sum_range_add_sum_Ico _ (show 3 ≤ N + 1 by omega)]
  refine (norm_add_le ..).trans (add_le_add le_rfl
    (tail_bound hχ f (show 3 < N+1 by omega) ?_ ?_))
  · intro i hi
    have h : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
  · intro i hi
    have hm : Real.exp 1 ≤ (i : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast hi)
    have hle : (i : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    exact Real.log_div_self_antitoneOn hm (hm.trans hle) hle

omit [NeZero q] in
private lemma norm_weight (χ : DirichletCharacter ℂ q) (d : ℕ) :
    ‖weight χ d‖ ≤ vonMangoldt d / d := by
  simp only [weight, rat, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)) (Nat.cast_nonneg _)

private lemma weight_bound (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ N : ℕ, ‖∑ n ∈ range N, weight χ n‖ ≤ B := by
  obtain ⟨A,hA⟩ := log_bound hχ
  let L := χ.LFunction 1
  let C := 2 * (q : ℝ) * (Real.log 4 + 4)
  have hL : 0 < ‖L‖ := norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hχ)
  have he (N : ℕ) (hN : 3 ≤ N) :
      ‖∑ d ∈ Ioc 0 N, weight χ d‖ ≤ (A+C)/‖L‖ := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [le_div_iff₀ hL, ← norm_mul, sum_mul]
    let S (d : ℕ) := ∑ i ∈ range (N/d+1), rat χ i
    have hb (d : ℕ) (hd : d ∈ Ioc 0 N) :
        ‖weight χ d * (L - S d)‖ ≤ vonMangoldt d * (2 * q / N) := by
      have hd' := (mem_Ioc.mp hd).1
      have dh : (0 : ℝ) < d := by exact_mod_cast hd'
      have hm : (N : ℝ) ≤ ((N/d+1 : ℕ) : ℝ) * d := by
        exact_mod_cast ((Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self (N/d))).le
      rw [norm_mul]
      refine (mul_le_mul (norm_weight χ d)
        (ltail hχ (N/d+1) (Nat.succ_pos _)) (norm_nonneg _)
        (div_nonneg vonMangoldt_nonneg dh.le)).trans ?_
      calc
        _ = vonMangoldt d * (2 * q) / (((N/d+1 : ℕ) : ℝ) * d) := by ring
        _ ≤ vonMangoldt d * (2 * q) / N :=
          div_le_div_of_nonneg_left (mul_nonneg vonMangoldt_nonneg (by positivity)) hN' hm
        _ = _ := by ring
    have herror : ‖∑ d ∈ Ioc 0 N, weight χ d * (L - S d)‖ ≤ C := by
      refine (norm_sum_le ..).trans ((sum_le_sum hb).trans ?_)
      rw [← sum_mul]
      have hψ := Chebyshev.psi_le_const_mul_self hN'.le
      rw [Chebyshev.psi, Nat.floor_natCast] at hψ
      exact (mul_le_mul_of_nonneg_right hψ (by positivity : 0 ≤ 2 * (q : ℝ) / N)).trans
        (le_of_eq (by unfold C; field_simp))
    have hmain : ‖∑ d ∈ Ioc 0 N, weight χ d * S d‖ ≤ A := by
      unfold S
      rw [convolution]
      exact hA N hN
    have h := (norm_add_le ..).trans (add_le_add hmain herror)
    simpa only [mul_sub, sum_sub_distrib, add_sub_cancel] using h
  let P := ∑ d ∈ range 4, ‖weight χ d‖
  refine ⟨max P ((A+C)/‖L‖), fun N => ?_⟩
  by_cases hn : N ≤ 4
  · exact le_max_of_le_left ((norm_sum_le ..).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => norm_nonneg _)))
  obtain _ | M := N
  · omega
  apply le_max_of_le_right
  rw [← ioc_range _ (by simp [weight])]
  exact he M (by omega)

private lemma prime_bound (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ N : ℕ, ‖∑ n ∈ range N, if n.Prime then weight χ n else 0‖ ≤ B := by
  obtain ⟨B,hB⟩ := weight_bound hχ
  let r : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) / n
  have hr : Summable r := by
    have he (n : ℕ) : residueClass (0 : ZMod 1) n = vonMangoldt n :=
      by
        unfold residueClass
        rw [Set.indicator_of_mem]
        exact Subsingleton.elim _ _
    simpa only [r, he] using summable_residueClass_non_primes_div (0 : ZMod 1)
  have hr0 (n : ℕ) : 0 ≤ r n := by
    unfold r
    exact div_nonneg (by split <;> first | exact le_rfl | exact vonMangoldt_nonneg)
      (Nat.cast_nonneg _)
  refine ⟨B + ∑' i, r i, fun N => ?_⟩
  have he (n : ℕ) : (if n.Prime then weight χ n else 0) =
      weight χ n - (if n.Prime then 0 else weight χ n) := by split <;> simp
  simp_rw [he, sum_sub_distrib]
  refine (norm_sub_le ..).trans (add_le_add (hB N) ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum (g := r) ?_).trans
    (hr.sum_le_tsum _ (fun i _ => hr0 i)))
  intro i _
  unfold r
  split_ifs
  · simp
  · exact norm_weight χ i

private lemma prime_series (hχ : χ ≠ 1) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ p ∈ (range (N+1)).filter Nat.Prime, rat χ p)
      atTop (𝓝 L) := by
  obtain ⟨B,hB⟩ := prime_bound hχ
  let f := fun n : ℕ => (Real.log (max 2 n : ℕ))⁻¹
  have h2 (n : ℕ) : (1 : ℝ) < (max 2 n : ℕ) := by
    exact_mod_cast (show 1 < max 2 n by omega)
  have hm : Antitone f := by
    intro i j hij
    exact inv_anti₀ (Real.log_pos (h2 i)) (Real.log_le_log (by positivity)
      (by exact_mod_cast max_le_max_left 2 hij))
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => max 2 n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_right 2 n) tendsto_id
    exact (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)).inv_tendsto_atTop
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
    (hm.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht hB)
  refine ⟨L, (hL.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [Function.comp_apply, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · have hn : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp only [hp, if_true, f, max_eq_right hp.two_le, weight,
      vonMangoldt_apply_prime hp, Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn), one_mul]
  · simp [hp]

open scoped Classical in
private lemma bias {p : ℕ} (hp : p.Prime) :
    (-(∑ χ ∈ (univ : Finset (DirichletCharacter ℂ 512)).erase 1, rat χ p)) =
    (((if p = 2 then 0 else if 512 ∣ p - 1 then (-255 : ℝ) else 1) / p : ℝ) : ℂ) := by
  classical
  by_cases h : p = 2
  · have hnu : ¬ IsUnit (p : ZMod 512) := by
      rw [ZMod.isUnit_iff_coprime, h]; decide
    simp [rat, fun χ : DirichletCharacter ℂ 512 => χ.map_nonunit hnu, if_pos h]
  have hu : IsUnit (p : ZMod 512) := by
    rw [ZMod.isUnit_iff_coprime, show 512 = 2 ^ 9 by decide]
    exact Nat.prime_two.coprime_pow_of_not_dvd
      (fun hd => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
  have hc : (p : ZMod 512) = 1 ↔ 512 ∣ p - 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_le, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, eq_comm]
  have ht : Nat.totient 512 = 256 := by
    rw [show 512 = 2 ^ 9 by decide, Nat.totient_prime_pow Nat.prime_two (by decide)]
    decide
  simp only [rat, ← sum_div, sum_erase_eq_sub (mem_univ _), DirichletCharacter.sum_characters_eq,
    MulChar.one_apply hu, hc, ht, if_neg h, Complex.ofReal_div, Complex.ofReal_natCast]
  split_ifs <;> norm_num
  ring

private lemma signed_limit :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ((∑ p ∈ (range (N+1)).filter Nat.Prime,
      (if p = 2 then 0 else if 512 ∣ p - 1 then (-255 : ℝ) else 1) / p : ℝ) : ℂ))
      atTop (𝓝 L) := by
  classical
  let T := (univ : Finset (DirichletCharacter ℂ 512)).erase 1
  have h : ∀ χ ∈ T, ∃ L : ℂ, Tendsto (fun N : ℕ =>
      ∑ p ∈ (range (N+1)).filter Nat.Prime, rat χ p) atTop (𝓝 L) :=
    fun χ hχ => prime_series (mem_erase.mp hχ).1
  choose! L hL using h
  refine ⟨_, (tendsto_finsetSum T hL).neg.congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [Complex.ofReal_sum]
  rw [sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl (fun p hp => bias (mem_filter.mp hp).2)

end PrimeBias

theorem OMA.solution : OMA.R_oeis_a215698_c2_R1.H1 := by
  obtain ⟨L,hL⟩ := PrimeBias.signed_limit
  exact ⟨L.re, Complex.continuous_re.continuousAt.tendsto.comp hL⟩

end
