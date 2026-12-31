import OMAReductions.R_oeis_a279609_R1

-- Credit: @yxchen-leo
-- The prime-layer estimate follows the approach of Caveney, Nicolas and Sondow,
-- On SA, CA, and GA numbers, Lemma 3. The cutoffs below are explicit.

section
open Real Finset OMA.S_oeis_a279609
open ArithmeticFunction (sigma isMultiplicative_sigma)

noncomputable def score (e : ℝ) (n : ℕ) : ℝ := log (sigma 1 n) - (1+e) * log n

def Supports (e : ℝ) (n : ℕ) : Prop := ∀ k : ℕ, 1 < k → score e k ≤ score e n

theorem ca_iff (n : ℕ) : IsCA n ↔ 1 < n ∧ ∃ e > 0, Supports e n := by
  refine and_congr_right fun hn => exists_congr fun e => and_congr_right' <| forall₂_congr fun k hk => ?_
  have : 0 < k := by omega
  have : 0 < n := by omega
  simp (disch := positivity) only [score, ← log_rpow, ← log_div, log_le_log_iff]

/-- Two adjacent maximizers share the slope of their chord, including ties. -/
theorem common_support {m n : ℕ} (hm : IsCA m) (hn : IsCA n) (hmn : m < n)
    (hadj : ∀ k, m < k → k < n → ¬ IsCA k) :
    ∃ e > 0, Supports e m ∧ Supports e n ∧ score e m = score e n := by
  obtain ⟨hm1, a, ha, ham⟩ := (ca_iff _).1 hm
  obtain ⟨hn1, b, hb, hbn⟩ := (ca_iff _).1 hn
  have : 0 < m := by omega
  have hlog : log m < log n := log_lt_log (by positivity) (mod_cast hmn)
  obtain ⟨e, he⟩ : ∃ e, score e m = score e n :=
    ⟨(log (sigma 1 n) - log (sigma 1 m)) / (log n - log m) - 1, by
      have := div_mul_cancel₀ (log (sigma 1 n) - log (sigma 1 m)) (sub_ne_zero.2 hlog.ne')
      unfold score; linarith⟩
  have hba : b ≤ e := le_of_mul_le_mul_right (by
    have := hbn m hm1; unfold score at *; linarith) (sub_pos.2 hlog)
  have hea : e ≤ a := le_of_mul_le_mul_right (by
    have := ham n hn1; unfold score at *; linarith) (sub_pos.2 hlog)
  have tilt {c : ℝ} {p k : ℕ} (h : Supports c p) (hk : 1 < k)
      (hs : 0 ≤ (c-e) * (log p - log k)) : score e k ≤ score e p := by
    have := h k hk
    unfold score at *
    linarith
  obtain ⟨j, hj, hmax⟩ := exists_max_image (Icc m n) (score e) (nonempty_Icc.2 hmn.le)
  obtain ⟨hmj, hjn⟩ := mem_Icc.1 hj
  have hjmax : Supports e j := by
    intro k hk
    have : 0 < k := by omega
    rcases le_total k m with h | h
    · exact (tilt ham hk (mul_nonneg (sub_nonneg.2 hea) (sub_nonneg.2
        (log_le_log (by positivity) (mod_cast h))))).trans (hmax m (left_mem_Icc.2 hmn.le))
    rcases le_total n k with h' | h'
    · exact (tilt hbn hk (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hba) (sub_nonpos.2
        (log_le_log (by positivity) (mod_cast h'))))).trans (hmax n (right_mem_Icc.2 hmn.le))
    exact hmax k (mem_Icc.2 ⟨h, h'⟩)
  have hend : score e j = score e m := by
    obtain h | h := hmj.eq_or_lt
    · rw [h]
    obtain h' | h' := hjn.eq_or_lt
    · rw [h', he]
    exact (hadj j h h' ((ca_iff j).2 ⟨by omega, e, hb.trans_le hba, hjmax⟩)).elim
  exact ⟨e, hb.trans_le hba, fun k hk => (hjmax k hk).trans_eq hend,
    fun k hk => (hjmax k hk).trans_eq (hend.trans he), he⟩

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]

theorem prime_log_sum_le {S : Finset ℕ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ S, log (p:ℝ) ≤ 139/100 * x := by
  have h4 : log 4 ≤ 139/100 := by rw [log_four_eq]; linarith [log_two_lt_d9]
  refine le_trans ?_ ((Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right h4 hx))
  rw [Chebyshev.theta_eq_sum_primesLE]
  exact sum_le_sum_of_subset_of_nonneg
    (fun p hp => Nat.mem_primesLE.2 ⟨Nat.le_floor (h p hp).2, (h p hp).1⟩)
    fun p _ _ => log_natCast_nonneg p

/-- The supporting exponent is bounded at the upper endpoint. -/
theorem cap {e L : ℝ} {n : ℕ} (hn : 2 < n) (he : 0 < e) (H : Supports e n) (hnL : log n = L)
    (hL : 65536 ≤ L) : e * L * log L ≤ 3/2 := by
  by_contra! hcap
  have hL0 : 0 < L := by linarith
  have h256 : (2:ℝ)^8 ≤ √L := le_sqrt_of_sq_le (by linarith)
  have hl := log_le_log (by positivity) h256
  have hr := log_le_sub_one_of_pos (show 0 < √L / 2^8 by positivity)
  rw [log_div (by positivity) (by positivity)] at hr
  simp only [log_pow, log_sqrt hL0.le, Nat.cast_ofNat] at hl hr
  have hlog : 10 < log L := by linarith [log_two_gt_d9]
  have hu : log L ≤ 3/64 * √L := by linarith [log_two_lt_d9]
  have cut (p : ℕ) (hpn : p ∈ n.primeFactors) : (p:ℝ) ≤ 7/10 * L ∧
      (2 ≤ n.factorization p → (p:ℝ) ≤ 6/5 * √L) ∧ (3 ≤ n.factorization p → (p:ℝ) ≤ √L / 5) ∧
      n.factorization p * log p ≤ 2 * log L := by
    obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.1 hpn
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (hp.factorization_pos_of_dvd hn0 hd)
    have hprod := Nat.ordProj_mul_ordCompl_eq_self n p
    have hu0 := Nat.ordCompl_pos p hn0
    have hc := Nat.coprime_ordCompl hp hn0
    rw [hb] at hprod hu0 hc ⊢
    generalize n / p^(b+1) = u at hprod hu0 hc
    have h1 : 1 < p^b * u := by
      by_contra! hr
      have := Nat.mul_pos (pow_pos hp.pos b) hu0
      rw [pow_succ', mul_assoc, show p^b * u = 1 by omega, mul_one] at hprod
      subst hprod
      have h2 := H 2 one_lt_two
      unfold score at h2
      rw [sigma_prime hp, sigma_prime Nat.prime_two] at h2
      push_cast at h2
      have : (2:ℝ) < p := mod_cast hn
      have h3 := log_le_log (by positivity) (show ((p:ℝ)+1)*2 ≤ 3*p by linarith)
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h3
      linarith [mul_pos he (sub_pos.2 (log_lt_log two_pos this))]
    have h2 := H _ h1
    have hrec : sigma 1 (p^(b+1)) = p * sigma 1 (p^b) + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
        ArithmeticFunction.sigma_one_apply_prime_pow hp, geom_sum_succ]
    have hlarge : p^(b+1) ≤ p * sigma 1 (p^b) := by
      rw [pow_succ', ArithmeticFunction.sigma_one_apply_prime_pow hp, sum_range_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : 0 < p := hp.pos
    have : 0 < sigma 1 (p^b) := by positivity
    rw [← hprod] at h2
    simp (disch := positivity) only [score, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      hrec, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, log_mul, log_pow] at h2
    generalize sigma 1 (p^b) = S at *
    have h3 := log_le_sub_one_of_pos (show (0:ℝ) < (p*S+1)/(p*S) by positivity)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h3
    have h4 := (le_div_iff₀ (show (0:ℝ) < p*S by positivity)).1
      (show e * log p + 1 ≤ (p*S+1)/(p*S) by linarith)
    have h : (p:ℝ)^(b+1) * log p ≤ 2/3 * L * log L := le_of_mul_le_mul_left (by
      linarith [mul_le_mul_of_nonneg_left (show (p:ℝ)^(b+1) ≤ p*S from mod_cast hlarge)
        (mul_nonneg he.le (log_natCast_nonneg p))]) he
    have hP : (2:ℝ) ≤ p := mod_cast hp.two_le
    have hP' : 2/3 ≤ log p := by linarith [log_le_log two_pos hP, log_two_gt_d9]
    have key {j : ℕ} {k : ℝ} (hj : j ≤ b+1) (h1 : 2/3*k*L < p^j) (h2 : log L ≤ k * log p) :
        False := by
      have := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) hj)
        (by linarith : 0 ≤ log p)).trans h
      linarith [mul_lt_mul_of_pos_right h1 (show 0 < log p by linarith),
        mul_le_mul_of_nonneg_left h2 hL0.le]
    have root {j : ℕ} (hj : j ≤ b+1) (h2 : (2:ℝ) ≤ j) (h1 : 2/3*j*L < (p:ℝ)^j) : False :=
      key hj h1 (by
        rw [← log_pow]
        exact log_le_log hL0 (by linarith [mul_le_mul_of_nonneg_right h2 hL0.le]))
    refine ⟨?_, fun ha => ?_, fun ha => ?_, ?_⟩
    · by_contra! h5
      have h6 := log_le_log (by positivity) h5.le
      rw [log_mul (by norm_num) (by positivity)] at h6
      have h7 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 7/10 by norm_num)
      norm_num at h7
      exact key (j := 1) (k := 21/20) (by omega) (by linarith) (by linarith)
    · by_contra! h5
      refine root ha (by norm_num) ?_
      push_cast
      linarith [mul_self_lt_mul_self (by positivity) h5, sq_sqrt hL0.le]
    · by_contra! h5
      refine root ha (by norm_num) ?_
      push_cast
      linarith [pow_lt_pow_left₀ h5 (by positivity) three_ne_zero, sq_sqrt hL0.le,
        mul_le_mul_of_nonneg_right (show 250 ≤ √L by linarith) (sq_nonneg √L)]
    · have h5 : (p:ℝ)^(b+1) ≤ L^2 := by
        linarith [mul_le_mul_of_nonneg_left hP' (pow_nonneg (by positivity : (0:ℝ) ≤ p) (b+1)),
          mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hL0) hL0.le]
      simpa [log_pow] using log_le_log (by positivity) h5
  have hS : ∑ p ∈ n.primeFactors, log (p:ℝ) ≤ 139/100 * (7/10*L) :=
    prime_log_sum_le (by positivity) fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (cut p hp).1⟩
  let T := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  let U := n.primeFactors.filter (fun p => 3 ≤ n.factorization p)
  have hT : ∑ p ∈ T, log (p:ℝ) ≤ 139/100 * (6/5*√L) :=
    prime_log_sum_le (by positivity) fun p hp => by
      obtain ⟨hp, ha⟩ := mem_filter.1 hp
      exact ⟨Nat.prime_of_mem_primeFactors hp, (cut p hp).2.1 ha⟩
  have hU : (U.card : ℝ) ≤ √L/5 := by
    refine (Nat.le_floor_iff (by positivity)).1 ?_
    simpa using card_le_card (show U ⊆ Icc 1 ⌊√L/5⌋₊ from fun p hp => by
      obtain ⟨hp, ha⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_floor ((cut p hp).2.2.1 ha)⟩)
  have hd : L ≤ ∑ p ∈ n.primeFactors, log (p:ℝ) + ∑ p ∈ T, log (p:ℝ) + ∑ p ∈ U, 2 * log L := by
    simp only [T, U, sum_filter, ← sum_add_distrib]
    refine (hnL.symm.trans (log_nat_eq_sum_factorization n)).trans_le (sum_le_sum fun p hp => ?_)
    have := (cut p hp).2.2.2
    have := log_natCast_nonneg p
    obtain h | h | h : n.factorization p = 1 ∨ n.factorization p = 2 ∨ 3 ≤ n.factorization p := by
      have : 0 < n.factorization p := (Finsupp.mem_support_iff.1 hp).bot_lt
      omega
    · simp [h]
    · simp [h, two_mul]
    · simp [h, show 2 ≤ n.factorization p by omega]
      linarith
  rw [sum_const, nsmul_eq_mul] at hd
  linarith [mul_le_mul hU (show 2 * log L ≤ 3/32*√L by linarith) (by linarith) (by positivity),
    mul_le_mul_of_nonneg_left h256 (sqrt_nonneg L), sq_sqrt hL0.le]

theorem OMA.solution : OMA.R_oeis_a279609_R1.H2 := by
  intro m n hm hn hmn hadj hcut
  obtain ⟨e, he, hm', hn', heq⟩ := common_support hm hn hmn hadj
  have := hm.1
  have : 0 < m := by omega
  have hL : 65536 ≤ log n := by linarith
  have hc := cap (by omega) he hn' rfl hL
  have hsub : Nat.primesLE 1024 ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp1, hp'⟩ := Nat.mem_primesLE.1 hp
    apply hp'.mem_primeFactors _ (by omega)
    by_contra hd
    have := hp'.pos
    have hpR : (p:ℝ) ≤ 1024 := mod_cast hp1
    have h1 := hm' (p*m) (by nlinarith [hp'.two_le])
    unfold score at h1
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp'.coprime_iff_not_dvd.2 hd), sigma_prime hp'] at h1
    simp (disch := positivity) only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, log_mul] at h1
    have h2 := one_sub_inv_le_log_of_pos (show (0:ℝ) < (p+1)/p by positivity)
    rw [log_div (by positivity) (by positivity), inv_div] at h2
    have h3 : (p:ℝ)/(p+1) ≤ 1024/1025 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left (log_le_log (by positivity : (0:ℝ) < p)
        (by linarith : (p:ℝ) ≤ log n)) he.le,
      mul_le_mul_of_nonneg_left hL (mul_nonneg he.le (log_nonneg (by linarith : 1 ≤ log n)))]
  have hdvd : primorial 1024 ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  have h100 : 100 ≤ log m := by
    have h := Chebyshev.theta_ge 1024
    norm_num at h
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat] at h
    have h10 := log_le_log (by norm_num) (show (1024:ℝ) ≤ 2^11 by norm_num)
    have h11 := log_le_log (by norm_num) (show (1025:ℝ) ≤ 2^11 by norm_num)
    rw [log_pow] at h10 h11
    push_cast at h10 h11
    have := log_le_log (Nat.cast_pos.2 (primorial_pos _))
      (Nat.cast_le.2 (Nat.le_of_dvd (by omega) hdvd) : (primorial 1024 : ℝ) ≤ m)
    linarith [log_two_gt_d9]
  have h5040 : 5040 < m := (by decide : 5040 < primorial 13).trans_le
    (Nat.le_of_dvd (by omega) ((primorial_dvd_primorial (by omega)).trans hdvd))
  have H {k : ℕ} (hk : 0 < k) : exp (score e k) * exp (e * log k) = (sigma 1 k : ℝ) / k := by
    rw [← exp_add, score, ← exp_log (show (0:ℝ) < sigma 1 k / k by positivity),
      log_div (by positivity) (by positivity)]
    ring_nf
  refine ⟨h5040, h100, e, exp (score e m), he, exp_pos _, H (by omega), heq ▸ H (by omega),
    fun s hs => ?_⟩
  have : 1 ≤ s := by linarith [hs.1]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 he.le) (log_le_log (by linarith) hs.2)
    (log_nonneg this) (mul_nonneg he.le (by linarith))).trans hc

end
