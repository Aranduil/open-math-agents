import OMAReductions.R_oeis_a201267_R1

open Filter Topology
open OMA.S_oeis_a201267

namespace OMA_a201267_H3

lemma cf_zero (a : ℕ) : cf a 0 = [] := by
  rw [cf]

lemma cf_pos (a b : ℕ) (hb : 0 < b) : cf a b = (a / b) :: cf b (a % b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [cf]

lemma cf_one (a : ℕ) : cf a 1 = [a] := by
  rw [cf_pos a 1 (by decide), Nat.div_one, Nat.mod_one, cf_zero]

lemma cf_length_pos (a b : ℕ) (hb : 0 < b) : 1 ≤ (cf a b).length := by
  rw [cf_pos a b hb]
  simp

lemma cf_length_ge_two_imp_den_ge_two (a b : ℕ) (hb : 0 < b) (h : 2 ≤ (cf a b).length) :
    2 ≤ b := by
  by_contra hlt
  have hb1 : b = 1 := by omega
  subst hb1
  rw [cf_one] at h
  simp at h

lemma exists_cf_step :
    ∀ b : ℕ, ∀ a : ℕ, 0 < b → Nat.Coprime a b →
      (∃ p' q' : ℕ, 0 < q' ∧ Nat.Coprime p' q' ∧
        (cf p' q').length = (cf a b).length + 1 ∧ p' * b = a * q' + 1) ∧
      (1 ≤ a → ∃ p' q' : ℕ, 0 < q' ∧ Nat.Coprime p' q' ∧
        (cf p' q').length = (cf a b).length + 1 ∧ p' * b + 1 = a * q') := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb hcop
    by_cases hb1 : b = 1
    · subst hb1
      constructor
      · refine ⟨2 * a + 1, 2, by decide, ?_, ?_, by omega⟩
        · rw [Nat.coprime_comm]
          exact Nat.coprime_two_left.mpr ⟨a, rfl⟩
        · rw [cf_one, cf_pos (2 * a + 1) 2 (by decide)]
          have hmod : (2 * a + 1) % 2 = 1 := by omega
          rw [hmod, cf_one]
          simp
      · intro ha1
        refine ⟨2 * a - 1, 2, by decide, ?_, ?_, by omega⟩
        · rw [Nat.coprime_comm]
          exact Nat.coprime_two_left.mpr ⟨a - 1, by omega⟩
        · rw [cf_one, cf_pos (2 * a - 1) 2 (by decide)]
          have hmod : (2 * a - 1) % 2 = 1 := by omega
          rw [hmod, cf_one]
          simp
    · have hb2 : 2 ≤ b := by omega
      set d := a / b
      set r := a % b
      have hrb : r < b := Nat.mod_lt a hb
      have hr0 : 0 < r := by
        by_contra h0
        have hr_eq : r = 0 := by omega
        have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hr_eq
        have h1 : b ∣ Nat.gcd a b := Nat.dvd_gcd hdvd (dvd_refl b)
        rw [hcop.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        omega
      have hcop_br : Nat.Coprime b r := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec b a, Nat.gcd_comm]
        exact hcop
      have hab_eq : d * b + r = a := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod a b
      have hcf_ab : (cf a b).length = 1 + (cf b r).length := by
        rw [cf_pos a b hb]
        simp [r, Nat.add_comm]
      obtain ⟨ih_plus, ih_minus⟩ := ih r hrb b hr0 hcop_br
      constructor
      · obtain ⟨u, v, hv, hcop_uv, hlen_uv, heq_uv⟩ := ih_minus (by omega)
        have hv2 : 2 ≤ v := by
          apply cf_length_ge_two_imp_den_ge_two u v hv
          have := cf_length_pos b r hr0
          omega
        have hvu : v < u := by
          by_contra hle
          have huv : u ≤ v := by omega
          have h1 : u * r + 1 ≤ v * r + 1 := by nlinarith
          have h2 : v * r + 1 ≤ v * (b - 1) + 1 := by
            have : r ≤ b - 1 := by omega
            nlinarith
          have h3 : v * (b - 1) + 1 < b * v := by
            have : v * (b - 1) + v = b * v := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
              ring
            omega
          omega
        refine ⟨d * u + v, u, by omega, ?_, ?_, ?_⟩
        · have h1 : Nat.Coprime (v + d * u) u := (Nat.coprime_add_mul_right_left v u d).mpr hcop_uv.symm
          rwa [Nat.add_comm] at h1
        · rw [cf_pos (d * u + v) u (by omega)]
          have hmod : (d * u + v) % u = v := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvu]
          rw [hmod]
          simp [hlen_uv, hcf_ab, Nat.add_comm]
        · calc (d * u + v) * b = d * b * u + b * v := by ring
            _ = d * b * u + (u * r + 1) := by rw [← heq_uv]
            _ = (d * b + r) * u + 1 := by ring
            _ = a * u + 1 := by rw [hab_eq]
      · intro _
        obtain ⟨u, v, hv, hcop_uv, hlen_uv, heq_uv⟩ := ih_plus
        have hvu : v < u := by
          nlinarith
        refine ⟨d * u + v, u, by omega, ?_, ?_, ?_⟩
        · have h1 : Nat.Coprime (v + d * u) u := (Nat.coprime_add_mul_right_left v u d).mpr hcop_uv.symm
          rwa [Nat.add_comm] at h1
        · rw [cf_pos (d * u + v) u (by omega)]
          have hmod : (d * u + v) % u = v := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvu]
          rw [hmod]
          simp [hlen_uv, hcf_ab, Nat.add_comm]
        · calc (d * u + v) * b + 1 = d * b * u + (b * v + 1) := by ring
            _ = d * b * u + u * r := by rw [← heq_uv]
            _ = (d * b + r) * u := by ring
            _ = a * u := by rw [hab_eq]

lemma cfQ_div_of_coprime (p q : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    cfQ ((p : ℚ) / (q : ℚ)) = cf p q := by
  let r : ℚ := ⟨(p : ℤ), q, hq.ne', by simpa using hcop⟩
  have hr : (p : ℚ) / (q : ℚ) = r := by
    have := Rat.num_div_den r
    simpa [r] using this
  rw [hr]
  simp [cfQ, r]

lemma exists_step_for_rat (q : ℚ) (hq : 0 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ (cfQ (q + 1 / (k : ℚ))).length = (cfQ q).length + 1 := by
  have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hqden : 0 < q.den := q.pos
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  obtain ⟨⟨p', q', hq', hcop', hlen', heq'⟩, _⟩ := exists_cf_step q.den q.num.natAbs hqden hcop
  refine ⟨q.den * q', by nlinarith, ?_⟩
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
        congr 1
        have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hqnum).symm
        conv_lhs => rw [hnum_eq]
        rw [Int.cast_natCast]
  have hsum : (q.num.natAbs : ℚ) / (q.den : ℚ) + 1 / ((q.den * q' : ℕ) : ℚ) = (p' : ℚ) / (q' : ℚ) := by
    have hd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hqden.ne'
    have hq0 : (q' : ℚ) ≠ 0 := by exact_mod_cast hq'.ne'
    have heq_q : (p' : ℚ) * (q.den : ℚ) = (q.num.natAbs : ℚ) * (q' : ℚ) + 1 := by
      exact_mod_cast heq'
    push_cast
    field_simp
    linarith
  have hsum' : q + 1 / ((q.den * q' : ℕ) : ℚ) = (p' : ℚ) / (q' : ℚ) := by
    conv_lhs => arg 1; rw [hq_eq]
    exact hsum
  rw [hsum', cfQ_div_of_coprime p' q' hq' hcop']
  exact hlen'

lemma st_invariants (n : ℕ) :
    0 ≤ (st n).2 ∧ 1 ≤ (st n).1 ∧ (cfQ (st n).2).length = n + 1 := by
  induction n with
  | zero =>
    refine ⟨by norm_num [st], by norm_num [st], ?_⟩
    have : cfQ (1 : ℚ) = [1] := by
      have h := cfQ_div_of_coprime 1 1 (by decide) (by decide)
      simpa [cf_one] using h
    simp [st, this]
  | succ n ih =>
    obtain ⟨hq_nonneg, _, hlen⟩ := ih
    have hne : {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2}.Nonempty := by
      obtain ⟨k, hk1, hkl⟩ := exists_step_for_rat (st n).2 hq_nonneg
      exact ⟨k, hk1, by omega⟩
    have hmem := Nat.sInf_mem hne
    change 1 ≤ sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} ∧
      (cfQ ((st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ))).length = n + 2 at hmem
    change 0 ≤ (st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ) ∧
      1 ≤ sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} ∧
      (cfQ ((st n).2 + 1 / ((sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2} : ℕ) : ℚ))).length = n + 2
    refine ⟨by positivity, hmem.1, hmem.2⟩

lemma st_snd_eq_sum (n : ℕ) :
    (st n).2 = ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / ((st i).1 : ℚ) := by
  induction n with
  | zero =>
    simp [st]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

lemma rat_den_dvd_of_mul_eq_int (q : ℚ) (M : ℕ)
    (h : ∃ m : ℤ, q * (M : ℚ) = (m : ℚ)) : q.den ∣ M := by
  obtain ⟨m, hm⟩ := h
  have h1 : (q.num : ℚ) * (M : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hq := Rat.mul_den_eq_num q
    calc (q.num : ℚ) * (M : ℚ) = (q * (q.den : ℚ)) * (M : ℚ) := by rw [hq]
      _ = (q * (M : ℚ)) * (q.den : ℚ) := by ring
      _ = (m : ℚ) * (q.den : ℚ) := by rw [hm]
  have h2 : q.num * (M : ℤ) = m * (q.den : ℤ) := by exact_mod_cast h1
  have hdvd_z : (q.den : ℤ) ∣ q.num * (M : ℤ) := ⟨m, by linarith⟩
  have hcop_z : IsCoprime (q.den : ℤ) q.num := by
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.symm)
  have hdvd_M : (q.den : ℤ) ∣ (M : ℤ) := hcop_z.dvd_of_dvd_mul_left hdvd_z
  exact_mod_cast hdvd_M

lemma st_den_dvd_factorial (n M : ℕ) (hM : ∀ i ≤ n, (st i).1 ≤ M) :
    (st n).2.den ∣ M.factorial := by
  apply rat_den_dvd_of_mul_eq_int
  rw [st_snd_eq_sum, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ∃ m : ℤ, (1 : ℚ) / ((st i).1 : ℚ) * (M.factorial : ℚ) = (m : ℚ) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : 1 ≤ (st i).1 := (st_invariants i).2.1
    have hle : (st i).1 ≤ M := hM i hin
    have hdvd : (st i).1 ∣ M.factorial := Nat.dvd_factorial (by omega) hle
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨(c : ℤ), ?_⟩
    have hst0 : ((st i).1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : (st i).1 ≠ 0)
    have hcq : (M.factorial : ℚ) = ((st i).1 : ℚ) * (c : ℚ) := by exact_mod_cast hc
    rw [hcq]
    push_cast
    field_simp
  choose f hf using hterm
  refine ⟨∑ i ∈ Finset.range (n + 1), if h : i ∈ Finset.range (n + 1) then f i h else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hi, dite_true]
  exact hf i hi

lemma fib_le_of_cf :
    ∀ b : ℕ, ∀ a : ℕ, 0 < b →
      Nat.fib (cf a b).length ≤ b ∧ (b < a → Nat.fib ((cf a b).length + 1) ≤ a) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb
    by_cases hr0 : a % b = 0
    · rw [cf_pos a b hb, hr0]
      simp [cf, Nat.fib_one, Nat.fib_two]
      omega
    · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hr0
      have hrb : a % b < b := Nat.mod_lt a hb
      obtain ⟨ih1, ih2⟩ := ih (a % b) hrb b hrpos
      have hlen : (cf a b).length = (cf b (a % b)).length + 1 := by
        rw [cf_pos a b hb]
        simp
      rw [hlen]
      refine ⟨ih2 hrb, ?_⟩
      intro hba
      rw [Nat.fib_add_two]
      have hdiv : 1 ≤ a / b := Nat.div_pos hba.le hb
      have hab : b + a % b ≤ a := by
        have := Nat.div_add_mod a b
        nlinarith
      have hfib1 : Nat.fib (cf b (a % b)).length ≤ a % b := ih1
      have hfib2 : Nat.fib ((cf b (a % b)).length + 1) ≤ b := ih2 hrb
      omega

lemma two_pow_le_fib (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by omega
    rw [hstep, Nat.fib_add_two, pow_succ]
    have hmono : Nat.fib (2 * m + 3) ≤ Nat.fib (2 * m + 3 + 1) := Nat.fib_mono (by omega)
    omega

lemma a_pos (k : ℕ) : 1 ≤ a k := (st_invariants (k - 1)).2.1

end OMA_a201267_H3

open OMA_a201267_H3 in
theorem OMA.solution : OMA.R_oeis_a201267_R1.H3 := by
  intro htend
  have hball : Metric.ball (0 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, Real.log (a k : ℝ) / Real.log (k : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 4) :=
    htend hball
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set N := max N₀ 2
  have ha_bound : ∀ k : ℕ, N ≤ k → (a k) ^ 4 ≤ k := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hkN₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
    have hmem := hN₀ k hkN₀
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have hlt : Real.log (a k : ℝ) / Real.log (k : ℝ) < 1 / 4 := (abs_lt.mp hmem).2
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hmul : 4 * Real.log (a k : ℝ) < Real.log (k : ℝ) := by
      have := (div_lt_iff₀ hlogk_pos).mp hlt
      linarith
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast (a_pos k)
    have hpow_log : Real.log ((a k : ℝ) ^ 4) < Real.log (k : ℝ) := by
      rw [Real.log_pow]
      exact_mod_cast hmul
    have hpow_lt : (a k : ℝ) ^ 4 < (k : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hpow_log
    have hpow_nat : (a k) ^ 4 < k := by exact_mod_cast hpow_lt
    omega
  set C := (Finset.range N).sup (fun i => (st i).1)
  set M := max C 4
  have hM4 : 4 ≤ M := le_max_right _ _
  set n := M ^ 4 - 1
  have hn_succ : n + 1 = M ^ 4 := by
    have : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
    omega
  have hst_le : ∀ i ≤ n, (st i).1 ≤ M := by
    intro i hi
    by_cases hiN : i + 1 < N
    · have hi_mem : i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1 : (st i).1 ≤ C := Finset.le_sup (f := fun j => (st j).1) hi_mem
      exact le_trans h1 (le_max_left _ _)
    · have hkN : N ≤ i + 1 := by omega
      have h4 : (a (i + 1)) ^ 4 ≤ i + 1 := ha_bound (i + 1) hkN
      have ha_eq : a (i + 1) = (st i).1 := by simp [a]
      rw [ha_eq] at h4
      have h4M : (st i).1 ^ 4 ≤ M ^ 4 := by omega
      by_contra hgt
      have hlt : M < (st i).1 := by omega
      have : M ^ 4 < (st i).1 ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      omega
  have hdvd : (st n).2.den ∣ M.factorial := st_den_dvd_factorial n M hst_le
  have hden_le_fact : (st n).2.den ≤ M.factorial := Nat.le_of_dvd (Nat.factorial_pos M) hdvd
  have hfact_le : M.factorial ≤ M ^ M := Nat.factorial_le_pow M
  have hM_le_pow : M ≤ 2 ^ M := le_of_lt (Nat.lt_two_pow_self)
  have hpow_le : M ^ M ≤ 2 ^ (M * M) := by
    calc M ^ M ≤ (2 ^ M) ^ M := Nat.pow_le_pow_left hM_le_pow M
      _ = 2 ^ (M * M) := (pow_mul 2 M M).symm
  have hden_upper : (st n).2.den ≤ 2 ^ (M * M) := le_trans (le_trans hden_le_fact hfact_le) hpow_le
  have hfib_le : Nat.fib (n + 1) ≤ (st n).2.den := by
    have hinv := (st_invariants n).2.2
    rw [← hinv]
    exact (fib_le_of_cf (st n).2.den (st n).2.num.natAbs (st n).2.pos).1
  have hM_ineq : 2 * (M * M + 1) + 3 ≤ M ^ 4 := by
    have hM2 : 16 ≤ M * M := by nlinarith
    have h1 : M ^ 4 = (M * M) * (M * M) := by ring
    nlinarith
  have hlower : 2 ^ (M * M + 1) ≤ (st n).2.den := by
    calc 2 ^ (M * M + 1) ≤ Nat.fib (2 * (M * M + 1) + 3) := two_pow_le_fib (M * M + 1)
      _ ≤ Nat.fib (M ^ 4) := Nat.fib_mono hM_ineq
      _ = Nat.fib (n + 1) := by rw [hn_succ]
      _ ≤ (st n).2.den := hfib_le
  have hcontra : 2 ^ (M * M + 1) ≤ 2 ^ (M * M) := le_trans hlower hden_upper
  have hlt : 2 ^ (M * M) < 2 ^ (M * M + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega
