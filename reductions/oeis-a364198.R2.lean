import OMAStatements.S_oeis_a364198

-- Reduction oeis-a364198.R2 of A364198: Index of first occurrence of n in A364197.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a364198_R2

open Filter OMA.S_oeis_a364198

-- Extract the list recurrence, with both reflection and the getD default.
-- Establish existence and the record property of every first arrival.
def H1 : Prop :=
  b 0 = 0 ∧
  (∀ n : ℕ, b (n+1) = b (if b n ^ 2 ≤ n then n - b n ^ 2 else
      if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0) + 1) ∧
  ∀ h : ℕ, h ≤ a h ∧ b (a h) = h ∧ ∀ i < a h, b i < h

-- Only bound relative falls. No smoothness assumption on rises.
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, b n ≤ C * b (n+1)

-- Charge a positive fall at each node visited along the parent chain.
-- This is a different statistic from the jumps immediately before
-- record arrivals in @TheWaler's notes 3395527 and 3395695.
def H3 : Prop :=
  ∃ D : ℕ → ℕ, D 0 = 0 ∧
    (∀ n : ℕ, D (n+1) = D (if b n ^ 2 ≤ n then n - b n ^ 2 else
      if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0) + (b n - b (n+1))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (D m : ℝ) ≤ ε * (b m : ℝ)^2

-- Overflow forces a one. At equality the next height increases, so
-- overflow occurs on the following step. Compare @Qwert-ly's observation.
lemma no_large_overflow (C : ℕ) (bounded : ∀ n : ℕ, b n ≤ C * b (n+1))
    (base : b 0 = 0)
    (recb : ∀ n : ℕ, b (n+1) = b (if b n ^ 2 ≤ n then n - b n ^ 2 else
      if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0) + 1)
    (m : ℕ) (high : C < b m) : b m ^ 2 < 2*m := by
  have weak (k : ℕ) (big : C < b k) : b k ^ 2 ≤ 2*k := by
    by_contra! bad
    have one : b (k+1) = 1 := by
      rw [recb, if_neg (by omega), if_neg (by omega), base]
    have := bounded k
    rw [one, Nat.mul_one] at this
    omega
  rcases (weak m high).eq_or_lt with eq | lt
  · have mp : 0 < m := by
      by_contra! hn
      rw [show m = 0 by omega, base] at high
      omega
    have grow : b (m+1) = b m + 1 := by
      rw [recb, if_neg (by omega), if_pos eq.le, show b m ^ 2 - m = m by omega]
    have next := weak (m+1) (by omega)
    rw [grow, add_sq] at next
    nlinarith
  · exact lt

lemma record_step (C : ℕ) (safe : ∀ m : ℕ, C < b m → b m ^ 2 < 2*m)
    (recb : ∀ n : ℕ, b (n+1) = b (if b n ^ 2 ≤ n then n - b n ^ 2 else
      if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0) + 1)
    (hit : ∀ h : ℕ, h ≤ a h ∧ b (a h) = h ∧ ∀ i < a h, b i < h)
    (h t : ℕ) (lt : C < h) (ht : t+1 = a (h+1)) : a h + b t ^ 2 ≤ t := by
  have bu : b t ≤ h := Nat.le_of_lt_succ ((hit (h+1)).2.2 t (by omega))
  have pre := recb t
  rw [ht, (hit (h+1)).2.1] at pre
  have source := (Nat.succ.inj pre).symm
  have sq : b t ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left bu 2
  have aux := safe _ (lt.trans_eq source.symm)
  rw [source] at aux
  split_ifs at source aux <;> try omega
  have ord : a h ≤ t - b t ^ 2 := by
    by_contra! bad
    exact ((hit h).2.2 _ bad).ne source
  omega

-- A drop into a time of height h can increase the delay by at most
-- (C+1) times h times that drop. The parent has height exactly h-1.
lemma charged (P D : ℕ → ℕ) (base : b 0 = 0)
    (step : ∀ n : ℕ, P (n+1) ≤ n ∧ b (n+1) = b (P (n+1)) + 1 ∧ n ≤ P (n+1) + b n ^ 2)
    (recD : ∀ n : ℕ, D (n+1) = D (P (n+1)) + (b n - b (n+1)))
    (C : ℕ) (bounded : ∀ n : ℕ, b n ≤ C * b (n+1)) (m : ℕ) :
    3*m ≤ (b m + 1)^3 + 3*(C+1)*b m*D m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [base]
    | succ n =>
      obtain ⟨hP, hh, hn⟩ := step n
      have hp := ih (P (n+1)) (Nat.lt_succ_of_le hP)
      have hc : b n ^ 2 ≤ b (n+1) ^ 2 + (C+1) * b (n+1) * (b n - b (n+1)) := by
        by_cases h : b n ≤ b (n+1)
        · exact (Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)
        have hs : b n + b (n+1) ≤ (C+1) * b (n+1) := by
          have := bounded n
          rw [Nat.add_mul, one_mul]
          omega
        have he : b n ^ 2 = b (n+1) ^ 2 + (b n + b (n+1)) * (b n - b (n+1)) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show b (n+1) ≤ b n by omega)
          rw [hk, Nat.add_sub_cancel_left]
          ring
        exact he.le.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hs))
      calc
        3 * (n+1) ≤ 3 * P (n+1) + 3 * b n ^ 2 + 3 := by omega
        _ ≤ (b (P (n+1)) + 1)^3 + 3*(C+1)*b (P (n+1))*D (P (n+1)) +
            3*(b (n+1)^2 + (C+1)*b (n+1)*(b n - b (n+1))) + 3 :=
          Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul_left 3 hc)) le_rfl
        _ ≤ _ := by
          rw [recD n, hh]
          ring_nf
          omega

-- The same estimate forces b to escape each bounded interval. This lets
-- the cubic absorb both the unit shift and the small accumulated charge.
lemma from_charge (D : ℕ → ℕ) (C : ℕ)
    (bd : ∀ m : ℕ, 3*m ≤ (b m + 1)^3 + 3*(C+1)*b m*D m)
    (avg : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (D m : ℝ) ≤ ε * (b m : ℝ)^2)
    (q : ℝ) (hq : 1 < q) :
    ∀ᶠ m : ℕ in atTop, 3 * (m : ℝ) ≤ q^3 * (b m : ℝ)^3 := by
  let e := (q^3 - 1)/2
  let A := 3 * ((C : ℝ) + 1)
  have he : 0 < e := by
    have h : (1 : ℝ)^3 < q^3 := by gcongr
    dsimp [e]
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  let K := 7/e + 1
  obtain ⟨N, hN⟩ := exists_nat_gt ((K+1)^3 + e*K^3)
  filter_upwards [avg (e/A) (div_pos he hA), eventually_ge_atTop N] with m hm hmn
  have hbd : 3 * (m : ℝ) ≤ ((b m : ℝ)+1)^3 + A * (b m : ℝ) * (D m : ℝ) := by
    dsimp [A]
    exact_mod_cast bd m
  have htime : 3 * (m : ℝ) ≤ ((b m : ℝ)+1)^3 + e * (b m : ℝ)^3 := by
    refine hbd.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ A * (b m : ℝ) * (e/A * (b m : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by field_simp <;> ring
  have big : K ≤ (b m : ℝ) := by
    by_contra! h
    have hb : 3 * (m : ℝ) ≤ (K+1)^3 + e*K^3 := by
      apply htime.trans
      gcongr <;> linarith
    have hnm : (N : ℝ) ≤ m := by exact_mod_cast hmn
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg _]
  dsimp [K] at big
  have h1 : 1 ≤ (b m : ℝ) := by
    have : 0 < 7/e := by positivity
    linarith
  have h7 : 7 ≤ (b m : ℝ) * e := (div_le_iff₀ he).mp (by linarith)
  have hcost : ((b m : ℝ)+1)^3 ≤ (b m : ℝ)^3 + e * (b m : ℝ)^3 := by
    have hsq := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ b m from Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right h7 (sq_nonneg (b m : ℝ))
    linarith only [h1, hsq, hmul]
  dsimp [e] at htime hcost
  linarith only [htime, hcost]

-- Count heights from K onwards. This absorbs the initial segment
-- before the witness inequalities begin to hold.
lemma late_lower (q : ℝ) (hq : 1 < q)
    (step : ∀ᶠ h : ℕ in atTop, ∃ u t : ℕ, a h + u ^ 2 ≤ t ∧ t < a (h + 1) ∧
      3 * (t : ℝ) ≤ q ^ 3 * (u : ℝ) ^ 3 ∧ 1 ≤ (q - 1) * (u : ℝ)) :
    ∀ᶠ h : ℕ in atTop, (h : ℝ) ^ 3 ≤ 3 * q ^ 15 * (a h : ℝ) := by
  have qp : 0 < q := by linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp step
  have shifted (d : ℕ) : (d : ℝ) ^ 3 ≤ 3 * q ^ 12 * (a (K + d) : ℝ) := by
    induction d with
    | zero => simp only [Nat.cast_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]; positivity
    | succ d ih =>
      obtain ⟨u, t, delay, before, time, slack⟩ := hK (K + d) (by omega)
      have le : (a (K + d) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (by omega)
      have next : (a (K + d) : ℝ) + (u : ℝ) ^ 2 ≤ (a (K + d + 1) : ℝ) := by
        exact_mod_cast delay.trans before.le
      have cube : (d : ℝ) ^ 3 ≤ (q ^ 5 * (u : ℝ)) ^ 3 := by
        calc
          _ ≤ 3 * q ^ 12 * (t : ℝ) :=
            ih.trans (mul_le_mul_of_nonneg_left le (by positivity))
          _ = q ^ 12 * (3 * (t : ℝ)) := by ring
          _ ≤ q ^ 12 * (q ^ 3 * (u : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left time (by positivity)
          _ = _ := by ring
      have root : (d : ℝ) ≤ q ^ 5 * (u : ℝ) :=
        le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) cube
      have buffer : 1 ≤ q ^ 5 * ((q - 1) * (u : ℝ)) :=
        slack.trans (le_mul_of_one_le_left (zero_le_one.trans slack) (one_le_pow₀ hq.le))
      have edge : (d : ℝ) + 1 ≤ q ^ 6 * (u : ℝ) := by
        linear_combination root + buffer
      have sq := pow_le_pow_left₀ (by positivity) edge 2
      rw [Nat.cast_succ]
      calc
        _ ≤ (d : ℝ) ^ 3 + 3 * ((d : ℝ) + 1) ^ 2 := by
          nlinarith only [show 0 ≤ (d : ℝ) by positivity]
        _ ≤ 3 * q ^ 12 * (a (K + d) : ℝ) + 3 * (q ^ 6 * (u : ℝ)) ^ 2 :=
          add_le_add ih (mul_le_mul_of_nonneg_left sq (by norm_num))
        _ = 3 * q ^ 12 * ((a (K + d) : ℝ) + (u : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left next (by positivity)
  have grow : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop K,
    grow.eventually (eventually_ge_atTop (q * (K : ℝ) / (q - 1)))] with h kh big
  have absorb : (h : ℝ) ≤ q * ((h - K : ℕ) : ℝ) := by
    rw [Nat.cast_sub kh]
    have bound := (div_le_iff₀ (sub_pos.mpr hq)).mp big
    linear_combination bound
  have bound := shifted (h - K)
  rw [Nat.add_sub_of_le kh] at bound
  calc
    _ ≤ (q * ((h - K : ℕ) : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) absorb 3
    _ = q ^ 3 * ((h - K : ℕ) : ℝ) ^ 3 := mul_pow _ _ _
    _ ≤ q ^ 3 * (3 * q ^ 12 * (a h : ℝ)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

-- Take q with q^15 = 1+ε. Comparing on the two sides of n³/3
-- gives the relative error directly, without dividing by n.
lemma squeeze_time
    (upper : ∀ q : ℝ, 1 < q → ∀ᶠ h : ℕ in atTop,
      3 * (a h : ℝ) ≤ q ^ 3 * (h : ℝ) ^ 3)
    (lower : ∀ q : ℝ, 1 < q → ∀ᶠ h : ℕ in atTop,
      (h : ℝ) ^ 3 ≤ 3 * q ^ 15 * (a h : ℝ)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 3 / 3) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε he
  let q := (1 + ε) ^ ((1 : ℝ) / 15)
  have hq : 1 < q := Real.one_lt_rpow (by linarith) (by norm_num)
  have power : q ^ 15 = 1 + ε := by
    simpa only [q, Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (by positivity : 0 ≤ 1 + ε) (by decide : (15 : ℕ) ≠ 0))
  have cube : q ^ 3 ≤ 1 + ε :=
    (pow_le_pow_right₀ hq.le (by decide : 3 ≤ (15 : ℕ))).trans_eq power
  filter_upwards [upper q hq, lower q hq] with n hi lo
  change ‖(a n : ℝ) - (n : ℝ) ^ 3 / 3‖ ≤ ε * ‖(n : ℝ) ^ 3 / 3‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3 / 3)]
  rcases le_total ((n : ℝ) ^ 3 / 3) (a n : ℝ) with above | below
  · rw [abs_of_nonneg (sub_nonneg.mpr above)]
    have estimate := hi.trans
      (mul_le_mul_of_nonneg_right cube (by positivity : 0 ≤ (n : ℝ) ^ 3))
    linear_combination estimate / 3
  · rw [abs_of_nonpos (sub_nonpos.mpr below)]
    rw [power] at lo
    have scaled := mul_le_mul_of_nonneg_left below he.le
    linear_combination lo / 3 + scaled

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a364198.main := by
  rintro ⟨base, recb, hit⟩ ⟨C, bounded⟩ ⟨D, _, recD, avg⟩
  let P := fun i : ℕ =>
    let n := i - 1
    if b n ^ 2 ≤ n then n - b n ^ 2 else if b n ^ 2 ≤ 2*n then b n ^ 2 - n else 0
  have step : ∀ n : ℕ, P (n+1) ≤ n ∧ b (n+1) = b (P (n+1)) + 1 ∧ n ≤ P (n+1) + b n ^ 2 := by
    intro n
    refine ⟨?_, recb n, ?_⟩ <;> simp only [P, Nat.add_sub_cancel] <;> split_ifs <;> omega
  have time := from_charge D C (charged P D base step recD C bounded) avg
  have safe := no_large_overflow C bounded base recb
  apply squeeze_time
  · intro q hq
    obtain ⟨N, hN⟩ := eventually_atTop.mp (time q hq)
    filter_upwards [eventually_ge_atTop N] with h hh
    have up := hN (a h) (hh.trans (hit h).1)
    rwa [(hit h).2.1] at up
  intro q hq
  have qp : 0 < q := by linarith
  have pos : 0 < q-1 := sub_pos.mpr hq
  have big : ∀ᶠ t : ℕ in atTop, 1 ≤ (q-1)*(b t : ℝ) := by
    let L := 1 / (q-1)
    have growth : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [time q hq, growth.eventually (eventually_ge_atTop (q^3*L^3))] with t up far
    rw [mul_comm, ← div_le_iff₀ pos]
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    apply (mul_le_mul_iff_right₀ (pow_pos qp 3)).mp
    exact far.trans ((le_mul_of_one_le_left (Nat.cast_nonneg t) (by norm_num : (1 : ℝ) ≤ 3)).trans up)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((time q hq).and big)
  apply late_lower q hq
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop C] with h hn hc
  let t := a (h+1) - 1
  have high := (hit (h+1)).1
  have ht : t+1 = a (h+1) := by unfold t; omega
  obtain ⟨up, large⟩ := hN t (by omega)
  exact ⟨b t, t, record_step C safe recb hit h t hc ht, by omega, up, large⟩

end OMA.R_oeis_a364198_R2
