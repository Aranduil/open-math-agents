-- Credit: @dynamicwebpaige
import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2

/-!
Proof of step `HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R2.H2`.

Every nonzero term in the filtered dyadic sum has at least one shift `p + m i` that is a
proper prime power `q ^ r` with `r ≥ 2`, `q ≤ √(2 n)`, and `r ≤ log₂(2 n)`. A union bound
over `i`, `q`, `r` combined with the pointwise bound `Λ(p + m i) ≤ log(2 n)` bounds the
normalized sum by `O((log √(2 n))^(k + 2) / √(2 n))`, which tends to `0`.
-/

open Filter Finset ArithmeticFunction
open scoped Topology

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R2.H2 := by
  intro k m
  let M : ℕ := Finset.univ.sup m
  let C : ℝ := ((k.succ : ℕ) : ℝ) * 4 * (1 / Real.log 2 + 1) * (2 : ℝ) ^ (k.succ + 1)
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (max b 0 ^ 2), fun n hn => ?_⟩
    have h1 : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : max b 0 ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (max b 0)])
    exact (le_max_left b 0).trans h2
  have hlim : Tendsto
      (fun n : ℕ => C * (Real.log (Real.sqrt (2 * (n : ℝ))) ^ (k.succ + 1) /
        (1 * Real.sqrt (2 * (n : ℝ)) + 0)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k.succ + 1) one_ne_zero).comp
        hsqrt_top).const_mul C
  refine squeeze_zero'
    (Eventually.of_forall fun n => div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Nat.cast_nonneg n))
    ?_ hlim
  filter_upwards [eventually_ge_atTop (max 4 M)] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hM : M ≤ n := le_trans (le_max_right _ _) hn
  have hm : ∀ i : Fin k.succ, m i ≤ n := fun i =>
    (Finset.le_sup (f := m) (Finset.mem_univ i)).trans hM
  classical
  let A : Finset ℕ :=
    (Ioc (n / 2) n).filter (fun p => ∃ i : Fin k.succ, ¬(p + m i).Prime ∧ IsPrimePow (p + m i))
  have hsum_eq : (∑ p ∈ (Ioc (n / 2) n).filter (fun p => ¬∀ i, (p + m i).Prime),
      ∏ i, vonMangoldt (p + m i)) = ∑ p ∈ A, ∏ i, vonMangoldt (p + m i) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, i, hnp, _⟩
      exact Finset.mem_filter.mpr ⟨hpI, fun hall => hnp (hall i)⟩
    · intro p hp hpA
      rcases Finset.mem_filter.mp hp with ⟨hpI, hnot⟩
      obtain ⟨i, hnp⟩ := not_forall.mp hnot
      have hnotpp : ¬IsPrimePow (p + m i) := fun hpp =>
        hpA (Finset.mem_filter.mpr ⟨hpI, i, hnp, hpp⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (vonMangoldt_eq_zero_iff.mpr hnotpp)
  rw [show (∑ p ∈ _, ∏ i, vonMangoldt (p + m i)) = ∑ p ∈ A, ∏ i, vonMangoldt (p + m i) from by
    convert hsum_eq using 2]
  let B := (Finset.univ : Finset (Fin k.succ)) ×ˢ
    (Finset.range (Nat.sqrt (2 * n) + 1) ×ˢ Finset.range (Nat.log 2 (2 * n) + 1))
  have hA_sub : A ⊆ B.image (fun t => t.2.1 ^ t.2.2 - m t.1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, i, hnp, hpp⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨_, hpn⟩
    rcases (isPrimePow_nat_iff _).mp hpp with ⟨q, r, hq, hr0, hqr⟩
    have hle : q ^ r ≤ 2 * n := by
      have := hm i
      omega
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      rw [hr1, pow_one] at hqr
      exact hnp (hqr ▸ hq)
    have hq_le : q ≤ Nat.sqrt (2 * n) := by
      rw [Nat.le_sqrt]
      calc
        q * q = q ^ 2 := (sq q).symm
        _ ≤ q ^ r := Nat.pow_le_pow_right hq.pos hr2
        _ ≤ 2 * n := hle
    have hr_le : r ≤ Nat.log 2 (2 * n) :=
      Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le r).trans hle)
    refine Finset.mem_image.mpr ⟨(i, (q, r)), ?_, ?_⟩
    · simp only [B, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨Nat.lt_succ_of_le hq_le, Nat.lt_succ_of_le hr_le⟩
    · dsimp only
      rw [hqr, Nat.add_sub_cancel]
  have hcard_nat : A.card ≤ k.succ * ((Nat.sqrt (2 * n) + 1) * (Nat.log 2 (2 * n) + 1)) := by
    calc
      A.card ≤ (B.image (fun t => t.2.1 ^ t.2.2 - m t.1)).card := Finset.card_le_card hA_sub
      _ ≤ B.card := Finset.card_image_le
      _ = k.succ * ((Nat.sqrt (2 * n) + 1) * (Nat.log 2 (2 * n) + 1)) := by
        simp [B]
  have hterm : ∀ p ∈ A, ∏ i : Fin k.succ, vonMangoldt (p + m i) ≤
      Real.log (2 * (n : ℝ)) ^ k.succ := by
    intro p hp
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hlo, hhi⟩
    calc
      ∏ i : Fin k.succ, vonMangoldt (p + m i)
        ≤ ∏ _i : Fin k.succ, Real.log (2 * (n : ℝ)) := by
          refine Finset.prod_le_prod (fun _ _ => vonMangoldt_nonneg) fun i _ => ?_
          have hpos : (0 : ℝ) < ((p + m i : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < p + m i by omega)
          have hle : ((p + m i : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            have := hm i
            exact_mod_cast (show p + m i ≤ 2 * n by omega)
          exact vonMangoldt_le_log.trans (Real.log_le_log hpos hle)
      _ = Real.log (2 * (n : ℝ)) ^ k.succ := by simp
  have hsum_le : ∑ p ∈ A, ∏ i, vonMangoldt (p + m i) ≤
      (A.card : ℝ) * Real.log (2 * (n : ℝ)) ^ k.succ := by
    calc
      ∑ p ∈ A, ∏ i, vonMangoldt (p + m i)
        ≤ ∑ _p ∈ A, Real.log (2 * (n : ℝ)) ^ k.succ := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) * Real.log (2 * (n : ℝ)) ^ k.succ := by simp
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set x : ℝ := Real.sqrt (2 * (n : ℝ))
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hx_sq : x ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by linarith)
  have hx_ge1 : 1 ≤ x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_eq : Real.log (2 * (n : ℝ)) = 2 * Real.log x := by
    rw [← hx_sq, Real.log_pow]
    norm_num
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ x := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    apply Real.sqrt_le_sqrt
    have h : (Nat.sqrt (2 * n) : ℝ) * Nat.sqrt (2 * n) ≤ 2 * (n : ℝ) := by
      exact_mod_cast Nat.sqrt_le (2 * n)
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog_le : (Nat.log 2 (2 * n) : ℝ) ≤ Real.log (2 * (n : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h : ((2 : ℝ) ^ Nat.log 2 (2 * n)) ≤ 2 * (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow] at h'
  have hcard1 : (A.card : ℝ) ≤
      ((k.succ : ℕ) : ℝ) * (((Nat.sqrt (2 * n) : ℝ) + 1) * ((Nat.log 2 (2 * n) : ℝ) + 1)) := by
    exact_mod_cast hcard_nat
  have h1 : (Nat.sqrt (2 * n) : ℝ) + 1 ≤ 2 * x := by linarith
  have h2 : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log (2 * (n : ℝ)) := by
    rw [add_mul, one_div_mul_eq_div, one_mul]
    linarith
  have hcardR : (A.card : ℝ) ≤
      ((k.succ : ℕ) : ℝ) * (2 * x * ((1 / Real.log 2 + 1) * Real.log (2 * (n : ℝ)))) :=
    hcard1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity))
  calc
    (∑ p ∈ A, ∏ i, vonMangoldt (p + m i)) / (n : ℝ)
      ≤ (((k.succ : ℕ) : ℝ) * (2 * x * ((1 / Real.log 2 + 1) * Real.log (2 * (n : ℝ)))) *
          Real.log (2 * (n : ℝ)) ^ k.succ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hn_pos.le
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))
    _ = C * (Real.log x ^ (k.succ + 1) / (1 * x + 0)) := by
        have hn_eq : (n : ℝ) = x ^ 2 / 2 := by linarith
        rw [hlog_eq, hn_eq]
        dsimp only [C]
        rw [mul_pow]
        simp only [pow_succ]
        field_simp [hx_pos.ne', hlog2_pos.ne']
        ring
