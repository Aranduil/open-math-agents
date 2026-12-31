import OMAReductions.R_Erdos685_erdos_685_parts_i_R2_H1_R2

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b9bcc91ccfb2652e45b1249e2055f03508aba91/proofs/Erdos685.erdos_685.parts.i.R2.H1.R2.H2.lean

/-!
# Proof of `Erdos685.erdos_685.parts.i.R2.H1.R2.H2`

We show that for all `ε > 0`, `δ > 0`, and sufficiently large `n`, whenever `n^ε < k ≤ n^(1-ε)`,
the prime counting function satisfies `π(k) ≤ δ * k * ∑_{k < p < n} 1/p`.

Using Mathlib's `Chebyshev` bounds:
1. For `m ≥ 160^4`, `θ(3m) - θ(m) ≥ (log 2 / 2) * m`.
2. Each triadic block `(m, 3m] ⊆ (k, n)` contributes at least `log 2 / (6 * log n)` to
   `primeRecipSum k n`.
3. Summing `J = ⌊(ε / 2) * log n / log 3⌋₊` disjoint triadic blocks `(3^j * k, 3^(j+1) * k]`
   inside `(k, n)` yields `primeRecipSum k n ≥ ε * log 2 / (24 * log 3)`.
4. Meanwhile `Chebyshev.pi_le_log4_mul_div` yields `π(k) ≤ ((2 * log 4 + 2) / log k) * k`,
   which is `O(k / (ε * log n)) ≤ δ * k * primeRecipSum k n` for sufficiently large `n`.
-/

namespace Erdos685H2Proof

open Filter Real Finset

private lemma theta_triadic_diff_eq (m : ℕ) :
    Chebyshev.theta ((3 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      ∑ p ∈ (Finset.Ioc m (3 * m)).filter Nat.Prime, Real.log (p : ℝ) := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  have hdisj : Disjoint ((Finset.Ioc 0 m).filter Nat.Prime)
      ((Finset.Ioc m (3 * m)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hunion : (Finset.Ioc 0 (3 * m)).filter Nat.Prime =
      (Finset.Ioc 0 m).filter Nat.Prime ∪ (Finset.Ioc m (3 * m)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h0, h3⟩, hp⟩
      by_cases hpm : p ≤ m
      · exact Or.inl ⟨⟨h0, hpm⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h3⟩, hp⟩
    · rintro (⟨⟨h0, hpm⟩, hp⟩ | ⟨⟨hmp, h3⟩, hp⟩)
      · exact ⟨⟨h0, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h3⟩, hp⟩
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma log_le_eight_rpow_quarter {c : ℝ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    {m : ℝ} (hm : 1 ≤ m) :
    Real.log (c * m) ≤ 8 * m ^ (1 / 4 : ℝ) := by
  have hcm : 0 ≤ c * m := by positivity
  have h1 : Real.log (c * m) ≤ (c * m) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hcm (by norm_num)
  have h2 : (c * m) ^ (1 / 4 : ℝ) = c ^ (1 / 4 : ℝ) * m ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by linarith) (by linarith)
  have h3 : c ^ (1 / 4 : ℝ) ≤ 2 := by
    have h4 : c ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h24, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hm0 : 0 ≤ m ^ (1 / 4 : ℝ) := by positivity
  calc Real.log (c * m)
      ≤ (c * m) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := h1
    _ = 4 * (c ^ (1 / 4 : ℝ) * m ^ (1 / 4 : ℝ)) := by rw [h2]; ring
    _ ≤ 4 * (2 * m ^ (1 / 4 : ℝ)) := by nlinarith
    _ = 8 * m ^ (1 / 4 : ℝ) := by ring

private lemma theta_triadic_ge {m : ℕ} (hm : 160 ^ 4 ≤ m) :
    (Real.log 2 / 2) * (m : ℝ) ≤
      Chebyshev.theta ((3 * m : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) := by
  have hm1_nat : 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hge := Chebyshev.theta_ge (3 * m)
  have hle := Chebyshev.theta_le_log4_mul_x hm0
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hterm1 : Real.log ((3 * m : ℕ) + 1 : ℝ) ≤ 8 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hle4m : ((3 * m : ℕ) + 1 : ℝ) ≤ 4 * (m : ℝ) := by
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((3 * m : ℕ) + 1 : ℝ) := by positivity
    have hlog_le : Real.log ((3 * m : ℕ) + 1 : ℝ) ≤ Real.log (4 * (m : ℝ)) :=
      Real.log_le_log hpos hle4m
    have h8 := log_le_eight_rpow_quarter (c := 4) (by norm_num) (by norm_num) hm1
    have hrpow : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    linarith
  have hterm2 : 2 * Real.sqrt ((3 * m : ℕ) : ℝ) * Real.log ((3 * m : ℕ) : ℝ) ≤
      32 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hcast : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have hsq : Real.sqrt (3 * (m : ℝ)) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (m : ℝ)]
      have hsq3 : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hm12 : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have hlg : Real.log (3 * (m : ℝ)) ≤ 8 * (m : ℝ) ^ (1 / 4 : ℝ) :=
      log_le_eight_rpow_quarter (c := 3) (by norm_num) (by norm_num) hm1
    have hlg0 : 0 ≤ Real.log (3 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hsq0 : 0 ≤ Real.sqrt (3 * (m : ℝ)) := Real.sqrt_nonneg _
    have hm12 : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hmul : Real.sqrt (3 * (m : ℝ)) * Real.log (3 * (m : ℝ)) ≤
        (2 * (m : ℝ) ^ (1 / 2 : ℝ)) * (8 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul hsq hlg hlg0 (by positivity)
    have hprod : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    nlinarith
  have hm_big : (160 : ℝ) ^ (4 : ℝ) ≤ (m : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hm
  have h160 : (160 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hm_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have h40 : 40 * (m : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) := by
    have hm34 : 0 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hprod : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have hmul : 160 * (m : ℝ) ^ (3 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right h160 hm34
    linarith
  have h3m_cast : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
  have hge' : 3 * (m : ℝ) * Real.log 2 - Real.log ((3 * m : ℕ) + 1 : ℝ) -
      2 * Real.sqrt ((3 * m : ℕ) : ℝ) * Real.log ((3 * m : ℕ) : ℝ) ≤
      Chebyshev.theta ((3 * m : ℕ) : ℝ) := by
    simpa [h3m_cast] using hge
  rw [hlog4] at hle
  nlinarith

private lemma triadic_block_recip_ge {m n : ℕ} (hm : 160 ^ 4 ≤ m) (hmn : 3 * m < n) :
    Real.log 2 / (6 * Real.log (n : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc m (3 * m)).filter Nat.Prime, (1 : ℝ) / p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hden_pos : 0 < (3 * (m : ℝ)) * Real.log (n : ℝ) := by positivity
  have hterm : ∀ p ∈ (Finset.Ioc m (3 * m)).filter Nat.Prime,
      Real.log (p : ℝ) / ((3 * (m : ℝ)) * Real.log (n : ℝ)) ≤ (1 : ℝ) / p := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    have hp_le3m : (p : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hp.1.2
    have hp_le_n : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show p ≤ n by omega)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hp_pos hp_le_n
    rw [div_le_div_iff₀ hden_pos hp_pos]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_div, ← theta_triadic_diff_eq m] at hsum
  have hdiff := theta_triadic_ge hm
  have hstep : Real.log 2 / (6 * Real.log (n : ℝ)) =
      ((Real.log 2 / 2) * (m : ℝ)) / ((3 * (m : ℝ)) * Real.log (n : ℝ)) := by
    field_simp
    ring
  rw [hstep]
  exact (div_le_div_of_nonneg_right hdiff hden_pos.le).trans hsum

private lemma primeRecipSum_ge_of_triadic {k n J : ℕ}
    (hk : 160 ^ 4 ≤ k) (hJk : 3 ^ J * k < n) :
    (J : ℝ) * (Real.log 2 / (6 * Real.log (n : ℝ))) ≤ Erdos685.primeRecipSum k n := by
  let S : ℕ → Finset ℕ := fun j => (Finset.Ioc (3 ^ j * k) (3 ^ (j + 1) * k)).filter Nat.Prime
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 3 ^ (i + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 3 ^ (i + 1) * k ≤ 3 ^ j * k := Nat.mul_le_mul_right k hpow
      omega
    · have hpow : 3 ^ (j + 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 3 ^ (j + 1) * k ≤ 3 ^ i * k := Nat.mul_le_mul_right k hpow
      omega
  have hsub : (Finset.range J).biUnion S ⊆ (Finset.Ioo k n).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨j, hj, hpj⟩ := hp
    rw [Finset.mem_range] at hj
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hpj
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    have hpow_lo : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have hlo : k ≤ 3 ^ j * k := Nat.le_mul_of_pos_left k hpow_lo
    have hpow_hi : 3 ^ (j + 1) ≤ 3 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hhi : 3 ^ (j + 1) * k ≤ 3 ^ J * k := Nat.mul_le_mul_right k hpow_hi
    exact ⟨⟨by omega, by omega⟩, hpj.2⟩
  have hblock : ∀ j ∈ Finset.range J,
      Real.log 2 / (6 * Real.log (n : ℝ)) ≤ ∑ p ∈ S j, (1 : ℝ) / p := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpow_lo : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have hm : 160 ^ 4 ≤ 3 ^ j * k := le_trans hk (Nat.le_mul_of_pos_left k hpow_lo)
    have h3m : 3 * (3 ^ j * k) = 3 ^ (j + 1) * k := by
      rw [pow_succ']
      ring
    have hpow_hi : 3 ^ (j + 1) ≤ 3 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmn : 3 * (3 ^ j * k) < n := by
      rw [h3m]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right k hpow_hi) hJk
    simpa [S, h3m] using triadic_block_recip_ge hm hmn
  calc (J : ℝ) * (Real.log 2 / (6 * Real.log (n : ℝ)))
      = ∑ _j ∈ Finset.range J, (Real.log 2 / (6 * Real.log (n : ℝ))) := by
        simp
    _ ≤ ∑ j ∈ Finset.range J, ∑ p ∈ S j, (1 : ℝ) / p := Finset.sum_le_sum hblock
    _ = ∑ p ∈ (Finset.range J).biUnion S, (1 : ℝ) / p := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ (Finset.Ioo k n).filter Nat.Prime, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = Erdos685.primeRecipSum k n := rfl

private lemma card_Iic_prime_eq_primeCounting (k : ℕ) :
    ((Finset.Iic k).filter Nat.Prime).card = Nat.primeCounting k := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp

private lemma card_Iic_prime_le_div_log {k : ℕ} (hk : 2 ≤ k) :
    (((Finset.Iic k).filter Nat.Prime).card : ℝ) ≤
      ((2 * Real.log 4 + 2) / Real.log (k : ℝ)) * (k : ℝ) := by
  rw [card_Iic_prime_eq_primeCounting]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hpi := Chebyshev.pi_le_log4_mul_div hk1
  rw [Nat.floor_natCast] at hpi
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hlog_sq : Real.log (Real.sqrt (k : ℝ)) = Real.log (k : ℝ) / 2 := Real.log_sqrt hk_pos.le
  have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog_le_sq : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hsq_pos) (by linarith)
  have hlogk_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by linarith
  have hsq_le : Real.sqrt (k : ℝ) ≤ (2 / Real.log (k : ℝ)) * (k : ℝ) := by
    rw [mul_comm, mul_div_assoc', le_div_iff₀ hlogk_pos]
    have hmul : Real.sqrt (k : ℝ) * Real.log (k : ℝ) ≤
        Real.sqrt (k : ℝ) * (2 * Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogk_le hsq_pos.le
    have hsq2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    linarith
  have hterm1 : Real.log 4 * (k : ℝ) / Real.log (Real.sqrt (k : ℝ)) =
      (2 * Real.log 4 / Real.log (k : ℝ)) * (k : ℝ) := by
    rw [hlog_sq]
    field_simp
  calc (Nat.primeCounting k : ℝ)
      ≤ Real.log 4 * (k : ℝ) / Real.log (Real.sqrt (k : ℝ)) + Real.sqrt (k : ℝ) := hpi
    _ ≤ (2 * Real.log 4 / Real.log (k : ℝ)) * (k : ℝ) + (2 / Real.log (k : ℝ)) * (k : ℝ) := by
        rw [hterm1]
        linarith
    _ = ((2 * Real.log 4 + 2) / Real.log (k : ℝ)) * (k : ℝ) := by ring

end Erdos685H2Proof

open Filter Real in
theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R2_H1_R2.H2 := by
  intro ε hε δ hδ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c : ℝ := ε * Real.log 2 / (24 * Real.log 3)
  have hc_pos : 0 < c := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hpow.eventually (eventually_ge_atTop ((160 ^ 4 : ℕ) : ℝ)),
    hlog.eventually (eventually_ge_atTop (4 * Real.log 3 / ε)),
    hlog.eventually (eventually_ge_atTop ((2 * Real.log 4 + 2) / (ε * δ * c)))]
    with n hn hm hlogn_ge_L2 hlogn_ge_L3 k hk1 hk2
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt1
  have hlogn_pos := Real.log_pos hn_gt1
  have hk_ge_M0 : 160 ^ 4 ≤ k := by exact_mod_cast hm.trans hk1.le
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let J : ℕ := ⌊(ε / 2) * Real.log (n : ℝ) / Real.log 3⌋₊
  have hJ_real_ge : (ε / 4) * Real.log (n : ℝ) / Real.log 3 ≤ (J : ℝ) := by
    have hx_ge2 : (2 : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) / Real.log 3 := by
      have hmul : 4 * Real.log 3 ≤ ε * Real.log (n : ℝ) := by
        linarith [(div_le_iff₀ hε).mp hlogn_ge_L2]
      rw [le_div_iff₀ hlog3_pos]
      linarith
    have hlt := Nat.sub_one_lt_floor ((ε / 2) * Real.log (n : ℝ) / Real.log 3)
    have hhalf : (ε / 4) * Real.log (n : ℝ) / Real.log 3 =
        ((ε / 2) * Real.log (n : ℝ) / Real.log 3) / 2 := by ring
    dsimp only [J]
    linarith
  have hJk : 3 ^ J * k < n := by
    have hJ_le : (J : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) / Real.log 3 :=
      Nat.floor_le (by positivity)
    have hu := Real.log_le_log hk_pos hk2
    rw [Real.log_rpow hn_pos] at hu
    have hlt : (3 : ℝ) ^ J * (k : ℝ) < (n : ℝ) := by
      apply (Real.log_lt_log_iff (by positivity) hn_pos).mp
      rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_pow]
      linarith [(le_div_iff₀ hlog3_pos).mp hJ_le, mul_pos hε hlogn_pos]
    exact_mod_cast hlt
  have hrecip_ge : c ≤ Erdos685.primeRecipSum k n := by
    have htri := Erdos685H2Proof.primeRecipSum_ge_of_triadic hk_ge_M0 hJk
    have hJc : c ≤ (J : ℝ) * (Real.log 2 / (6 * Real.log (n : ℝ))) := by
      have hcoef_pos : 0 ≤ Real.log 2 / (6 * Real.log (n : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hJ_real_ge hcoef_pos
      have heq : ((ε / 4) * Real.log (n : ℝ) / Real.log 3) *
          (Real.log 2 / (6 * Real.log (n : ℝ))) = c := by
        dsimp only [c]
        field_simp
        ring
      linarith
    exact hJc.trans htri
  have hlogk_gt : ε * Real.log (n : ℝ) < Real.log (k : ℝ) := by
    have h := Real.log_lt_log (by positivity) hk1
    rw [Real.log_rpow hn_pos] at h
    exact h
  have hpi := Erdos685H2Proof.card_Iic_prime_le_div_log hk_ge2
  have hcoef_le : (2 * Real.log 4 + 2) / Real.log (k : ℝ) ≤ δ * c := by
    have hnum_pos : 0 ≤ 2 * Real.log 4 + 2 := by positivity
    have hstep1 : (2 * Real.log 4 + 2) / Real.log (k : ℝ) ≤
        (2 * Real.log 4 + 2) / (ε * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left hnum_pos (by positivity) hlogk_gt.le
    have hstep2 : (2 * Real.log 4 + 2) / (ε * Real.log (n : ℝ)) ≤ δ * c := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : 0 < ε * δ * c)).mp hlogn_ge_L3
      linarith
    exact hstep1.trans hstep2
  calc (((Finset.Iic k).filter Nat.Prime).card : ℝ)
      ≤ ((2 * Real.log 4 + 2) / Real.log (k : ℝ)) * (k : ℝ) := hpi
    _ ≤ (δ * c) * (k : ℝ) := mul_le_mul_of_nonneg_right hcoef_le hk_pos.le
    _ = δ * ((k : ℝ) * c) := by ring
    _ ≤ δ * ((k : ℝ) * Erdos685.primeRecipSum k n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrecip_ge hk_pos.le) hδ.le
