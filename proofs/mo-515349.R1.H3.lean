import OMAReductions.R_mo_515349_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
namespace PrimeMassBounds

open Real Finset
open ArithmeticFunction (vonMangoldt_apply_prime vonMangoldt_apply vonMangoldt_eq_zero_iff)

/-- Each p contributes at least floor(N/p) copies in N!. -/
theorem factor_lower {N p : ℕ} (hp : p.Prime) (hle : p ≤ N) :
    (N : ℝ) ≤ 2 * (N.factorial.factorization p : ℝ) * p := by
  have lo : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    have h := single_le_sum (s := Ico 1 (Nat.log p N + 2)) (f := fun i => N / p ^ i)
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < Nat.log p N + 2 by omega))
    simpa using h
  have hpos := Nat.div_pos hle hp.pos
  have aux : N / p + 1 ≤ 2 * N.factorial.factorization p := by omega
  have h : N ≤ 2 * N.factorial.factorization p * p := by
    rw [mul_comm _ p]
    exact (Nat.lt_mul_div_succ N hp.pos).le.trans (Nat.mul_le_mul_left p aux)
  exact_mod_cast h

theorem sum_log_factors (m : ℕ) (hm : m ≠ 0) :
    (∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p) = log m := by
  have he : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  conv_rhs => rw [he]
  rw [log_prod]
  · exact sum_congr rfl fun p _ => (log_pow _ _).symm
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem reciprocal (N : ℕ) (hN : 0 < N) (A : Finset ℕ)
    (ha : ∀ p ∈ A, p.Prime ∧ p ≤ N) :
    ∑ p ∈ A, log p / p ≤ 2 * log N := by
  have hpN : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ hpN
  have sub : A ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨pr,le⟩ := ha p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos le,N.factorial_ne_zero⟩
  calc
    _ = ∑ p ∈ A, (N : ℝ) * (log p / p) := mul_sum _ _ _
    _ ≤ ∑ p ∈ A, 2 * ((N.factorial.factorization p : ℝ) * log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨pr,le⟩ := ha p hp
      have pos : (0 : ℝ) < p := by exact_mod_cast pr.pos
      have lp := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast pr.one_le)
      rw [←mul_div_assoc, div_le_iff₀ pos]
      calc
        _ ≤ (2 * (N.factorial.factorization p : ℝ) * p) * log p :=
          mul_le_mul_of_nonneg_right (factor_lower pr le) lp
        _ = _ := by ring
    _ ≤ ∑ p ∈ N.factorial.primeFactors, 2 * ((N.factorial.factorization p : ℝ) * log p) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      have lp := log_nonneg (show (1 : ℝ) ≤ p by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      positivity
    _ = 2 * log N.factorial := by
      rw [←mul_sum, sum_log_factors _ N.factorial_ne_zero]
    _ ≤ 2 * log ((N : ℝ)^N) := by
      gcongr
      · exact_mod_cast Nat.factorial_le_pow N
    _ = _ := by rw [log_pow];ring

theorem prime_powers (X : ℝ) (hx : 1 ≤ X) :
    (∑ m ∈ Ioc 0 ⌊X⌋₊ with IsPrimePow m, log m) ≤ 100 * X := by
  have xp : 0 < X := by linarith
  have xl := log_nonneg hx
  have comp :
      (∑ m ∈ Ioc 0 ⌊X⌋₊ with IsPrimePow m, log m) ≤
        Chebyshev.theta X + 2 * log X * (Chebyshev.psi X - Chebyshev.theta X) := by
    unfold Chebyshev.psi Chebyshev.theta
    rw [sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    have mx : (m : ℝ) ≤ X := (Nat.le_floor_iff xp.le).mp (mem_Ioc.mp hm).2
    by_cases pr : m.Prime
    · simp [pr, pr.isPrimePow, vonMangoldt_apply_prime pr]
    rw [if_neg pr, zero_add, sub_zero]
    by_cases pp : IsPrimePow m
    · rw [if_pos pp, vonMangoldt_apply, if_pos pp]
      have pos : (0 : ℝ) < m := by exact_mod_cast (mem_Ioc.mp hm).1
      have lo : (2 : ℝ) ≤ m.minFac := by
        exact_mod_cast (Nat.minFac_prime (ne_of_gt pp.one_lt)).two_le
      have hl : 1/2 ≤ log m.minFac := by
        have := log_le_log (by norm_num) lo
        linarith [Real.log_two_gt_d9]
      exact (log_le_log pos mx).trans (by nlinarith)
    · rw [if_neg pp, vonMangoldt_eq_zero_iff.mpr pp, mul_zero]
  have l4 : log 4 ≤ 4 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have aux : log X ^ 2 ≤ 16 * √X := by
    have hl : log X ≤ 4 * √(√X) := by
      have hk := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos xp))
      rw [log_sqrt (sqrt_nonneg _), log_sqrt xp.le] at hk
      linarith
    calc
      _ ≤ (4 * √(√X))^2 := by gcongr
      _ = _ := by rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)];ring
  calc
    _ ≤ _ := comp
    _ ≤ 4 * X + 2 * log X * (2 * √X * log X) := by
      exact add_le_add ((Chebyshev.theta_le_log4_mul_x xp.le).trans
        (mul_le_mul_of_nonneg_right l4 xp.le))
        (mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx) (by positivity))
    _ = 4 * X + 4 * √X * log X ^ 2 := by ring
    _ ≤ 4 * X + 4 * √X * (16 * √X) := by gcongr
    _ ≤ _ := by nlinarith [sq_sqrt xp.le]

end PrimeMassBounds

open PrimeMassBounds Real Finset

theorem OMA.solution : OMA.R_mo_515349_R1.H3 := by
  refine ⟨100,by norm_num,?_,prime_powers⟩
  intro T ht A hA
  have ht' : 1 ≤ T := (one_le_exp (by norm_num)).trans ht
  have pos : 0 < T := by linarith
  have h : ∀ p ∈ A, p.Prime ∧ p ≤ ⌊T⌋₊ :=
    fun p hp => ⟨(hA p hp).1, (Nat.le_floor_iff pos.le).mpr (hA p hp).2⟩
  constructor
  · calc
      _ ≤ Chebyshev.theta T := by
        rw [Chebyshev.theta_eq_sum_primesLE]
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun p hp => Nat.mem_primesLE.mpr (h p hp).symm
        · intro p hp _
          exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ ≤ log 4 * T := Chebyshev.theta_le_log4_mul_x pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) pos.le
  · have npos := Nat.floor_pos.mpr ht'
    calc
      _ ≤ 2 * log ⌊T⌋₊ := reciprocal _ npos A h
      _ ≤ 2 * log T := by
        exact mul_le_mul_of_nonneg_left
          (log_le_log (by exact_mod_cast npos) (Nat.floor_le pos.le)) (by norm_num)
      _ ≤ _ := by nlinarith [log_nonneg ht']
