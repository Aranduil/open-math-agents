import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1

/-!
The arithmetic Euler product for zeta moments converges absolutely and is positive.
The terms of degree one in the local factors cancel, leaving an error bounded by a
constant times the square of the reciprocal prime.
-/

namespace ZetaSmooth

open Filter Finset

/-- The factor at a prime in the arithmetic constant for zeta moments. -/
noncomputable def arithmeticLocalFactor (k : ℕ) (p : Nat.Primes) : ℝ :=
  (1 - 1 / p) ^ (k ^ 2) * ∑' m : ℕ, (k.multichoose m : ℝ) ^ 2 / p ^ m

private theorem summable_coeff_mul_pow (k : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun n : ℕ ↦ (k.multichoose n : ℝ) ^ 2 * x ^ n) := by
  cases k with
  | zero =>
    refine (summable_geometric_of_lt_one hx₀ hx₁).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [Nat.multichoose_zero_succ] using (pow_nonneg hx₀ (m + 1))
  | succ d =>
    have h := summable_pow_mul_geometric_of_norm_lt_one (d * 2)
      (show ‖x‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hx₀])
    refine (h.mul_left ((2 : ℝ) ^ (d * 2))).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    have hb : (d + 1).multichoose n ≤ (2 * n) ^ d := by
      rw [Nat.multichoose_eq, show d + 1 + n - 1 = n + d by omega, Nat.choose_symm_add]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have hb' : ((d + 1).multichoose n : ℝ) ≤ (2 * (n : ℝ)) ^ d := by exact_mod_cast hb
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      ((d + 1).multichoose n : ℝ) ^ 2 * x ^ n ≤ ((2 * (n : ℝ)) ^ d) ^ 2 * x ^ n := by
        gcongr
      _ = (2 : ℝ) ^ (d * 2) * ((n : ℝ) ^ (d * 2) * x ^ n) := by
        rw [← pow_mul, mul_pow, mul_assoc]

private theorem summable_tail (k : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun n : ℕ ↦ (k.multichoose (n + 2) : ℝ) ^ 2 * x ^ n) := by
  rcases eq_or_lt_of_le hx₀ with rfl | hx
  · refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    simp [zero_pow (by simpa using hn : n ≠ 0)]
  · have h := (summable_nat_add_iff 2).2 (summable_coeff_mul_pow k hx₀ hx₁)
    refine (h.mul_left (x ^ 2)⁻¹).congr fun n ↦ ?_
    simp only [pow_add, ← mul_assoc]
    field_simp

private theorem sum_coeff_eq (k : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (∑' n : ℕ, (k.multichoose n : ℝ) ^ 2 * x ^ n) =
      1 + (k : ℝ) ^ 2 * x + x ^ 2 * ∑' n : ℕ, (k.multichoose (n + 2) : ℝ) ^ 2 * x ^ n := by
  rw [← (summable_coeff_mul_pow k hx₀ hx₁).sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    Nat.multichoose_zero_right, Nat.cast_one, one_pow, Nat.multichoose_one_right]
  congr 1
  rw [← (summable_tail k hx₀ hx₁).tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_add]
  ring

-- Multiplying by the linear term cancels the linear part of the binomial power.
private theorem linearized_pow_error (n : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ 1 - (1 - x) ^ n * (1 + (n : ℝ) * x) ∧
      1 - (1 - x) ^ n * (1 + (n : ℝ) * x) ≤ (n : ℝ) ^ 2 * x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hp₀ : 0 ≤ (1 - x) ^ n := pow_nonneg (sub_nonneg.mpr hx₁) _
    have hp₁ : (1 - x) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx₁) (by linarith)
    rw [show 1 - (1 - x) ^ (n + 1) * (1 + ((n : ℝ) + 1) * x) =
      (1 - (1 - x) ^ n * (1 + (n : ℝ) * x)) + (1 - x) ^ n * ((n : ℝ) + 1) * x ^ 2 by
        rw [pow_succ]
        ring]
    refine ⟨add_nonneg ih.1 (by positivity), ?_⟩
    calc
      _ ≤ (n : ℝ) ^ 2 * x ^ 2 + ((n : ℝ) + 1) * x ^ 2 := by
        apply add_le_add ih.2
        calc
          _ ≤ 1 * ((n : ℝ) + 1) * x ^ 2 := by gcongr
          _ = _ := by rw [one_mul]
      _ ≤ ((n : ℝ) + 1) ^ 2 * x ^ 2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

private theorem localFactor_error (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 →
      |(1 - x) ^ (k ^ 2) * (∑' n : ℕ, (k.multichoose n : ℝ) ^ 2 * x ^ n) - 1| ≤ C * x ^ 2 := by
  let B : ℝ := ∑' n : ℕ, (k.multichoose (n + 2) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  refine ⟨((k ^ 2 : ℕ) : ℝ) ^ 2 + B, add_nonneg (sq_nonneg _) hB, ?_⟩
  intro x hx₀ hx
  have hx₁ : x < 1 := by linarith
  let A := (1 - x) ^ (k ^ 2)
  let S := ∑' n : ℕ, (k.multichoose (n + 2) : ℝ) ^ 2 * x ^ n
  have hA₀ : 0 ≤ A := pow_nonneg (sub_nonneg.mpr hx₁.le) _
  have hA₁ : A ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx₁.le) (by linarith)
  have hS₀ : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hS₁ : S ≤ B := by
    refine (summable_tail k hx₀ hx₁).tsum_le_tsum (fun n ↦ ?_)
      (summable_tail k (by norm_num) (by norm_num))
    gcongr
  obtain ⟨h₀, h₁⟩ := linearized_pow_error (k ^ 2) hx₀ hx₁.le
  push_cast at h₀ h₁ ⊢
  change 0 ≤ 1 - A * (1 + (k : ℝ) ^ 2 * x) at h₀
  change 1 - A * (1 + (k : ℝ) ^ 2 * x) ≤ ((k : ℝ) ^ 2) ^ 2 * x ^ 2 at h₁
  rw [sum_coeff_eq k hx₀ hx₁]
  change |A * (1 + (k : ℝ) ^ 2 * x + x ^ 2 * S) - 1| ≤ (((k : ℝ) ^ 2) ^ 2 + B) * x ^ 2
  have hsplit : A * (1 + (k : ℝ) ^ 2 * x + x ^ 2 * S) - 1 =
      (A * (1 + (k : ℝ) ^ 2 * x) - 1) + A * x ^ 2 * S := by ring
  rw [hsplit]
  calc
    _ ≤ |A * (1 + (k : ℝ) ^ 2 * x) - 1| + |A * x ^ 2 * S| := abs_add_le ..
    _ ≤ ((k : ℝ) ^ 2) ^ 2 * x ^ 2 + B * x ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp h₀)), abs_of_nonneg (by positivity)]
      exact add_le_add (by linarith) (by
        calc
          A * x ^ 2 * S ≤ 1 * x ^ 2 * B := by gcongr
          _ = B * x ^ 2 := by ring)
    _ = _ := by ring

private theorem prime_inv_bounds (p : Nat.Primes) : 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) hp

private theorem arithmeticLocalFactor_eq (k : ℕ) (p : Nat.Primes) :
    arithmeticLocalFactor k p = (1 - (p : ℝ)⁻¹) ^ (k ^ 2) *
      ∑' n : ℕ, (k.multichoose n : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ n := by
  simp [arithmeticLocalFactor, div_eq_mul_inv]

theorem arithmeticLocalFactor_pos (k : ℕ) (p : Nat.Primes) : 0 < arithmeticLocalFactor k p := by
  obtain ⟨hx₀, hx⟩ := prime_inv_bounds p
  have hx₁ : (p : ℝ)⁻¹ < 1 := by linarith
  rw [arithmeticLocalFactor_eq, sum_coeff_eq k hx₀ hx₁]
  have hS : 0 ≤ ∑' n : ℕ, (k.multichoose (n + 2) : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ n :=
    tsum_nonneg fun _ ↦ by positivity
  have hbase : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  positivity

/-- The arithmetic Euler product is absolutely convergent. -/
theorem summable_abs_arithmeticLocalFactor_sub_one (k : ℕ) :
    Summable (fun p : Nat.Primes ↦ |arithmeticLocalFactor k p - 1|) := by
  obtain ⟨C, _, hC⟩ := localFactor_error k
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine ((h.comp_injective Nat.Primes.coe_nat_injective).mul_left C).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
  rw [arithmeticLocalFactor_eq]
  change _ ≤ C * (1 / (p : ℝ) ^ 2)
  simpa [one_div] using hC (prime_inv_bounds p).1 (prime_inv_bounds p).2

private theorem summable_arithmeticLocalFactor_log (k : ℕ) :
    Summable (fun p : Nat.Primes ↦ Real.log (arithmeticLocalFactor k p)) := by
  have h := Real.summable_log_one_add_of_summable (summable_abs_arithmeticLocalFactor_sub_one k).of_abs
  refine h.congr fun p ↦ congrArg Real.log ?_
  ring

theorem summable_abs_arithmeticLocalFactor_log (k : ℕ) :
    Summable (fun p : Nat.Primes ↦ |Real.log (arithmeticLocalFactor k p)|) :=
  (summable_arithmeticLocalFactor_log k).abs

theorem multipliable_arithmeticLocalFactor (k : ℕ) : Multipliable (arithmeticLocalFactor k) :=
  Real.multipliable_of_summable_log (arithmeticLocalFactor_pos k) (summable_arithmeticLocalFactor_log k)

theorem arithmeticFactor_pos (k : ℕ) : 0 < RiemannZetaMoments.arithmeticFactor k := by
  change 0 < ∏' p : Nat.Primes, arithmeticLocalFactor k p
  rw [← Real.rexp_tsum_eq_tprod (arithmeticLocalFactor_pos k) (summable_arithmeticLocalFactor_log k)]
  exact Real.exp_pos _

end ZetaSmooth
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1_H1_R1.H1 := fun k => ⟨ZetaSmooth.arithmeticFactor_pos k, ZetaSmooth.summable_abs_arithmeticLocalFactor_log k⟩
