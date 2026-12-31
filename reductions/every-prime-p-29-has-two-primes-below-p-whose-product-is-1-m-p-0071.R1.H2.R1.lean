import OMAReductions.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1

-- Credit: @kumagi
-- Signed second moments of von Mangoldt sums, with an explicit prime-power loss.
namespace OMA.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1_H2_R1

open OMA.S_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071
open Finset Chebyshev Real
open scoped ArithmeticFunction Classical
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)

/-- Uniform budget for the two orientations of proper prime-power terms. -/
def H1 : Prop := ∀ x : ℝ, 1000000 ≤ x →
    2 * (ψ x - θ x) * log x ≤ x / 5

/-- A one-sided estimate on the nonprincipal characters only.
These are complex squares, not squared absolute values. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 1000000 ≤ p →
    -(p : ℝ)^2 / 4 ≤
      (∑ χ : DirichletCharacter ℂ p with χ ≠ 1,
        (∑ n ∈ Ioc 0 (p-1), (Λ n : ℂ) * χ n)^2).re

lemma log_control {x : ℝ} (hx : 1000000 ≤ x) : log x ≤ 0.014 * √x := by
  have hx' : 0 < x := by linarith
  have hs : 1000 ≤ √x := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have h : log 1000 ≤ 7 := by
    have hlt := log_le_log (show (0 : ℝ) < 1000 by norm_num)
      (show (1000 : ℝ) ≤ 2^10 by norm_num)
    rw [log_pow] at hlt
    norm_num at hlt
    linarith [log_two_lt_d9]
  have hu := log_le_sub_one_of_pos (show 0 < √x / 1000 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt (by positivity)] at hu
  linarith

theorem power_loss : H1 := by
  intro x hx
  have hx' : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h6 : 10 ≤ x ^ (1/6 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num)]
    norm_num
    exact hx
  have h3 : 10 * x ^ (3 : ℝ)⁻¹ ≤ √x := by
    calc
      _ ≤ x ^ (1/6 : ℝ) * x ^ (3 : ℝ)⁻¹ := by gcongr
      _ = √x := by rw [← rpow_add hx0, sqrt_eq_rpow]; norm_num
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    rpow_le_rpow_of_exponent_le hx' (by norm_num)
  have h4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have aux (t : ℝ) (ht : 0 ≤ t) : ψ t ≤ 5.4 * t :=
    (psi_le_const_mul_self ht).trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  have h : ψ x - θ x ≤ 6.48 * √x := by
    have hh := psi_sub_theta_le_psi_add_psi_add_psi x
    rw [← one_div, ← sqrt_eq_rpow] at hh
    linarith [aux (√x) (by positivity), aux (x ^ (3 : ℝ)⁻¹) (by positivity),
      aux (x ^ (5 : ℝ)⁻¹) (by positivity)]
  calc
    _ ≤ 2 * (6.48 * √x) * (0.014 * √x) := by
      have := log_nonneg hx'
      have := log_control hx
      gcongr
    _ ≤ x / 5 := by nlinarith [sq_sqrt hx0.le]

lemma principal_lower {p : ℕ} (hp : 1000000 ≤ p) :
    0.68 * p ≤ ψ ((p-1 : ℕ) : ℝ) := by
  have hx : (1000000 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 1000 ≤ √(p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hu : √(p : ℝ) ≤ p / 1000 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ p by positivity)]
  have h := psi_ge (p-1)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith [log_control hx, mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show 0 ≤ (p:ℝ)-1 by linarith)]

lemma in_interval {p n : ℕ} (hn : n ∈ Ioc 0 (p-1)) : 0 < n ∧ n < p := by
  rw [mem_Ioc] at hn
  omega

lemma nonzero_residue {p n : ℕ} (hn : n ∈ Ioc 0 (p-1)) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (in_interval hn).1 (in_interval hn).2

lemma principal {p : ℕ} [Fact p.Prime] :
    (∑ n ∈ Ioc 0 (p-1), (Λ n : ℂ) * (1 : DirichletCharacter ℂ p) n) =
      (ψ ((p-1 : ℕ) : ℝ) : ℂ) := by
  rw [psi, Nat.floor_natCast, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (nonzero_residue hn)), mul_one]

/-- Product orthogonality gives a signed moment, without conjugation. -/
lemma moment {p : ℕ} [Fact p.Prime] (s : Finset ℕ) :
    (∑ χ : DirichletCharacter ℂ p, (∑ n ∈ s, (Λ n : ℂ) * χ n)^2) =
      ((p.totient : ℂ) * ((∑ m ∈ s, ∑ n ∈ s,
        if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0 : ℝ) : ℂ)) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have hiff : ((m*n : ℕ) : ZMod p) = 1 ↔ m*n ≡ 1 [MOD p] := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff (m*n) 1 p
  calc
    _ = (Λ m : ℂ) * Λ n * (∑ χ : DirichletCharacter ℂ p, χ (↑(m*n) : ZMod p)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      rw [Nat.cast_mul, map_mul]
      ring
    _ = _ := by
      rw [DirichletCharacter.sum_characters_eq, if_congr hiff rfl rfl]
      split <;> simp
      ring

lemma row_bound {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ∈ Ioc 0 (p-1)) :
    (∑ n ∈ Ioc 0 (p-1), if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0) ≤
      Λ m * log p := by
  have h0 := (in_interval hm).2
  have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  by_cases h : ∃ n ∈ Ioc 0 (p-1), m*n ≡ 1 [MOD p]
  · obtain ⟨n,hn,hprod⟩ := h
    rw [sum_eq_single_of_mem n hn, if_pos hprod]
    · apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      refine vonMangoldt_le_log.trans (log_le_log ?_ ?_)
      · exact_mod_cast (in_interval hn).1
      · exact_mod_cast (in_interval hn).2.le
    intro k hk hne
    refine if_neg fun hk' => hne ?_
    have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hk'.trans hprod.symm)
    rw [Nat.cast_mul, Nat.cast_mul] at he
    have := (ZMod.natCast_eq_natCast_iff' k n p).mp (mul_left_cancel₀ (nonzero_residue hm) he)
    rwa [Nat.mod_eq_of_lt (in_interval hk).2, Nat.mod_eq_of_lt (in_interval hn).2] at this
  · rw [sum_eq_zero (fun n hn => if_neg (fun he => h ⟨n,hn,he⟩))]
    exact mul_nonneg vonMangoldt_nonneg hlog

lemma bad_rows {p : ℕ} [Fact p.Prime] :
    (∑ m ∈ Ioc 0 (p-1), ∑ n ∈ Ioc 0 (p-1),
      if ¬m.Prime then (if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0) else 0)
        ≤ (ψ p - θ p) * log p := by
  have hp : Nat.Prime p := Fact.out
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  calc
    _ = ∑ m ∈ Ioc 0 (p-1) with ¬m.Prime, ∑ n ∈ Ioc 0 (p-1),
        if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m _
      by_cases h : m.Prime <;> simp [h]
    _ ≤ ∑ m ∈ Ioc 0 (p-1) with ¬m.Prime, Λ m * log p :=
      sum_le_sum fun m hm => row_bound (mem_filter.mp hm).1
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hp.one_le))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc
        le_rfl (Nat.sub_le p 1))) (fun _ _ _ => vonMangoldt_nonneg)

lemma mass_bound {p : ℕ} [Fact p.Prime] :
    (∑ m ∈ Ioc 0 (p-1), ∑ n ∈ Ioc 0 (p-1),
      if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0) ≤
      2 * (ψ p - θ p) * log p + R p * (log p)^2 := by
  let s := Ioc 0 (p-1)
  let w (m n : ℕ) : ℝ := if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0
  let b (m n : ℕ) := if ¬m.Prime then w m n else 0
  let a (m n : ℕ) : ℝ := if m.Prime ∧ n.Prime ∧ m*n ≡ 1 [MOD p] then (log p)^2 else 0
  have hpr : (∑ m ∈ s, ∑ n ∈ s, a m n) = R p * (log p)^2 := by
    have hset : (s ×ˢ s).filter (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1*z.2 ≡ 1 [MOD p]) =
        (Nat.primesBelow p ×ˢ Nat.primesBelow p).filter (fun z => z.1*z.2 ≡ 1 [MOD p]) := by
      ext ⟨m,n⟩
      simp only [mem_filter,mem_product,Nat.mem_primesBelow,s,mem_Ioc]
      constructor
      · rintro ⟨⟨hm,hn⟩,h₁,h₂,h⟩
        exact ⟨⟨⟨by omega,h₁⟩,⟨by omega,h₂⟩⟩,h⟩
      · rintro ⟨⟨⟨hm,h₁⟩,⟨hn,h₂⟩⟩,h⟩
        exact ⟨⟨⟨h₁.pos,by omega⟩,⟨h₂.pos,by omega⟩⟩,h₁,h₂,h⟩
    unfold R
    rw [← hset, ← nsmul_eq_mul, ← sum_const, sum_filter, sum_product]
  have hbad : (∑ m ∈ s, ∑ n ∈ s, b m n) ≤ (ψ p - θ p) * log p := bad_rows
  have hbad' : (∑ m ∈ s, ∑ n ∈ s, b n m) ≤ (ψ p - θ p) * log p := by
    rw [sum_comm]
    exact hbad
  have small (m : ℕ) (hm : m ∈ s) : Λ m ≤ log p := by
    apply vonMangoldt_le_log.trans
    exact log_le_log (by exact_mod_cast (in_interval hm).1)
      (by exact_mod_cast (in_interval hm).2.le)
  have nn (m n : ℕ) : 0 ≤ w m n := by
    unfold w
    split
    · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    · exact le_rfl
  calc
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, (b m n + b n m + a m n) := by
      apply sum_le_sum
      intro m hm
      apply sum_le_sum
      intro n hn
      change w m n ≤ _
      have sym : w n m = w m n := by unfold w; rw [mul_comm n, mul_comm (Λ n)]
      have ha : 0 ≤ a m n := by unfold a; split <;> positivity
      unfold b
      rw [sym]
      by_cases h : m.Prime ∧ n.Prime
      · simp only [a, h.1, h.2, not_true_eq_false, if_false, true_and, zero_add, w]
        split
        · rw [sq]
          exact mul_le_mul (small m hm) (small n hn) vonMangoldt_nonneg
            (vonMangoldt_nonneg.trans (small m hm))
        · exact le_rfl
      · have hw := nn m n
        split_ifs <;> first | linarith | tauto
    _ ≤ _ := by
      simp only [sum_add_distrib]
      linarith

/-- A quantitative unconditional inequality. Thus an exceptional prime with
R(p) = 0 must have a negative nonprincipal moment of order at least 0.2624 p². -/
theorem moment_upper (h1 : H1) (p : ℕ) [Fact p.Prime] (hp : 1000000 ≤ p) :
    (∑ χ : DirichletCharacter ℂ p with χ ≠ 1,
        (∑ n ∈ Ioc 0 (p-1), (Λ n : ℂ) * χ n)^2).re ≤
      (p : ℝ) * R p * (log p)^2 - 0.2624 * (p : ℝ)^2 := by
  let s := Ioc 0 (p-1)
  let F (χ : DirichletCharacter ℂ p) := (∑ n ∈ s, (Λ n : ℂ) * χ n)^2
  have total := moment (p := p) s
  change (∑ χ, F χ) = _ at total
  rw [← add_sum_erase _ F (mem_univ (1 : DirichletCharacter ℂ p))] at total
  have hpr : F 1 = (ψ ((p-1 : ℕ) : ℝ) : ℂ)^2 := by
    unfold F s
    rw [principal]
  rw [hpr] at total
  have he := congrArg Complex.re total
  rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at he
  simp only [Complex.add_re, Complex.ofReal_re] at he
  have hx : (1000000 : ℝ) ≤ p := by exact_mod_cast hp
  have hu := h1 p hx
  have ht : (p.totient : ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
  have hmass : (p.totient : ℝ) * (∑ m ∈ s, ∑ n ∈ s,
      if m*n ≡ 1 [MOD p] then Λ m * Λ n else 0) ≤
      (p : ℝ) * (p / 5 + R p * (log p)^2) :=
    mul_le_mul ht (mass_bound.trans (add_le_add_left hu _))
      (by apply sum_nonneg; intros; apply sum_nonneg; intros; split
          · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
          · exact le_rfl) (by positivity)
  have hl := pow_le_pow_left₀ (by positivity) (principal_lower hp) 2
  have hset : (univ.filter (fun χ : DirichletCharacter ℂ p => χ ≠ 1)) = univ.erase 1 := by
    ext χ
    simp
  rw [hset]
  change (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ p), F χ).re ≤ _
  linarith

/-- The proposed cancellation estimate would give the expected order
of magnitude as a lower bound, with an explicit constant. -/
theorem many_pairs (h1 : H1) (h2 : H2) (p : ℕ) [Fact p.Prime] (hp : 1000000 ≤ p) :
    0.0124 * (p : ℝ) ≤ R p * (log p)^2 := by
  have hx : (1000000 : ℝ) ≤ p := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by linarith)
  linarith [(h2 p hp).trans (moment_upper h1 p hp)]

theorem main : H1 → H2 → OMA.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1.H2 := by
  intro h1 h2 p hp hbig
  let _ : Fact p.Prime := ⟨hp⟩
  have h := many_pairs h1 h2 p hbig
  by_contra! hzero
  rw [show R p = 0 by omega, Nat.cast_zero, zero_mul] at h
  have hx : (1000000 : ℝ) ≤ p := by exact_mod_cast hbig
  linarith

end OMA.R_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071_R1_H2_R1
