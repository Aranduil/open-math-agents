import OMAReductions.R_oeis_a024206_R2_H2_R1

-- Reduction oeis-a024206.R2.H2.R1.H1.R1 of step oeis-a024206.R2.H2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a024206_R2_H2_R1_H1_R1

/-!
# The square case of the common-factor obstruction for A024206

Write c=x² and e=y². The two equations involving u,v imply
  (uy)² - (vx)² = y² - x² > 0.
The gap between the squares on the left is at least uy+vx, so y>u.
This forces p# > 16g³. But g contains all primes congruent to 3 mod 4
through p. Their product M always satisfies p# ≤ 16M³.

We check the initial interval using integer arithmetic. The two analytic
inputs for the rest are specializations to k=4, l=3 of the published
estimates of O. Ramaré and R. Rumely, Primes in arithmetic progressions,
Math. Comp. 65 (1996), p. 398, Theorems 2 and 1, respectively.
https://ramare-olivier.github.io/Maths/rumely.pdf#page=2

The proof below needs only the one-sided estimates at the endpoint.
-/

open Finset

/-- Ramaré and Rumely, Theorem 2 for the progression 3 mod 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n ≤ 10^10 →
    (n : ℝ)/2 - 2.072 * Real.sqrt n ≤
      ∑ l ∈ (range (n+1)).filter (fun l => l.Prime ∧ l % 4 = 3), Real.log l

/-- Ramaré and Rumely, Theorem 1 with x₀ = 10¹⁰ and ε = 0.004560. -/
def H2 : Prop :=
  ∀ n : ℕ, 10^10 ≤ n →
    (1 - 0.004560) * (n : ℝ)/2 ≤
      ∑ l ∈ (range (n+1)).filter (fun l => l.Prime ∧ l % 4 = 3), Real.log l

/-- The gap between the squares uses no restriction on the prime factors of v. -/
theorem square_gap {g c e u v H : ℕ}
    (hc : 0 < c) (he : c < e) (hce : c.Coprime e)
    (hu : u^2 = 4*g*c+1) (hv : v^2 = 4*g*e+1)
    (hH : H = c + e*u^2) (hsq : IsSquare (c*e)) :
    16*g^2 < H := by
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hc1 : IsUnit (gcd c e) := by
    change IsUnit (Nat.gcd c e)
    rw [hce.gcd_eq_one]
    exact isUnit_one
  have he1 : IsUnit (gcd e c) := by rwa [gcd_comm]
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow hc1 hz
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow he1 (show e*c = z^2 by rwa [mul_comm])
  subst c e
  have hid : (u*y)^2 + x^2 = (v*x)^2 + y^2 := by
    rw [mul_pow, mul_pow, hu, hv]
    ring
  have hlt : v*x < u*y := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hgap : u*y+x^2 ≤ y^2 := by
    have hs := Nat.mul_le_mul_right (v*x) hlt.le
    have ht := Nat.mul_le_mul_right (u*y) hlt
    rw [Nat.succ_eq_add_one] at ht
    nlinarith only [hs, ht, hid]
  have hyu : u < y := by
    by_contra! hyu
    have := Nat.mul_le_mul_right y hyu
    rw [← sq] at this
    omega
  have hu' : 4*g ≤ u^2 := by
    have := Nat.le_mul_of_pos_right (4*g) hc
    omega
  have low := Nat.pow_le_pow_left hu' 2
  have high := Nat.mul_le_mul_right (u^2) (Nat.pow_le_pow_left hyu.le 2)
  nlinarith only [low, high, hH, hc]

/- Exact finite range. Carry the primorial and the product in the chosen
progression together and check the inequality after each prime. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem prefix_bound (n : ℕ) (hn : n ≤ 10000) :
    primorial n ≤ 16 * (∏ l ∈ (range (n+1)).filter
      (fun l => l.Prime ∧ l % 4 = 3), l)^3 := by
  let M := fun a : ℕ => ∏ l ∈ (range (a+1)).filter
      (fun l => l.Prime ∧ l % 4 = 3), l
  let pc := fun a : ℕ =>
    if 100 < a ∧ a < 101*101 then decide (a.Coprime (Nat.factorial 100))
    else decide a.Prime
  have pc_iff (a : ℕ) : pc a = true ↔ a.Prime := by
    unfold pc
    split
    · rename_i h
      rw [decide_eq_true_eq, Nat.coprime_factorial_iff (by omega : a ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have small := Nat.minFac_sq_le_self (by omega : 0 < a) hnp
        have big := Nat.mul_self_le_mul_self (show 101 ≤ a.minFac by omega)
        rw [sq] at small
        omega
      · intro hp
        rw [hp.minFac_eq]
        exact h.1
    · simp only [decide_eq_true_eq]
  let scan : ℕ → ℕ → ℕ → ℕ → Bool :=
    fun k => (List.replicate k ()).foldr (fun _ next a P B =>
      if pc (a+1) then
        let P' := P * (a+1)
        let B' := if (a+1) % 4 = 3 then B * (a+1) else B
        decide (P' ≤ 16 * B'^3) && next (a+1) P' B'
      else next (a+1) P B) (fun _ _ _ => true)
  have sound (k a : ℕ) (ha : primorial a ≤ 16 * M a ^ 3)
      (h : scan k a (primorial a) (M a) = true) (al : a ≤ n) (up : n ≤ a+k) :
      primorial n ≤ 16 * M n ^ 3 := by
    induction k generalizing a with
    | zero =>
      have he : n = a := by omega
      rwa [he]
    | succ k ih =>
      by_cases hna : n = a
      · rwa [hna]
      change (if pc (a+1) then
          decide (primorial a * (a+1) ≤ 16 *
            (if (a+1) % 4 = 3 then M a * (a+1) else M a)^3) &&
            scan k (a+1) (primorial a * (a+1))
              (if (a+1) % 4 = 3 then M a * (a+1) else M a)
          else scan k (a+1) (primorial a) (M a)) = true at h
      have hp : primorial (a+1) =
          if pc (a+1) then primorial a * (a+1) else primorial a := by
        simp only [primorial, prod_filter]
        rw [prod_range_succ]
        simp only [pc_iff]
        by_cases hpp : (a+1).Prime <;> simp [hpp]
      have hm : M (a+1) =
          if pc (a+1) then (if (a+1)%4 = 3 then M a * (a+1) else M a) else M a := by
        simp only [M, prod_filter]
        rw [prod_range_succ]
        simp only [pc_iff]
        by_cases hpp : (a+1).Prime <;> by_cases hd : (a+1)%4 = 3 <;> simp [hpp, hd]
      by_cases hpc : pc (a+1) = true
      · rw [if_pos hpc] at hp hm h
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        apply ih (a+1) _ _ (by omega) (by omega)
        · rw [hp,hm]
          exact h.1
        · rw [hp,hm]
          exact h.2
      · rw [if_neg hpc] at hp hm h
        apply ih (a+1) _ _ (by omega) (by omega)
        · rwa [hp,hm]
        · rwa [hp,hm]
  have h0 : M 0 = 1 := by simp [M]
  apply sound 10000 0 _ _ (by omega) (by omega)
  · rw [primorial_zero,h0]
    decide
  · rw [primorial_zero,h0]
    unfold scan pc
    decide +kernel

theorem theta_lower (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 10000 ≤ n) :
    (47/100:ℝ)*n ≤
      ∑ l ∈ (range (n+1)).filter (fun l => l.Prime ∧ l % 4 = 3), Real.log l := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : n ≤ 10^10
  · have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hpos : 100 ≤ Real.sqrt n := by
      have := Real.sqrt_nonneg (n : ℝ)
      nlinarith
    have hs : 100 * Real.sqrt n ≤ (n : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hpos (Real.sqrt_nonneg (n : ℝ))]
    linarith [h₁ n hn h, Real.sqrt_nonneg (n : ℝ)]
  · linarith [h₂ n (by omega)]

theorem product_bound (h₁ : H1) (h₂ : H2) (n : ℕ) :
    primorial n ≤ 16 * (∏ l ∈ (range (n+1)).filter
      (fun l => l.Prime ∧ l % 4 = 3), l)^3 := by
  by_cases hs : n ≤ 10000
  · exact prefix_bound n hs
  let S := (range (n+1)).filter (fun l => l.Prime ∧ l % 4 = 3)
  let M := ∏ l ∈ S, l
  have hl (l : ℕ) (h : l ∈ S) : 0 < l := (mem_filter.mp h).2.1.pos
  have hp : 0 < M := prod_pos hl
  have hlog : (47/100:ℝ)*n ≤ Real.log M := by
    unfold M
    rw [Nat.cast_prod, Real.log_prod]
    · exact theta_lower h₁ h₂ n (by omega)
    · intro l h
      exact_mod_cast (hl l h).ne'
  have h4 : Real.log 4 < 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hpow : (4:ℕ)^n ≤ M^3 := by
    have hh : (4:ℝ)^n ≤ (M:ℝ)^3 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hn : (0:ℝ) ≤ n := by positivity
      linarith [mul_le_mul_of_nonneg_left h4.le hn]
    exact_mod_cast hh
  exact (primorial_le_four_pow n).trans (hpow.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem main : H1 → H2 → OMA.R_oeis_a024206_R2_H2_R1.H1 := by
  intro h₁ h₂ p u v g H c e _ _ _ _ _ hg _ hc he hce hu hv hf _ hH _ _ _ _ hs hS
  have hgap := square_gap hc he hce hu hv hH hs
  let S := (range (p+1)).filter (fun l => l.Prime ∧ l % 4 = 3)
  have hmem (l : ℕ) (hl : l ∈ S) : l.Prime ∧ l ≤ p ∧ l % 4 = 3 := by
    obtain ⟨ha, hb, hd⟩ := mem_filter.mp hl
    exact ⟨hb, Nat.lt_succ_iff.mp (mem_range.mp ha), hd⟩
  have hd := Nat.le_of_dvd hg (hS S hmem).1
  have hle : primorial p ≤ 16*g^3 :=
    (product_bound h₁ h₂ p).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hd 3))
  have hlt : 16*g^3 < primorial p := by
    rw [hf]
    calc
      _ = g*(16*g^2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hgap hg
  exact hlt.not_ge hle

end OMA.R_oeis_a024206_R2_H2_R1_H1_R1
