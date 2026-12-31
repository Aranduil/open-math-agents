import OMAStatements.S_oeis_a024199

-- Problem: A024199: a(n) = (2n-1)!! * Sum_{k=0..n-1}(-1)^k/(2k+1).
-- Upstream: formal-conjectures statements/oeis-a024199.lean:0 (declaration OMA.S_oeis_a024199.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: Gamma(s+1) = s*Gamma(s) gives D(m+1) = (2m+1)*D(m) for D(m) = dfact(2m-1), every
-- integer m, and D(0) = 1, so D(n) = (2n-1)!! for n >= 0. Let T(n,k) be the k-th summand. Then
-- T(n+1,k) = -(2n+1)*T(n,k) + 2*T(n+1,k+1), with T(n+1,k+1) = (k+1)*T(n,k).
-- Taking k = 2n shows that the two final summands in row n+1 are equal.
-- Thus summing only up to k < 2n reduces the recurrence to the left endpoint
-- T(n+1,0) = (-1)^n*(2n-1)!!, exactly the term in the recurrence for a(n).

open OMA.S_oeis_a024199 in
theorem OMA.solution : type_of% @OMA.S_oeis_a024199.main := by
  have hD : ∀ m : ℤ, dfact (2 * (m + 1) - 1) = (2 * (m : ℝ) + 1) * dfact (2 * m - 1) := by
    intro m
    have hm : (m : ℝ) + 1 / 2 ≠ 0 := by
      intro h
      have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
        push_cast
        linarith
      have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
      omega
    have D (k : ℤ) : dfact (2*k-1) =
        (2 : ℝ)^(k:ℝ) * Real.Gamma ((k:ℝ)+1/2) / Real.sqrt Real.pi := by
      unfold dfact
      push_cast
      congr 3 <;> ring
    rw [D, D, Int.cast_add, Int.cast_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, add_right_comm (m:ℝ), Real.Gamma_add_one hm]
    ring
  have hD0 : dfact (-1) = 1 := by
    have e1 : (((-1 : ℤ) : ℝ) + 1) / 2 = 0 := by norm_num
    have e2 : ((-1 : ℤ) : ℝ) / 2 + 1 = 1 / 2 := by norm_num
    unfold dfact
    rw [e1, e2, Real.rpow_zero, Real.Gamma_one_half_eq, one_mul]
    exact div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have df_succ : ∀ n : ℕ, Nat.doubleFactorial (2 * (n + 1) - 1) =
      (2 * n + 1) * Nat.doubleFactorial (2 * n - 1) := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      rw [show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
  have dfN : ∀ n : ℕ, dfact (2 * (n : ℤ) - 1) = ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simpa using hD0
    | succ m ih =>
      have hc : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by norm_cast
      rw [show 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * ((m : ℤ) + 1) - 1 by omega, hD, ih, df_succ,
        Nat.cast_mul, Int.cast_natCast, hc]
  have ha (n : ℕ) : (a (n + 1) : ℝ) = (2 * (n : ℝ) + 1) * a n +
      (-1 : ℝ)^n * (Nat.doubleFactorial (2*n-1) : ℝ) := by
    unfold a
    rw [df_succ, Finset.sum_range_succ]
    push_cast
    field_simp
  let T (n k : ℕ) := (-1 : ℝ)^((n:ℤ)-k+1) * k.factorial * dfact (2*(n:ℤ)-2*k-3)
  have diagonal (n k : ℕ) : T (n+1) (k+1) = (k+1:ℝ) * T n k := by
    unfold T
    rw [show 2*((n+1:ℕ):ℤ)-2*((k+1:ℕ):ℤ)-3 = 2*(n:ℤ)-2*k-3 by omega,
      show ((n+1:ℕ):ℤ)-((k+1:ℕ):ℤ) = (n:ℤ)-k by omega, Nat.factorial_succ]
    push_cast
    ring
  have key (n k : ℕ) : T (n+1) k = -(2*(n:ℝ)+1)*T n k + 2*T (n+1) (k+1) := by
    rw [diagonal]
    unfold T
    rw [show ((n+1:ℕ):ℤ)-k = (n:ℤ)-k+1 by omega, zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0),
      show 2*((n+1:ℕ):ℤ)-2*k-3 = 2*((n:ℤ)-k-1+1)-1 by omega, hD,
      show 2*((n:ℤ)-k-1)-1 = 2*(n:ℤ)-2*k-3 by omega]
    push_cast
    ring
  have ht0 (n : ℕ) : T (n+1) 0 = (-1:ℝ)^n * (Nat.doubleFactorial (2*n-1) : ℝ) := by
    unfold T
    rw [show 2*((n+1:ℕ):ℤ)-2*((0:ℕ):ℤ)-3 = 2*(n:ℤ)-1 by omega, dfN]
    simp [zpow_add_one₀ (by norm_num : (-1:ℝ) ≠ 0)]
  intro n
  change _ = 1/2 * ∑ k ∈ Finset.range (2*n), T n k
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have endEq : T (n+1) (2*n) = T (n+1) (2*n+1) := by
      rw [key, diagonal]
      push_cast
      ring
    have hsum := Finset.sum_congr (s₁ := Finset.range (2*n)) rfl (fun k _ => key n k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have right := Finset.sum_range_succ (T (n+1)) (2*n)
    have left := Finset.sum_range_succ' (T (n+1)) (2*n)
    rw [ha, show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, ← endEq]
    linear_combination (2*(n:ℝ)+1)*ih + hsum/2 - left + right/2 - ht0 n
