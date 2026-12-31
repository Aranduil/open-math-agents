import OMAReductions.R_oeis_a248136_R1_H2_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A248136
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401718
-- Credit: @PythonProgrammer77 for the recurrence proof and scan design.
-- On 601..1200 we strengthen the threshold from n to 4096 and certify
-- a divisor exceeding 2^1450 all of whose prime factors exceed 4096.

namespace DelannoyCofactor
open OMA.S_oeis_a248136 Finset

private def T (n k : ℕ) := n.choose k * (n+k).choose k

private lemma upper (n k : ℕ) :
    (n+k+1) * (n+k).choose k = (n+1) * (n+k+1).choose k := by
  have e := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1-k = n+1 by omega] at e
  simpa only [mul_comm] using e

private lemma vertical (n k : ℕ) :
    (n+1+k)*T n k + k*T (n+1) k = (n+1)*T (n+1) k := by
  by_cases hk : k ≤ n+1
  · have e : (n+1+k)*T n k = (n+1-k)*T (n+1) k := by
      unfold T
      rw [show n+1+k = n+k+1 by omega]
      calc
        _ = n.choose k * ((n+k+1)*(n+k).choose k) := by ring
        _ = (n.choose k * (n+1)) * (n+k+1).choose k := by rw [upper]; ring
        _ = _ := by rw [Nat.choose_mul_succ_eq n k]; ring
    rw [e, ← add_mul, Nat.sub_add_cancel hk]
  · simp [T, Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]

private lemma diagonal (n j : ℕ) :
    (j+1)*(j+1)*T (n+1) (j+1) =
    (n+1+(j+1))*(n+(j+1))*T n j := by
  unfold T
  rw [show n+1+(j+1) = n+j+1+1 by omega, show n+(j+1) = n+j+1 by omega]
  calc
    _ = ((n+1).choose (j+1) * (j+1)) * ((n+j+1+1).choose (j+1) * (j+1)) := by ring
    _ = (n+j+1+1) * n.choose j * ((n+1) * (n+j+1).choose j) := by
      rw [← Nat.add_one_mul_choose_eq n j, ← Nat.add_one_mul_choose_eq (n+j+1) j]
      ring
    _ = _ := by rw [← upper n j]; ring

private lemma combine (n k a b c d : ℕ) (hn : 0 < n)
    (u : (n+k)*a + k*b = n*b)
    (v : (n+1+k)*b + k*c = (n+1)*c)
    (w : k*k*c = (n+1+k)*(n+k)*d) :
    (n+1)*c + n*a = (2*n+1)*(b + 2*d) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (n+k)*(n+1+k) by positivity)
  zify at u v w ⊢
  linear_combination n*(n+1+k)*u - (n*(n+1)+k*(3*n+1))*v + 2*(2*n+1)*w

private lemma summed (n m : ℕ) (h : n ≤ m) :
    (∑ i ∈ range m, T n (i+1)) + 1 = D n := by
  have one : T n 0 = 1 := by simp [T]
  have es := sum_range_succ' (T n) m
  rw [one] at es
  rw [← es]
  unfold D
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro i _ hx
  simp only [mem_range] at hx
  simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

theorem recurrence (n : ℕ) :
    (n+2)*D (n+2) + (n+1)*D n = 3*(2*(n+1)+1)*D (n+1) := by
  have h := sum_congr (s₁ := range (n+2)) rfl
    (fun j _ => combine (n+1) (j+1) _ _ _ _ (by omega)
      (vertical n (j+1)) (vertical (n+1) (j+1)) (diagonal (n+1) j))
  simp only [sum_add_distrib, ← mul_sum] at h
  change _ = _ * (_ + 2 * D (n+1)) at h
  rw [← summed (n+2) (n+2) le_rfl, ← summed n (n+2) (by omega),
    ← summed (n+1) (n+2) (by omega)]
  rw [← summed (n+1) (n+2) (by omega)] at h
  nlinarith only [h]

private def nextD (n a b : ℕ) : ℕ :=
  (3*(2*(n+1)+1)*b - (n+1)*a) / (n+2)

private lemma next_eq (n : ℕ) : nextD n (D n) (D (n+1)) = D (n+2) := by
  unfold nextD
  rw [← recurrence, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/384872
-- Credit: @Tina-Sprant for the factorial test and large-prime method.
private def residual (x : ℕ) := x / x.gcd (Nat.factorial 4096)

-- The *whole* residual is large, even after removing a gcd with a
-- single fixed factorial. Checking coprimality after division also
-- rules out any surviving powers of small primes.
private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f+1, n, a, b =>
    let y := residual (a+b)
    (decide (n < 600) || decide (2^1450 < y ∧ y.gcd (Nat.factorial 4096) = 1)) &&
      walk f (n+1) b (nextD n a b)

private lemma sound (f n : ℕ) (h : walk f n (D n) (D (n+1)) = true)
    (k : ℕ) (lo : n < k) (hi : k ≤ n+f) (large : 600 < k) :
    let y := residual (D (k-1) + D k)
    2^1450 < y ∧ y.gcd (Nat.factorial 4096) = 1 := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    rw [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases (show n+1 ≤ k from lo).eq_or_lt with rfl | lt
    · exact h.1.resolve_left (by omega)
    · apply ih (n+1) _ lt (by omega)
      simpa only [next_eq] using h.2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
private theorem checked : walk 1200 0 1 3 = true := by decide +kernel

theorem rough_divisor (k : ℕ) (lo : 600 < k) (hi : k ≤ 1200) :
    ∃ y : ℕ, y ∣ D (k-1)+D k ∧ 2^1450 < y ∧ y.Coprime (Nat.factorial 4096) := by
  have hw : walk 1200 0 (D 0) (D (0+1)) = true := by
    rw [show D 0 = 1 by decide, show D (0+1) = 3 by decide]
    exact checked
  have h := sound 1200 0 hw k (by omega) (by omega) lo
  exact ⟨residual _,Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _),h.1,h.2⟩

theorem large_prime (k : ℕ) (lo : 600 < k) (hi : k ≤ 1200) :
    ∃ p : ℕ, p.Prime ∧ 4096 < p ∧ p ∣ D (k-1) + D k := by
  obtain ⟨y,hdiv,hbig,hcop⟩ := rough_divisor k lo hi
  have hne : y ≠ 1 := (lt_trans (Nat.one_lt_pow (by decide) (by decide) : 1 < 2^1450) hbig).ne'
  exact ⟨y.minFac, Nat.minFac_prime hne,
    (Nat.coprime_factorial_iff hne).mp hcop, (Nat.minFac_dvd y).trans hdiv⟩

end DelannoyCofactor

theorem OMA.solution : OMA.R_oeis_a248136_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨p,hp,gt,div⟩ := DelannoyCofactor.large_prime n lo hi
  exact ⟨p,hp,by omega,div⟩
