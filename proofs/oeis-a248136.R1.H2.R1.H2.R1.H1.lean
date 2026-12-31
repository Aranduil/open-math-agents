import OMAReductions.R_oeis_a248136_R1_H2_R1_H2_R1

/-!
Zhi-Wei Sun, OEIS A248136, https://oeis.org/A248136.
Large prime divisors of sums of consecutive central Delannoy numbers.

We prove the classical three-term recurrence directly from the defining
binomial sum. The key is a coefficient identity before summation, with
a one-column shift. This makes it possible to carry two consecutive
values and a factorial through the entire interval.
-/

namespace DelannoyScan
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
-- Credit: @Tina-Sprant for the factorial test and the large-prime lemma.
private def part (n x : ℕ) : ℕ := x / Nat.gcd x (n.factorial^2)

private theorem large (n x : ℕ) (ne : part n x ≠ 1)
    (co : (part n x).gcd n.factorial = 1) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ x := by
  have cop : (part n x).Coprime n.factorial := co
  have divides : part n x ∣ x :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x (n.factorial^2))
  exact ⟨(part n x).minFac, Nat.minFac_prime ne,
    (Nat.coprime_factorial_iff ne).mp cop, (Nat.minFac_dvd _).trans divides⟩

/-- At position n the state is D(n), D(n+1), (n+1)!.
Check the sum at index n+1 before advancing the state. -/
private def walk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | f+1, n, a, b, t =>
    let s := a+b
    let y := s / Nat.gcd s (t^2)
    decide (n+1 = 2 ∨ n+1 = 4 ∨ (y ≠ 1 ∧ Nat.gcd y t = 1)) &&
      walk f (n+1) b (nextD n a b) ((n+2)*t)

private lemma sound (f n : ℕ)
    (h : walk f n (D n) (D (n+1)) (n+1).factorial = true)
    (k : ℕ) (lo : n < k) (hi : k ≤ n+f) (h2 : k ≠ 2) (h4 : k ≠ 4) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ D (k-1) + D k := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    rw [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : k = n+1
    · subst k
      have hr := (h.1.resolve_left h2).resolve_left h4
      rw [Nat.add_sub_cancel]
      exact large _ _ hr.1 hr.2
    · apply ih (n+1) _ (by omega) (by omega)
      rw [Nat.factorial_succ (n+1)]
      simpa only [next_eq] using h.2

set_option maxRecDepth 20000 in
private theorem checked : walk 4096 0 1 3 1 = true := by decide +kernel

theorem interval (k : ℕ) (lo : 0 < k) (hi : k ≤ 4096) (h2 : k ≠ 2) (h4 : k ≠ 4) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ D (k-1) + D k := by
  have h : walk 4096 0 (D 0) (D (0+1)) (0+1).factorial = true := by
    rw [show D 0 = 1 by decide, show D (0+1) = 3 by decide]
    exact checked
  exact sound 4096 0 h k lo (by omega) h2 h4

end DelannoyScan

theorem OMA.solution : OMA.R_oeis_a248136_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h2 h4
  exact DelannoyScan.interval n (by omega) (by omega) h2 h4
