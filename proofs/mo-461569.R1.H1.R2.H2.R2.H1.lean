import OMAReductions.R_mo_461569_R1_H1_R2_H2_R2

/-!
# A product estimate for the common-divisor branch of MO 461569

Source: https://mathoverflow.net/questions/461569
Credit: @PythonProgrammer77 for the recurrence method in
https://github.com/lefttosolve2/open-math-agents/pull/403629 and
@retiredrats for the consecutive-index suggestion in the parent reduction.

Write x = 10^r, B = x² and M = 10^a. The recurrence below tracks signed
powers of k modulo M. At m = floor(a/(2r)), B^m divides term m-1 and M
divides term m. Their product avoids any loss from the remainder a % (2r).
The growth estimate gives the stronger conclusion 5a ≥ 22r²x + 10r.
-/

namespace DecimalSeparation

private def term (B k : ℕ) : ℕ → ℕ
  | 0 => k
  | 1 => k - B
  | n + 2 => term B k (n + 1) + B * term B k n

private theorem term_pos {B k : ℕ} (hk : B < k) (n : ℕ) : 0 < term B k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [term]; omega
  | one => simp only [term]; omega
  | more n _ h => rw [term]; exact Nat.add_pos_left h _

/-- Modulo M the multiplier at each step is -k. -/
private theorem transport {B k M : ℕ} (hk : B < k) (he : k * (k + 1) = M + B)
    (n : ℕ) : M ∣ k * term B k n + term B k (n + 1) := by
  induction n with
  | zero =>
    simp only [term]
    rw [mul_add, mul_one] at he
    rw [show k * k + (k - B) = M by omega]
  | succ n ih =>
    have hd := dvd_mul_of_dvd_right ih (k + 1)
    have eq : (k + 1) * (k * term B k n + term B k (n + 1)) =
        M * term B k n + (k * term B k (n + 1) + term B k (n + 2)) := by
      rw [term, mul_add (k + 1), ← mul_assoc (k + 1) k, mul_comm (k + 1) k, he]
      ring
    rw [eq] at hd
    exact (Nat.dvd_add_right (dvd_mul_right M _)).mp hd

private theorem divisibility {b k a : ℕ} (hk : 10^b < k) (hd : 10^b ∣ k)
    (he : k * (k + 1) = 10^a + 10^b) (n d : ℕ)
    (hnd : d ≤ (n + 1) * b) (had : d ≤ a) : 10^d ∣ term (10^b) k n := by
  induction n generalizing d with
  | zero =>
    rw [term]
    exact (pow_dvd_pow 10 (by simpa using hnd : d ≤ b)).trans hd
  | succ n ih =>
    have hi := ih (d - b) (by rw [Nat.succ_mul] at hnd; omega) (by omega)
    have hprod : 10^d ∣ k * term (10^b) k n := by
      refine dvd_trans (pow_dvd_pow 10 (show d ≤ b + (d - b) by omega)) ?_
      rw [pow_add]
      exact Nat.mul_dvd_mul hd hi
    exact (Nat.dvd_add_right hprod).mp ((pow_dvd_pow 10 had).trans (transport hk he n))

/-- An upper bound for the positive characteristic root, uniform for x ≥ 100. -/
private theorem growth {B k : ℕ} {x : ℝ} (hx : 100 ≤ x) (hb : (B : ℝ) = x^2)
    (n : ℕ) : (term B k n : ℝ) ≤ k * (x + 51/100)^n := by
  let y := x + 51/100
  have hy : 1 ≤ y := by unfold y; linarith
  have root : y + (B : ℝ) ≤ y^2 := by rw [hb]; unfold y; nlinarith
  change (term B k n : ℝ) ≤ k * y^n
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one =>
    rw [term, pow_one]
    exact le_trans (Nat.cast_le.mpr (Nat.sub_le k B)) (le_mul_of_one_le_right (by positivity) hy)
  | more n h0 h1 =>
    rw [term, Nat.cast_add, Nat.cast_mul]
    calc
      _ ≤ k * y^(n+1) + B * (k * y^n) := add_le_add h1 (mul_le_mul_of_nonneg_left h0 (by positivity))
      _ = k * y^n * (y + B) := by ring
      _ ≤ k * y^n * y^2 := mul_le_mul_of_nonneg_left root (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
      _ = k * y^(n+2) := by ring

private theorem exp_bound : Real.exp (9/4) < 10 := by
  have h : Real.exp 1 ≤ 272/100 := by linarith [Real.exp_one_lt_d9]
  have h' := Real.exp_bound_div_one_sub_of_interval (x := 1/4) (by norm_num) (by norm_num)
  rw [show (9:ℝ)/4 = (1+1)+1/4 by norm_num, Real.exp_add, Real.exp_add]
  calc
    Real.exp 1 * Real.exp 1 * Real.exp (1/4) ≤ 272/100 * (272/100) * (1 / (1 - 1/4)) := by
      exact mul_le_mul (mul_le_mul h h (Real.exp_pos _).le (by norm_num)) h'
        (Real.exp_pos _).le (by norm_num)
    _ < 10 := by norm_num

private theorem short_growth (r t : ℕ) (hr : 1 < r) (x : ℝ)
    (hx : 100 ≤ x) (hx10 : x = 10^r) (ht : 5 * (t : ℝ) < 11 * r * x) :
    (x + 51/100)^(t + (t+1)) < x^(2*(t+1)) := by
  let n := t + (t + 1)
  let z := 51/100 / x
  have xp : 0 < x := by linarith
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hz : n * z ≤ (r : ℝ) * (9/4) := by
    unfold n z
    rw [← mul_div_assoc, div_le_iff₀ xp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hr' xp.le]
  have he : Real.exp (n * z) < x := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr hz) ?_
    rw [Real.exp_nat_mul, hx10]
    exact pow_lt_pow_left₀ exp_bound (Real.exp_pos _).le (by omega)
  have h : x + 51/100 ≤ x * Real.exp z := by
    calc
      _ = x * (z + 1) := by unfold z; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) xp.le
  calc
    _ ≤ (x * Real.exp z)^n := pow_le_pow_left₀ (by positivity) h n
    _ = x^n * Real.exp (n * z) := by rw [mul_pow, Real.exp_nat_mul]
    _ < x^n * x := mul_lt_mul_of_pos_left he (by positivity)
    _ = _ := by rw [← pow_succ, show n + 1 = 2*(t+1) by unfold n; omega]

/-- The two divisibilities at the quotient and its successor give a product
which cannot fit under the growth bound if the quotient is too small. -/
private theorem separation {k r a : ℕ} (hr : 1 < r) (ha : 4*r < a)
    (hd : 10^(2*r) ∣ k) (he : k*(k+1) = 10^a+10^(2*r)) :
    22*r^2*10^r + 10*r ≤ 5*a := by
  let B : ℕ := 10^(2*r)
  let x : ℝ := 10^r
  have hx : 100 ≤ x := by
    have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) (show 2 ≤ r by omega)
    norm_num at h
    exact h
  have hb : (B : ℝ) = x^2 := by
    unfold B x
    push_cast
    rw [mul_comm 2 r, pow_mul]
  have hk : B < k := by
    have h : B^2 < 10^a := by
      unfold B
      rw [← pow_mul, show 2*r*2 = 4*r by ring]
      exact pow_lt_pow_right₀ (by decide) ha
    change k*(k+1) = 10^a+B at he
    by_contra! hl
    nlinarith [Nat.pow_le_pow_left hl 2]
  have hksq : k^2 ≤ 10^a := by
    change k*(k+1) = 10^a+B at he
    nlinarith
  let t := a / (2*r) - 1
  have hrp : 0 < 2*r := by omega
  have hq : t+1 = a/(2*r) := by
    have : 1 ≤ a/(2*r) := (Nat.le_div_iff_mul_le hrp).mpr (by omega)
    unfold t
    omega
  have hlow : (t+1)*(2*r) ≤ a := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hhigh : a ≤ (t+1+1)*(2*r) := by
    rw [hq, mul_comm]
    exact (Nat.lt_mul_div_succ a hrp).le
  have lo : B^(t+1) ≤ term B k t := by
    apply Nat.le_of_dvd (term_pos hk _)
    unfold B
    rw [← pow_mul, mul_comm (2*r)]
    exact divisibility hk hd he t _ le_rfl hlow
  have hi : 10^a ≤ term B k (t+1) :=
    Nat.le_of_dvd (term_pos hk _) (divisibility hk hd he (t+1) a hhigh le_rfl)
  have prod : (B : ℝ)^(t+1) * 10^a ≤ (term B k t : ℝ) * term B k (t+1) := by
    exact_mod_cast Nat.mul_le_mul lo hi
  have bound : x^(2*(t+1)) ≤ (x+51/100)^(t+(t+1)) := by
    rw [pow_mul, ← hb]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 10^a by positivity)
    have sq : (k : ℝ)^2 ≤ 10^a := by exact_mod_cast hksq
    calc
      _ ≤ _ := prod
      _ ≤ (k * (x+51/100)^t) * (k * (x+51/100)^(t+1)) :=
        mul_le_mul (growth hx hb t) (growth hx hb (t+1)) (by positivity) (by positivity)
      _ = (x+51/100)^(t+(t+1)) * (k:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)
  have ht : 11*r*10^r ≤ 5*t := by
    by_contra! h
    exact (short_growth r t hr x hx rfl (by unfold x; exact_mod_cast h)).not_ge bound
  nlinarith [Nat.mul_le_mul_right (2*r) ht]

theorem main (k r a : ℕ) (hr : 1 < r) (ha : 4*r < a)
    (hd : 10^(2*r) ∣ k) (he : k*(k+1) = 10^a+10^(2*r)) :
    4*r^2*10^r + 2*r ≤ a := by
  have h := separation hr ha hd he
  nlinarith [show 0 ≤ r^2*10^r by positivity]

end DecimalSeparation

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R2.H1 := by
  exact DecimalSeparation.main
