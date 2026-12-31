import OMAStatements.S_mo_336756_c2
import Mathlib

/-!
The largest coefficient is the central one (products of symmetric unimodal sequences with blocks of
ones stay symmetric and unimodal), so it is a Fourier integral of a product of the functions
sin (m s) / sin s. Going from n to n + 1 multiplies the normalised integrand f n by one factor g n,
and n (1 - g n) has a simple limit at the scale n^(-3/2). Dominated convergence for the integrals of
f n and of f n * n (1 - g n) then gives n (1 - I (n+1) / I n) → 3/2, which is the claim.
-/

namespace OMA.P_mo_336756_c2

open Real Finset Filter Topology MeasureTheory

/-- `sin (m s) / sin s` as a sum of cosines. -/
noncomputable def D (m : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range m, cos ((2 * (j : ℝ) - (m - 1)) * s)

noncomputable def h (m : ℕ) (s : ℝ) : ℝ := D m s / m

noncomputable def g (k : ℕ) (s : ℝ) : ℝ := cos (k * s) * h (k + 1) s

noncomputable def f (n : ℕ) (s : ℝ) : ℝ := ∏ k ∈ range n, g k s

theorem D_mul_sin (m : ℕ) (s : ℝ) : D m s * sin s = sin (m * s) := by
  have h1 : ∀ j ∈ range m, 2 * (cos ((2 * (j : ℝ) - (m - 1)) * s) * sin s) =
      sin ((2 * ((j + 1 : ℕ) : ℝ) - m) * s) - sin ((2 * (j : ℝ) - m) * s) := by
    intro j _
    have e1 : (2 * ((j + 1 : ℕ) : ℝ) - m) * s = (2 * (j : ℝ) - (m - 1)) * s + s := by push_cast; ring
    have e2 : (2 * (j : ℝ) - m) * s = (2 * (j : ℝ) - (m - 1)) * s - s := by ring
    rw [e1, e2, sin_add, sin_sub]; ring
  have h2 : 2 * (D m s * sin s) = 2 * sin (m * s) := by
    rw [D, sum_mul, mul_sum, sum_congr rfl h1, sum_range_sub (fun j => sin ((2 * (j : ℝ) - m) * s))]
    have e1 : (2 * (m : ℝ) - m) * s = m * s := by ring
    have e2 : (2 * ((0 : ℕ) : ℝ) - m) * s = -(m * s) := by push_cast; ring
    rw [e1, e2, sin_neg]; ring
  linarith

theorem sum_sq (m : ℕ) : ∑ j ∈ range m, (2 * (j : ℝ) - (m - 1)) ^ 2 = m * ((m : ℝ) ^ 2 - 1) / 3 := by
  have h0 : ∀ (c : ℝ) (m : ℕ), ∑ j ∈ range m, (2 * (j : ℝ) - c) ^ 2 =
      2 * m * (m - 1) * (2 * m - 1) / 3 - 2 * c * m * (m - 1) + m * c ^ 2 := by
    intro c m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [h0]; ring

theorem idx (m j : ℕ) (hj : j ∈ range m) : |2 * (j : ℝ) - (m - 1)| ≤ m - 1 := by
  have h1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
  have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [abs_le]; constructor <;> linarith

/-- A pointwise bound for `cos` gives a bound for the average `h`. -/
theorem avg_le {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (c : ℝ)
    (H : ∀ j ∈ range m, cos ((2 * (j : ℝ) - (m - 1)) * s) ≤ 1 - c * ((2 * (j : ℝ) - (m - 1)) * s) ^ 2) :
    h m s ≤ 1 - c * (((m : ℝ) ^ 2 - 1) / 3 * s ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h, div_le_iff₀ hm', D]
  refine (sum_le_sum H).trans (le_of_eq ?_)
  have e : ∀ j ∈ range m, 1 - c * ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 =
      1 - c * s ^ 2 * (2 * (j : ℝ) - (m - 1)) ^ 2 := fun j _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_sq]
  simp; ring

theorem le_avg {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : 1 - ((m : ℝ) ^ 2 - 1) / 6 * s ^ 2 ≤ h m s := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h, le_div_iff₀ hm', D]
  have H : ∀ j ∈ range m, 1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2 ≤
      cos ((2 * (j : ℝ) - (m - 1)) * s) := fun j _ => one_sub_sq_div_two_le_cos
  refine le_trans (le_of_eq ?_) (sum_le_sum H)
  have e : ∀ j ∈ range m, 1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2 =
      1 - s ^ 2 / 2 * (2 * (j : ℝ) - (m - 1)) ^ 2 := fun j _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_sq]
  simp; ring

theorem abs_h_le (m : ℕ) (s : ℝ) : |h m s| ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [h, abs_div, abs_of_pos hm', div_le_one hm', D]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => abs_cos_le_one _).trans ?_)
  simp

theorem abs_g_le (k : ℕ) (s : ℝ) : |g k s| ≤ 1 := by
  rw [g, abs_mul]
  exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_h_le _ _)

theorem h_sq {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : |s| ≤ π / 2) :
    h m s ^ 2 * (1 + (m * s) ^ 2 / 20) ≤ 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hpi3 := pi_gt_three
  by_cases hx : |m * s| ≤ 2
  · have hx2 : (m * s) ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (m * s)]
    have h1 : h m s ≤ 1 - 1 / 5 * (((m : ℝ) ^ 2 - 1) / 3 * s ^ 2) := by
      refine avg_le (by omega) s _ fun j hj => ?_
      have hy : |(2 * (j : ℝ) - (m - 1)) * s| ≤ π := by
        rw [abs_mul]
        have := idx m j hj
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < m)] at hx
        nlinarith [abs_nonneg s]
      refine (cos_le_one_sub_mul_cos_sq hy).trans ?_
      have : (1 : ℝ) / 5 ≤ 2 / π ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      nlinarith [sq_nonneg ((2 * (j : ℝ) - (m - 1)) * s)]
    have h2 := le_avg (by omega : 1 ≤ m) s
    have hs2 := sq_nonneg s
    have h3 : (m : ℝ) ^ 2 / 4 * s ^ 2 ≤ ((m : ℝ) ^ 2 - 1) / 3 * s ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hs2; nlinarith
    have h4 : h m s ≤ 1 - (m * s) ^ 2 / 20 := by nlinarith
    have h5 : 0 ≤ h m s := by nlinarith
    set y := (m * s) ^ 2 / 20 with hy
    have y0 : 0 ≤ y := by positivity
    have y1 : y ≤ 1 := by rw [hy]; linarith
    calc h m s ^ 2 * (1 + y) ≤ (1 - y) ^ 2 * (1 + y) := by gcongr
      _ ≤ 1 := by nlinarith [mul_nonneg y0 y0, mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 y1)]
  · push Not at hx
    have h1 : |h m s| * |m * s| ≤ π / 2 := by
      have e : |h m s| * (m * |sin s|) ≤ 1 := by
        have := D_mul_sin m s
        have h2 : h m s * (m * sin s) = sin (m * s) := by
          rw [h, ← this]; field_simp
        calc |h m s| * (m * |sin s|) = |h m s * (m * sin s)| := by
              rw [abs_mul, abs_mul, Nat.abs_cast]
          _ ≤ 1 := by rw [h2]; exact abs_sin_le_one _
      have e2 : 2 / π * |s| ≤ |sin s| := mul_abs_le_abs_sin hs
      have e3 : |h m s| * (m * (2 / π * |s|)) ≤ 1 :=
        le_trans (by gcongr) e
      rw [abs_mul, Nat.abs_cast]
      have : |h m s| * (m * |s|) = (|h m s| * (m * (2 / π * |s|))) * (π / 2) := by field_simp
      rw [this]
      nlinarith [pi_pos]
    have h2 : h m s ^ 2 * (m * s) ^ 2 ≤ 5 / 2 := by
      have : (|h m s| * |m * s|) ^ 2 ≤ (π / 2) ^ 2 := by gcongr
      rw [mul_pow, sq_abs, sq_abs] at this; nlinarith
    have h3 : 4 ≤ (m * s) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (h m s)]

theorem abs_f_le_one (n : ℕ) (s : ℝ) : |f n s| ≤ 1 := by
  rw [f, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun k _ => abs_g_le k s

/-- Decay of the product, uniform in `n`. -/
theorem f_bound {n : ℕ} (hn : 8 ≤ n) {s : ℝ} (hs : |s| ≤ π / 2) :
    |f n s| ≤ ((1 + n ^ 3 * s ^ 2 / 1280) ^ 2)⁻¹ := by
  set L := n / 8 with hL
  have hL1 : (n : ℝ) / 16 ≤ L := by
    have : n ≤ 16 * L := by omega
    have : (n : ℝ) ≤ 16 * L := by exact_mod_cast this
    linarith
  set y := (n : ℝ) ^ 2 * s ^ 2 / 80 with hy
  have y0 : 0 ≤ y := by positivity
  have h4 : n = (n - 4 * L) + 4 * L := by omega
  have h1 : f n s = (∏ k ∈ range (n - 4 * L), g k s) * ∏ j ∈ range (4 * L), g (n - 4 * L + j) s := by
    conv_lhs => rw [f, h4, prod_range_add]
  have h2 : f n s ^ 2 ≤ ∏ j ∈ range (4 * L), (1 + y)⁻¹ := by
    rw [h1, mul_pow, ← prod_pow (range (4 * L))]
    have a1 : (∏ k ∈ range (n - 4 * L), g k s) ^ 2 ≤ 1 := by
      have := abs_f_le_one (n - 4 * L) s
      rw [f] at this
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    have a2 : ∏ j ∈ range (4 * L), g (n - 4 * L + j) s ^ 2 ≤ ∏ j ∈ range (4 * L), (1 + y)⁻¹ := by
      refine prod_le_prod (fun _ _ => sq_nonneg _) fun j _ => ?_
      have b1 := h_sq (m := n - 4 * L + j + 1) (by omega) hs
      have b2 : g (n - 4 * L + j) s ^ 2 ≤ h (n - 4 * L + j + 1) s ^ 2 := by
        rw [g, mul_pow]
        have : cos (((n - 4 * L + j : ℕ) : ℝ) * s) ^ 2 ≤ 1 := cos_sq_le_one _
        nlinarith [sq_nonneg (h (n - 4 * L + j + 1) s)]
      have b3 : y ≤ (((n - 4 * L + j + 1 : ℕ) : ℝ) * s) ^ 2 / 20 := by
        have : (n : ℝ) / 2 ≤ ((n - 4 * L + j + 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - 4 * L + j + 1) := by omega
          have : (n : ℝ) ≤ 2 * ((n - 4 * L + j + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h5 : ((n : ℝ) / 2) ^ 2 ≤ ((n - 4 * L + j + 1 : ℕ) : ℝ) ^ 2 := by gcongr
        rw [hy, mul_pow]; nlinarith [sq_nonneg s]
      refine b2.trans ?_
      rw [← one_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ b1
      gcongr
    calc _ ≤ 1 * ∏ j ∈ range (4 * L), (1 + y)⁻¹ :=
          mul_le_mul a1 a2 (prod_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h3 : 1 + n ^ 3 * s ^ 2 / 1280 ≤ (1 + y) ^ L := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ y) L)
    have : (n : ℝ) / 16 * y ≤ L * y := by gcongr
    have e : (n : ℝ) / 16 * y = n ^ 3 * s ^ 2 / 1280 := by rw [hy]; ring
    linarith
  have h5 : f n s ^ 2 ≤ (((1 + n ^ 3 * s ^ 2 / 1280) ^ 2)⁻¹) ^ 2 := by
    refine h2.trans ?_
    rw [prod_const, card_range, inv_pow, inv_pow, ← pow_mul, mul_comm 4 L, pow_mul]
    exact inv_anti₀ (by positivity) (by gcongr)
  exact abs_le_of_sq_le_sq h5 (by positivity)

theorem h_approx {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : m * |s| ≤ 1) :
    |h m s - (1 - ((m : ℝ) ^ 2 - 1) / 6 * s ^ 2)| ≤ (m * s) ^ 4 * (5 / 96) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e0 : (∑ j ∈ range m, (1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2)) =
      m * (1 - ((m : ℝ) ^ 2 - 1) / 6 * s ^ 2) := by
    have e : ∀ j ∈ range m, 1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2 =
      1 - s ^ 2 / 2 * (2 * (j : ℝ) - (m - 1)) ^ 2 := fun j _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_sq]
    simp; ring
  have e1 : h m s - (1 - ((m : ℝ) ^ 2 - 1) / 6 * s ^ 2) =
      (∑ j ∈ range m, (cos ((2 * (j : ℝ) - (m - 1)) * s) -
        (1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2))) / m := by
    rw [sum_sub_distrib, e0, h, D, eq_div_iff hm'.ne', sub_mul, div_mul_cancel₀ _ hm'.ne',
      mul_comm (m : ℝ)]
  rw [e1, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ j ∈ range m, |cos ((2 * (j : ℝ) - (m - 1)) * s) -
        (1 - ((2 * (j : ℝ) - (m - 1)) * s) ^ 2 / 2)| ≤ (m * s) ^ 4 * (5 / 96) := by
    intro j hj
    have b0 : |(2 * (j : ℝ) - (m - 1)) * s| ≤ m * |s| := by
      rw [abs_mul]; have := idx m j hj
      nlinarith [abs_nonneg s]
    refine (cos_bound (b0.trans hs)).trans ?_
    have : |(2 * (j : ℝ) - (m - 1)) * s| ^ 4 ≤ (m * |s|) ^ 4 := by gcongr
    have e : (m * |s|) ^ 4 = (m * s) ^ 4 := by rw [mul_pow, mul_pow, Even.pow_abs (by decide)]
    rw [e] at this; linarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  simp; ring

theorem g_approx {k : ℕ} {s : ℝ} (hs : ((k : ℝ) + 1) * |s| ≤ 1) :
    |g k s - (1 - (4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2)| ≤ (((k : ℝ) + 1) * s) ^ 4 := by
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 := h_approx (m := k + 1) (by omega) (s := s) (by push_cast; exact hs)
  push_cast at h1
  have hc : |(k : ℝ) * s| ≤ (k + 1) * |s| := by
    rw [abs_mul, Nat.abs_cast]; nlinarith [abs_nonneg s]
  have h2 := cos_bound (hc.trans hs)
  set x := (((k : ℝ) + 1) * s) ^ 2 with hx
  have x1 : x ≤ 1 := by
    rw [hx, mul_pow, ← sq_abs s, ← mul_pow]; exact pow_le_one₀ (by positivity) hs
  have x0 : 0 ≤ x := by positivity
  have hx4 : (((k : ℝ) + 1) * s) ^ 4 = x ^ 2 := by rw [hx]; ring
  have h2' : |cos (k * s) - (1 - (k * s) ^ 2 / 2)| ≤ x ^ 2 * (5 / 96) := by
    refine h2.trans ?_
    have : |(k : ℝ) * s| ^ 4 ≤ ((k + 1) * |s|) ^ 4 := by gcongr
    have e : (((k : ℝ) + 1) * |s|) ^ 4 = x ^ 2 := by
      rw [← hx4, mul_pow, mul_pow, Even.pow_abs (by decide)]
    rw [e] at this; linarith
  rw [hx4] at h1 ⊢
  set a := (k * s) ^ 2 / 2 with ha
  set b := (((k : ℝ) + 1) ^ 2 - 1) / 6 * s ^ 2 with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by rw [hb]; apply mul_nonneg _ (sq_nonneg _); nlinarith
  have a1 : a ≤ x / 2 := by rw [ha, hx, mul_pow, mul_pow]; nlinarith [sq_nonneg s]
  have b1 : b ≤ x / 6 := by rw [hb, hx, mul_pow]; nlinarith [sq_nonneg s]
  have e : g k s - (1 - (4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2) =
      (cos (k * s) - (1 - a)) * h (k + 1) s + (1 - a) * (h (k + 1) s - (1 - b)) + a * b := by
    rw [g, ha, hb]; ring
  rw [e]
  have t1 : |(cos (k * s) - (1 - a)) * h (k + 1) s| ≤ x ^ 2 * (5 / 96) := by
    rw [abs_mul]; nlinarith [abs_nonneg (cos (k * s) - (1 - a)), abs_h_le (k + 1) s, abs_nonneg (h (k + 1) s)]
  have t2 : |(1 - a) * (h (k + 1) s - (1 - b))| ≤ x ^ 2 * (5 / 96) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
    nlinarith [abs_nonneg (h (k + 1) s - (1 - b))]
  have t3 : |a * b| ≤ x ^ 2 / 12 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  refine (abs_add_three _ _ _).trans ?_
  nlinarith

theorem g_exp {k : ℕ} {s : ℝ} (hs : ((k : ℝ) + 1) * |s| ≤ 1) :
    |g k s - exp (-((4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2))| ≤ 2 * (((k : ℝ) + 1) * s) ^ 4 := by
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 := g_approx hs
  set z := (4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2 with hz
  have z0 : 0 ≤ z := by positivity
  have x1 : (((k : ℝ) + 1) * s) ^ 2 ≤ 1 := by
    rw [mul_pow, ← sq_abs s, ← mul_pow]; exact pow_le_one₀ (by positivity) hs
  have z1 : z ≤ (((k : ℝ) + 1) * s) ^ 2 := by rw [hz, mul_pow]; nlinarith [sq_nonneg s]
  have h2 := abs_exp_sub_one_sub_id_le (x := -z) (by rw [abs_neg, abs_of_nonneg z0]; linarith)
  have h3 : z ^ 2 ≤ (((k : ℝ) + 1) * s) ^ 4 := by
    calc z ^ 2 ≤ ((((k : ℝ) + 1) * s) ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  rw [abs_le] at *
  constructor <;> nlinarith

theorem prod_diff (a b : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1) (n : ℕ) :
    |∏ k ∈ range n, a k - ∏ k ∈ range n, b k| ≤ ∑ k ∈ range n, |a k - b k| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have e : (∏ k ∈ range n, a k) * a n - (∏ k ∈ range n, b k) * b n =
        (∏ k ∈ range n, a k - ∏ k ∈ range n, b k) * a n + (∏ k ∈ range n, b k) * (a n - b n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |∏ k ∈ range n, b k| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) fun k _ => hb k
    have := mul_le_of_le_one_right (abs_nonneg (∏ k ∈ range n, a k - ∏ k ∈ range n, b k)) (ha n)
    have := mul_le_of_le_one_left (abs_nonneg (a n - b n)) h1
    linarith

theorem f_exp {n : ℕ} {s : ℝ} (hs : (n : ℝ) * |s| ≤ 1) :
    |f n s - exp (-((n : ℝ) * (n - 1) * (4 * n + 1) / 18 * s ^ 2))| ≤ 2 * n ^ 5 * s ^ 4 := by
  have e : exp (-((n : ℝ) * (n - 1) * (4 * n + 1) / 18 * s ^ 2)) =
      ∏ k ∈ range n, exp (-((4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2)) := by
    rw [← exp_sum]
    congr 1
    clear hs
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih]; push_cast; ring
  rw [e, f]
  refine (prod_diff _ _ (fun k => abs_g_le k s) (fun k => ?_) n).trans ?_
  · rw [abs_of_pos (exp_pos _), exp_le_one_iff]
    have : (0 : ℝ) ≤ (4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2 := by positivity
    linarith
  have key : ∀ k ∈ range n, |g k s - exp (-((4 * (k : ℝ) ^ 2 + 2 * k) / 6 * s ^ 2))| ≤
      2 * n ^ 4 * s ^ 4 := by
    intro k hk
    have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
    have h2 : ((k : ℝ) + 1) * |s| ≤ 1 := le_trans (by gcongr) hs
    refine (g_exp h2).trans ?_
    have : ((k : ℝ) + 1) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
    have h4 : 0 ≤ s ^ 4 := by positivity
    rw [mul_pow]; nlinarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  simp; ring

theorem one_sub_g {k : ℕ} (hk : 1 ≤ k) (s : ℝ) : |1 - g k s| ≤ 4 * k ^ 2 * s ^ 2 := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := le_avg (by omega : 1 ≤ k + 1) s
  have h2 : 1 - (k * s) ^ 2 / 2 ≤ cos (k * s) := one_sub_sq_div_two_le_cos
  have h3 := abs_le.1 (abs_h_le (k + 1) s)
  have h4 := abs_le.1 (abs_cos_le_one (k * s))
  have h5 := abs_le.1 (abs_g_le k s)
  rw [abs_of_nonneg (by linarith)]
  push_cast at h1
  have h6 : (1 : ℝ) - g k s ≤ (1 - cos (k * s)) + (1 - h (k + 1) s) := by
    rw [g]; nlinarith [mul_nonneg (sub_nonneg.2 h4.2) (sub_nonneg.2 h3.2)]
  have h7 : ((k : ℝ) + 1) ^ 2 - 1 ≤ 3 * k ^ 2 := by nlinarith
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right h7 (sq_nonneg s), mul_pow (k : ℝ) s 2]

/-- The scale `n^(-3/2)`. -/
noncomputable def sc (n : ℕ) : ℝ := (√((n : ℝ) ^ 3))⁻¹

theorem sc_sq (n : ℕ) : sc n ^ 2 = ((n : ℝ) ^ 3)⁻¹ := by
  rw [sc, inv_pow, sq_sqrt (by positivity)]

theorem sc_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sc n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sc]; positivity

theorem cont_D (m : ℕ) : Continuous (D m) := by unfold D; fun_prop

theorem cont_h (m : ℕ) : Continuous (h m) := by
  unfold h; exact (cont_D m).div_const _

theorem cont_g (k : ℕ) : Continuous (g k) := by
  unfold g; exact (by fun_prop : Continuous fun s : ℝ => cos (k * s)).mul (cont_h _)

theorem cont_f (n : ℕ) : Continuous (f n) := by
  unfold f; exact continuous_finsetProd _ fun k _ => cont_g k

/-- `sc n * v` is small compared with `1 / n`. -/
theorem small (v : ℝ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |v * sc n|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * |v * sc n|) ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 4 * v ^ 2 * (1 / (n : ℝ))) atTop (𝓝 (4 * v ^ 2 * 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_pow, sq_abs, mul_pow, sc_sq]
    have : ((n : ℝ) + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    calc ((n : ℝ) + 1) ^ 2 * (v ^ 2 * ((n : ℝ) ^ 3)⁻¹) ≤ 4 * n ^ 2 * (v ^ 2 * ((n : ℝ) ^ 3)⁻¹) := by gcongr
      _ = _ := by field_simp
  have h3 := (continuous_sqrt.tendsto _).comp h1
  simp only [sqrt_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]
  rw [sqrt_sq (by positivity)]

theorem inv_nat : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat

theorem lim_f (v : ℝ) : Tendsto (fun n : ℕ => f n (v * sc n)) atTop (𝓝 (exp (-(2 / 9) * v ^ 2))) := by
  have h1 : Tendsto (fun n : ℕ => exp (-((n : ℝ) * (n - 1) * (4 * n + 1) / 18 * (v * sc n) ^ 2)))
      atTop (𝓝 (exp (-(2 / 9) * v ^ 2))) := by
    refine (continuous_exp.tendsto _).comp ?_
    have h2 : Tendsto (fun n : ℕ => -((1 - (n : ℝ)⁻¹) * (4 + (n : ℝ)⁻¹) / 18 * v ^ 2)) atTop
        (𝓝 (-((1 - 0) * (4 + 0) / 18 * v ^ 2))) :=
      (((((inv_nat.const_sub 1).mul (inv_nat.const_add 4)).div_const 18).mul_const _).neg)
    have e : -((1 - 0) * (4 + 0) / 18 * v ^ 2) = -(2 / 9) * v ^ 2 := by ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have n1 : (n : ℝ) ≠ 0 := by positivity
    rw [mul_pow, sc_sq]; field_simp
  have h3 : Tendsto (fun n : ℕ => f n (v * sc n) -
      exp (-((n : ℝ) * (n - 1) * (4 * n + 1) / 18 * (v * sc n) ^ 2))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => 2 * v ^ 4 * (n : ℝ)⁻¹) atTop (𝓝 (2 * v ^ 4 * 0)) :=
      inv_nat.const_mul _
    rw [mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop 1, (small v).eventually (ge_mem_nhds zero_lt_one)] with n hn hs
    have n1 : (n : ℝ) ≠ 0 := by positivity
    rw [Real.norm_eq_abs]
    refine (f_exp (le_trans (by gcongr; linarith) hs)).trans (le_of_eq ?_)
    have : (v * sc n) ^ 4 = v ^ 4 * ((sc n) ^ 2) ^ 2 := by ring
    rw [this, sc_sq]; field_simp
  have := h3.add h1
  simpa using this

theorem lim_g (v : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - g n (v * sc n))) atTop (𝓝 (2 / 3 * v ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ => (4 + 2 * (n : ℝ)⁻¹) / 6 * v ^ 2) atTop
      (𝓝 ((4 + 2 * 0) / 6 * v ^ 2)) :=
    (((inv_nat.const_mul 2).const_add 4).div_const 6).mul_const _
  have e : (4 + 2 * 0) / 6 * v ^ 2 = 2 / 3 * v ^ 2 := by ring
  rw [e] at h1
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - g n (v * sc n)) - (4 + 2 * (n : ℝ)⁻¹) / 6 * v ^ 2)
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => 16 * v ^ 4 * (n : ℝ)⁻¹) atTop (𝓝 (16 * v ^ 4 * 0)) :=
      inv_nat.const_mul _
    rw [mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop 1, (small v).eventually (ge_mem_nhds zero_lt_one)] with n hn hs
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (n : ℝ) ≠ 0 := by positivity
    rw [Real.norm_eq_abs]
    have h5 := g_approx hs
    have e1 : (n : ℝ) * (1 - g n (v * sc n)) - (4 + 2 * (n : ℝ)⁻¹) / 6 * v ^ 2 =
        -(n * (g n (v * sc n) - (1 - (4 * (n : ℝ) ^ 2 + 2 * n) / 6 * (v * sc n) ^ 2))) := by
      rw [mul_pow, sc_sq]; field_simp; ring
    rw [e1, abs_neg, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)).trans ?_
    have e2 : (((n : ℝ) + 1) * (v * sc n)) ^ 4 = (n + 1) ^ 4 * (v ^ 4 * ((sc n) ^ 2) ^ 2) := by ring
    rw [e2, sc_sq]
    have h6 : ((n : ℝ) + 1) ^ 4 ≤ (2 * n) ^ 4 := by gcongr; linarith
    calc (n : ℝ) * ((n + 1) ^ 4 * (v ^ 4 * (((n : ℝ) ^ 3)⁻¹) ^ 2))
        ≤ n * ((2 * n) ^ 4 * (v ^ 4 * (((n : ℝ) ^ 3)⁻¹) ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  have := h3.add h1
  simpa using this

/-- The interval of integration. -/
def J : Set ℝ := Set.Ioc (-(π / 2)) (π / 2)

theorem mem_J {s : ℝ} (hs : s ∈ J) : |s| ≤ π / 2 := abs_le.2 ⟨hs.1.le, hs.2⟩

/-- The central integral. -/
noncomputable def Ic (n : ℕ) : ℝ := ∫ s in J, f n s

theorem int_f (n : ℕ) : IntegrableOn (f n) J :=
  ((cont_f n).integrableOn_Icc (a := -(π / 2)) (b := π / 2)).mono_set Set.Ioc_subset_Icc_self

theorem scale (F : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ v, J.indicator F (v * sc n) = (sc n)⁻¹ * ∫ s in J, F s := by
  rw [Measure.integral_comp_mul_right (fun s => J.indicator F s), smul_eq_mul,
    abs_of_pos (inv_pos.2 (sc_pos hn))]
  congr 1
  exact integral_indicator measurableSet_Ioc

theorem ev_mem (v : ℝ) : ∀ᶠ n : ℕ in atTop, v * sc n ∈ J := by
  filter_upwards [(small v).eventually (ge_mem_nhds zero_lt_one)] with n hs
  have h1 : |v * sc n| ≤ 1 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [abs_nonneg (v * sc n)]
  have := pi_gt_three
  rw [abs_le] at h1
  exact ⟨by linarith, by linarith⟩

theorem int_bound : Integrable fun v : ℝ => (1 + v ^ 2 / 1280)⁻¹ := by
  have h1 := integrable_inv_one_add_sq.comp_mul_left' (R := (√1280)⁻¹) (by positivity)
  refine h1.congr (Eventually.of_forall fun v => ?_)
  simp only [mul_pow, inv_pow]
  rw [sq_sqrt (by norm_num)]; congr 2; ring

theorem bound_f {n : ℕ} (hn : 8 ≤ n) (v : ℝ) (hv : v * sc n ∈ J) :
    |f n (v * sc n)| ≤ ((1 + v ^ 2 / 1280) ^ 2)⁻¹ := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have := f_bound hn (mem_J hv)
  rwa [mul_pow, sc_sq, show (n : ℝ) ^ 3 * (v ^ 2 * ((n : ℝ) ^ 3)⁻¹) = v ^ 2 by field_simp] at this

theorem lim_A : Tendsto (fun n : ℕ => (sc n)⁻¹ * Ic n) atTop (𝓝 (∫ v : ℝ, exp (-(2 / 9) * v ^ 2))) := by
  have key : Tendsto (fun n : ℕ => ∫ v, J.indicator (f n) (v * sc n)) atTop
      (𝓝 (∫ v : ℝ, exp (-(2 / 9) * v ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => (1 + v ^ 2 / 1280)⁻¹) ?_ ?_
      int_bound ?_
    · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
      exact ((cont_f n).measurable.indicator measurableSet_Ioc).comp (measurable_id.mul_const _)
    · filter_upwards [eventually_ge_atTop 8] with n hn
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v * sc n ∈ J
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs]
        refine (bound_f hn v hv).trans (inv_anti₀ (by positivity) ?_)
        have : 0 ≤ v ^ 2 := sq_nonneg v
        nlinarith
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine Eventually.of_forall fun v => (lim_f v).congr' ?_
      filter_upwards [ev_mem v] with n hn
      rw [Set.indicator_of_mem hn]
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact scale _ hn

theorem lim_B : Tendsto (fun n : ℕ => (sc n)⁻¹ * (n * (Ic n - Ic (n + 1)))) atTop
    (𝓝 (∫ v : ℝ, exp (-(2 / 9) * v ^ 2) * (2 / 3 * v ^ 2))) := by
  have key : Tendsto (fun n : ℕ => ∫ v, J.indicator (fun s => f n s * (n * (1 - g n s))) (v * sc n)) atTop
      (𝓝 (∫ v : ℝ, exp (-(2 / 9) * v ^ 2) * (2 / 3 * v ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => 5120 * (1 + v ^ 2 / 1280)⁻¹) ?_ ?_
      (int_bound.const_mul _) ?_
    · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
      refine (Measurable.indicator ?_ measurableSet_Ioc).comp (measurable_id.mul_const _)
      exact ((cont_f n).mul (continuous_const.mul (continuous_const.sub (cont_g n)))).measurable
    · filter_upwards [eventually_ge_atTop 8] with n hn
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v * sc n ∈ J
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast]
        have n0 : (n : ℝ) ≠ 0 := by positivity
        have h1 : (n : ℝ) * |1 - g n (v * sc n)| ≤ 4 * v ^ 2 := by
          refine (mul_le_mul_of_nonneg_left (one_sub_g (by omega) _) n.cast_nonneg).trans (le_of_eq ?_)
          rw [mul_pow, sc_sq]; field_simp
        have h2 := bound_f hn v hv
        have h3 : 0 < 1 + v ^ 2 / 1280 := by positivity
        calc |f n (v * sc n)| * (n * |1 - g n (v * sc n)|)
            ≤ ((1 + v ^ 2 / 1280) ^ 2)⁻¹ * (4 * v ^ 2) := by gcongr
          _ ≤ ((1 + v ^ 2 / 1280) ^ 2)⁻¹ * (5120 * (1 + v ^ 2 / 1280)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [sq_nonneg v]
          _ = _ := by field_simp
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine Eventually.of_forall fun v => ((lim_f v).mul (lim_g v)).congr' ?_
      filter_upwards [ev_mem v] with n hn
      rw [Set.indicator_of_mem hn]
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scale _ hn]
  congr 1
  rw [Ic, Ic, ← integral_sub (int_f n) (int_f (n + 1)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [f, f, prod_range_succ]; ring

theorem gauss : ∫ v : ℝ, exp (-(2 / 9) * v ^ 2) * (2 / 3 * v ^ 2) =
    3 / 2 * ∫ v : ℝ, exp (-(2 / 9) * v ^ 2) := by
  have b0 : (0 : ℝ) < 2 / 9 := by norm_num
  have i1 : Integrable fun v : ℝ => exp (-(2 / 9) * v ^ 2) := integrable_exp_neg_mul_sq b0
  have i2 : Integrable fun v : ℝ => exp (-(2 / 9) * v ^ 2) * (2 / 3 * v ^ 2) := by
    have := (integrable_rpow_mul_exp_neg_mul_sq b0 (s := 2) (by norm_num)).const_mul (2 / 3)
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp only [rpow_two]; ring
  have d : ∀ v : ℝ, HasDerivAt (fun v => 3 / 2 * (v * exp (-(2 / 9) * v ^ 2)))
      (3 / 2 * exp (-(2 / 9) * v ^ 2) - exp (-(2 / 9) * v ^ 2) * (2 / 3 * v ^ 2)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => -(2 / 9) * v ^ 2) (-(2 / 9) * (2 * v)) v := by
      simpa using (hasDerivAt_pow 2 v).const_mul (-(2 / 9))
    have h2 := ((hasDerivAt_id v).mul h1.exp).const_mul (3 / 2)
    refine h2.congr_deriv ?_
    simp only [id]; ring
  have i3 : Integrable fun v : ℝ => 3 / 2 * (v * exp (-(2 / 9) * v ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq b0).const_mul _
  have := integral_eq_zero_of_hasDerivAt_of_integrable d ((i1.const_mul _).sub i2) i3
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul] at this
  linarith

theorem lim_ratio : Tendsto (fun n : ℕ => (n : ℝ) * (1 - Ic (n + 1) / Ic n)) atTop (𝓝 (3 / 2)) := by
  have G0 : 0 < ∫ v : ℝ, exp (-(2 / 9) * v ^ 2) := by
    rw [integral_gaussian]; positivity
  have h1 := lim_B.div lim_A G0.ne'
  rw [gauss, mul_div_assoc, div_self G0.ne', mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, lim_A.eventually (lt_mem_nhds G0)] with n hn hA
  have s0 := sc_pos hn
  have i0 : Ic n ≠ 0 := by rintro h; rw [h, mul_zero] at hA; exact lt_irrefl _ hA
  simp only [Pi.div_apply]
  field_simp

open Polynomial (X)
open OMA.S_mo_336756_c2

/-- Symmetric about `N / 2` and increasing towards the centre. -/
structure Uni (a : ℤ → ℕ) (N : ℤ) : Prop where
  symm : ∀ z, a (N - z) = a z
  mono : ∀ x y, x ≤ y → x + y ≤ N → a x ≤ a y

/-- The sums of `m` consecutive values keep the shape. -/
theorem Uni.box {a : ℤ → ℕ} {N : ℤ} (ha : Uni a N) (m : ℕ) :
    Uni (fun z => ∑ i ∈ range (m + 1), a (z - i)) (N + m) := by
  have hs : ∀ z : ℤ, ∑ i ∈ range (m + 1), a (N + m - z - i) = ∑ i ∈ range (m + 1), a (z - i) := by
    intro z
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [← ha.symm (z - i)]
    congr 1
    have : ((m + 1 - 1 - i : ℕ) : ℤ) = m - i := by omega
    rw [this]; ring
  have step : ∀ z : ℤ, 2 * z + 2 ≤ N + m + 1 →
      ∑ i ∈ range (m + 1), a (z - i) ≤ ∑ i ∈ range (m + 1), a (z + 1 - i) := by
    intro z hz
    rw [sum_range_succ, sum_range_succ' (fun i : ℕ => a (z + 1 - i))]
    have e : ∑ i ∈ range m, a (z + 1 - ((i + 1 : ℕ) : ℤ)) = ∑ i ∈ range m, a (z - i) := by
      refine sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e]
    have := ha.mono (z - m) (z + 1) (by omega) (by omega)
    simpa using this
  have up : ∀ (k : ℕ) (x : ℤ), 2 * (x + k) ≤ N + m + 1 →
      ∑ i ∈ range (m + 1), a (x - i) ≤ ∑ i ∈ range (m + 1), a (x + k - i) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      refine (ih x (by push_cast at hx; omega)).trans ?_
      have := step (x + k) (by push_cast at hx; omega)
      have e : ∀ i : ℕ, x + ((k + 1 : ℕ) : ℤ) - i = x + k + 1 - i := fun i => by push_cast; ring
      simp only [e]; exact this
  refine ⟨hs, fun x y hxy hN => ?_⟩
  by_cases hy : 2 * y ≤ N + m + 1
  · have := up (y - x).toNat x (by omega)
    rwa [show x + ((y - x).toNat : ℤ) = y by omega] at this
  · have := up (N + m - y - x).toNat x (by omega)
    rw [show x + ((N + m - y - x).toNat : ℤ) = N + m - y by omega, hs y] at this
    exact this

/-- The coefficients of a polynomial, extended by zero to the integers. -/
noncomputable def ext (p : Polynomial ℕ) (z : ℤ) : ℕ := if 0 ≤ z then p.coeff z.toNat else 0

theorem ext_box (p : Polynomial ℕ) (m : ℕ) (z : ℤ) :
    ext (p * ∑ j ∈ range m, X ^ j) z = ∑ i ∈ range m, ext p (z - i) := by
  unfold ext
  split_ifs with hz
  · rw [mul_sum, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow']
    by_cases h : i ≤ z.toNat
    · rw [if_pos h, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h, if_neg (by omega)]
  · symm; refine sum_eq_zero fun i _ => if_neg (by omega)

theorem uni_one : Uni (ext 1) 0 := by
  have h : ∀ z, ext 1 z = if z = 0 then 1 else 0 := by
    intro z; unfold ext
    rw [Polynomial.coeff_one]
    split_ifs <;> first | rfl | omega
  constructor
  · intro z; rw [h, h]; congr 1; simp
  · intro x y hxy hN; rw [h, h]; split_ifs <;> omega

theorem uni_mul {p : Polynomial ℕ} {N : ℤ} (hp : Uni (ext p) N) {m : ℕ} (hm : 1 ≤ m) :
    Uni (ext (p * ∑ j ∈ range m, X ^ j)) (N + m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := hp.box m
  have e : ext (p * ∑ j ∈ range (m + 1), X ^ j) = fun z => ∑ i ∈ range (m + 1), ext p (z - i) :=
    funext fun z => ext_box p (m + 1) z
  rw [e, show N + ((m + 1 : ℕ) : ℤ) - 1 = N + m by push_cast; ring]
  exact this

theorem uni_poincare {n : ℕ} (hn : 1 ≤ n) : Uni (ext (poincare n)) (n * (n - 1)) := by
  have h : ∀ k : ℕ, Uni (ext (∏ i ∈ Icc 1 k, ∑ j ∈ range (2 * i), X ^ j)) (k ^ 2) := by
    intro k
    induction k with
    | zero => simpa using uni_one
    | succ k ih =>
      rw [prod_Icc_succ_top (by omega)]
      have := uni_mul ih (m := 2 * (k + 1)) (by omega)
      rwa [show ((k : ℤ)) ^ 2 + ((2 * (k + 1) : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) ^ 2 by push_cast; ring] at this
  have := uni_mul (h (n - 1)) hn
  rwa [show (((n - 1 : ℕ) : ℤ)) ^ 2 + (n : ℤ) - 1 = n * (n - 1) by
    rw [Nat.cast_sub hn]; push_cast; ring] at this

theorem M_eq {n : ℕ} (hn : 1 ≤ n) : M n = (poincare n).coeff (n * (n - 1) / 2) := by
  have hu := uni_poincare hn
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  set c := n * (n - 1) / 2 with hc
  have h3 : (n : ℤ) * (n - 1) = 2 * c := by
    have : ((2 * c : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by rw [h2]
    rw [Nat.cast_mul n, Nat.cast_sub hn] at this
    push_cast at this; exact this.symm
  rw [h3] at hu
  have ec : ∀ k : ℕ, ext (poincare n) k = (poincare n).coeff k := fun k => by simp [ext]
  have hmax : ∀ k : ℕ, (poincare n).coeff k ≤ (poincare n).coeff c := by
    intro k
    rw [← ec, ← ec]
    by_cases hk : (k : ℤ) ≤ c
    · exact hu.mono _ _ hk (by omega)
    · rw [← hu.symm k]; exact hu.mono _ _ (by omega) (by omega)
  refine le_antisymm (Finset.sup_le fun k _ => hmax k) ?_
  by_cases h0 : (poincare n).coeff c = 0
  · rw [h0]; exact Nat.zero_le _
  · exact Finset.le_sup (f := (poincare n).coeff) (Polynomial.mem_support_iff.2 h0)

/-! ### Fourier inversion -/

open Complex in
/-- The geometric sum on the unit circle. -/
theorem box_eval {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ∑ j ∈ range m, cexp (2 * s * I) ^ j = (D m s : ℂ) * cexp ((m - 1) * s * I) := by
  have h1 : ∀ j ∈ range m, cexp (2 * s * I) ^ j =
      cexp (((2 * (j : ℝ) - (m - 1)) * s : ℝ) * I) * cexp ((m - 1) * s * I) := by
    intro j _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [sum_congr rfl h1, ← sum_mul]
  congr 1
  have h2 : ∑ j ∈ range m, Real.sin ((2 * (j : ℝ) - (m - 1)) * s) = 0 := by
    have h3 : ∑ j ∈ range m, Real.sin ((2 * (j : ℝ) - (m - 1)) * s) =
        ∑ j ∈ range m, -Real.sin ((2 * (j : ℝ) - (m - 1)) * s) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]; simp
      rw [this, ← Real.sin_neg]; congr 1; ring
    rw [sum_neg_distrib] at h3; linarith
  simp only [Complex.exp_mul_I]
  rw [sum_add_distrib, ← sum_mul]
  have e1 : ∑ j ∈ range m, Complex.cos (((2 * (j : ℝ) - (m - 1)) * s : ℝ) : ℂ) = (D m s : ℂ) := by
    rw [D]; push_cast; rfl
  have e2 : ∑ j ∈ range m, Complex.sin (((2 * (j : ℝ) - (m - 1)) * s : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_zero, ← h2]; push_cast; rfl
  rw [e1, e2]; ring

/-- The product of the factors `sin (m s) / sin s`. -/
noncomputable def F (n : ℕ) (s : ℝ) : ℝ := (∏ i ∈ Icc 1 (n - 1), D (2 * i) s) * D n s

theorem D_double (n : ℕ) (s : ℝ) : D (2 * n) s = 2 * Real.cos (n * s) * D n s := by
  rw [D, two_mul n, sum_range_add, D, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  have e1 : (2 * (j : ℝ) - (n + n - 1)) * s = (2 * (j : ℝ) - (n - 1)) * s - n * s := by ring
  have e2 : (2 * ((n : ℝ) + j) - (n + n - 1)) * s = (2 * (j : ℝ) - (n - 1)) * s + n * s := by ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

theorem F_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) : F n s = 2 ^ (n - 1) * n.factorial * f n s := by
  induction n, hn using Nat.le_induction with
  | base => simp [F, f, g, h, D]
  | succ n hn ih =>
    have e : F (n + 1) s = F n s * (2 * Real.cos (n * s) * D (n + 1) s) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [F, F, show k + 1 + 1 - 1 = k + 1 by rfl, show k + 1 - 1 = k by rfl,
        prod_Icc_succ_top (by omega), D_double]; ring
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [e, ih, f, f, prod_range_succ, g, h, show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ,
      Nat.factorial_succ]
    push_cast; field_simp

open Complex in
theorem poincare_eval {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (poincare n).eval₂ (Nat.castRingHom ℂ) (cexp (2 * s * I)) = (F n s : ℂ) * cexp (n * (n - 1) * s * I) := by
  have h1 : ∀ m : ℕ, (∑ j ∈ range m, (X : Polynomial ℕ) ^ j).eval₂ (Nat.castRingHom ℂ) (cexp (2 * s * I)) =
      ∑ j ∈ range m, cexp (2 * s * I) ^ j := by
    intro m; rw [Polynomial.eval₂_finsetSum]; simp
  have h2 : ∀ k : ℕ, (∏ i ∈ Icc 1 k, ∑ j ∈ range (2 * i), (X : Polynomial ℕ) ^ j).eval₂
      (Nat.castRingHom ℂ) (cexp (2 * s * I)) =
      ((∏ i ∈ Icc 1 k, D (2 * i) s : ℝ) : ℂ) * cexp (k ^ 2 * s * I) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_Icc_succ_top (by omega), Polynomial.eval₂_mul, ih, h1, box_eval (by omega),
        prod_Icc_succ_top (by omega)]
      have : cexp (((k + 1 : ℕ) : ℂ) ^ 2 * s * I) =
          cexp ((k : ℂ) ^ 2 * s * I) * cexp ((((2 * (k + 1) : ℕ) : ℂ) - 1) * s * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; push_cast; ring
  rw [poincare, Polynomial.eval₂_mul, h2, h1, box_eval hn, F]
  have : cexp ((n : ℂ) * (n - 1) * s * I) =
      cexp (((n - 1 : ℕ) : ℂ) ^ 2 * s * I) * cexp (((n : ℂ) - 1) * s * I) := by
    rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub hn]; push_cast; ring
  rw [this]; push_cast; ring

open Complex in
theorem orth (k : ℤ) : ∫ s in (-(π / 2))..(π / 2), cexp ((2 * k * I) * s) = if k = 0 then (π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * (k : ℂ) * I) ≠ 0 := by
      simp [hk]
    rw [integral_exp_mul_complex hc]
    have : cexp (2 * k * I * ((π / 2 : ℝ) : ℂ)) = cexp (2 * k * I * ((-(π / 2) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

open Complex in
theorem fourier {n : ℕ} (hn : 1 ≤ n) : π * (M n : ℝ) = 2 ^ (n - 1) * n.factorial * Ic n := by
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [M_eq hn]
  set c := n * (n - 1) / 2 with hc
  have h3 : (n : ℂ) * (n - 1) = 2 * c := by
    have : ((2 * c : ℕ) : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by rw [h2]
    rw [Nat.cast_mul n, Nat.cast_sub hn] at this
    push_cast at this; exact this.symm
  have h4 : ∀ s : ℝ, (F n s : ℂ) =
      ∑ k ∈ (poincare n).support, ((poincare n).coeff k : ℂ) * cexp ((2 * ((k : ℤ) - (c : ℤ) : ℤ) * I) * s) := by
    intro s
    have h5 := poincare_eval hn s
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum] at h5
    have h6 : (F n s : ℂ) = (∑ k ∈ (poincare n).support,
        (Nat.castRingHom ℂ) ((poincare n).coeff k) * cexp (2 * s * I) ^ k) * cexp (-(2 * c * s * I)) := by
      rw [h5, h3, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [h6, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    simp only [eq_natCast]
    congr 2; push_cast; ring
  have h7 : ((∫ s in (-(π / 2))..(π / 2), F n s : ℝ) : ℂ) = (π : ℂ) * (poincare n).coeff c := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [h4]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, orth]
      rw [sum_eq_single c]
      · simp; ring
      · intro k _ hk
        rw [if_neg (by omega), mul_zero]
      · intro h0; rw [Polynomial.notMem_support_iff.1 h0]; simp
    · intro k _
      exact (by fun_prop : Continuous fun s : ℝ => ((poincare n).coeff k : ℂ) *
        cexp ((2 * ((k : ℤ) - (c : ℤ) : ℤ) * I) * s)).intervalIntegrable _ _
  have h8 : ∫ s in (-(π / 2))..(π / 2), F n s = 2 ^ (n - 1) * n.factorial * Ic n := by
    simp_rw [F_eq hn]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith [pi_pos])]
    rfl
  rw [← h8]
  exact_mod_cast h7.symm

theorem final : Tendsto (fun n : ℕ => (M (n + 1) : ℝ) / M n - (2 * n - 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 3 - 2 * (1 + (n : ℝ)⁻¹) * ((n : ℝ) * (1 - Ic (n + 1) / Ic n))) atTop
      (𝓝 (3 - 2 * (1 + 0) * (3 / 2))) :=
    (((inv_nat.const_add 1).const_mul 2).mul lim_ratio).const_sub 3
  rw [show (3 : ℝ) - 2 * (1 + 0) * (3 / 2) = 0 by norm_num] at h1
  refine h1.congr' ?_
  have G0 : 0 < ∫ v : ℝ, rexp (-(2 / 9) * v ^ 2) := by
    rw [integral_gaussian]; positivity
  filter_upwards [eventually_ge_atTop 1, lim_A.eventually (lt_mem_nhds G0)] with n hn hA
  have i0 : Ic n ≠ 0 := by rintro h; rw [h, mul_zero] at hA; exact lt_irrefl _ hA
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have p0 := pi_pos.ne'
  have f1 := fourier hn
  have f2 := fourier (show 1 ≤ n + 1 by omega)
  have fn : (n.factorial : ℝ) ≠ 0 := by positivity
  have e1 : (M n : ℝ) = 2 ^ (n - 1) * n.factorial * Ic n / π := by rw [← f1]; field_simp
  have e2 : (M (n + 1) : ℝ) = 2 ^ (n - 1) * n.factorial * (2 * (n + 1)) * Ic (n + 1) / π := by
    rw [eq_div_iff p0, mul_comm, f2, show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ,
      Nat.factorial_succ]
    push_cast; ring
  have e3 : (M (n + 1) : ℝ) / M n = 2 * (n + 1) * (Ic (n + 1) / Ic n) := by
    rw [e1, e2]; field_simp
  rw [e3]; field_simp; ring

theorem main_proof :
    Tendsto (fun n : ℕ => (M (n + 1) : ℝ) / M n - (2 * n - 1)) atTop (𝓝 0) := final

end OMA.P_mo_336756_c2

theorem OMA.solution : type_of% @OMA.S_mo_336756_c2.main := OMA.P_mo_336756_c2.main_proof
