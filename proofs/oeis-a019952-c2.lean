import OMAStatements.S_oeis_a019952_c2
import Mathlib

/-!
* The conditions fix the factors: `(10 m + 2) / (10 m + 3)` at `n = 2 m` and `(10 m + 8) / (10 m + 7)` at `n = 2 m + 1`
  (`even_val`, `odd_val`).
* The first `2 N + 1` factors have the product of Euler's partial products for `sin (π / 5)` and `sin (3 π / 10)`, one divided
  by the other (`partial_eq`). As `sin (3 π / 10) = cos (π / 5)`, the limit is `tan (π / 5)`. The factors tend to 1, so the
  products with an even number of factors have the same limit.
* `tan (3 π / 10) = 1 / tan (π / 5)` and the known value `cos (π / 5) = (1 + √5) / 4` give the closed form.
-/

open Filter Topology

namespace OMA.S_oeis_a019952_c2

private lemma even_val {a b : ℕ → ℕ} (h : Factors a b) (m : ℕ) : a (2 * m) = 10 * m + 2 ∧ b (2 * m) = 10 * m + 3 := by
  obtain ⟨⟨k, hk⟩, h2, h3⟩ := h (2 * m)
  unfold Nat.dist at h3
  omega

private lemma odd_val {a b : ℕ → ℕ} (h : Factors a b) (m : ℕ) :
    a (2 * m + 1) = 10 * m + 8 ∧ b (2 * m + 1) = 10 * m + 7 := by
  obtain ⟨⟨k, hk⟩, h2, h3⟩ := h (2 * m + 1)
  unfold Nat.dist at h3
  omega

private lemma exists_factors : ∃ a b, Factors a b := by
  refine ⟨fun n => 5 * n + 2 + n % 2, fun n => 5 * n + 3 - n % 2, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [Nat.even_iff]; dsimp only; omega
  · dsimp only; omega
  · unfold Nat.dist; dsimp only; omega

/-- Euler's partial product for `sin (π x)`. -/
private noncomputable def E (x : ℝ) (N : ℕ) : ℝ := Real.pi * x * ∏ j ∈ Finset.range N, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)

private lemma partial_eq {a b : ℕ → ℕ} (h : Factors a b) (N : ℕ) :
    (∏ n ∈ Finset.range (2 * N + 1), (a n : ℝ) / b n) * E (3 / 10) N = E (1 / 5) N := by
  induction N with
  | zero =>
    obtain ⟨h1, h2⟩ := even_val h 0
    simp only [Nat.mul_zero, Nat.zero_add] at h1 h2
    simp [E, h1, h2]
    ring
  | succ N ih =>
    obtain ⟨h1, h2⟩ := odd_val h N
    obtain ⟨h3, h4⟩ := even_val h (N + 1)
    have e : 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 := by ring
    have e' : 2 * N + 1 + 1 = 2 * (N + 1) := by ring
    rw [e, Finset.prod_range_succ, Finset.prod_range_succ, h1, h2, e', h3, h4]
    unfold E at ih ⊢
    rw [Finset.prod_range_succ (fun j : ℕ => 1 - (3 / 10 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2),
      Finset.prod_range_succ (fun j : ℕ => 1 - (1 / 5 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2)]
    have q : ((10 * N + 8 : ℕ) : ℝ) / (10 * N + 7 : ℕ) * (((10 * (N + 1) + 2 : ℕ) : ℝ) / (10 * (N + 1) + 3 : ℕ)) *
        (1 - (3 / 10 : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) = 1 - (1 / 5 : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
      have n1 : (10 * (N : ℝ) + 7) ≠ 0 := by positivity
      have n2 : (10 * ((N : ℝ) + 1) + 3) ≠ 0 := by positivity
      have n3 : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linear_combination (1 - (1 / 5 : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) * ih +
      (∏ n ∈ Finset.range (2 * N + 1), (a n : ℝ) / b n) *
        (Real.pi * (3 / 10) * ∏ j ∈ Finset.range N, (1 - (3 / 10 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2)) * q

private lemma sin_eq : Real.sin (Real.pi * (3 / 10)) = Real.cos (Real.pi / 5) := by
  rw [← Real.sin_pi_div_two_sub]; congr 1; ring

private lemma cos_pos : 0 < Real.cos (Real.pi / 5) := by
  rw [Real.cos_pi_div_five]; positivity

private lemma odd_lim {a b : ℕ → ℕ} (h : Factors a b) :
    Tendsto (fun N => ∏ n ∈ Finset.range (2 * N + 1), (a n : ℝ) / b n) atTop (𝓝 (Real.tan (Real.pi / 5))) := by
  have h1 : Tendsto (E (1 / 5)) atTop (𝓝 (Real.sin (Real.pi * (1 / 5)))) := Real.tendsto_euler_sin_prod _
  have h2 : Tendsto (E (3 / 10)) atTop (𝓝 (Real.sin (Real.pi * (3 / 10)))) := Real.tendsto_euler_sin_prod _
  have hne : Real.sin (Real.pi * (3 / 10)) ≠ 0 := by rw [sin_eq]; exact cos_pos.ne'
  have h3 := h1.div h2 hne
  rw [sin_eq, show Real.pi * (1 / 5) = Real.pi / 5 by ring, ← Real.tan_eq_sin_div_cos] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually_ne hne] with N hN
  rw [Pi.div_apply, ← partial_eq h N, mul_div_cancel_right₀ _ hN]

private lemma lim {a b : ℕ → ℕ} (h : Factors a b) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (a n : ℝ) / b n) atTop (𝓝 (Real.tan (Real.pi / 5))) := by
  have h1 := odd_lim h
  have hf : Tendsto (fun N : ℕ => (a (2 * N + 1) : ℝ) / b (2 * N + 1)) atTop (𝓝 1) := by
    have e : ∀ N : ℕ, (a (2 * N + 1) : ℝ) / b (2 * N + 1) = 1 + 1 / (10 * (N : ℝ) + 7) := by
      intro N
      obtain ⟨p, q⟩ := odd_val h N
      have n1 : (10 * (N : ℝ) + 7) ≠ 0 := by positivity
      rw [p, q]; push_cast; field_simp; ring
    simp only [e]
    have : Tendsto (fun N : ℕ => 10 * (N : ℝ) + 7) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using (this.const_div_atTop 1).const_add 1
  have h2 := h1.mul hf
  rw [mul_one] at h2
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  obtain ⟨N1, H1⟩ := h1 ε hε
  obtain ⟨N2, H2⟩ := h2 ε hε
  refine ⟨2 * (N1 + N2) + 2, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 1 + 1 := ⟨(n - 1) / 2, by omega⟩
  · exact H1 k (by omega)
  · rw [Finset.prod_range_succ]; exact H2 k (by omega)

private lemma tan_val : √(25 + 10 * √5) / 5 = Real.tan (3 * Real.pi / 10) := by
  have s5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have p5 : (0 : ℝ) < √5 := by positivity
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have e : Real.tan (3 * Real.pi / 10) = Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5) := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_two_sub]
  have hc := Real.cos_pi_div_five
  have hq : Real.sin (Real.pi / 5) ^ 2 = 1 - ((1 + √5) / 4) ^ 2 := by rw [← hc, Real.sin_sq]
  rw [e, div_eq_iff (by norm_num : (5 : ℝ) ≠ 0), Real.sqrt_eq_iff_mul_self_eq (by positivity)
    (by have := div_pos cos_pos hs; positivity)]
  have : (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5) * 5) * (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5) * 5) =
      25 * ((1 + √5) / 4) ^ 2 / Real.sin (Real.pi / 5) ^ 2 := by
    rw [hc]; field_simp; norm_num
  have hp : 1 - ((1 + √5) / 4) ^ 2 ≠ 0 := by rw [← hq]; positivity
  rw [this, hq, eq_comm, div_eq_iff hp]
  linear_combination (35 / 8 + 5 / 8 * √5 : ℝ) * s5

private lemma tan_inv : Real.tan (3 * Real.pi / 10) = (Real.tan (Real.pi / 5))⁻¹ := by
  rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, Real.tan_pi_div_two_sub]

private lemma tan_pos : 0 < Real.tan (Real.pi / 5) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])

private lemma one_lt : 1 < Real.tan (3 * Real.pi / 10) := by
  rw [← tan_val, lt_div_iff₀ (by norm_num)]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)])

private lemma lt_one : Real.tan (Real.pi / 5) < 1 := by
  have h := one_lt
  rw [tan_inv] at h
  exact (one_lt_inv₀ tan_pos).1 h

private lemma erase_lim {a b : ℕ → ℕ} (h : Factors a b) :
    Tendsto (fun N => ∏ n ∈ (Finset.range N).erase 5, (a n : ℝ) / b n) atTop
      (𝓝 (27 / 28 * Real.tan (Real.pi / 5))) := by
  refine ((lim h).const_mul (27 / 28)).congr' ?_
  filter_upwards [eventually_gt_atTop 5] with N hN
  obtain ⟨p, q⟩ := odd_val h 2
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hN), show 5 = 2 * 2 + 1 from rfl, p, q, ← mul_assoc]
  norm_num

end OMA.S_oeis_a019952_c2

open OMA.S_oeis_a019952_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a019952_c2.main := by
  refine ⟨exists_factors, fun a b h => ⟨?_, ?_, tan_val, lim h, ?_, erase_lim h, ?_⟩⟩
  · have e0 := even_val h 0
    have e1 := even_val h 1
    have e2 := even_val h 2
    have e3 := even_val h 3
    have o0 := odd_val h 0
    have o1 := odd_val h 1
    have o2 := odd_val h 2
    norm_num at e0 e1 e2 e3 o0 o1 o2
    exact ⟨e0, o0, e1, o1, e2, o2, e3⟩
  · rw [tan_val, tan_inv]
    refine ((lim h).inv₀ tan_pos.ne').congr fun N => ?_
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun n _ => inv_div _ _
  · intro H
    have := tendsto_nhds_unique H (lim h)
    linarith [one_lt, lt_one]
  · intro H
    have := tendsto_nhds_unique H (erase_lim h)
    linarith [one_lt, lt_one, tan_pos]
