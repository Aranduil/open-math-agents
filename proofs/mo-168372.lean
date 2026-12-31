import OMAStatements.S_mo_168372
import Mathlib

-- Credit: @Qwert-ly

/-! Put two hills at 10⁻² and 10⁻³ and a valley at 10⁻⁵ in the exponent.
The full drop of three is possible for these two inputs, but powers r and r^t
can lose at most two. A sufficiently high power handles inputs close to one. -/

namespace Hills

open Real Set

noncomputable def b : ContDiffBump (3 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def f (x : ℝ) := b (300*x) + b (3000*x) - b (300000*x)

lemma smooth : ContDiff ℝ 1 f := by
  have h (k : ℝ) : ContDiff ℝ 1 (fun x : ℝ => b (k*x)) :=
    b.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ((h 300).add (h 3000)).sub (h 300000)

lemma bump (x : ℝ) : 0 ≤ b x ∧ b x ≤ 1 ∧ (b x = 0 ∨ 2 < x ∧ x < 4) := by
  refine ⟨b.nonneg, b.le_one, or_iff_not_imp_left.mpr fun h => ?_⟩
  have hx : dist x 3 < 1 := lt_of_not_ge fun e => h (b.zero_of_le_dist e)
  rw [Real.dist_eq, abs_lt] at hx
  constructor <;> linarith

lemma bounds (x : ℝ) :
    -1 ≤ f x ∧ f x ≤ 1 ∧
    (f x ≤ 0 ∨ 2 < 300*x ∧ 300*x < 4 ∨ 2 < 3000*x ∧ 3000*x < 4) ∧
    (0 ≤ f x ∨ 2 < 300000*x ∧ 300000*x < 4) := by
  unfold f
  have := bump (300*x)
  have := bump (3000*x)
  have := bump (300000*x)
  grind

lemma flat {x : ℝ} (h : 1 ≤ 10*x) : f x = 0 := by
  have := bounds x
  grind

lemma drop {r s : ℝ} (h : s = r ∨ s ≤ r^2) :
    f r + f s - f (r*s) ≤ 2 := by
  obtain ⟨_, a, u, _⟩ := bounds r
  obtain ⟨_, c, v, _⟩ := bounds s
  obtain ⟨d, _, _, w⟩ := bounds (r*s)
  rcases w with w | w
  · linarith
  rcases u with u | u | u <;> rcases v with v | v | v <;>
    first | linarith | rcases h with rfl | h <;> nlinarith

lemma power {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    n * (1-r) * r^n ≤ 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have e : r^(n+1) ≤ 1 := pow_le_one₀ hr.le hr'.le
    rw [pow_succ] at e
    linarith [mul_le_mul_of_nonneg_right ih hr.le,
      mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr e)]

noncomputable def F (n : ℕ) (x : ℝ) := f x + 5/2 * (x^n - 1)

noncomputable def g (n : ℕ) (x : ℝ) := x^n * exp (F n x)

lemma product {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    g n r * g n s < g n (r*s) ↔ F n r + F n s < F n (r*s) := by
  unfold g
  rw [mul_mul_mul_comm, mul_pow, ← exp_add, mul_lt_mul_iff_right₀ (by positivity), exp_lt_exp]

variable {K : ℝ} {n : ℕ}
  (lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y ≤ x →
    |f x - f y| ≤ K * (x-y))
  (big : 10*K < n) (hn : 0 < n)

include lip big hn in
lemma key {r s : ℝ} (hs : 0 < s) (le : s ≤ r) (hr : r < 1)
    (gap : s = r ∨ s ≤ r^2) : g n r * g n s < g n (r*s) := by
  have h := hs.trans_le le
  have a := pow_le_of_le_one h.le hr.le hn.ne'
  have c := pow_le_of_le_one hs.le (le.trans hr.le) hn.ne'
  rw [product h hs]
  unfold F
  rw [mul_pow]
  rcases le_or_gt (10*r^n) 1 with u | u
  · have v := pow_le_pow_left₀ hs.le le n
    linarith [drop gap, mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ 1 - 10*s^n by linarith)]
  rw [flat (by linarith : 1 ≤ 10*r)]
  rcases le_or_gt 1 (10*s) with v | v
  · rw [flat v]
    have : 0 ≤ f (r*s) := by
      rcases (bounds (r*s)).2.2.2 with e | e
      · exact e
      nlinarith
    linarith [mul_pos (sub_pos.mpr (a.trans_lt hr)) (sub_pos.mpr (c.trans_lt (le.trans_lt hr)))]
  have e : r*s ≤ s := by nlinarith
  have l := lip s ⟨hs.le, le.trans hr.le⟩ (r*s) ⟨by positivity, by linarith⟩ e
  have t : K * (s-r*s) < 1-r^n := by
    have q : K * s < n * r^n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    linarith [mul_lt_mul_of_pos_right q (sub_pos.mpr hr), power h hr n]
  linarith [(le_abs_self _).trans l, mul_pos (sub_pos.mpr (a.trans_lt hr))
    (show 0 < 1-10*s^n by linarith)]

include lip big hn in
lemma mono : StrictMonoOn (g n) (Icc 0 1) := by
  intro a ha b hb h
  have ha0 := ha.1
  have hb0 := ha0.trans_lt h
  have t : a ≤ b * exp (a-b) := by
    nlinarith [hb.2, mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) hb0.le]
  have e : n * (a-b) + F n a < F n b := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have k : K < n := by linarith
    unfold F
    linarith [neg_abs_le (f b - f a), lip b hb a ha h.le, pow_le_pow_left₀ ha0 h.le n,
      mul_lt_mul_of_pos_right k (sub_pos.mpr h)]
  calc
    g n a ≤ (b * exp (a-b))^n * exp (F n a) := by unfold g; gcongr
    _ < g n b := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr e) (pow_pos hb0 n)

lemma failure (n : ℕ) :
    ¬ g n ((1/10)^2) * g n ((1/10)^3) < g n ((1/10)^(2+3)) := by
  rw [pow_add, product (by norm_num) (by norm_num)]
  have top : b 3 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have off (x : ℝ) (h : x ≤ 2 ∨ 4 ≤ x) : b x = 0 := by
    have := bump x
    grind
  norm_num [F, f, top, off 30 (by norm_num), off 3000 (by norm_num),
    off (3/10) (by norm_num), off 300 (by norm_num), off (3/1000) (by norm_num),
    off (3/100) (by norm_num)]
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/100000)
    (by norm_num : (1 : ℝ)/100000 ≤ 1/1000) n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/100) n]

end Hills

open Hills Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168372.main) := by
  intro h
  obtain ⟨K, hk⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  obtain ⟨n, big⟩ := exists_nat_gt (10 * (K : ℝ))
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from lt_of_le_of_lt (by positivity) big)
  have lip (x) (hx : x ∈ Icc (0 : ℝ) 1) (y) (hy : y ∈ Icc (0 : ℝ) 1) (e : y ≤ x) :
      |f x - f y| ≤ K * (x-y) := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr e)] using hk.dist_le_mul x hx y hy
  have m := Hills.mono lip big hn
  have z : g n 0 = 0 := by simp [g, hn.ne']
  have o : g n 1 = 1 := by norm_num [g, F, flat (by norm_num : (1 : ℝ) ≤ 10*1)]
  apply failure n
  refine h (g n) ?_ ?_ m z o ?_ (1/10) ⟨by norm_num, by norm_num⟩ 2 3 (by decide) (by decide)
  · intro x hx
    exact ⟨z ▸ m.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1,
      o ▸ m.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2⟩
  · have hf := smooth
    unfold g F
    fun_prop
  · rintro t ht r ⟨hr, hr'⟩
    rw [pow_succ']
    apply key lip big hn (pow_pos hr t) (pow_le_of_le_one hr.le hr'.le ht.ne') hr'
    by_cases e : t = 1
    · exact Or.inl (by rw [e, pow_one])
    exact Or.inr (pow_le_pow_of_le_one hr.le hr'.le (by omega))
