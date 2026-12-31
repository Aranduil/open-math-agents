import OMAStatements.S_oeis_a338041_c2
import Mathlib

/-!
Proof of oeis-a338041-c2.

* For a point z let u = (z - P)/(P - Q) and v = (z - Q)/(Q - P). Then u + v = -1, and z is off the drawing if and only
  if neither u nor v lies on one of the n full rays with angles 2πk/n from 0 (`off_drawing`). Cutting a ray at the other
  point changes nothing, since the rest of it is covered by ray 0 of the other point.
* For n ≥ 2 the plane without the n rays is the disjoint union of n open sectors, each an intersection of two open half
  planes (`mem_sec`, `off_star`). So the regions are the nonempty sets of points z with u in sector i and v in
  sector j: these are open, convex and disjoint (`regions_pairs`, `comp_card`).
* Such a set is nonempty if and only if there are positive multiples of unit vectors in the sectors i and j with sum -1.
  For i ≤ j this means 2i < n < 2j + 2 and 2j < n + 2i + 2 (`meet_imp`, `meet_of`), and the pairs are counted row by
  row (`card_even`, `card_odd`).
* For n = 1 the rest of the plane is star shaped around the midpoint (`regions_one`).
-/

open Finset

namespace OMA.S_oeis_a338041_c2


/-! ### Sectors at one point -/

/-- The unit vector with angle `t`. -/
private noncomputable def e (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

private lemma e_re (t : ℝ) : (e t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
private lemma e_im (t : ℝ) : (e t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

private lemma polar (z : ℂ) (hz : z ≠ 0) : ∃ r t : ℝ, 0 < r ∧ 0 ≤ t ∧ t < 2 * Real.pi ∧ z = r * e t := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := Complex.norm_mul_exp_arg_mul_I z
  rcases le_or_gt 0 z.arg with h0 | h0
  · exact ⟨‖z‖, z.arg, hr, h0, by have := Complex.arg_le_pi z; linarith [Real.pi_pos], h.symm⟩
  · refine ⟨‖z‖, z.arg + 2 * Real.pi, hr, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_⟩
    rw [e]; push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h]

/-- The angle between neighbouring rays. -/
private noncomputable def th (n : ℕ) : ℝ := 2 * Real.pi / n

private lemma dir_eq (n k : ℕ) : dir n k = e (k * th n) := by
  rw [dir, e, th]; congr 3; ring

/-- `t` lies strictly between the angles of the rays `i` and `i + 1`. -/
private def bet (n i : ℕ) (t : ℝ) : Prop := i * th n < t ∧ t < (i + 1) * th n

/-- The open sector between the rays `i` and `i + 1`, as an intersection of two half planes. -/
private def sec (n i : ℕ) : Set ℂ :=
  {z | 0 < z.im * Real.cos (i * th n) - z.re * Real.sin (i * th n) ∧
    z.im * Real.cos ((i + 1) * th n) - z.re * Real.sin ((i + 1) * th n) < 0}

private lemma sec_open (n i : ℕ) : IsOpen (sec n i) := by
  apply IsOpen.inter
  · exact isOpen_lt (f := fun _ : ℂ => (0 : ℝ))
      (g := fun z : ℂ => z.im * Real.cos (i * th n) - z.re * Real.sin (i * th n)) (by fun_prop) (by fun_prop)
  · exact isOpen_lt (f := fun z : ℂ => z.im * Real.cos ((i + 1) * th n) - z.re * Real.sin ((i + 1) * th n))
      (g := fun _ : ℂ => (0 : ℝ)) (by fun_prop) (by fun_prop)

private lemma th_pos {n : ℕ} (hn : 2 ≤ n) : 0 < th n := by
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold th; positivity

private lemma th_mul {n : ℕ} (hn : 2 ≤ n) : n * th n = 2 * Real.pi := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold th; field_simp

private lemma th_le {n : ℕ} (hn : 2 ≤ n) : th n ≤ Real.pi := by
  have h1 := th_mul hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [th_pos hn]

private lemma mem_sec {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) {r t : ℝ} (hr : 0 < r) (h0 : 0 ≤ t) (h1 : t < 2 * Real.pi) :
    (r * e t : ℂ) ∈ sec n i ↔ bet n i t := by
  have hp := th_pos hn
  have hl := th_le hn
  have hm := th_mul hn
  have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have b1 : ((i : ℝ) + 1) * th n ≤ 2 * Real.pi := by rw [← hm]; exact mul_le_mul_of_nonneg_right hi' hp.le
  have b0 : 0 ≤ (i : ℝ) * th n := by positivity
  have hs : ∀ u : ℝ, (r * e t : ℂ).im * Real.cos u - (r * e t : ℂ).re * Real.sin u = r * Real.sin (t - u) := by
    intro u
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, e_re, e_im, Real.sin_sub]; ring
  have key : (r * e t : ℂ) ∈ sec n i ↔ 0 < Real.sin (t - i * th n) ∧ Real.sin (t - (i + 1) * th n) < 0 := by
    change (0 < _ ∧ _ < 0) ↔ _
    rw [hs, hs, mul_pos_iff_of_pos_left hr]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hr h⟩
    by_contra hc
    exact absurd h (not_lt.mpr (mul_nonneg hr.le (not_lt.mp hc)))
  rw [key, bet]
  have e1 : ((i : ℝ) + 1) * th n = i * th n + th n := by ring
  constructor
  · rintro ⟨s1, s2⟩
    have c1 : i * th n < t := by
      by_contra hc
      rw [not_lt] at hc
      rcases le_or_gt (-Real.pi) (t - i * th n) with h | h
      · exact absurd s1 (not_lt.mpr (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h))
      · have : 0 ≤ Real.sin (t - (i + 1) * th n) := by
          rw [← Real.sin_add_two_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
    refine ⟨c1, ?_⟩
    by_contra hc
    rw [not_lt] at hc
    rcases le_or_gt (t - (i + 1) * th n) Real.pi with h | h
    · exact absurd s2 (not_lt.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h))
    · have : Real.sin (t - i * th n) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      linarith
  · rintro ⟨c1, c2⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

private lemma sec_convex (n i : ℕ) : Convex ℝ (sec n i) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  constructor
  · change 0 < (a • x + b • y).im * _ - (a • x + b • y).re * _
    rw [hre, him]
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; linarith
    · nlinarith [mul_pos h x1, mul_nonneg hb y1.le]
  · change (a • x + b • y).im * _ - (a • x + b • y).re * _ < 0
    rw [hre, him]
    rcases ha.eq_or_lt with h | h
    · subst h; rw [zero_add] at hab; subst hab; linarith
    · nlinarith [mul_pos h (neg_pos.mpr x2), mul_nonneg hb (neg_pos.mpr y2).le]

/-- The full rays from the origin. -/
private def rays (n : ℕ) : Set ℂ := {z | ∃ k < n, ∃ r : ℝ, 0 ≤ r ∧ z = r * e (k * th n)}

private lemma bet_unique {n i j : ℕ} (hn : 2 ≤ n) {t : ℝ} (h1 : bet n i t) (h2 : bet n j t) : i = j := by
  have hp := th_pos hn
  have a1 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (h1.1.trans h2.2) hp.le
  have a2 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (h2.1.trans h1.2) hp.le
  have b1 : i < j + 1 := by exact_mod_cast a1
  have b2 : j < i + 1 := by exact_mod_cast a2
  omega

/-- Off the rays, a point lies in exactly one sector. -/
private lemma off_star {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    z ∉ rays n ↔ ∃ i < n, ∃ r t : ℝ, 0 < r ∧ bet n i t ∧ z = r * e t := by
  have hp := th_pos hn
  have hm := th_mul hn
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      exact h ⟨0, by omega, 0, le_rfl, by simp⟩
    obtain ⟨r, t, hr, h0, h1, rfl⟩ := polar z hz
    have hf := Nat.floor_le (div_nonneg h0 hp.le)
    have hf' := Nat.lt_floor_add_one (t / th n)
    rw [le_div_iff₀ hp] at hf
    rw [div_lt_iff₀ hp] at hf'
    have hi : ⌊t / th n⌋₊ < n := by
      rw [Nat.floor_lt (div_nonneg h0 hp.le), div_lt_iff₀ hp, hm]; exact h1
    refine ⟨_, hi, r, t, hr, ⟨lt_of_le_of_ne hf fun h2 => ?_, hf'⟩, rfl⟩
    exact h ⟨_, hi, r, hr.le, by rw [h2]⟩
  · rintro ⟨i, hi, r, t, hr, hb, rfl⟩ ⟨k, hk, s, hs, h⟩
    have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
    have hk' : (k : ℝ) < n := by exact_mod_cast hk
    have t1 : t < 2 * Real.pi := lt_of_lt_of_le hb.2 (by rw [← hm]; exact mul_le_mul_of_nonneg_right hi' hp.le)
    have t0 : 0 ≤ t := le_trans (by positivity) hb.1.le
    have hs0 : 0 < s := by
      rcases hs.eq_or_lt with h' | h'
      · rw [← h', Complex.ofReal_zero, zero_mul, mul_eq_zero] at h
        rcases h with h | h
        · exact absurd (Complex.ofReal_eq_zero.mp h) hr.ne'
        · exact absurd h (Complex.exp_ne_zero _)
      · exact h'
    have hb2 := (mem_sec hn hi hr t0 t1).mpr hb
    rw [h, mem_sec hn hi hs0 (by positivity) (by rw [← hm]; exact mul_lt_mul_of_pos_right hk' hp)] at hb2
    have c1 : (i : ℝ) < k := lt_of_mul_lt_mul_right hb2.1 hp.le
    have c2 : (k : ℝ) < i + 1 := lt_of_mul_lt_mul_right hb2.2 hp.le
    have d1 : i < k := by exact_mod_cast c1
    have d2 : k < i + 1 := by exact_mod_cast c2
    omega

private lemma sec_iff {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) (z : ℂ) :
    z ∈ sec n i ↔ ∃ r t : ℝ, 0 < r ∧ bet n i t ∧ z = r * e t := by
  have hp := th_pos hn
  have hm := th_mul hn
  constructor
  · intro h
    have hz : z ≠ 0 := by rintro rfl; have := h.1; simp at this
    obtain ⟨r, t, hr, h0, h1, rfl⟩ := polar z hz
    exact ⟨r, t, hr, (mem_sec hn hi hr h0 h1).mp h, rfl⟩
  · rintro ⟨r, t, hr, hb, rfl⟩
    have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
    refine (mem_sec hn hi hr (le_trans (by positivity) hb.1.le) (lt_of_lt_of_le hb.2 ?_)).mpr hb
    rw [← hm]; exact mul_le_mul_of_nonneg_right hi' hp.le

private lemma sec_unique {n i j : ℕ} (hn : 2 ≤ n) (hi : i < n) (hj : j < n) {z : ℂ} (h1 : z ∈ sec n i)
    (h2 : z ∈ sec n j) : i = j := by
  have hp := th_pos hn
  have hm := th_mul hn
  obtain ⟨r, t, hr, hb, rfl⟩ := (sec_iff hn hi z).mp h1
  have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
  have := (mem_sec hn hj hr (le_trans (by positivity) hb.1.le) (lt_of_lt_of_le hb.2
    (by rw [← hm]; exact mul_le_mul_of_nonneg_right hi' hp.le))).mp h2
  exact bet_unique hn hb this

/-! ### Which pairs of sectors meet -/

/-- The sectors `i` at `P` and `j` at `Q` have a point in common. -/
private def crit (n i j : ℕ) : Prop :=
  (i ≤ j ∧ 2 * i < n ∧ n < 2 * j + 2 ∧ 2 * j < n + 2 * i + 2) ∨
    (j ≤ i ∧ 2 * j < n ∧ n < 2 * i + 2 ∧ 2 * i < n + 2 * j + 2)

private instance (n i j : ℕ) : Decidable (crit n i j) := by unfold crit; infer_instance

private lemma meet_imp {n i j : ℕ} (hn : 2 ≤ n) (hj : j < n) (hij : i ≤ j) {r s t u : ℝ} (hr : 0 < r)
    (hs : 0 < s) (ht : bet n i t) (hu : bet n j u) (h : (r * e t + s * e u : ℂ) = -1) :
    2 * i < n ∧ n < 2 * j + 2 ∧ 2 * j < n + 2 * i + 2 := by
  have hp := th_pos hn
  have hm := th_mul hn
  have hpi := Real.pi_pos
  have hj' : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e_re, e_re] at h1
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, e_im, e_im] at h2
  simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, neg_zero] at h1 h2
  have u1 : u < 2 * Real.pi := lt_of_lt_of_le hu.2 (by rw [← hm]; exact mul_le_mul_of_nonneg_right hj' hp.le)
  have t0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
  have u0 : 0 < u := lt_of_le_of_lt (by positivity) hu.1
  have ij : (i : ℝ) * th n ≤ j * th n := mul_le_mul_of_nonneg_right hij' hp.le
  have ij1 : ((i : ℝ) + 1) * th n ≤ (j + 1) * th n := mul_le_mul_of_nonneg_right (by linarith) hp.le
  have t1 : t < 2 * Real.pi := lt_of_lt_of_le (ht.2.trans_le ij1)
    (by rw [← hm]; exact mul_le_mul_of_nonneg_right hj' hp.le)
  have neg : ∀ x, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := fun x a b => by
    rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    have hc' : (n : ℝ) ≤ 2 * i := by exact_mod_cast not_lt.mp hc
    have : Real.pi ≤ i * th n := by nlinarith
    have a1 := neg t (by linarith [ht.1]) t1
    have a2 := neg u (by linarith [hu.1]) u1
    nlinarith [mul_pos hr (neg_pos.mpr a1), mul_pos hs (neg_pos.mpr a2)]
  · by_contra hc
    have hc' : (2 : ℝ) * j + 2 ≤ n := by exact_mod_cast not_lt.mp hc
    have : ((j : ℝ) + 1) * th n ≤ Real.pi := by nlinarith
    have a1 := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [ht.2])
    have a2 := Real.sin_pos_of_pos_of_lt_pi u0 (by linarith [hu.2])
    nlinarith [mul_pos hr a1, mul_pos hs a2]
  · by_contra hc
    have hc' : (n : ℝ) + 2 * i + 2 ≤ 2 * j := by exact_mod_cast not_lt.mp hc
    have : Real.pi ≤ j * th n - (i + 1) * th n := by nlinarith
    have a1 := neg (u - t) (by linarith [ht.2, hu.1]) (by linarith)
    have a2 := neg u (by linarith [ht.2, hu.1]) u1
    have h3 : r * Real.sin (u - t) = - Real.sin u := by
      rw [Real.sin_sub]
      linear_combination Real.sin u * h1 - Real.cos u * h2
    nlinarith [mul_pos hr (neg_pos.mpr a1)]

private lemma meet_of {n i j : ℕ} (hn : 2 ≤ n) (hj : j < n) (hij : i ≤ j) (h1 : 2 * i < n) (h2 : n < 2 * j + 2)
    (h3 : 2 * j < n + 2 * i + 2) :
    ∃ r s t u : ℝ, 0 < r ∧ 0 < s ∧ bet n i t ∧ bet n j u ∧ (r * e t + s * e u : ℂ) = -1 := by
  have hp := th_pos hn
  have hm := th_mul hn
  have hpi := Real.pi_pos
  have h1' : (2 : ℝ) * i < n := by exact_mod_cast h1
  have h2' : (n : ℝ) < 2 * j + 2 := by exact_mod_cast h2
  have h3' : (2 : ℝ) * j < n + 2 * i + 2 := by exact_mod_cast h3
  have hj' : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have p1 : i * th n < Real.pi := by nlinarith
  have p2 : Real.pi < (j + 1) * th n := by nlinarith
  have p3 : j * th n - (i + 1) * th n < Real.pi := by nlinarith
  have p4 : ((j : ℝ) + 1) * th n ≤ 2 * Real.pi := by rw [← hm]; exact mul_le_mul_of_nonneg_right hj' hp.le
  have p5 : 0 ≤ (i : ℝ) * th n := by positivity
  rcases hij.eq_or_lt with h | h
  · subst h
    refine ⟨1 / 2, 1 / 2, Real.pi, Real.pi, by norm_num, by norm_num, ⟨p1, p2⟩, ⟨p1, p2⟩, ?_⟩
    rw [e, Complex.exp_pi_mul_I]; push_cast; ring
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have q1 : ((i : ℝ) + 1) * th n ≤ j * th n := mul_le_mul_of_nonneg_right h' hp.le
    have q2 : (i : ℝ) * th n < (i + 1) * th n := by nlinarith
    have q3 : (j : ℝ) * th n < (j + 1) * th n := by nlinarith
    -- the angles are `min ((i + 1) θ) π - x` and `max (j θ) π + x`
    set lo := max (j * th n) Real.pi with hlo
    set hi := min ((i + 1) * th n) Real.pi with hhi
    have l1 : lo < (j + 1) * th n := max_lt q3 p2
    have l2 : (i : ℝ) * th n < hi := lt_min q2 p1
    have l3 : lo - hi < Real.pi := by
      rcases max_cases (j * th n) Real.pi with ⟨a, _⟩ | ⟨a, _⟩ <;>
        rcases min_cases ((i + 1) * th n) Real.pi with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [hlo, hhi, a, b] <;> nlinarith
    have m1 : j * th n ≤ lo := le_max_left _ _
    have m2 : Real.pi ≤ lo := le_max_right _ _
    have m3 : hi ≤ (i + 1) * th n := min_le_left _ _
    have m4 : hi ≤ Real.pi := min_le_right _ _
    obtain ⟨x, x0, x1⟩ := exists_between (lt_min (lt_min (sub_pos.mpr l1) (sub_pos.mpr l2))
      (half_pos (sub_pos.mpr l3)))
    rw [lt_min_iff, lt_min_iff] at x1
    obtain ⟨⟨x1, x2⟩, x3⟩ := x1
    have s1 : 0 < Real.sin (hi - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : Real.sin (lo + x) < 0 := by
      rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have s3 : 0 < Real.sin (lo + x - (hi - x)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨-Real.sin (lo + x) / Real.sin (lo + x - (hi - x)), Real.sin (hi - x) / Real.sin (lo + x - (hi - x)),
      hi - x, lo + x, div_pos (by linarith) s3, div_pos s1 s3, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    have s4 := s3.ne'
    rw [Real.sin_sub] at s4 ⊢
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e_re, e_re, Complex.neg_re, Complex.one_re]
      field_simp
      ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, e_im, e_im, Complex.neg_im, Complex.one_im]
      field_simp
      ring

private lemma meet {n i j : ℕ} (hn : 2 ≤ n) (hi : i < n) (hj : j < n) :
    (∃ z, z ∈ sec n i ∧ -1 - z ∈ sec n j) ↔ crit n i j := by
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨r, t, hr, ht, rfl⟩ := (sec_iff hn hi z).mp h1
    obtain ⟨s, u, hs, hu, h⟩ := (sec_iff hn hj _).mp h2
    rcases le_total i j with hij | hij
    · exact Or.inl ⟨hij, meet_imp hn hj hij hr hs ht hu (by rw [← h]; ring)⟩
    · exact Or.inr ⟨hij, meet_imp hn hi hij hs hr hu ht (by rw [← h]; ring)⟩
  · rintro (⟨hij, h1, h2, h3⟩ | ⟨hij, h1, h2, h3⟩)
    · obtain ⟨r, s, t, u, hr, hs, ht, hu, h⟩ := meet_of hn hj hij h1 h2 h3
      exact ⟨r * e t, (sec_iff hn hi _).mpr ⟨r, t, hr, ht, rfl⟩,
        (sec_iff hn hj _).mpr ⟨s, u, hs, hu, by rw [← h]; ring⟩⟩
    · obtain ⟨r, s, t, u, hr, hs, ht, hu, h⟩ := meet_of hn hi hij h1 h2 h3
      exact ⟨s * e u, (sec_iff hn hi _).mpr ⟨s, u, hs, hu, rfl⟩,
        (sec_iff hn hj _).mpr ⟨r, t, hr, ht, by rw [← h]; ring⟩⟩

/-! ### Counting the pairs -/

private def pairs (n : ℕ) : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter fun p => crit n p.1 p.2

private lemma pairs_card (n : ℕ) : (pairs n).card = ∑ i ∈ range n, ((range n).filter fun j => crit n i j).card := by
  rw [pairs, card_filter, sum_product]
  simp only [card_filter]

private lemma sum_up (h : ℕ) : 2 * ∑ i ∈ range h, (i + 1) = h * (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma card_even (h : ℕ) : (pairs (2 * h)).card = h * (h + 1) := by
  rw [pairs_card, two_mul, sum_range_add]
  have e1 : ∀ i ∈ range h, ((range (h + h)).filter fun j => crit (h + h) i j).card = i + 1 := by
    intro i hi
    have hi := mem_range.mp hi
    rw [show ((range (h + h)).filter fun j => crit (h + h) i j) = Finset.Icc h (h + i) by
      ext j; simp only [mem_filter, mem_range, Finset.mem_Icc]; unfold crit; omega, Nat.card_Icc]
    omega
  have e2 : ∀ i ∈ range h, ((range (h + h)).filter fun j => crit (h + h) (h + i) j).card = h - 1 - i + 1 := by
    intro i hi
    have hi := mem_range.mp hi
    rw [show ((range (h + h)).filter fun j => crit (h + h) (h + i) j) = Finset.Ico i h by
      ext j; simp only [mem_filter, mem_range, Finset.mem_Ico]; unfold crit; omega, Nat.card_Ico]
    omega
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_range_reflect (fun i => i + 1) h, ← two_mul, sum_up]

private lemma card_odd (h : ℕ) : (pairs (2 * h + 1)).card = h ^ 2 + 5 * h + 1 := by
  rw [pairs_card, show 2 * h + 1 = h + (1 + h) by ring, sum_range_add, sum_range_add, sum_range_one]
  have e1 : ∀ i ∈ range h, ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) i j).card = i + 1 + 1 := by
    intro i hi
    have hi := mem_range.mp hi
    rw [show ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) i j) = Finset.Icc h (h + i + 1) by
      ext j; simp only [mem_filter, mem_range, Finset.mem_Icc]; unfold crit; omega, Nat.card_Icc]
    omega
  have e2 : ∀ i ∈ range h, ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) (h + (1 + i)) j).card =
      h - 1 - i + 1 + 1 := by
    intro i hi
    have hi := mem_range.mp hi
    rw [show ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) (h + (1 + i)) j) = Finset.Icc i h by
      ext j; simp only [mem_filter, mem_range, Finset.mem_Icc]; unfold crit; omega, Nat.card_Icc]
    omega
  have e3 : ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) (h + 0) j).card = 2 * h + 1 := by
    rw [show ((range (h + (1 + h))).filter fun j => crit (h + (1 + h)) (h + 0) j) = range (2 * h + 1) by
      ext j; simp only [mem_filter, mem_range]; unfold crit; omega, card_range]
  rw [sum_congr rfl e1, sum_congr rfl e2, e3, sum_range_reflect (fun i => i + 1 + 1) h, sum_add_distrib]
  have := sum_up h
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  nlinarith

/-! ### Connected components -/

private lemma comp_card {ι : Type*} [DecidableEq ι] (X : Set ℂ) (C : Finset ι) (R : ι → Set ℂ)
    (ho : ∀ p ∈ C, IsOpen (R p)) (hc : ∀ p ∈ C, IsPreconnected (R p)) (hne : ∀ p ∈ C, (R p).Nonempty)
    (hd : ∀ p ∈ C, ∀ q ∈ C, ∀ z, z ∈ R p → z ∈ R q → p = q) (hX : ∀ z, z ∈ X ↔ ∃ p ∈ C, z ∈ R p) :
    Nat.card (ConnectedComponents X) = C.card := by
  choose! f hf using hne
  have fX : ∀ p ∈ C, f p ∈ X := fun p hp => (hX _).mpr ⟨p, hp, hf p hp⟩
  let g : C → ConnectedComponents X := fun p => ConnectedComponents.mk ⟨f p, fX p p.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      have hcl : IsClopen (Subtype.val ⁻¹' R p : Set X) := by
        refine ⟨⟨?_⟩, (ho p hp).preimage continuous_subtype_val⟩
        have : (Subtype.val ⁻¹' R p : Set X)ᶜ = ⋃ q ∈ C.erase p, (Subtype.val ⁻¹' R q : Set X) := by
          ext ⟨z, hz⟩
          simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, mem_erase, exists_prop]
          constructor
          · intro h1
            obtain ⟨q, hq, h2⟩ := (hX z).mp hz
            exact ⟨q, ⟨fun h3 => h1 (h3 ▸ h2), hq⟩, h2⟩
          · rintro ⟨q, ⟨h1, hq⟩, h2⟩ h3
            exact h1 (hd q hq p hp z h2 h3)
        rw [this]
        exact isOpen_biUnion fun q hq => (ho q (mem_of_mem_erase hq)).preimage continuous_subtype_val
      have h1 : (⟨f q, fX q hq⟩ : X) ∈ connectedComponent (⟨f p, fX p hp⟩ : X) := by
        rw [ConnectedComponents.coe_eq_coe.mp h]; exact mem_connectedComponent
      have h2 : f q ∈ R p := hcl.connectedComponent_subset (x := ⟨f p, fX p hp⟩) (hf p hp) h1
      exact Subtype.ext (hd p hp q hq _ h2 (hf q hq))
    · intro c
      obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨p, hp, h1⟩ := (hX z).mp hz
      refine ⟨⟨p, hp⟩, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
      have h2 : IsPreconnected (Subtype.val ⁻¹' R p : Set X) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_of_subset]
        · exact hc p hp
        · intro w hw; exact ⟨⟨w, (hX w).mpr ⟨p, hp, hw⟩⟩, rfl⟩
      exact h2.subset_connectedComponent (x := ⟨z, hz⟩) h1
        (show (⟨f p, fX p hp⟩ : X) ∈ (Subtype.val ⁻¹' R p : Set X) from hf p hp)
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### The regions of the drawing -/

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma ray_div {n k : ℕ} (hk : k < n) {P Q z : ℂ} (h : P ≠ Q) (hz : z ∈ ray n k P Q) :
    (z - P) / (P - Q) ∈ rays n := by
  obtain ⟨r, hr, rfl, -⟩ := hz
  have h' : P - Q ≠ 0 := sub_ne_zero.mpr h
  refine ⟨k, hk, r, hr, ?_⟩
  rw [← dir_eq]
  field_simp
  ring

private lemma div_ray {n : ℕ} {P Q z : ℂ} (h : P ≠ Q) (hz : (z - P) / (P - Q) ∈ rays n) : z ∈ drawing n P Q := by
  have h' : P - Q ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨k, hk, r, hr, hzr⟩ := hz
  rw [← dir_eq, div_eq_iff h'] at hzr
  have hz : z = P + r * ((P - Q) * dir n k) := by linear_combination hzr
  by_cases hc : ∀ s : ℝ, 0 ≤ s → s < r → P + s * ((P - Q) * dir n k) ≠ Q
  · exact ⟨k, hk, Or.inl ⟨r, hr, hz, hc⟩⟩
  · push Not at hc
    obtain ⟨s, hs, hsr, hq⟩ := hc
    have hs1 : (s : ℂ) * dir n k = -1 := by
      apply mul_left_cancel₀ h'
      linear_combination hq
    have hs0 : (s : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hs1; norm_num at hs1
    have hs0' : 0 < s := lt_of_le_of_ne hs fun h0 => hs0 (by rw [← h0]; rfl)
    have hd : dir n k = -1 / s := by rw [eq_div_iff hs0]; linear_combination hs1
    have d0 : dir n 0 = 1 := by rw [dir_eq]; simp [e_zero]
    refine ⟨0, by omega, Or.inr ⟨(r - s) / s, div_nonneg (by linarith) hs, ?_, ?_⟩⟩
    · rw [hz, hd, d0]; push_cast; field_simp; ring
    · intro u hu _ hp
      rw [d0] at hp
      have : ((u + 1 : ℝ) : ℂ) * (Q - P) = 0 := by push_cast; linear_combination hp
      rcases mul_eq_zero.mp this with h1 | h1
      · have := Complex.ofReal_eq_zero.mp h1; linarith
      · exact h (sub_eq_zero.mp h1).symm

private lemma drawing_symm (n : ℕ) (P Q : ℂ) : drawing n P Q = drawing n Q P := by
  ext z; simp only [drawing, Set.mem_ofPred_eq, or_comm]

/-- The points off the drawing are the points off the full rays: cutting a ray at the other point changes nothing. -/
private lemma off_drawing {n : ℕ} {P Q : ℂ} (h : P ≠ Q) (z : ℂ) :
    z ∈ (drawing n P Q)ᶜ ↔ (z - P) / (P - Q) ∉ rays n ∧ (z - Q) / (Q - P) ∉ rays n := by
  constructor
  · intro hz
    refine ⟨fun h1 => hz (div_ray h h1), fun h1 => hz ?_⟩
    rw [drawing_symm]; exact div_ray h.symm h1
  · rintro ⟨h1, h2⟩ ⟨k, hk, h3 | h3⟩
    · exact h1 (ray_div hk h h3)
    · exact h2 (ray_div hk h.symm h3)

private lemma regions_pairs {n : ℕ} (hn : 2 ≤ n) {P Q : ℂ} (h : P ≠ Q) : regions n P Q = (pairs n).card := by
  have h' : P - Q ≠ 0 := sub_ne_zero.mpr h
  have h'' : Q - P ≠ 0 := sub_ne_zero.mpr h.symm
  have hmem : ∀ p ∈ pairs n, p.1 < n ∧ p.2 < n ∧ crit n p.1 p.2 := by
    intro p hp
    rw [pairs, mem_filter, mem_product, mem_range, mem_range] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have rel : ∀ z, (z - Q) / (Q - P) = -1 - (z - P) / (P - Q) := by intro z; field_simp; ring
  refine comp_card _ (pairs n) (fun p => {z | (z - P) / (P - Q) ∈ sec n p.1 ∧ (z - Q) / (Q - P) ∈ sec n p.2})
    ?_ ?_ ?_ ?_ ?_
  · intro p _
    exact ((sec_open n p.1).preimage (by fun_prop : Continuous fun z : ℂ => (z - P) / (P - Q))).inter
      ((sec_open n p.2).preimage (by fun_prop : Continuous fun z : ℂ => (z - Q) / (Q - P)))
  · intro p _
    apply Convex.isPreconnected
    intro x hx y hy a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have c1 := sec_convex n p.1 hx.1 hy.1 ha hb hab
    have c2 := sec_convex n p.2 hx.2 hy.2 ha hb hab
    rw [show a • ((x - P) / (P - Q)) + b • ((y - P) / (P - Q)) = (a • x + b • y - P) / (P - Q) by
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      field_simp; linear_combination -P * hab'] at c1
    rw [show a • ((x - Q) / (Q - P)) + b • ((y - Q) / (Q - P)) = (a • x + b • y - Q) / (Q - P) by
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      field_simp; linear_combination -Q * hab'] at c2
    exact ⟨c1, c2⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨w, w1, w2⟩ := (meet hn h1 h2).mpr h3
    have hw : (P + w * (P - Q) - P) / (P - Q) = w := by field_simp; ring
    exact ⟨P + w * (P - Q), by rw [hw]; exact w1, by rw [rel, hw]; exact w2⟩
  · intro p hp q hq z h1 h2
    obtain ⟨a1, a2, -⟩ := hmem p hp
    obtain ⟨b1, b2, -⟩ := hmem q hq
    exact Prod.ext (sec_unique hn a1 b1 h1.1 h2.1) (sec_unique hn a2 b2 h1.2 h2.2)
  · intro z
    rw [off_drawing h, off_star hn, off_star hn]
    constructor
    · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      have s1 := (sec_iff hn hi _).mpr h1
      have s2 := (sec_iff hn hj _).mpr h2
      refine ⟨(i, j), ?_, s1, s2⟩
      rw [pairs, mem_filter, mem_product, mem_range, mem_range]
      exact ⟨⟨hi, hj⟩, (meet hn hi hj).mp ⟨_, s1, by rw [← rel]; exact s2⟩⟩
    · rintro ⟨p, hp, h1, h2⟩
      obtain ⟨a1, a2, -⟩ := hmem p hp
      exact ⟨⟨_, a1, (sec_iff hn a1 _).mp h1⟩, ⟨_, a2, (sec_iff hn a2 _).mp h2⟩⟩

/-- With one ray at each point the rest of the plane is star shaped around the midpoint. -/
private lemma regions_one {P Q : ℂ} (h : P ≠ Q) : regions 1 P Q = 1 := by
  have h' : P - Q ≠ 0 := sub_ne_zero.mpr h
  have h'' : Q - P ≠ 0 := sub_ne_zero.mpr h.symm
  have hr : ∀ w : ℂ, w ∈ rays 1 ↔ ∃ r : ℝ, 0 ≤ r ∧ w = r := by
    intro w
    constructor
    · rintro ⟨k, hk, r, hr, rfl⟩
      obtain rfl : k = 0 := by omega
      exact ⟨r, hr, by simp [e_zero]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨0, by norm_num, r, hr, by simp [e_zero]⟩
  have key : ∀ (w : ℂ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → w ∉ rays 1 → (a * (-1 / 2) + b * w : ℂ) ∉ rays 1 := by
    intro w a b ha hb hab hw hc
    obtain ⟨r, hr0, h1⟩ := (hr _).mp hc
    rcases hb.eq_or_lt with h0 | h0
    · subst h0
      have ha1 : a = 1 := by linarith
      subst ha1
      have := congrArg Complex.re h1
      norm_num at this
      linarith
    · refine hw ((hr w).mpr ⟨(r + a / 2) / b, by positivity, ?_⟩)
      have : (b : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast
      rw [eq_div_iff this]
      linear_combination h1
  have hm : (-1 / 2 : ℂ) ∉ rays 1 := by
    intro hc
    obtain ⟨r, hr0, h1⟩ := (hr _).mp hc
    have := congrArg Complex.re h1
    norm_num at this
    linarith
  have m1 : ((P + Q) / 2 - P) / (P - Q) = -1 / 2 := by field_simp; ring
  have m2 : ((P + Q) / 2 - Q) / (Q - P) = -1 / 2 := by field_simp; ring
  have hM : (P + Q) / 2 ∈ (drawing 1 P Q)ᶜ := by rw [off_drawing h, m1, m2]; exact ⟨hm, hm⟩
  have hs : StarConvex ℝ ((P + Q) / 2) (drawing 1 P Q)ᶜ := by
    intro x hx a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    rw [off_drawing h] at hx ⊢
    rw [Complex.real_smul, Complex.real_smul]
    constructor
    · rw [show (a * ((P + Q) / 2) + b * x - P) / (P - Q) = a * (-1 / 2) + b * ((x - P) / (P - Q)) by
        field_simp; linear_combination 2 * P * hab']
      exact key _ a b ha hb hab hx.1
    · rw [show (a * ((P + Q) / 2) + b * x - Q) / (Q - P) = a * (-1 / 2) + b * ((x - Q) / (Q - P)) by
        field_simp; linear_combination 2 * Q * hab']
      exact key _ a b ha hb hab hx.2
  have hc : IsPreconnected (drawing 1 P Q)ᶜ := (hs.isPathConnected hM).isConnected.isPreconnected
  have : PreconnectedSpace ((drawing 1 P Q)ᶜ : Set ℂ) := Subtype.preconnectedSpace hc
  have : Nonempty ((drawing 1 P Q)ᶜ : Set ℂ) := ⟨⟨_, hM⟩⟩
  rw [regions, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

/-! ### The formulas -/

private def cl (n : ℕ) : ℕ := if n % 2 = 1 then (n / 2) ^ 2 + 5 * (n / 2) + 1 else (n / 2) * (n / 2 + 1)

private lemma regions_cl {n : ℕ} (hn : 0 < n) {P Q : ℂ} (h : P ≠ Q) : regions n P Q = cl n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    rw [regions_one h]; rfl
  · rw [regions_pairs h2 h, cl]
    split_ifs with h1
    · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      exact card_odd _
    · conv_lhs => rw [show n = 2 * (n / 2) by omega]
      exact card_even _

private lemma cl_formula (n : ℕ) :
    (cl n : ℚ) = if n % 2 = 1 then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4 := by
  rw [cl]
  split_ifs with h1
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [show n / 2 = m by omega, hm]; push_cast; ring
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show n / 2 = m by omega, hm]; push_cast; ring

private lemma cl_rec (n : ℕ) (hn : 5 ≤ n) (h5 : n ≠ 5) :
    (cl n : ℤ) = cl (n - 1) + 2 * cl (n - 2) - 2 * cl (n - 3) - cl (n - 4) + cl (n - 5) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    simp only [cl]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
      show 2 * (k + 3) / 2 = k + 3 by omega, show (2 * (k + 3) - 1) / 2 = k + 2 by omega,
      show (2 * (k + 3) - 2) / 2 = k + 2 by omega, show (2 * (k + 3) - 3) / 2 = k + 1 by omega,
      show (2 * (k + 3) - 4) / 2 = k + 1 by omega, show (2 * (k + 3) - 5) / 2 = k by omega]
    push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    simp only [cl]
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      show (2 * (k + 3) + 1) / 2 = k + 3 by omega, show (2 * (k + 3) + 1 - 1) / 2 = k + 3 by omega,
      show (2 * (k + 3) + 1 - 2) / 2 = k + 2 by omega, show (2 * (k + 3) + 1 - 3) / 2 = k + 2 by omega,
      show (2 * (k + 3) + 1 - 4) / 2 = k + 1 by omega, show (2 * (k + 3) + 1 - 5) / 2 = k + 1 by omega]
    push_cast; ring

private lemma cl_gf : (PowerSeries.mk fun n => (cl n : ℤ)) * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2) =
    PowerSeries.X * (1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3) := by
  set F : PowerSeries ℤ := PowerSeries.mk fun n => (cl n : ℤ) with hF
  have hc : ∀ n, PowerSeries.coeff n F = cl n := fun n => PowerSeries.coeff_mk _ _
  have e1 : F * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2) = F - F * PowerSeries.X ^ 1
      - (F * PowerSeries.X ^ 2 + F * PowerSeries.X ^ 2) + (F * PowerSeries.X ^ 3 + F * PowerSeries.X ^ 3)
      + F * PowerSeries.X ^ 4 - F * PowerSeries.X ^ 5 := by ring
  have e2 : (PowerSeries.X * (1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3) : PowerSeries ℤ) =
      PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + (PowerSeries.X ^ 3 + PowerSeries.X ^ 3 + PowerSeries.X ^ 3)
      - (PowerSeries.X ^ 4 + PowerSeries.X ^ 4 + PowerSeries.X ^ 4) := by ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hc]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> norm_num [cl]
  · have := cl_rec n (by omega) (by omega)
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    linarith

private lemma all_parts (P Q : ℂ) (h : P ≠ Q) :
    (∀ n : ℕ, 0 < n →
      (regions n P Q : ℚ) = if n % 2 = 1 then ((n : ℚ) ^ 2 + 8 * n - 5) / 4 else ((n : ℚ) ^ 2 + 2 * n) / 4) ∧
    (∀ n : ℕ, 5 < n → (regions n P Q : ℤ) = regions (n - 1) P Q + 2 * regions (n - 2) P Q
      - 2 * regions (n - 3) P Q - regions (n - 4) P Q + regions (n - 5) P Q) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else regions n P Q) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2) =
      PowerSeries.X * (1 + PowerSeries.X + 3 * PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3) ∧
    (List.range 57).map (fun i => regions (i + 1) P Q) =
      [1, 2, 7, 6, 15, 12, 25, 20, 37, 30, 51, 42, 67, 56, 85, 72, 105, 90, 127, 110, 151, 132, 177, 156, 205, 182, 235,
        210, 267, 240, 301, 272, 337, 306, 375, 342, 415, 380, 457, 420, 501, 462, 547, 506, 595, 552, 645, 600, 697,
        650, 751, 702, 807, 756, 865, 812, 925] := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, ?_⟩
  · rw [regions_cl hn h]; exact cl_formula n
  · rw [regions_cl (by omega) h, regions_cl (by omega) h, regions_cl (by omega) h, regions_cl (by omega) h,
      regions_cl (by omega) h, regions_cl (by omega) h]
    exact cl_rec n (by omega) (by omega)
  · rw [show (fun n => if n = 0 then (0 : ℤ) else regions n P Q) = fun n => (cl n : ℤ) from funext fun n => ?_]
    · exact cl_gf
    · split_ifs with h0
      · subst h0; rfl
      · rw [regions_cl (by omega) h]
  · rw [show (fun i => regions (i + 1) P Q) = fun i => cl (i + 1) from funext fun i => regions_cl (by omega) h]
    decide

end OMA.S_oeis_a338041_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a338041_c2.main := OMA.S_oeis_a338041_c2.all_parts
