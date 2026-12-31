import OMAStatements.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree
import Mathlib

-- Credit: @Qwert-ly

/-!
# A coloring bound from degree 87 and a split at tight vertices

Following the counting approach of Kang and Rosenfeld and the weighted
occupancy idea of @Ethant35 in R2, we condition on the tuple of neighbor
lists. A one-draw comparison proves the generating function bound directly.
Adding a linear term to the exponential majorants of the list fee allows
a palette of size 46 at maximum degree 88. All endpoint checks are internal.

For the lower end we maximize a connected region with two external neighbors
at a common vertex, then color greedily toward that vertex. This excludes
degrees through five. In the remaining window we remove comparable
neighborhoods and distinguish a collision problem from the denser case.
-/

namespace OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R3

open Finset SimpleGraph Function
noncomputable section

/- The correction for a list of size one caps the tangent. For larger lists
we round up the logarithmic correction, keeping the table short. -/
private def fee : ℕ → ℝ
  | 0 => 0
  | 1 => 3.05
  | 2 => 0.774
  | 3 => 0.651
  | 4 => 0.604
  | 5 => 0.58
  | 6 => 0.564
  | 7 => 0.555
  | _ => 0.55

lemma fee_big (n : ℕ) (hn : 8 ≤ n) : fee n = 0.55 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

lemma fee_range (n : ℕ) : 0 ≤ fee n ∧ fee n ≤ 3.05 := by
  by_cases h : 8 ≤ n
  · rw [fee_big n h]; norm_num
  interval_cases n <;> norm_num [fee]

lemma tailFactor (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1/9) :
    Real.exp (-(u + 0.55*u^2)) ≤ 1-u := by
  have he : 1+u+u^2/2+u^3/6 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 4
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  have h := mul_le_mul he (Real.add_one_le_exp (0.55*u^2)) (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-u))
  have h2 : u^2 ≤ 1/81 := by nlinarith
  have h3 : u^3 ≤ 1/729 := by nlinarith [mul_le_mul_of_nonneg_right h2 hu]
  have h4 : u^4 ≤ 1/6561 := by nlinarith [mul_le_mul_of_nonneg_right h3 hu]
  have aux : 0 ≤ 1/20-u/3-(0.55/2+1/6)*u^2-0.55/3*u^3-0.55/6*u^4 := by linarith
  linarith only [mul_nonneg (sq_nonneg u) aux]

lemma feeFactor (n : ℕ) (hn : 2 ≤ n) :
    let u := (n : ℝ)⁻¹
    Real.exp (-(u + fee n*u^2)) ≤ 1-u := by
  intro u
  by_cases h : 9 ≤ n
  · rw [fee_big n (by omega)]
    exact tailFactor u (by dsimp [u]; positivity) (by
      rw [show u = 1/(n:ℝ) by simp [u]]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have hw := (fee_range n).1
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (show 0 ≤ u + fee n*u^2 by positivity) 7) (sub_nonneg.mpr hv))
  dsimp [u]
  interval_cases n <;> norm_num [fee, sum_range_succ, Nat.factorial]

/-- A certificate can be averaged using only the first moment and one
probability generating function value. The linear coefficient is essential. -/
private def Cover (a b z w : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ z ∧ z ≤ 1 ∧ ∀ n : ℕ, fee n ≤ a + b*z^n + w*n

lemma coverCheck (a b z w : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hm : 0.55 ≤ a ∨ b*(1-z)*z^8 ≤ w) (hw : 0 ≤ w)
    (hf : ∀ n : ℕ, n ≤ 8 → fee n ≤ a+b*z^n+w*n) : Cover a b z w := by
  refine ⟨hb,hz,hz',fun n => ?_⟩
  rcases le_total n 8 with h|h
  · exact hf n h
  rw [fee_big n h]
  rcases hm with hm|hm
  · linarith [show 0 ≤ b*z^n by positivity,show 0 ≤ w*(n:ℝ) by positivity]
  induction n, h using Nat.le_induction with
  | base => exact hf 8 le_rfl
  | succ n hn ih =>
    have hp := pow_le_pow_of_le_one hz hz' hn
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, hm, mul_le_mul_of_nonneg_left hp (mul_nonneg hb (sub_nonneg.mpr hz'))]

lemma cover3 : Cover (-1675.348) 1679.392 0.99 15.8 := by
  apply coverCheck <;> try norm_num
  intro n hn
  interval_cases n <;> norm_num [fee]

lemma cover4 : Cover (-174.068) 178.798 0.95 7.26 := by
  apply coverCheck <;> try norm_num
  intro n hn
  interval_cases n <;> norm_num [fee]

lemma cover1 : Cover (-1.802) 7.487 0.6 0.36 := by
  apply coverCheck <;> try norm_num
  intro n hn
  interval_cases n <;> norm_num [fee]

lemma cover0 : Cover 0.557 8.042 0.31 0 := by
  apply coverCheck <;> try norm_num
  intro n hn
  interval_cases n <;> norm_num [fee]

lemma expLimit (t r : ℝ) (m n : ℕ) (hn : n ≠ 0) (hr : 0 ≤ r)
    (ht : n*t = (m : ℝ)) (h : (2.7182818286 : ℝ)^m ≤ r^n) : Real.exp t ≤ r := by
  by_contra! he
  have hh := pow_lt_pow_left₀ he hr hn
  rw [← Real.exp_nat_mul, ht, ← mul_one (m : ℝ), Real.exp_nat_mul] at hh
  exact hh.not_ge ((pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le m).trans h)

private def budget (t r x : ℝ) := 0.318*x + 0.0566*((1+t)*46-r*x-1.318*87)

lemma endpoint (a b z w t r x : ℝ) (k : ℕ)
    (hx : 0 ≤ (1-z)*x) (hy : 0 ≤ budget t r x - a - w*x)
    (hc : b ≤ (budget t r x - a - w*x) *
      ∑ i ∈ range k, ((1-z)*x)^i / (i.factorial : ℝ)) :
    a + b*Real.exp ((z-1)*x) + w*x ≤ budget t r x := by
  have h := hc.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) hy)
  rw [show (z-1)*x = -((1-z)*x) by ring, Real.exp_neg, ← div_eq_mul_inv]
  linarith only [(div_le_iff₀ (Real.exp_pos _)).mpr h]

lemma segment (a b z w t r l u : ℝ) (hb : 0 ≤ b) (hl : l < u)
    (h₁ : a + b*Real.exp ((z-1)*l) + w*l ≤ budget t r l)
    (h₂ : a + b*Real.exp ((z-1)*u) + w*u ≤ budget t r u)
    (x : ℝ) (hx : l ≤ x) (hy : x ≤ u) :
    a + b*Real.exp ((z-1)*x) + w*x ≤ budget t r x := by
  have hd : 0 < u-l := by linarith
  let p := (u-x)/(u-l)
  let s := (x-l)/(u-l)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hy) hd.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx) hd.le
  have hsum : p+s = 1 := by unfold p s; field_simp; ring
  have heq : p*l+s*u = x := by unfold p s; field_simp; ring
  have he := convexOn_exp.2 (Set.mem_univ ((z-1)*l)) (Set.mem_univ ((z-1)*u)) hp hs hsum
  simp only [smul_eq_mul] at he
  rw [show p*((z-1)*l)+s*((z-1)*u) = (z-1)*x by rw [← heq]; ring] at he
  have ha : p*a+s*a = a := by rw [← add_mul,hsum,one_mul]
  have hw : p*(w*l)+s*(w*u) = w*x := by rw [← heq]; ring
  have he' : p*budget t r l+s*budget t r u = budget t r x := by
    unfold budget
    rw [← heq]
    linear_combination (0.0566*((1+t)*46-1.318*87))*hsum
  linarith only [ha,hw,he',mul_le_mul_of_nonneg_left he hb,
    mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hs]

lemma bound0 (x : ℝ) (hl : 1.14 ≤ x) (hu : x ≤ 1.4) :
    -1675.348 + 1679.392*Real.exp ((0.99-1)*x) + 15.8*x ≤ budget 3.05 21.1154 x := by
  refine segment (-1675.348) 1679.392 0.99 15.8 3.05 21.1154 1.14 1.4 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 3 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 3 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap0 : Real.exp 3.05 ≤ 21.1154 :=
  expLimit _ _ 61 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound1 (x : ℝ) (hl : 1.4 ≤ x) (hu : x ≤ 2.15) :
    -174.068 + 178.798*Real.exp ((0.95-1)*x) + 7.26*x ≤ budget 3.05 21.1154 x := by
  refine segment (-174.068) 178.798 0.95 7.26 3.05 21.1154 1.4 2.15 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 3 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 3 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma bound2 (x : ℝ) (hl : 2.15 ≤ x) (hu : x ≤ 2.83) :
    -1.802 + 7.487*Real.exp ((0.6-1)*x) + 0.36*x ≤ budget 2.95 19.106 x := by
  refine segment (-1.802) 7.487 0.6 0.36 2.95 19.106 2.15 2.83 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 5 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 6 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap2 : Real.exp 2.95 ≤ 19.106 :=
  expLimit _ _ 59 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound3 (x : ℝ) (hl : 2.83 ≤ x) (hu : x ≤ 3.35) :
    -1.802 + 7.487*Real.exp ((0.6-1)*x) + 0.36*x ≤ budget 2.65 14.1541 x := by
  refine segment (-1.802) 7.487 0.6 0.36 2.65 14.1541 2.83 3.35 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 5 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 5 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap3 : Real.exp 2.65 ≤ 14.1541 :=
  expLimit _ _ 53 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound4 (x : ℝ) (hl : 3.35 ≤ x) (hu : x ≤ 4.92) :
    0.557 + 8.042*Real.exp ((0.31-1)*x) + 0*x ≤ budget 2.45 11.5884 x := by
  refine segment 0.557 8.042 0.31 0 2.45 11.5884 3.35 4.92 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 8 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 9 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap4 : Real.exp 2.45 ≤ 11.5884 :=
  expLimit _ _ 49 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound5 (x : ℝ) (hl : 4.92 ≤ x) (hu : x ≤ 6.65) :
    0.557 + 8.042*Real.exp ((0.31-1)*x) + 0*x ≤ budget 2.05 7.768 x := by
  refine segment 0.557 8.042 0.31 0 2.05 7.768 4.92 6.65 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 7 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 10 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap5 : Real.exp 2.05 ≤ 7.768 :=
  expLimit _ _ 41 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound6 (x : ℝ) (hl : 6.65 ≤ x) (hu : x ≤ 8.1) :
    0.557 + 8.042*Real.exp ((0.31-1)*x) + 0*x ≤ budget 1.85 6.3599 x := by
  refine segment 0.557 8.042 0.31 0 1.85 6.3599 6.65 8.1 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 8 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 10 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap6 : Real.exp 1.85 ≤ 6.3599 :=
  expLimit _ _ 37 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma bound7 (x : ℝ) (hl : 8.1 ≤ x) (hu : x ≤ 9) :
    0.557 + 8.042*Real.exp ((0.31-1)*x) + 0*x ≤ budget 1.65 5.207 x := by
  refine segment 0.557 8.042 0.31 0 1.65 5.207 8.1 9 (by norm_num) (by norm_num) ?_ ?_ x hl hu
  · apply endpoint _ _ _ _ _ _ _ 8 <;> norm_num [budget, sum_range_succ, Nat.factorial]
  · apply endpoint _ _ _ _ _ _ _ 6 <;> norm_num [budget, sum_range_succ, Nat.factorial]

lemma cap7 : Real.exp 1.65 ≤ 5.207 :=
  expLimit _ _ 33 20 (by decide) (by norm_num) (by norm_num) (by norm_num)

lemma envelope (q m x y f : ℝ) (hq : 46 ≤ q) (hm : m+5 ≤ 2*q)
    (hx : 0 ≤ x) (hf : f ≤ 3.05)
    (hc : ∀ a b z w, Cover a b z w → f ≤ a+b*Real.exp ((z-1)*x)+w*x)
    (ht : ∀ t : ℝ, t ≤ 3.05 → (1+t)*q - Real.exp t*x ≤ y) :
    f ≤ 0.318*x + 0.0566*(y-1.318*m) := by
  have hb (t r : ℝ) (hl : 1.636 ≤ t) (hu : t ≤ 3.05) (he : Real.exp t ≤ r) :
      budget t r x ≤ 0.318*x + 0.0566*(y-1.318*m) := by
    unfold budget
    linarith only [ht t hu, mul_le_mul_of_nonneg_right he hx, hm,
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hq)]
  by_cases hs : x ≤ 1.14
  · have h := hb 3.05 21.1154 (by norm_num) le_rfl cap0
    unfold budget at h
    linarith
  by_cases h0 : x ≤ 1.4
  · exact (hc _ _ _ _ cover3).trans ((bound0 x (by linarith) h0).trans
      (hb 3.05 21.1154 (by norm_num) (by norm_num) cap0))
  by_cases h1 : x ≤ 2.15
  · exact (hc _ _ _ _ cover4).trans ((bound1 x (by linarith) h1).trans
      (hb 3.05 21.1154 (by norm_num) (by norm_num) cap0))
  by_cases h2 : x ≤ 2.83
  · exact (hc _ _ _ _ cover1).trans ((bound2 x (by linarith) h2).trans
      (hb 2.95 19.106 (by norm_num) (by norm_num) cap2))
  by_cases h3 : x ≤ 3.35
  · exact (hc _ _ _ _ cover1).trans ((bound3 x (by linarith) h3).trans
      (hb 2.65 14.1541 (by norm_num) (by norm_num) cap3))
  by_cases h4 : x ≤ 4.92
  · exact (hc _ _ _ _ cover0).trans ((bound4 x (by linarith) h4).trans
      (hb 2.45 11.5884 (by norm_num) (by norm_num) cap4))
  by_cases h5 : x ≤ 6.65
  · exact (hc _ _ _ _ cover0).trans ((bound5 x (by linarith) h5).trans
      (hb 2.05 7.768 (by norm_num) (by norm_num) cap5))
  by_cases h6 : x ≤ 8.1
  · exact (hc _ _ _ _ cover0).trans ((bound6 x (by linarith) h6).trans
      (hb 1.85 6.3599 (by norm_num) (by norm_num) cap6))
  by_cases h7 : x ≤ 9
  · exact (hc _ _ _ _ cover0).trans ((bound7 x (by linarith) h7).trans
      (hb 1.65 5.207 (by norm_num) (by norm_num) cap7))
  have h := bound7 9 (by norm_num) le_rfl
  have he : Real.exp ((0.31-1)*x) ≤ Real.exp ((0.31-1)*9) :=
    Real.exp_le_exp.mpr (by linarith)
  have ht' := hb 1.65 5.207 (by norm_num) (by norm_num) cap7
  unfold budget at h ht'
  linarith only [hc _ _ _ _ cover0, h, ht', he, h7]

section Occupancy
variable {V C : Type} [DecidableEq V] [DecidableEq C]

private def prob (L : Finset C) (c : C) : ℝ := if c ∈ L then (L.card : ℝ)⁻¹ else 0

lemma prob_bounds (L : Finset C) (c : C) : 0 ≤ prob L c ∧ prob L c ≤ 1 := by
  unfold prob
  split
  next h => exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast card_pos.mpr ⟨c,h⟩)⟩
  · norm_num

lemma scale_prob (L : Finset C) (c : C) :
    (L.card : ℝ)*prob L c = if c ∈ L then 1 else 0 := by
  unfold prob
  split
  next h =>
    have : 0 < L.card := card_pos.mpr ⟨c,h⟩
    field_simp
  · ring

/-- Replacing a single categorical draw by independent hits increases
the product moment. The exceptional summand has all other factors unchanged. -/
lemma draw (L B : Finset C) (r : C → ℝ) (hr : ∀ c, 0 ≤ r c ∧ r c ≤ 1) :
    (∑ d ∈ L, ∏ c ∈ B, if d = c then (1:ℝ) else 1-r c) ≤
      L.card * ∏ c ∈ B, (1-r c*(1-prob L c)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert c B hc ih =>
    let F (d : C) := ∏ e ∈ B, if d = e then (1:ℝ) else 1-r e
    let P := ∏ e ∈ B, (1-r e*(1-prob L e))
    have hF : F c ≤ P := by
      have he : F c = ∏ e ∈ B, (1-r e) := by
        exact prod_congr rfl fun e he => if_neg (by rintro rfl; contradiction)
      rw [he]
      exact prod_le_prod (fun e _ => sub_nonneg.mpr (hr e).2)
        fun e _ => by nlinarith [(hr e).1,(prob_bounds L e).1]
    have he (d : C) : (if d = c then (1:ℝ) else 1-r c)*F d =
        (1-r c)*F d + if d = c then r c*F c else 0 := by
      by_cases h : d = c <;> simp [h]
      ring
    simp only [prod_insert hc]
    change (∑ d ∈ L, (if d = c then (1:ℝ) else 1-r c)*F d) ≤
      L.card * ((1-r c*(1-prob L c))*P)
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq']
    have hi : (1-r c)*(∑ d ∈ L, F d) ≤ (1-r c)*(L.card*P) :=
      mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hr c).2)
    have hh : (if c ∈ L then r c*F c else 0) ≤ L.card*prob L c*(r c*P) := by
      rw [scale_prob]
      split
      · simpa using mul_le_mul_of_nonneg_left hF (hr c).1
      · simp
    linarith only [hi,hh]

private def miss (N : Finset V) (L : V → Finset C) (c : C) :=
  ∏ u ∈ N, (1-prob (L u) c)

private def blank (N : Finset V) (f : V → C) (c : C) : ℝ :=
  if ∀ i ∈ N, f i ≠ c then 1 else 0

omit [DecidableEq V] in
lemma blank_range (N : Finset V) (f : V → C) (c : C) :
    0 ≤ blank N f c ∧ blank N f c ≤ 1 := by unfold blank; split <;> norm_num

lemma blank_step (N : Finset V) (u : V) (hu : u ∉ N) (f : V → C) (d c : C) :
    blank (insert u N) (update f u d) c = if d = c then 0 else blank N f c := by
  have h (v : V) (hv : v ∈ N) : update f u d v = f v :=
    update_of_ne (by rintro rfl; contradiction) _ _
  simp only [blank, forall_mem_insert, update_self]
  by_cases e : d = c
  · simp [e]
  simp only [e, if_false, ne_eq, not_false_eq_true, true_and]
  congr 1
  exact propext (forall_congr' fun v => forall_congr' fun hv => by rw [h v hv])

private structure Box (A : Finset (V → C)) (N : Finset V) (L : V → Finset C) : Prop where
  mem : ∀ f ∈ A, ∀ u ∈ N, f u ∈ L u
  closed : ∀ f ∈ A, ∀ u ∈ N, ∀ d ∈ L u, update f u d ∈ A
  pos : ∀ u ∈ N, 0 < (L u).card

variable {A : Finset (V → C)} {N : Finset V} {L : V → Finset C}

omit [DecidableEq C] in
lemma Box.shrink {u : V} (h : Box A (insert u N) L) : Box A N L :=
  ⟨fun f hf v hv => h.mem f hf v (mem_insert_of_mem hv),
   fun f hf v hv => h.closed f hf v (mem_insert_of_mem hv),
   fun v hv => h.pos v (mem_insert_of_mem hv)⟩

omit [DecidableEq C] in
lemma Box.swap (h : Box A N L) (u : V) (hu : u ∈ N) (g : (V → C) → ℝ) :
    (∑ f ∈ A, ∑ d ∈ L u, g (update f u d)) = (L u).card * ∑ f ∈ A, g f := by
  let s (p : (V → C) × C) := (update p.1 u p.2, p.1 u)
  have hm (p) (hp : p ∈ A ×ˢ L u) : s p ∈ A ×ˢ L u := by
    obtain ⟨hf,hd⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨h.closed _ hf u hu _ hd,h.mem _ hf u hu⟩
  have hi (p) (_ : p ∈ A ×ˢ L u) : s (s p) = p := by simp [s]
  calc
    _ = ∑ p ∈ A ×ˢ L u, g (s p).1 := by rw [sum_product]
    _ = ∑ p ∈ A ×ˢ L u, g p.1 :=
      sum_bij' (fun p _ => s p) (fun p _ => s p) hm hm hi hi (fun _ _ => rfl)
    _ = _ := by simp [sum_product, mul_sum]

lemma Box.marginal (h : Box A N L) (c : C) :
    (∑ f ∈ A, blank N f c) = A.card * miss N L c := by
  induction N using Finset.induction_on with
  | empty => simp [blank, miss]
  | @insert u N hu ih =>
    have hpos : 0 < ((L u).card : ℝ) := by exact_mod_cast h.pos u (mem_insert_self _ _)
    have hd (f : V → C) (d : C) : blank (insert u N) (update f u d) c =
        blank N f c - if d = c then blank N f c else 0 := by
      rw [blank_step N u hu]
      split <;> ring
    have hs (f : V → C) :
        (∑ d ∈ L u, blank (insert u N) (update f u d) c) =
        (L u).card*(1-prob (L u) c)*blank N f c := by
      simp_rw [hd]
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', mul_sub, scale_prob]
      split <;> ring
    apply mul_left_cancel₀ hpos.ne'
    rw [← h.swap u (mem_insert_self _ _) (fun f => blank (insert u N) f c)]
    simp_rw [hs]
    rw [← mul_sum, ih h.shrink]
    simp only [miss, prod_insert hu]
    ring

lemma Box.moment (h : Box A N L) (B : Finset C) (r : C → ℝ)
    (hr : ∀ c, 0 ≤ r c ∧ r c ≤ 1) :
    (∑ f ∈ A, ∏ c ∈ B, (1-r c*blank N f c)) ≤
      A.card * ∏ c ∈ B, (1-r c*miss N L c) := by
  induction N using Finset.induction_on generalizing r with
  | empty => simp [blank, miss]
  | @insert u N hu ih =>
    let r' (c : C) := r c*(1-prob (L u) c)
    have hr' (c : C) : 0 ≤ r' c ∧ r' c ≤ 1 := by
      obtain ⟨h₁,h₂⟩ := prob_bounds (L u) c
      exact ⟨mul_nonneg (hr c).1 (by linarith), mul_le_one₀ (hr c).2 (by linarith) (by linarith)⟩
    have step (f : V → C) :
        (∑ d ∈ L u, ∏ c ∈ B, (1-r c*blank (insert u N) (update f u d) c)) ≤
          (L u).card * ∏ c ∈ B, (1-r' c*blank N f c) := by
      have H := draw (L u) B (fun c => r c*blank N f c) fun c =>
        ⟨mul_nonneg (hr c).1 (blank_range N f c).1,
         mul_le_one₀ (hr c).2 (blank_range N f c).1 (blank_range N f c).2⟩
      refine le_trans (le_of_eq ?_) (H.trans_eq ?_)
      · refine sum_congr rfl fun d _ => prod_congr rfl fun c _ => ?_
        rw [blank_step N u hu]
        split <;> simp
      · congr 1
        exact prod_congr rfl fun c _ => by unfold r'; ring
    have hp : 0 < ((L u).card : ℝ) := by exact_mod_cast h.pos u (mem_insert_self _ _)
    apply le_of_mul_le_mul_left _ hp
    rw [← h.swap u (mem_insert_self _ _) (fun f => ∏ c ∈ B, (1-r c*blank (insert u N) f c))]
    refine (sum_le_sum fun f _ => step f).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (ih h.shrink r' hr').trans_eq
    simp only [miss, prod_insert hu, r', mul_assoc]

private def leftOver (B : Finset C) (N : Finset V) (f : V → C) :=
  (B.filter fun c => ∀ i ∈ N, f i ≠ c).card

lemma Box.mean (h : Box A N L) (B : Finset C) :
    (∑ f ∈ A, (leftOver B N f : ℝ)) = A.card * ∑ c ∈ B, miss N L c := by
  unfold leftOver
  simp_rw [← Finset.sum_boole]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun c _ => h.marginal c

lemma Box.pgf (h : Box A N L) (B : Finset C) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ f ∈ A, z^leftOver B N f) ≤ A.card * Real.exp ((z-1)*∑ c ∈ B, miss N L c) := by
  have eqn (f : V → C) : z^leftOver B N f = ∏ c ∈ B, (1-(1-z)*blank N f c) := by
    unfold leftOver
    rw [← prod_const, prod_filter]
    exact prod_congr rfl fun c _ => by unfold blank; split <;> ring
  simp_rw [eqn]
  apply (h.moment B (fun _ => 1-z) (fun _ => ⟨by linarith,by linarith⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro c _
    have hm : miss N L c ≤ 1 := prod_le_one
      (fun i _ => sub_nonneg.mpr (prob_bounds (L i) c).2)
      (fun i _ => sub_le_self _ (prob_bounds (L i) c).1)
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hz')]
  · intro c _
    linarith [Real.add_one_le_exp ((z-1)*miss N L c)]

private def charge (n : ℕ) := fee n * (n : ℝ)⁻¹

private def cost (M : Finset C) (c : C) := prob M c + fee M.card * (prob M c)^2

lemma cost_sum (M B : Finset C) (h : M ⊆ B) (hp : 0 < M.card) :
    (∑ c ∈ B, cost M c) = 1 + charge M.card := by
  rw [← sum_subset h (f := cost M) (by intro c _ hc; simp [cost,prob,hc])]
  have he (c : C) (hc : c ∈ M) : cost M c =
      (M.card : ℝ)⁻¹ + fee M.card * ((M.card : ℝ)⁻¹)^2 := by simp [cost,prob,hc]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  unfold charge
  field_simp

omit [DecidableEq V] in
lemma tangent (N : Finset V) (L : V → Finset C) (hp : ∀ i ∈ N, 0 < (L i).card)
    (c : C) (t : ℝ) (ht : t ≤ 3.05) :
    1+t-Real.exp t*miss N L c ≤ ∑ i ∈ N, cost (L i) c := by
  by_cases h : ∃ i ∈ N, (L i).card = 1 ∧ c ∈ L i
  · obtain ⟨i,hi,he,hc⟩ := h
    have hm : miss N L c = 0 := prod_eq_zero hi (by simp [prob,he,hc])
    have hs : cost (L i) c ≤ ∑ j ∈ N, cost (L j) c :=
      single_le_sum (f := fun j => cost (L j) c)
        (fun j _ => add_nonneg (prob_bounds _ _).1
          (mul_nonneg (fee_range _).1 (sq_nonneg _))) hi
    rw [hm]
    apply le_trans _ hs
    simp only [cost,prob,hc,if_true,he,fee,Nat.cast_one,inv_one,one_pow]
    linarith
  have he (i : V) (hi : i ∈ N) : Real.exp (-cost (L i) c) ≤ 1-prob (L i) c := by
    by_cases hc : c ∈ L i
    · have hn := hp i hi
      have hn' : (L i).card ≠ 1 := fun he => h ⟨i,hi,he,hc⟩
      simpa [cost,prob,hc] using feeFactor (L i).card (by omega)
    simp [cost,prob,hc]
  have hi : Real.exp (t - ∑ i ∈ N, cost (L i) c) ≤ Real.exp t * miss N L c := by
    rw [sub_eq_add_neg, Real.exp_add, ← sum_neg_distrib, Real.exp_sum]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => (Real.exp_pos _).le) he)
      (Real.exp_pos _).le
  linarith only [hi, Real.add_one_le_exp (t - ∑ i ∈ N, cost (L i) c)]

omit [DecidableEq V] in
lemma total_tangent (B : Finset C) (hp : ∀ i ∈ N, 0 < (L i).card)
    (hb : ∀ i ∈ N, L i ⊆ B) (t : ℝ) (ht : t ≤ 3.05) :
    (1+t)*B.card-Real.exp t*(∑ c ∈ B, miss N L c) ≤
      ∑ i ∈ N, (1+charge (L i).card) := by
  have h := sum_le_sum (s := B) fun c _ => tangent N L hp c t ht
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ (1+t), ← mul_sum, sum_comm] at h
  exact h.trans_eq (sum_congr rfl fun i hi => cost_sum _ _ (hb i hi) (hp i hi))

/-- Integrate the affine certificate over one fiber of fixed lists. -/
lemma Box.price (h : Box A N L) (ha : A.Nonempty) (B : Finset C)
    (hb : ∀ i ∈ N, L i ⊆ B) (hq : 46 ≤ B.card) (hd : N.card+5 ≤ 2*B.card) :
    (∑ f ∈ A, fee (leftOver B N f)) ≤ 0.318 * (∑ f ∈ A, (leftOver B N f : ℝ)) +
    0.0566 * (A.card * ((∑ i ∈ N, (1+charge (L i).card)) - 1.318*N.card)) := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  let x := ∑ c ∈ B, miss N L c
  have hx : 0 ≤ x := sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    sub_nonneg.mpr (prob_bounds _ _).2
  have he : (∑ f ∈ A, (leftOver B N f : ℝ)) = A.card*x := h.mean B
  rw [he]
  rw [show ∀ y : ℝ, 0.318*(A.card*x)+0.0566*(A.card*y) =
    (0.318*x+0.0566*y)*A.card by intro y; ring]
  apply (div_le_iff₀ hp).mp
  apply envelope B.card N.card x _ _ (by exact_mod_cast hq) (by exact_mod_cast hd) hx
  · apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using (sum_le_sum (s := A) fun f _ => (fee_range (leftOver B N f)).2)
  · intro a b z w hc
    apply (div_le_iff₀ hp).mpr
    apply (sum_le_sum (s := A) fun f _ => hc.2.2.2 (leftOver B N f)).trans
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, he]
    have hh := mul_le_mul_of_nonneg_left (h.pgf B z hc.2.1 hc.2.2.1) hc.1
    unfold x
    linarith only [hh]
  exact total_tangent B h.pos hb

end Occupancy

section Stars
variable {V C : Type} [DecidableEq V] [DecidableEq C]

private def bill (N : Finset V) (L : V → Finset C) :=
  (∑ i ∈ N, (1+charge (L i).card)) - 1.318*N.card

lemma star (A : Finset (V → C)) (N : Finset V) (B : Finset C)
    (L : (V → C) → V → Finset C)
    (hm : ∀ f ∈ A, ∀ i ∈ N, f i ∈ L f i)
    (hu : ∀ f ∈ A, ∀ i ∈ N, ∀ d ∈ L f i, update f i d ∈ A ∧ L (update f i d) = L f)
    (hs : ∀ f ∈ A, ∀ i ∈ N, L f i ⊆ B)
    (ht : ∀ i ∈ N, (∑ f ∈ A, charge (L f i).card) ≤ 0.318*A.card)
    (hq : 46 ≤ B.card) :
    (N.card + 5 ≤ 2*B.card → (∑ f ∈ A, fee (leftOver B N f)) ≤
      0.318*(∑ f ∈ A, (leftOver B N f : ℝ))) ∧
    ((4*B.card-1.318*(N.card:ℝ))*A.card ≤ Real.exp 3 * ∑ f ∈ A, (leftOver B N f : ℝ)) := by
  classical
  have hbill : (∑ f ∈ A, bill N (L f)) ≤ 0 := by
    unfold bill
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm]
    have he : (∑ i ∈ N, ∑ f ∈ A, (1+charge (L f i).card)) ≤
        ∑ _i ∈ N, 1.318*(A.card:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [ht i hi]
    rw [sum_const,nsmul_eq_mul] at he
    linarith only [he]
  let D (M : V → Finset C) := A.filter (fun f => L f = M)
  have box (M) (hM : M ∈ A.image L) :
      Box (D M) N M ∧ (D M).Nonempty ∧ ∀ i ∈ N, M i ⊆ B := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hM
    refine ⟨⟨?_,?_,fun i hi => card_pos.mpr ⟨_,hm g hg i hi⟩⟩,
      ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩,hs g hg⟩
    · intro f hf
      obtain ⟨hf,he⟩ := mem_filter.mp hf
      rw [← he]
      exact hm f hf
    · intro f hf i hi d hd
      obtain ⟨hf,he⟩ := mem_filter.mp hf
      rw [← he] at hd
      obtain ⟨ha,hb⟩ := hu f hf i hi d hd
      exact mem_filter.mpr ⟨ha,hb.trans he⟩
  have fibers (g : (V → C) → ℝ) :
      (∑ f ∈ A, g f) = ∑ M ∈ A.image L, ∑ f ∈ D M, g f :=
    (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem L) g).symm
  have hb : (∑ M ∈ A.image L, (D M).card * bill N M) ≤ 0 := by
    rw [fibers] at hbill
    refine le_trans (le_of_eq ?_) hbill
    refine sum_congr rfl fun M _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
  constructor
  · intro hd
    have he := sum_le_sum (s := A.image L) fun M hM =>
      (box M hM).1.price (box M hM).2.1 B (box M hM).2.2 hq hd
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he
    rw [fibers, fibers (fun f => (leftOver B N f : ℝ))]
    unfold bill at hb
    linarith only [he,hb]
  · have he : (∑ M ∈ A.image L, ((4*B.card-1.318*(N.card:ℝ))*(D M).card -
        Real.exp 3 * ∑ f ∈ D M, (leftOver B N f : ℝ))) ≤ 0 := by
      apply le_trans _ hb
      refine sum_le_sum fun M hM => ?_
      obtain ⟨h,-,hs'⟩ := box M hM
      rw [h.mean]
      unfold bill
      linarith only [mul_le_mul_of_nonneg_left (total_tangent B h.pos hs' 3 (by norm_num))
        (Nat.cast_nonneg (α := ℝ) (D M).card)]
    have hcard : (A.card : ℝ) = ∑ M ∈ A.image L, ((D M).card : ℝ) := by
      simpa using fibers (fun _ => 1)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hcard, ← fibers] at he
    exact sub_nonpos.mp he

end Stars

section Graphs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def near (S : Finset V) (v : V) := S ∩ G.neighborFinset v

@[simp] lemma near_iff {S : Finset V} {v u : V} :
    u ∈ near G S v ↔ u ∈ S ∧ G.Adj v u := by simp [near]

lemma cap_near (S : Finset V) (v : V) : (near G S v).card ≤ G.maxDegree :=
  (card_le_card inter_subset_right).trans
    ((G.card_neighborFinset_eq_degree v).le.trans (G.degree_le_maxDegree v))

omit [Fintype V] [DecidableRel G.Adj] in
lemma apart (hg : G.CliqueFree 3) {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) :
    ¬ G.Adj u w := fun h =>
  hg {v,u,w} (SimpleGraph.is3Clique_iff.mpr ⟨v,u,w,hu,hw,h,rfl⟩)

private def Good {q : ℕ} (S : Finset V) (f : V → Fin q) :=
  ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → f u ≠ f w

private def paints (q : ℕ) (S : Finset V) : Finset (V → Fin q) := by
  classical
  exact univ.filter (Good G S)

omit [DecidableRel G.Adj] in
@[simp] lemma paints_iff {q : ℕ} {S : Finset V} {f : V → Fin q} :
    f ∈ paints G q S ↔ Good G S f := by classical simp [paints]

private def opts {q : ℕ} (S : Finset V) (v : V) (f : V → Fin q) :=
  univ.filter fun c => ∀ i ∈ near G S v, f i ≠ c

lemma opts_upd {q : ℕ} {S : Finset V} {v i : V} (f : V → Fin q) (c : Fin q)
    (h : ¬ G.Adj v i) : opts G S v (update f i c) = opts G S v f := by
  refine filter_congr fun d _ => forall_congr' fun j => forall_congr' fun hj => ?_
  have he : j ≠ i := by rintro rfl; exact h (near_iff G |>.mp hj).2
  rw [update_of_ne he]

lemma near_del (S : Finset V) (v : V) : near G (S.erase v) v = near G S v := by
  ext i
  simp only [near_iff, mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

lemma update_good {q : ℕ} {S : Finset V} {v : V} {f : V → Fin q}
    (hf : Good G S f) (c : Fin q) :
    Good G (insert v S) (update f v c) ↔ c ∈ opts G S v f := by
  simp only [opts,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    obtain ⟨hi,ha⟩ := (near_iff G).mp hi
    simpa [update_of_ne ha.ne.symm] using
      h i (mem_insert_of_mem hi) v (mem_insert_self _ _) ha.symm
  intro h i hi j hj ha
  rcases mem_insert.mp hi with rfl|hiS
  · rw [update_self,update_of_ne ha.ne.symm]
    exact (h j ((near_iff G).mpr ⟨(mem_insert.mp hj).resolve_left ha.ne.symm,ha⟩)).symm
  rcases mem_insert.mp hj with rfl|hjS
  · rw [update_self,update_of_ne ha.ne]
    exact h i ((near_iff G).mpr ⟨hiS,ha.symm⟩)
  by_cases e : i = v
  · subst i
    rw [update_self,update_of_ne ha.ne.symm]
    exact (h j ((near_iff G).mpr ⟨hjS,ha⟩)).symm
  by_cases e' : j = v
  · subst j
    rw [update_self,update_of_ne ha.ne]
    exact h i ((near_iff G).mpr ⟨hiS,ha.symm⟩)
  rw [update_of_ne e, update_of_ne e']
  exact hf i hiS j hjS ha

lemma insert_sum (q : ℕ) (S : Finset V) (v : V) (hv : v ∉ S) (g : ℕ → ℝ) :
    (∑ f ∈ paints G q S, ((opts G S v f).card : ℝ)*g (opts G S v f).card) =
      q * ∑ f ∈ paints G q (insert v S), g (opts G S v f).card := by
  classical
  let A := paints G q S
  let D := paints G q (insert v S)
  let F (f : V → Fin q) := if f ∈ D then g (opts G S v f).card else 0
  let s (p : (V → Fin q) × Fin q) := (update p.1 v p.2,p.1 v)
  have hm (p) (hp : p ∈ A ×ˢ (univ : Finset (Fin q))) : s p ∈ A ×ˢ univ := by
    have hf := (paints_iff G).mp (mem_product.mp hp).1
    refine mem_product.mpr ⟨(paints_iff G).mpr ?_,mem_univ _⟩
    intro i hi j hj ha
    have h₁ : i ≠ v := by rintro rfl; contradiction
    have h₂ : j ≠ v := by rintro rfl; contradiction
    simp only [s, update_of_ne h₁,update_of_ne h₂]
    exact hf i hi j hj ha
  have hi (p) (_ : p ∈ A ×ˢ (univ : Finset (Fin q))) : s (s p) = p := by simp [s]
  have hD : A.filter (· ∈ D) = D := by
    ext f
    rw [mem_filter, and_iff_right_iff_imp]
    intro hf
    exact (paints_iff G).mpr fun i hi j hj =>
      (paints_iff G).mp hf i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  calc
    _ = ∑ p ∈ A ×ˢ (univ : Finset (Fin q)), F (s p).1 := by
      rw [sum_product]
      refine sum_congr rfl fun f hf => ?_
      have he (c : Fin q) : F (s (f,c)).1 =
          if c ∈ opts G S v f then g (opts G S v f).card else 0 := by
        simp only [s,F,D,paints_iff,update_good G ((paints_iff G).mp hf),
          opts_upd G f c (G.loopless.irrefl v)]
      simp_rw [he]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    _ = ∑ p ∈ A ×ˢ (univ : Finset (Fin q)), F p.1 :=
      sum_bij' (fun p _ => s p) (fun p _ => s p) hm hm hi hi (fun _ _ => rfl)
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,F]
      rw [← sum_filter,hD]

lemma extension (q : ℕ) (S : Finset V) (v : V) (hv : v ∉ S) :
    (∑ f ∈ paints G q S, ((opts G S v f).card : ℝ)) =
      q*((paints G q (insert v S)).card : ℝ) := by
  simpa using insert_sum G q S v hv (fun _ => 1)

lemma pay (q : ℕ) (hq : 46 ≤ q) (S : Finset V) (v : V) (hv : v ∈ S)
    (ih : (∑ f ∈ paints G q (S.erase v), fee (opts G (S.erase v) v f).card) ≤
      0.318 * ∑ f ∈ paints G q (S.erase v), ((opts G (S.erase v) v f).card : ℝ)) :
    (∑ f ∈ paints G q S, charge (opts G S v f).card) ≤ 0.318 * (paints G q S).card := by
  have he := extension G q (S.erase v) v (notMem_erase _ _)
  have hc := insert_sum G q (S.erase v) v (notMem_erase _ _) charge
  rw [insert_erase hv] at hc he
  have hd (n : ℕ) : n*charge n ≤ fee n := by
    by_cases h : n = 0
    · subst n; simp [fee]
    unfold charge
    apply le_of_eq
    field_simp
  rw [he] at ih
  have h := (sum_le_sum (s := paints G q (S.erase v))
    fun f _ => hd (opts G (S.erase v) v f).card).trans ih
  rw [hc] at h
  simp only [opts,near_del] at h ⊢
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by exact_mod_cast (show 0 < q by omega))
  linarith only [h]

/-- Adjacent to a vertex outside S, the induction has a spare edge.
At the final step only positivity of the number of extensions is needed. -/
lemma growth (hg : G.CliqueFree 3) (q : ℕ) (hq : 46 ≤ q) (hd : G.maxDegree+4 ≤ 2*q)
    (S : Finset V) (v : V) (hv : v ∉ S) :
    ((near G S v).card + 5 ≤ 2*q →
      (∑ f ∈ paints G q S, fee (opts G S v f).card) ≤
        0.318 * ∑ f ∈ paints G q S, ((opts G S v f).card : ℝ)) ∧
    ((4*(q:ℝ)-1.318*(near G S v).card)*(paints G q S).card ≤
      Real.exp 3 * ∑ f ∈ paints G q S, ((opts G S v f).card : ℝ)) := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    let N := near G S v
    let L (f : V → Fin q) (i : V) := if i ∈ N then opts G S i f else ∅
    have mem (f) (hf : f ∈ paints G q S) (i) (hi : i ∈ N) : f i ∈ L f i := by
      rw [show L f i = opts G S i f from if_pos hi]
      refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
      obtain ⟨hj,h⟩ := (near_iff G).mp hj
      exact ((paints_iff G).mp hf i ((near_iff G).mp hi).1 j hj h).symm
    have upd (f) (hf : f ∈ paints G q S) (i) (hi : i ∈ N) (d) (hd' : d ∈ L f i) :
        update f i d ∈ paints G q S ∧ L (update f i d) = L f := by
      obtain ⟨hiS,ha⟩ := (near_iff G).mp hi
      constructor
      · have h : Good G (S.erase i) f :=
          fun j hj k hk => (paints_iff G).mp hf j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
        rw [show L f i = opts G S i f from if_pos hi] at hd'
        have H := (update_good G (v := i) h d).mpr (by simpa only [opts,near_del] using hd')
        rw [insert_erase hiS] at H
        exact (paints_iff G).mpr H
      · funext j
        by_cases hj : j ∈ N
        · simp only [L,if_pos hj]
          exact opts_upd G _ _ (apart G hg ((near_iff G).mp hj).2 ha)
        simp [L,hj]
    have ht (i) (hi : i ∈ N) :
        (∑ f ∈ paints G q S, charge (L f i).card) ≤ 0.318*(paints G q S).card := by
      obtain ⟨hiS,ha⟩ := (near_iff G).mp hi
      have hh : near G (S.erase i) i ⊂ G.neighborFinset i := by
        refine ⟨inter_subset_right, fun h => ?_⟩
        exact hv (mem_of_mem_erase ((near_iff G).mp (h ((G.mem_neighborFinset _ _).mpr ha.symm))).1)
      have hlt := card_lt_card hh
      rw [G.card_neighborFinset_eq_degree] at hlt
      have hh' := G.degree_le_maxDegree i
      simp only [L,if_pos hi]
      exact pay G q hq S i hiS ((ih _ (erase_ssubset hiS) i (notMem_erase _ _)).1 (by omega))
    have h := star (paints G q S) N univ L mem upd (fun _ _ _ _ => subset_univ _) ht
      (by simpa using hq)
    simpa only [card_univ,Fintype.card_fin,N,opts,leftOver] using h

theorem high (hg : G.CliqueFree 3) (q : ℕ) (hq : 46 ≤ q) (hd : G.maxDegree+4 ≤ 2*q) :
    G.Colorable q := by
  have pos (S : Finset V) : 0 < (paints G q S).card := by
    induction S using Finset.induction_on with
    | empty =>
      exact card_pos.mpr ⟨fun _ => ⟨0,by omega⟩,(paints_iff G).mpr (by simp [Good])⟩
    | @insert v S hv ih =>
      have hh := (growth G hg q hq hd S v hv).2
      rw [extension G q S v hv] at hh
      have h₁ := cap_near G S v
      have h₂ : ((near G S v).card:ℝ) < 2*(q:ℝ) := by
        exact_mod_cast (show (near G S v).card < 2*q by omega)
      have h₃ : 0 < 4*(q:ℝ)-1.318*(near G S v).card := by linarith [Nat.cast_nonneg (α := ℝ) q]
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero,mul_zero,mul_zero] at hh
      exact hh.not_gt (mul_pos h₃ (by exact_mod_cast ih))
  obtain ⟨f,hf⟩ := card_pos.mp (pos univ)
  exact ⟨Coloring.mk f fun {_ _} ha => (paints_iff G).mp hf _ (mem_univ _) _ (mem_univ _) ha⟩

/-- No cut of S separates two nonempty parts. -/
private def Joined (S : Finset V) :=
  ∀ T : Finset V, T ⊂ S → T.Nonempty → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ G.Adj i j

omit [Fintype V] in
lemma join_one (v : V) : Joined G {v} := by
  intro T ht hn
  have h := card_lt_card ht
  rw [card_singleton] at h
  have := card_pos.mpr hn
  omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma join_add {S : Finset V} (h : Joined G S) {i j : V} (hi : i ∈ S) (ha : G.Adj i j) :
    Joined G (insert j S) := by
  intro T ht hn
  by_cases he : (T ∩ S).Nonempty
  · by_cases hs : S ⊆ T
    · have hj : j ∉ T := fun hj => ht.2 (insert_subset hj hs)
      exact ⟨i,hs hi,j,mem_insert_self _ _,hj,ha⟩
    obtain ⟨u,hu,v,hv,hv',huv⟩ := h (T ∩ S)
      ⟨inter_subset_right,fun e => hs (e.trans inter_subset_left)⟩ he
    exact ⟨u,(mem_inter.mp hu).1,v,mem_insert_of_mem hv,fun e => hv' (mem_inter.mpr ⟨e,hv⟩),huv⟩
  obtain ⟨u,hu⟩ := hn
  have e := (mem_insert.mp (ht.1 hu)).resolve_right fun h => he ⟨u,mem_inter.mpr ⟨hu,h⟩⟩
  subst u
  exact ⟨j,hu,i,mem_insert_of_mem hi,fun hi' => he ⟨i,mem_inter.mpr ⟨hi',hi⟩⟩,ha.symm⟩

private def Critical (S : Finset V) (q : ℕ) :=
  (∀ T : Finset V, T ⊂ S → ∃ f : V → Fin q, Good G T f) ∧
  ∀ f : V → Fin q, ¬ Good G S f

omit [Fintype V] in
lemma critical_join {S : Finset V} {q : ℕ} (hc : Critical G S q) : Joined G S := by
  intro T ht hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨f,hf⟩ := hc.1 T ht
  obtain ⟨g,hg⟩ := hc.1 (S \ T) ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (ht.1 hi))).2 hi⟩
  by_contra! h
  apply hc.2 (fun x => if x ∈ T then f x else g x)
  intro x hx y hy ha
  dsimp only
  split_ifs with h₁ h₂ h₃
  · exact hf x h₁ y h₂ ha
  · exact (h x h₁ y hy h₂ ha).elim
  · exact (h y h₃ x hx h₁ ha.symm).elim
  · exact hg x (mem_sdiff.mpr ⟨hx,h₁⟩) y (mem_sdiff.mpr ⟨hy,h₃⟩) ha

lemma forced {S : Finset V} {q : ℕ} {f : V → Fin q} {v : V} (h : Good G S f)
    (hn : ∀ c : Fin q, ¬ Good G (insert v S) (update f v c)) :
    q ≤ ((near G S v).image f).card := by
  have he : (near G S v).image f = univ := by
    apply eq_univ_of_forall
    intro c
    by_contra hc
    apply hn c
    exact (update_good G h c).mpr (mem_filter.mpr ⟨mem_univ _,fun i hi e =>
      hc (mem_image.mpr ⟨i,hi,e⟩)⟩)
  simp [he]

lemma critical_min {S : Finset V} {q : ℕ} (hc : Critical G S q) (v : V) (hv : v ∈ S) :
    q ≤ (near G S v).card := by
  obtain ⟨f,hf⟩ := hc.1 _ (erase_ssubset hv)
  have h := (forced G (v := v) hf (fun c => by rw [insert_erase hv]; exact hc.2 _)).trans card_image_le
  rwa [near_del] at h

private def Fork (S R : Finset V) :=
  Joined G R ∧ R ⊆ S ∧ ∃ v ∈ R, ∃ a ∈ S, ∃ b ∈ S,
    a ∉ R ∧ b ∉ R ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj v b

lemma two_inside {S T : Finset V} {v : V} (h : 4 ≤ (near G S v).card) (ht : T.card ≤ 2) :
    ∃ a ∈ near G S v \ T, ∃ b ∈ near G S v \ T, a ≠ b := by
  apply one_lt_card.mp
  have := le_card_sdiff T (near G S v)
  omega

/-- Maximize a connected region with a fork pointing out of it.
If more vertices remain, a boundary vertex yields a larger region. -/
lemma spanning_fork (S : Finset V) (hn : S.Nonempty) (hj : Joined G S)
    (hm : ∀ v ∈ S, 4 ≤ (near G S v).card) :
    ∃ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
      Joined G (S \ {a,b}) := by
  classical
  have hex : (S.powerset.filter (Fork G S)).Nonempty := by
    obtain ⟨v,hv⟩ := hn
    obtain ⟨a,ha,b,hb,e⟩ := two_inside G (T := ∅) (hm v hv) (by simp)
    obtain ⟨ha,h₁⟩ := (near_iff G).mp (mem_sdiff.mp ha).1
    obtain ⟨hb,h₂⟩ := (near_iff G).mp (mem_sdiff.mp hb).1
    exact ⟨{v},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv),
      join_one G v,singleton_subset_iff.mpr hv,v,mem_singleton_self _,a,ha,b,hb,
      by simpa using h₁.ne.symm,by simpa using h₂.ne.symm,e,h₁,h₂⟩⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image _ Finset.card hex
  obtain ⟨hr,hs,v,hv,a,ha,b,hb,ea,eb,e,h₁,h₂⟩ := (mem_filter.mp hR).2
  refine ⟨v,hs hv,a,ha,b,hb,e,h₁,h₂,?_⟩
  let U := insert a (insert b R)
  have hu : U ⊆ S := insert_subset ha (insert_subset hb hs)
  have hj' : Joined G U := join_add G (join_add G hr hv h₂) (mem_insert_of_mem hv) h₁
  have he : U = S := by
    by_contra h
    obtain ⟨i,hi,j,hj₁,hj₂,ha'⟩ := hj U (Finset.ssubset_iff_subset_ne.mpr ⟨hu,h⟩)
      ⟨a,mem_insert_self _ _⟩
    have hsep (z : V) (hz : z ∈ R) : ¬ G.Adj j z := by
      intro hz'
      have hR' : Fork G S (insert j R) := by
        have hja : a ≠ j := by rintro rfl; exact hj₂ (mem_insert_self _ _)
        have hjb : b ≠ j := by rintro rfl; exact hj₂ (mem_insert_of_mem (mem_insert_self _ _))
        exact ⟨join_add G hr hz hz'.symm,insert_subset hj₁ hs,v,mem_insert_of_mem hv,
          a,ha,b,hb,by simp [hja,ea],by simp [hjb,eb],e,h₁,h₂⟩
      have hlt := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hR'.2.1,hR'⟩)
      have nj : j ∉ R := fun hh => hj₂ (mem_insert_of_mem (mem_insert_of_mem hh))
      rw [card_insert_of_notMem nj] at hlt
      omega
    obtain ⟨c,hc,d,hd,ecd⟩ := two_inside G (T := {a,b}) (hm j hj₁)
      ((card_insert_le _ _).trans (by simp))
    have facts (x) (hx : x ∈ near G S j \ {a,b}) :
        x ∈ S ∧ x ∉ insert j U ∧ G.Adj j x := by
      obtain ⟨hx,hxn⟩ := mem_sdiff.mp hx
      obtain ⟨hx,hxj⟩ := (near_iff G).mp hx
      have hxr : x ∉ R := fun h => hsep x h hxj
      simp only [mem_insert,mem_singleton,not_or] at hxn
      exact ⟨hx,by simp [U,hxj.ne.symm,hxn.1,hxn.2,hxr],hxj⟩
    obtain ⟨hc,hc',ec⟩ := facts c hc
    obtain ⟨hd,hd',ed⟩ := facts d hd
    have H : Fork G S (insert j U) :=
      ⟨join_add G hj' hi ha',insert_subset hj₁ hu,j,mem_insert_self _ _,c,hc,d,hd,hc',hd',ecd,ec,ed⟩
    have hl := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr H.2.1,H⟩)
    rw [card_insert_of_notMem hj₂] at hl
    have : R ⊆ U := fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
    have := card_le_card this
    omega
  have hR' : S \ {a,b} = R := by
    rw [← he]
    ext x
    simp only [U,mem_sdiff,mem_insert,mem_singleton]
    grind
  rwa [hR']

lemma obstruction_degree (hg : G.CliqueFree 3) (S : Finset V) (hn : S.Nonempty)
    (q : ℕ) (hq : 4 ≤ q) (hc : Critical G S q) :
    ∃ i ∈ S, q < (near G S i).card := by
  classical
  by_contra! h
  obtain ⟨v,hv,a,ha,b,hb,e,hva,hvb,hj⟩ := spanning_fork G S hn (critical_join G hc)
    (fun i hi => hq.trans (critical_min G hc i hi))
  let R := S \ {a,b}
  have vr : v ∈ R := mem_sdiff.mpr ⟨hv,by simp [hva.ne,hvb.ne]⟩
  have paint (T : Finset V) (ht : T ⊆ R) (hvt : v ∉ T) :
      ∃ f : V → Fin q, Good G (insert a (insert b T)) f ∧ f a = f b := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with he|hn'
      · subst T
        have hab := apart G hg hva hvb
        refine ⟨fun _ => ⟨0,by omega⟩,?_,rfl⟩
        intro x hx y hy hxy
        simp at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact (hxy.ne rfl).elim
        · exact (hab hxy).elim
        · exact (hab hxy.symm).elim
        · exact (hxy.ne rfl).elim
      obtain ⟨i,hi,j,hj',hjT,ha'⟩ := hj T ⟨ht,fun h => hvt (h vr)⟩ hn'
      obtain ⟨f,hf,he⟩ := ih (T.erase i) (erase_ssubset hi) ((erase_subset _ _).trans ht)
        (fun h => hvt (mem_of_mem_erase h))
      let U := insert a (insert b (T.erase i))
      have hu : U ⊆ S := insert_subset ha (insert_subset hb
        ((erase_subset _ _).trans (ht.trans sdiff_subset)))
      have hjU : j ∉ U := by
        have := (mem_sdiff.mp hj').2
        simp only [mem_insert,mem_singleton,not_or] at this
        simp [U,this.1,this.2,hjT]
      have hl : near G U i ⊂ near G S i :=
        ⟨fun _ hk => mem_inter.mpr ⟨hu (mem_inter.mp hk).1,(mem_inter.mp hk).2⟩,
         fun hh => hjU ((near_iff G).mp (hh ((near_iff G).mpr ⟨(mem_sdiff.mp hj').1,ha'⟩))).1⟩
      have hcol : ∃ c : Fin q, Good G (insert i U) (update f i c) := by
        by_contra! hn''
        exact (card_lt_card hl).not_ge
          ((h i (mem_sdiff.mp (ht hi)).1).trans ((forced G hf hn'').trans card_image_le))
      obtain ⟨c,hc'⟩ := hcol
      have hi' := (mem_sdiff.mp (ht hi)).2
      simp only [mem_insert,mem_singleton,not_or] at hi'
      have heq : insert i U = insert a (insert b T) := by
        unfold U
        rw [insert_comm i a,insert_comm i b,insert_erase hi]
      rw [heq] at hc'
      exact ⟨_,hc',by rw [update_of_ne (Ne.symm hi'.1),update_of_ne (Ne.symm hi'.2),he]⟩
  obtain ⟨f,hf,he⟩ := paint (R.erase v) (erase_subset _ _) (notMem_erase _ _)
  have heq : insert a (insert b (R.erase v)) = S.erase v := by
    ext x
    simp only [R,mem_insert,mem_singleton,mem_erase,mem_sdiff]
    have := hva.ne
    have := hvb.ne
    grind
  rw [heq] at hf
  have hl := forced G (v := v) hf (fun c => by rw [insert_erase hv]; exact hc.2 _)
  rw [near_del] at hl
  have inj := card_image_iff.mp (card_image_le.antisymm ((h v hv).trans hl))
  exact e (inj ((near_iff G).mpr ⟨ha,hva⟩) ((near_iff G).mpr ⟨hb,hvb⟩) he)

lemma private_neighbor {q : ℕ} {S : Finset V} (hc : Critical G S q) (i j : V)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ∃ k ∈ near G S i, k ∉ near G S j := by
  by_contra! hs
  obtain ⟨f,hf⟩ := hc.1 _ (erase_ssubset hi)
  have ho : f j ∈ opts G (S.erase i) i f := by
    refine mem_filter.mpr ⟨mem_univ _, fun k hk => ?_⟩
    rw [near_del] at hk
    have ha := ((near_iff G).mp (hs k hk)).2
    exact (hf j (mem_erase.mpr ⟨hne.symm,hj⟩) k
      (mem_erase.mpr ⟨((near_iff G).mp hk).2.ne.symm,((near_iff G).mp hk).1⟩) ha).symm
  have h := (update_good G hf (f j)).mpr ho
  rw [insert_erase hi] at h
  exact hc.2 _ h

/-- All conditions refer to the graph induced on S. Every proper induced
subgraph has a coloring. No two neighborhoods are comparable. -/
private def Core (S : Finset V) (p : ℕ) : Prop :=
  3 ≤ p ∧ p ≤ 43 ∧ G.CliqueFree 3 ∧ Joined G S ∧
  (∀ i ∈ S, p+2 ≤ (near G S i).card ∧ (near G S i).card ≤ 2*p) ∧
  (∃ i ∈ S, p+2 < (near G S i).card) ∧
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ k ∈ near G S i, k ∉ near G S j) ∧
  (∀ T : Finset V, T ⊂ S → ∃ f : V → Fin (p+2), Good G T f)

end Graphs

/-- At a tight vertex, it suffices to make a single pair of neighbors agree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (p : ℕ),
    let N (v : V) := S ∩ G.neighborFinset v
    let Proper (T : Finset V) (f : V → Fin (p+2)) :=
      ∀ i ∈ T, ∀ j ∈ T, G.Adj i j → f i ≠ f j
    (3 ≤ p ∧ p ≤ 43 ∧ G.CliqueFree 3 ∧
      (∀ T : Finset V, T ⊂ S → T.Nonempty → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ G.Adj i j) ∧
      (∀ i ∈ S, p+2 ≤ (N i).card ∧ (N i).card ≤ 2*p) ∧
      (∃ i ∈ S, p+2 < (N i).card) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ k ∈ N i, k ∉ N j) ∧
      (∀ T : Finset V, T ⊂ S → ∃ f : V → Fin (p+2), Proper T f)) →
    ∀ v ∈ S, (N v).card = p+2 →
    ∃ f : V → Fin (p+2), Proper (S.erase v) f ∧
      ∃ i ∈ N v, ∃ j ∈ N v, i ≠ j ∧ f i = f j

/-- The denser case. All degrees exceed the palette size. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (p : ℕ),
    let N (v : V) := S ∩ G.neighborFinset v
    let Proper (T : Finset V) (f : V → Fin (p+2)) :=
      ∀ i ∈ T, ∀ j ∈ T, G.Adj i j → f i ≠ f j
    (3 ≤ p ∧ p ≤ 43 ∧ G.CliqueFree 3 ∧
      (∀ T : Finset V, T ⊂ S → T.Nonempty → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ G.Adj i j) ∧
      (∀ i ∈ S, p+2 ≤ (N i).card ∧ (N i).card ≤ 2*p) ∧
      (∃ i ∈ S, p+2 < (N i).card) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ k ∈ N i, k ∉ N j) ∧
      (∀ T : Finset V, T ⊂ S → ∃ f : V → Fin (p+2), Proper T f)) →
    (∀ v ∈ S, p+3 ≤ (N v).card) → ∃ f : V → Fin (p+2), Proper S f

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree.main := by
  intro h₁ h₂ V _ G _ hg
  classical
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  let p := (G.maxDegree+1)/2
  have hD : G.maxDegree ≤ 2*p := by unfold p; omega
  change G.Colorable (p+2)
  by_cases hl : 44 ≤ p
  · exact high G hg _ (by omega) (by omega)
  by_contra hbad
  have hb : (univ.powerset.filter fun S : Finset V =>
      ∀ f : V → Fin (p+2), ¬ Good G S f).Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _),fun f hf => hbad ?_⟩⟩
    exact ⟨Coloring.mk f fun {_ _} h => hf _ (mem_univ _) _ (mem_univ _) h⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image _ Finset.card hb
  have hc : Critical G S (p+2) := by
    refine ⟨?_,(mem_filter.mp hs).2⟩
    intro T ht
    by_contra! hh
    exact (card_lt_card ht).not_ge (hm T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hh⟩))
  have hn : S.Nonempty := by
    by_contra he
    exact hc.2 (fun _ => ⟨0,by omega⟩) (by simp [Good,not_nonempty_iff_eq_empty.mp he])
  obtain ⟨i,hi⟩ := hn
  have hh := (critical_min G hc i hi).trans (cap_near G S i)
  have ho := obstruction_degree G hg S ⟨i,hi⟩ (p+2) (by omega) hc
  have hp : 3 ≤ p := by
    obtain ⟨j,_,hj⟩ := ho
    have := cap_near G S j
    omega
  have core : Core G S p :=
    ⟨hp,by omega,hg,critical_join G hc,fun j hj =>
      ⟨critical_min G hc j hj,(cap_near G S j).trans hD⟩,ho,
      fun a ha b hb => private_neighbor G hc a b ha hb,hc.1⟩
  by_cases he : ∃ v ∈ S, (near G S v).card = p+2
  · obtain ⟨v,hv,he⟩ := he
    obtain ⟨f,hf,a,ha,b,hb,hab,e⟩ := h₁ V G S p core v hv he
    have hh' := forced G (v := v) hf (fun c => by rw [insert_erase hv]; exact hc.2 _)
    rw [near_del] at hh'
    have hh'' := he.le.trans hh'
    exact hab ((card_image_iff.mp (card_image_le.antisymm hh'')) ha hb e)
  push Not at he
  obtain ⟨f,hf⟩ := h₂ V G S p core (fun j hj => by
    change p+3 ≤ (near G S j).card
    have := critical_min G hc j hj
    have := he j hj
    omega)
  exact hc.2 f hf

end

end OMA.R_opg_bounding_the_chromatic_number_of_triangle_free_graphs_with_fixed_maximum_degree_R3
