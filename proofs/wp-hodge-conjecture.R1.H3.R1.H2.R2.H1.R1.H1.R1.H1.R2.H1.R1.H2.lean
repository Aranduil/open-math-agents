import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1

/-!
# The first-moment inequality for reversible scalar networks

By @William7743. Subtract the tangent of the angular logarithm at a
radius just below the selected bin. For an edge crossing the support
boundary use the tangent at the exterior endpoint. Integration by
parts then applies with no boundary loss, including atoms on the bin
boundary. The error estimate allows the test to be only approximately
subharmonic.
-/

namespace Upper10Angular
open scoped BigOperators

variable {N : ℕ}

/-- Discrete integration by parts with symmetric coefficients. -/
lemma switch_flow (A : Fin N → Fin N → ℝ) (sym : ∀ i j, A i j = A j i)
    (p q : Fin N → ℝ) :
    ∑ j, p j * (∑ y, A j y * (q y - q j)) =
      ∑ j, q j * (∑ y, A j y * (p y - p j)) := by
  simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [sym y j]
    ring
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring

lemma log_tangent {a y : ℝ} (ha : a < 1) (hy : y < 1) :
    0 ≤ a - y + (1-a) * (Real.log (1-a) - Real.log (1-y)) := by
  have u := sub_pos.mpr ha
  have v := sub_pos.mpr hy
  have b := Real.log_le_sub_one_of_pos (div_pos v u)
  rw [Real.log_div v.ne' u.ne'] at b
  have t := mul_le_mul_of_nonneg_right b u.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ u.ne'] at t
  linarith

lemma log_cut {a x y : ℝ} (ha : a < 1) (hx : x < 1) (hy : y < 1) :
    let q := fun z => if z < a then a - z +
        (1-a) * (Real.log (1-a) - Real.log (1-z)) else 0
    q y - q x ≤ -(y-x) + (1-max x a) * (Real.log (1-x) - Real.log (1-y)) := by
  dsimp only
  by_cases h : x < a
  · rw [if_pos h, max_eq_right h.le]
    have p := log_tangent ha hy
    split_ifs <;> linarith
  · rw [if_neg h, max_eq_left (le_of_not_gt h)]
    split_ifs with l
    · have u := Real.log_le_log (sub_pos.mpr ha) (sub_le_sub_left l.le 1)
      have v := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr u)
      linarith [log_tangent hx ha]
    · linarith [log_tangent hx hy]

lemma log_limits {a x : ℝ} (ha : a < 1) (px : 0 ≤ x) :
    let q := if x < a then a - x +
        (1-a) * (Real.log (1-a) - Real.log (1-x)) else 0
    0 ≤ q ∧ q ≤ 1 := by
  dsimp only
  split_ifs with h
  · have u := Real.log_le_log (sub_pos.mpr ha) (sub_le_sub_left h.le 1)
    have t := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ha.le) (sub_nonpos.mpr u)
    exact ⟨log_tangent ha (h.trans ha), by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma log_row {a k e : ℝ} (ha : a ≤ 1/2) (pe : 0 ≤ e) (se : e ≤ 1/4)
    (s w r : Fin N → ℝ) (A : Fin N → Fin N → ℝ) (j : Fin N)
    (hj : s j ≤ 1/2) (pj : 0 ≤ s j) (pr : 0 ≤ r j)
    (pa : ∀ y, 0 ≤ A j y)
    (near : ∀ y, A j y ≠ 0 → s y - s j ≤ e)
    (lower : (k - (k+1)*s j) * w j - e*r j ≤ (∑ y, A j y * (s y - s j)))
    (drift : (∑ y, A j y * (Real.log (1-s j) - Real.log (1-s y))) ≤
      k*w j + e*r j) :
    let q := fun y => if s y < a then a - s y +
        (1-a) * (Real.log (1-a) - Real.log (1-s y)) else 0
    (∑ y, A j y * (q y - q j)) ≤
      ((k+1)*s j - k * max (s j) a) * w j + 2*e*r j := by
  intro q
  let t := max (s j) a
  have bt : t ≤ 1/2 := max_le hj ha
  have pt : 0 ≤ t := pj.trans (le_max_left _ _)
  have step : (∑ y, A j y * (q y - q j)) ≤
      -(∑ y, A j y * (s y - s j)) +
      (1-t) * (∑ y, A j y * (Real.log (1-s j) - Real.log (1-s y))) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases z : A j y = 0
    · simp [z]
    have sy : s y < 1 := by linarith [near y z]
    have aux := log_cut (a:=a) (x:=s j) (y:=s y) (by linarith) (by linarith) sy
    apply (mul_le_mul_of_nonneg_left aux (pa y)).trans
    dsimp only [t]
    exact le_of_eq (by ring)
  have b := mul_le_mul_of_nonneg_left drift (show 0 ≤ 1-t by linarith)
  refine step.trans ((add_le_add (neg_le_neg lower) b).trans ?_)
  change _ ≤ ((k+1)*s j - k*t) * w j + 2*e*r j
  linarith [mul_nonneg (mul_nonneg pt pe) pr]

lemma log_scale {k m e x a b h w r v : ℝ}
    (pk : 0 ≤ k) (pm : 0 < m) (pe : 0 ≤ e) (pw : 0 ≤ w) (wr : w ≤ r)
    (cut : m*a = b - m*e) (round : m*x ≤ h)
    (row : v ≤ ((k+1)*x - k * max x a) * w + 2*e*r) :
    m*v ≤ ((k+1)*h - k*b) * w + m*(k+2)*e*r := by
  have low : b - m*e ≤ m * max x a :=
    cut ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) pm.le
  have u := mul_le_mul_of_nonneg_left low (mul_nonneg pk pw)
  have z := mul_le_mul_of_nonneg_left round (show 0 ≤ (k+1)*w by positivity)
  have bnd := mul_le_mul_of_nonneg_left wr (show 0 ≤ m*k*e by positivity)
  linarith only [u,z,bnd,mul_le_mul_of_nonneg_left row pm.le]

lemma outside_row {m e a b : ℝ} (pm : 0 < m) (cut : m*a = b-m*e) (pe : 0 ≤ e)
    (ha : a ≤ 1/2) (s : Fin N → ℝ) (A : Fin N → Fin N → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (near : ∀ i j, A i j ≠ 0 → s i ≤ 1/2 → s j - s i ≤ e)
    (j : Fin N) (far : b ≤ m * s j) :
    let q := fun y => if s y < a then a - s y +
        (1-a) * (Real.log (1-a) - Real.log (1-s y)) else 0
    (∑ y, A j y * (q y - q j)) = 0 := by
  intro q
  have ob : a+e ≤ s j := by
    apply le_of_mul_le_mul_left _ pm
    rw [mul_add, cut]
    linarith
  have z : q j = 0 := if_neg (by linarith)
  apply Finset.sum_eq_zero
  intro y _
  by_cases hy : A j y = 0
  · simp [hy]
  have out : ¬ s y < a := by
    intro t
    have hh : A y j ≠ 0 := by rwa [sym y j]
    linarith [near y j hh (t.le.trans ha)]
  have u : q y = 0 := if_neg out
  simp [u,z]

lemma budget_step {p w r k m e b h B v : ℝ}
    (pp : 0 ≤ p) (bp : p ≤ B) (pr : 0 ≤ r) (pk : 0 ≤ k)
    (pm : 0 < m) (pe : 0 ≤ e)
    (row : m * v ≤ ((k+1)*h - k*b) * w + m*(k+2)*e*r) :
    w * p * (k*b - (k+1)*h) + m * (p*v) ≤ m*(k+2)*B*e*r := by
  have one := mul_le_mul_of_nonneg_left row pp
  have two := mul_le_mul_of_nonneg_left bp
    (show 0 ≤ m*(k+2)*e*r by positivity)
  linarith

lemma integrate_budget {m k B e : ℝ} (pm : 0 < m) (pk : 0 ≤ k)
    (bB : 1 ≤ B) (pe : 0 ≤ e)
    (s w p q cost : Fin N → ℝ) (A : Fin N → Fin N → ℝ)
    (sym : ∀ j y, A j y = A y j)
    (pw : ∀ j, 0 ≤ w j) (total : (∑ j, w j) ≤ 1)
    (test : ∀ j, s j ≤ 1/2 → -e * w j ≤ ∑ y, A j y * (p y - p j))
    (unit : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (off : ∀ j, 1/2 < s j → q j = 0)
    (each : ∀ j, cost j + m * (p j * ∑ y, A j y * (q y - q j)) ≤
      m * (k+2) * B * e * w j) :
    (∑ j, cost j) ≤ m * ((k+2)*B+1) * e := by
  have high : (∑ j, cost j) + m * (∑ j, p j * ∑ y, A j y * (q y - q j)) ≤
      m * (k+2) * B * e * ∑ j, w j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => each j)
  rw [switch_flow A sym p q] at high
  have low : -e * (∑ j, w j) ≤ ∑ j, q j * ∑ y, A j y * (p y - p j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h : -e * w j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pe) (pw j)
    by_cases cut : s j ≤ 1/2
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (test j cut) (unit j).1)
      simpa using mul_le_mul_of_nonpos_right (unit j).2 h
    · rwa [off j (not_le.mp cut), zero_mul]
  have nonneg : 0 ≤ B := by linarith
  calc
    _ ≤ m * ((k+2)*B+1) * e * ∑ j, w j := by
      linarith only [high, mul_le_mul_of_nonneg_left low pm.le]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) total

end Upper10Angular

open Upper10Angular

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro N l k m B e pk hm radius hB pe se s w r p h A ps pw wr total pp bp round bin
    pa sym near lower drift test
  have pr (j : Fin N) : 0 ≤ r j := (pw j).trans (wr j)
  let a := (l:ℝ) / m - e
  have pm : 0 < m := by linarith
  have cut : m * a = (l:ℝ) - m*e := by
    dsimp only [a]
    rw [mul_sub, mul_div_cancel₀ _ pm.ne']
  have ba : a ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ pm
    rw [cut]
    linarith [mul_nonneg pm.le pe]
  let q := fun y => if s y < a then a - s y +
        (1-a) * (Real.log (1-a) - Real.log (1-s y)) else 0
  let cost := fun j => if h j ≤ l then w j * p j * (k*l - (k+1)*h j) else 0
  have unit (j : Fin N) : 0 ≤ q j ∧ q j ≤ 1 := log_limits (by linarith) (ps j)
  have off (j : Fin N) (t : 1/2 < s j) : q j = 0 := if_neg (by linarith)
  refine integrate_budget pm pk hB pe s r p q cost A sym pr total test unit off ?_
  intro j
  dsimp only [cost]
  by_cases hj : h j ≤ l
  · rw [if_pos hj]
    have close : s j ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ pm
      linarith [(bin j).mp hj]
    apply budget_step (pp j) (bp j close) (pr j) pk pm pe
    have row := log_row ba pe se s w r A j close (ps j) (pr j) (pa j)
      (fun y h => near j y h close) (lower j close) (drift j close)
    exact log_scale pk pm pe (pw j) (wr j) cut (round j) row
  · have far : (l:ℝ) ≤ m * s j := le_of_not_gt (mt (bin j).mpr hj)
    have z : (∑ y, A j y * (q y - q j)) = 0 :=
      outside_row pm cut pe ba s A sym near j far
    rw [if_neg hj, z, mul_zero, mul_zero, add_zero]
    have : 0 ≤ B := by linarith
    have := pr j
    positivity
