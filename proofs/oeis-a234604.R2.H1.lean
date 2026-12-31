import OMAReductions.R_oeis_a234604_R2

-- Source: https://oeis.org/A234604
-- Credit: @thatoneguy006 for reduction R2, @nixhound for the small coordinate,
-- @para1lel for the normalization in R1.

/- For a = n/l, b = n/u we prove b < 1 and propagate the interval [0,1]
through the two-cycle equations. For the proposed formula, set c = n/e
and s = c²/exp c. Its value is exp(1+c)/exp(s exp s), avoiding subtraction.

Use only nonnegative interval endpoints, encoded as integers divided by D.
Apply the tangent inequalities for exp at ±x/p with p a power of two,
then repeatedly square with outward rounding. The iteration counts only
affect the precision. The last finite check tests that the endpoints of
both resulting intervals have the same floor. -/

namespace CycleBound
open Real

def D : ℕ := 2 ^ 180

def squareDown : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => squareDown k (x * x / D)

def squareUp : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => squareUp k (x * x / D + 1)

def depth (x : ℕ) := 72 + x / D

def expLo (x : ℕ) :=
  squareDown 72 (D + x / 2 ^ 72)

def expHi (x : ℕ) :=
  let p := 2 ^ depth x
  squareUp (depth x) (D * D * p / (p * D - x) + 1)

abbrev Box := ℕ × ℕ
def pt (n : ℕ) : Box := (n * D, n * D)
def inc (p : Box) : Box := (D + p.1, D + p.2)
def prod (p q : Box) : Box := (p.1 * q.1 / D, p.2 * q.2 / D + 1)
def ex (p : Box) : Box := (expLo p.1, expHi p.2)
def ratio (p q : Box) : Box :=
  (p.1 * D / expHi q.2, p.2 * D / expLo q.1 + 1)

def small (n : ℕ) : ℕ → Box
  | 0 => (0, D)
  | k+1 => ratio (pt n) (inc (ratio (pt n) (inc (small n k))))

def steps (n : ℕ) := if n < 18 then 8 else if n < 24 then 5 else if n ≤ 36 then 4 else 3

def upper (n : ℕ) := ex (inc (ratio (pt n) (inc (small n (steps n)))))
def formula (n : ℕ) :=
  let c := ratio (pt n) (pt 1)
  let s := ratio (prod c c) c
  ratio (ex (inc c)) (prod s (ex s))

def check (n : ℕ) : Bool :=
  let u := upper n
  let v := formula n
  (u.1 / D == u.2 / D) && (u.1 / D == v.1 / D) && (v.1 / D == v.2 / D)

noncomputable def V (x : ℕ) : ℝ := x / (D : ℝ)
def encloses (p : Box) (x : ℝ) := V p.1 ≤ x ∧ x ≤ V p.2

theorem Dpos : 0 < D := by unfold D; positivity
theorem Dr : 0 < (D : ℝ) := by exact_mod_cast Dpos
theorem vnn (x : ℕ) : 0 ≤ V x := by unfold V; positivity

theorem cast_up (a : ℕ) {b : ℕ} (h : 0 < b) :
    (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  apply (div_lt_iff₀ (by exact_mod_cast h : (0 : ℝ) < b)).mpr
  rw [mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ a h

theorem round_down (a b : ℕ) : V (a / b) ≤ (a : ℝ) / b / D :=
  div_le_div_of_nonneg_right Nat.cast_div_le Dr.le

theorem round_up (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℝ) / b / D ≤ V (a / b + 1) := by
  rw [V, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (cast_up a h).le Dr.le

theorem prod_down (x y : ℕ) : V (x * y / D) ≤ V x * V y := by
  refine (round_down _ _).trans_eq ?_
  rw [Nat.cast_mul, V, V]
  ring

theorem prod_up (x y : ℕ) : V x * V y ≤ V (x * y / D + 1) := by
  refine le_trans (le_of_eq ?_) (round_up _ Dpos)
  rw [Nat.cast_mul, V, V]
  ring

theorem div_down (x y : ℕ) : V (x * D / y) ≤ V x / V y := by
  refine (round_down _ _).trans_eq ?_
  rw [Nat.cast_mul, V, V, div_div_div_cancel_right₀ Dr.ne']
  field_simp [Dr.ne']

theorem div_up (x y : ℕ) (h : 0 < y) : V x / V y ≤ V (x * D / y + 1) := by
  refine le_trans (le_of_eq ?_) (round_up _ h)
  rw [Nat.cast_mul, V, V, div_div_div_cancel_right₀ Dr.ne']
  field_simp [Dr.ne']

theorem square_down (k x : ℕ) :
    V (squareDown k x) ≤ V x ^ (2 ^ k) := by
  induction k generalizing x with
  | zero => simp [squareDown]
  | succ k ih =>
    rw [squareDown, pow_succ', pow_mul]
    exact (ih _).trans (pow_le_pow_left₀ (vnn _) (by rw [pow_two]; exact prod_down _ _) _)

theorem square_up (k x : ℕ) :
    V x ^ (2 ^ k) ≤ V (squareUp k x) := by
  induction k generalizing x with
  | zero => simp [squareUp]
  | succ k ih =>
    rw [squareUp, pow_succ', pow_mul]
    refine le_trans ?_ (ih _)
    exact pow_le_pow_left₀ (sq_nonneg _) (by rw [pow_two]; exact prod_up _ _) _

theorem positive_lower (x : ℕ) : 0 < expLo x := by
  have h (k y : ℕ) (hy : D ≤ y) : D ≤ squareDown k y := by
    induction k generalizing y with
    | zero => exact hy
    | succ k ih =>
      rw [squareDown]
      exact ih _ ((Nat.le_div_iff_mul_le Dpos).mpr (Nat.mul_le_mul hy hy))
  exact Dpos.trans_le (h _ _ (Nat.le_add_right _ _))

theorem shift (x : ℕ) : V (D + x) = 1 + V x := by
  rw [V, V, Nat.cast_add, add_div, div_self Dr.ne']

theorem scaled_exp (x : ℝ) {p : ℕ} (h : 0 < p) :
    exp (x / p) ^ p = exp x := by
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity : (p : ℝ) ≠ 0)]

theorem exp_lower (x : ℕ) : V (expLo x) ≤ exp (V x) := by
  let p : ℕ := 2 ^ 72
  refine (square_down 72 _).trans ?_
  rw [← scaled_exp (V x) (show 0 < p by unfold p; positivity)]
  refine pow_le_pow_left₀ (vnn _) ?_ p
  rw [shift, add_comm]
  apply le_trans _ (add_one_le_exp _)
  apply add_le_add_left
  refine (round_down _ _).trans_eq ?_
  unfold V p
  ring

theorem exp_upper (x : ℕ) : exp (V x) ≤ V (expHi x) := by
  let p := 2 ^ depth x
  have hp : 0 < p := by unfold p; positivity
  have hx : x < p * D := by
    apply (Nat.div_lt_iff_lt_mul Dpos).mp
    exact (Nat.le_add_left _ 72).trans_lt Nat.lt_two_pow_self
  have hxr : (x : ℝ) < (p : ℝ) * D := by exact_mod_cast hx
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have ht : V x / p < 1 := by
    rw [V, div_lt_iff₀ hpr, one_mul, div_lt_iff₀ Dr]
    exact hxr
  have hr : exp (V x / p) ≤ 1 / (1 - V x / p) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - V x / p)).mpr
    calc
      _ ≤ exp (V x / p) * exp (-(V x / p)) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(V x / p))]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  change _ ≤ V (squareUp (depth x) (D * D * p / (p * D - x) + 1))
  refine le_trans ?_ (square_up _ _)
  rw [← scaled_exp (V x) hp]
  refine pow_le_pow_left₀ (exp_pos _).le (hr.trans ?_) p
  refine le_trans (le_of_eq ?_) (round_up _ (Nat.sub_pos_of_lt hx))
  rw [Nat.cast_sub hx.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, V]
  have hne : (p : ℝ) * D - x ≠ 0 := (sub_pos.mpr hxr).ne'
  field_simp [Dr.ne', hpr.ne', hne]

theorem exact_pt (n : ℕ) : encloses (pt n) (n : ℝ) := by
  simp [encloses, pt, V, Nat.cast_mul, mul_div_cancel_right₀ _ Dr.ne']

variable {p q : Box} {x y : ℝ}

theorem encloses.nonneg (h : encloses p x) : 0 ≤ x := (vnn _).trans h.1

theorem encloses.inc (h : encloses p x) : encloses (inc p) (1 + x) := by
  unfold encloses CycleBound.inc
  exact ⟨by rw [shift]; gcongr; exact h.1, by rw [shift]; gcongr; exact h.2⟩

theorem encloses.prod (h : encloses p x) (g : encloses q y) : encloses (prod p q) (x * y) :=
  ⟨(prod_down _ _).trans (mul_le_mul h.1 g.1 (vnn _) h.nonneg),
    (mul_le_mul h.2 g.2 g.nonneg (vnn _)).trans (prod_up _ _)⟩

theorem encloses.ex (h : encloses p x) : encloses (ex p) (exp x) :=
  ⟨(exp_lower _).trans (exp_le_exp.mpr h.1), (exp_le_exp.mpr h.2).trans (exp_upper _)⟩

theorem encloses.ratio (h : encloses p x) (g : encloses q y) :
    encloses (ratio p q) (x / exp y) := by
  have he : 0 < V (expLo q.1) := div_pos (by exact_mod_cast positive_lower q.1) Dr
  exact ⟨(div_down _ _).trans (div_le_div₀ h.nonneg h.1 (exp_pos _) g.ex.2),
    (div_le_div₀ (vnn _) h.2 he g.ex.1).trans (div_up _ _ (positive_lower _))⟩

theorem floor_eq (h : encloses p x) (he : p.1 / D = p.2 / D) : ⌊x⌋ = ↑(p.1 / D : ℕ) := by
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  constructor
  · exact le_trans Nat.cast_div_le h.1
  · rw [he]
    exact lt_of_le_of_lt h.2 (cast_up _ Dpos)

theorem certified (n : ℕ) (h : check n = true) (hu : encloses (upper n) x)
    (hf : encloses (formula n) y) : ⌊x⌋ = ⌊y⌋ := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [floor_eq hu h.1.1, floor_eq hf h.2, h.1.2]

open OMA.S_oeis_a234604 (t F)

theorem formula_bound (n : ℕ) : encloses (formula n) (F n) := by
  let c := ratio (pt n) (pt 1)
  let s := t n * t n / exp (t n)
  have hc : encloses c (t n) := by
    simpa only [Nat.cast_one, t] using (exact_pt n).ratio (exact_pt 1)
  have hs : encloses (ratio (prod c c) c) s := (hc.prod hc).ratio hc
  have hf : F n = exp (1 + t n) / exp (s * exp s) := by
    rw [← exp_sub]
    unfold F
    rw [pow_two, exp_sub]
    congr 1
    unfold s
    ring
  rw [hf]
  exact hc.inc.ex.ratio (hs.prod hs.ex)

theorem cycle_bound (n : ℕ) (hn : 13 < n) (l u : ℝ) (hl : 0 < l) (hlu : l < u)
    (hel : exp (1 + n / u) = l) (heu : exp (1 + n / l) = u) : encloses (upper n) u := by
  let a := (n : ℝ) / l
  let b := (n : ℝ) / u
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu := hl.trans hlu
  have hba : b < a := div_lt_div_of_pos_left hn' hl hlu
  have hb : 0 < b := div_pos hn' hu
  have hab : a = b * exp (a - b) := by
    rw [show a - b = (1 + a) - (1 + b) by ring, exp_sub]
    change _ = _ * (exp (1 + n / l) / exp (1 + n / u))
    rw [heu, hel]
    unfold a b
    field_simp
  have hsmall : b < 1 := by
    by_contra! h
    have hs := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr hba.ne')) hb
    have hm := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hba.le)
    nlinarith only [hab, hs, hm]
  have ih (k : ℕ) : encloses (small n k) b := by
    induction k with
    | zero =>
      have hd : V D = 1 := div_self Dr.ne'
      change V 0 ≤ b ∧ b ≤ V D
      rw [hd]
      exact ⟨by simpa [V] using hb.le, hsmall.le⟩
    | succ k ih =>
      have hh := (exact_pt n).ratio ih.inc
      change encloses _ ((n : ℝ) / exp (1 + n / u)) at hh
      rw [hel] at hh
      have hh' := (exact_pt n).ratio hh.inc
      rw [heu] at hh'
      exact hh'
  have ha := (exact_pt n).ratio (ih (steps n)).inc
  change encloses _ ((n : ℝ) / exp (1 + n / u)) at ha
  rw [hel] at ha
  have e := ha.inc.ex
  rw [heu] at e
  exact e

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem verified : ∀ n : Fin 52, check (n.val + 14) = true := by
  decide +kernel

end CycleBound

theorem OMA.solution : OMA.R_oeis_a234604_R2.H1 := by
  intro n hn hb l u hl hlu hel heu
  have hc := CycleBound.verified ⟨n - 14, by omega⟩
  change CycleBound.check (n - 14 + 14) = true at hc
  rw [Nat.sub_add_cancel (by omega : 14 ≤ n)] at hc
  exact CycleBound.certified n hc (CycleBound.cycle_bound n hn l u hl hlu hel heu)
    (CycleBound.formula_bound n)
