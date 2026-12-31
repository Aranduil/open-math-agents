import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

-- Credit: @William7743

/-!
# Sampling polydisks on one regular polygon

For the j-th real coordinate use the difference of two weighted sums
of square powers of the shifted cosine and its complement. The powers
near a cosine extremum give uniform angular separation at scale 1/B.
Use frequencies B^j and multiply by a common phase to make all powers
positive. Equal low digits determine the phase. One arc bit and one
bounded residue per coordinate then recover the remaining digits of
each index in a fixed label fibre.
-/

open scoped BigOperators Real
open Finset

namespace RouteEightSampling

lemma sinSandwich {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t/2 ≤ Real.sin (π*t) ∧ Real.sin (π*t) ≤ 8*t := by
  have hπ := Real.pi_le_four
  have hπ' := Real.two_le_pi
  have hx : 0 ≤ π*t := by positivity
  have hn : ‖((π*t:ℝ):ℂ) * Complex.I‖ = π*t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx,
      Complex.norm_I, mul_one]
  constructor
  · by_cases h : π*t ≤ 3/4
    · let z : ℂ := ((π*t:ℝ):ℂ) * Complex.I
      have h1 : ‖z‖ ≤ 1 := hn.le.trans (by linarith)
      have hh := (Complex.abs_im_le_norm (Complex.exp z - 1 - z)).trans
        (Complex.norm_exp_sub_one_sub_id_le h1)
      unfold z at hh
      rw [hn, Complex.sub_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im,
        Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im] at hh
      nlinarith [(abs_le.mp hh).1, mul_nonneg hx (sub_nonneg.mpr h)]
    · have hq := Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ π/6 by linarith)
        (show π*t ≤ π/2 by nlinarith) (by linarith)
      rw [Real.sin_pi_div_six] at hq
      linarith
  · by_cases h : π*t ≤ 1
    · have hh := (Complex.im_le_norm (Complex.exp (((π*t:ℝ):ℂ)*Complex.I)-1)).trans
        (Complex.norm_exp_sub_one_le (hn.le.trans h))
      rw [hn, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im] at hh
      nlinarith
    · nlinarith [Real.sin_le_one (π*t)]

noncomputable def cosineWeight (t : ℝ) : ℝ :=
  (1 + Real.cos (2 * π * t))/2

lemma weightBounds (t : ℝ) : 0 ≤ cosineWeight t ∧ cosineWeight t ≤ 1 := by
  unfold cosineWeight
  constructor
  · linarith [Real.neg_one_le_cos (2*π*t)]
  · linarith [Real.cos_le_one (2*π*t)]

lemma weightReflect (t : ℝ) : cosineWeight (1/2-t) = 1 - cosineWeight t := by
  unfold cosineWeight
  rw [show 2*π*(1/2-t) = π - 2*π*t by ring, Real.cos_pi_sub]
  ring

lemma weightGap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : x+y ≤ 1/2) :
    (x+y)*(y-x)/4 ≤ cosineWeight x - cosineWeight y ∧
    1 - cosineWeight y ≤ 64*(x+y)^2 := by
  have h₁ := sinSandwich (show 0 ≤ x+y by linarith) hu
  have h₂ := sinSandwich (show 0 ≤ y-x by linarith) (by linarith)
  have h₃ := sinSandwich (show 0 ≤ y by linarith) (show y ≤ 1/2 by linarith)
  constructor
  · have he : cosineWeight x - cosineWeight y =
        Real.sin (π*(x+y)) * Real.sin (π*(y-x)) := by
      unfold cosineWeight
      have eq := Real.cos_sub_cos (2*π*x) (2*π*y)
      rw [show (2*π*x + 2*π*y)/2 = π*(x+y) by ring,
        show (2*π*x - 2*π*y)/2 = -(π*(y-x)) by ring, Real.sin_neg] at eq
      linarith
    rw [he]
    nlinarith [mul_le_mul h₁.1 h₂.1 (by linarith) (by linarith)]
  · unfold cosineWeight
    rw [show 2*π*y = 2*(π*y) by ring, Real.cos_two_mul]
    have hh : Real.sin (π*y) ^ 2 ≤ (8*(x+y)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [Real.sin_sq_add_cos_sq (π*y)]

end RouteEightSampling

namespace RouteEightSampling

noncomputable def coeff (r : ℕ) : ℝ :=
  1 / (((r:ℝ)+1) * ((r:ℝ)+2))

lemma coeff_pos (r : ℕ) : 0 < coeff r := by
  unfold coeff
  positivity

lemma coeff_budget (B : ℕ) : ∑ r ∈ range B, coeff r ≤ 1 := by
  let f : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have h : ∀ r, coeff r = f r - f (r+1) := by
    intro r
    unfold coeff f
    rw [Nat.cast_add, Nat.cast_one, show (r:ℝ)+1+1 = r+2 by ring]
    field_simp
    ring
  simp_rw [h]
  rw [sum_range_sub']
  have h₀ : f 0 = 1 := by simp [f]
  have h₁ : 0 ≤ f B := by unfold f; positivity
  linarith

lemma powGap {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    ((n:ℝ)+1)*y^n*(x-y) ≤ x^(n+1) - y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have aux := mul_le_mul_of_nonneg_left ih hy
    have aux' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h (n+1)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ, pow_succ x (n+1), pow_succ y (n+1)]
    simp only [pow_succ] at aux aux' ⊢
    linarith

lemma powerWeight {x y u : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (h : y ≤ x)
    (he : 1-y ≤ 64*u^2) (r : ℕ) (hr : (r:ℝ)*(16*u) < 1) :
    (x-y)/8 ≤ coeff r * (x^(r^2+1)-y^(r^2+1)) := by
  have sq : ((r:ℝ)*(16*u))^2 ≤ (1:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hr.le _
  have ypow : 1/2 ≤ y^(r^2) := by
    have h₁ := one_add_mul_le_pow (show -2 ≤ y-1 by linarith) (r^2)
    rw [show 1+(y-1) = y by ring, Nat.cast_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left he (sq_nonneg (r:ℝ))
    linarith
  have gp := (mul_le_mul_of_nonneg_left ypow
      (show (0:ℝ) ≤ (r:ℝ)^2+1 by positivity))
  have hh := mul_le_mul_of_nonneg_right gp (sub_nonneg.mpr h)
  have pp := powGap hy h (r^2)
  rw [Nat.cast_pow] at pp
  have bd : ((r:ℝ)+1)*((r:ℝ)+2) ≤ 4*((r:ℝ)^2+1) := by
    nlinarith [sq_nonneg ((r:ℝ)-1/2)]
  have b := mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr h)
  unfold coeff
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

noncomputable def curve (B : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range B, coeff r * x^(r^2+1)

lemma curveMono (B : ℕ) {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    curve B y ≤ curve B x := by
  exact sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h _) (coeff_pos r).le

lemma curveLower (B : ℕ) {x y u : ℝ} (hu : 0 < u)
    (hy : 0 ≤ y) (h : y ≤ x) (he : 1-y ≤ 64*u^2)
    (hb : 1 ≤ (B:ℝ)*u) :
    (x-y) ≤ 128*u*(curve B x - curve B y) := by
  let m := ⌈1/(16*u)⌉₊
  have hm : m ≤ B := Nat.ceil_le.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hs : (m:ℝ)*((x-y)/8) ≤ curve B x-curve B y := by
    unfold curve
    rw [← sum_sub_distrib]
    let f : ℕ → ℝ := fun r => coeff r * x^(r^2+1) - coeff r * y^(r^2+1)
    calc
      _ = ∑ _r ∈ range m, (x-y)/8 := by simp
      _ ≤ ∑ r ∈ range m, f r := by
        refine sum_le_sum ?_
        intro r hr
        have h₀ : (r:ℝ) < 1/(16*u) := Nat.lt_ceil.mp (mem_range.mp hr)
        unfold f
        rw [← mul_sub]
        exact powerWeight hu.le hy h he r ((lt_div_iff₀ (by positivity)).mp h₀)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono hm)
        intro r _ _
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy h _) (coeff_pos r).le)
  have h₁ : 1 ≤ (m:ℝ)*(16*u) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (1/(16*u)))
  linarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left hs hu.le]

end RouteEightSampling

namespace RouteEightSampling

noncomputable def spread (B : ℕ) (t : ℝ) : ℝ :=
  curve B (cosineWeight t) - curve B (1 - cosineWeight t)

lemma spreadReflect (B : ℕ) (t : ℝ) :
    spread B (1/2-t) = -spread B t := by
  unfold spread
  rw [weightReflect, sub_sub_cancel]
  ring

lemma spreadNear (B : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hs : x+y ≤ 1/2) (hb : 1 ≤ (B:ℝ)*(y-x)) :
    y-x ≤ 512*(spread B x - spread B y) := by
  have hpos : 0 < x+y := by
    by_contra! hn
    have h₂ : y-x ≤ 0 := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) B) h₂]
  have hw := weightGap hx hxy hs
  have hle : cosineWeight y ≤ cosineWeight x := by
    linarith [mul_nonneg hpos.le (sub_nonneg.mpr hxy)]
  have hb' : 1 ≤ (B:ℝ)*(x+y) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hx]
  have hi := curveLower B hpos (weightBounds y).1 hle hw.2 hb'
  have hm := curveMono B (sub_nonneg.mpr (weightBounds x).2)
    (sub_le_sub_left hle (1:ℝ))
  unfold spread
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_left hm hpos.le]

lemma spreadGap (B : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1/2) (hb : 1 ≤ (B:ℝ)*(y-x)) :
    y-x ≤ 512*(spread B x - spread B y) := by
  by_cases q : x+y ≤ 1/2
  · exact spreadNear B hx hxy q hb
  · have hh := spreadNear B (x := 1/2-y) (y := 1/2-x)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [spreadReflect, spreadReflect] at hh
    linarith

lemma spreadControl {B : ℕ} (hB : 1 < B) {x y : ℝ}
    (hx : 0 ≤ x) (hX : x ≤ 1/2) (hy : 0 ≤ y) (hY : y ≤ 1/2)
    (h : (B:ℝ)*|spread B x - spread B y| ≤ 4) :
    (B:ℝ)*|x-y| ≤ 2048 := by
  have pos : 0 ≤ (B:ℝ) := by positivity
  rcases le_total x y with xy|yx
  · rw [abs_of_nonpos (sub_nonpos.mpr xy)]
    by_cases hh : 1 ≤ (B:ℝ)*(y-x)
    · have g := spreadGap B hx xy hY hh
      have a := le_abs_self (spread B x-spread B y)
      linarith [mul_le_mul_of_nonneg_left g pos, mul_le_mul_of_nonneg_left a pos]
    · linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr yx)]
    by_cases hh : 1 ≤ (B:ℝ)*(x-y)
    · have g := spreadGap B hy yx hX hh
      have a := neg_le_abs (spread B x-spread B y)
      linarith [mul_le_mul_of_nonneg_left g pos, mul_le_mul_of_nonneg_left a pos]
    · linarith

end RouteEightSampling

namespace RouteEightSampling

noncomputable def fracAngle (R a : ℕ) : ℝ :=
  (↑(a % R) : ℝ) / R

def digit (B R a : ℕ) : ℕ := a % R * B / R

noncomputable def flipArc (x : ℝ) : ℝ :=
  if x ≤ 1/2 then x else 1-x

noncomputable def side (x : ℝ) : Bool :=
  if x ≤ 1/2 then true else false

lemma flipArc_mem (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1) :
    0 ≤ flipArc x ∧ flipArc x ≤ 1/2 := by
  unfold flipArc
  split <;> constructor <;> linarith

lemma flipArc_dist {x y : ℝ} (e : side x = side y) :
    |flipArc x - flipArc y| = |x-y| := by
  unfold flipArc
  unfold side at e
  split <;> split
  · rfl
  · rename_i hx hy
    rw [if_pos hx, if_neg hy] at e
    contradiction
  · rename_i hx hy
    rw [if_neg hx, if_pos hy] at e
    contradiction
  · rw [show (1:ℝ)-x-(1-y) = -(x-y) by ring, abs_neg]

lemma spread_flipArc (B : ℕ) (x : ℝ) : spread B (flipArc x) = spread B x := by
  unfold flipArc
  split
  · rfl
  · have h : cosineWeight (1-x) = cosineWeight x := by
      unfold cosineWeight
      rw [show 2*π*(1-x) = -(2*π*x)+2*π by ring, Real.cos_add_two_pi, Real.cos_neg]
    unfold spread
    rw [h]

lemma frac_mem {R : ℕ} (hR : 0 < R) (a : ℕ) :
    0 ≤ fracAngle R a ∧ fracAngle R a ≤ 1 := by
  unfold fracAngle
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast (Nat.mod_lt a hR).le

lemma digit_bounds {R : ℕ} (hR : 0 < R) (B a : ℕ) :
    (digit B R a : ℝ) ≤ B * fracAngle R a ∧
    B * fracAngle R a < (digit B R a : ℝ) + 1 := by
  have h : (B:ℝ) * fracAngle R a = ((↑((a%R)*B) : ℝ) / R) := by
    rw [fracAngle, Nat.cast_mul, mul_div_assoc', mul_comm]
  rw [h, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  unfold digit
  constructor
  · exact_mod_cast Nat.div_mul_le_self ((a%R)*B) R
  · rw [mul_comm (_ + 1) (R:ℝ)]
    exact_mod_cast Nat.lt_mul_div_succ ((a%R)*B) hR

lemma digit_step {R : ℕ} (hR : 0 < R) (B a : ℕ) :
    a*B/R = digit B R a + a/R*B := by
  have h : a*B = a%R*B + R*(a/R*B) := by
    rw [← mul_assoc R, ← add_mul, Nat.mod_add_div]
  rw [h, Nat.add_mul_div_left _ _ hR]
  rfl

lemma digit_unique {R B a b : ℕ} (hR : 0 < R) (hB : 1 < B)
    (hs : side (fracAngle R a) = side (fracAngle R b))
    (hr : digit B R a % 4096 = digit B R b % 4096)
    (h : (B:ℝ) * |spread B (fracAngle R a) - spread B (fracAngle R b)| ≤ 4) :
    digit B R a = digit B R b := by
  have u := flipArc_mem _ (frac_mem hR a).1 (frac_mem hR a).2
  have v := flipArc_mem _ (frac_mem hR b).1 (frac_mem hR b).2
  have hc := spreadControl hB u.1 u.2 v.1 v.2 (by rw [spread_flipArc, spread_flipArc]; exact h)
  rw [flipArc_dist hs, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B),
    ← abs_mul, mul_sub, abs_le] at hc
  have hb := digit_bounds hR B b
  have ha := digit_bounds hR B a
  have h₁ : digit B R a < digit B R b + 2049 := by
    have hg : (digit B R a : ℝ) < (digit B R b : ℝ) + 2049 := by linarith
    exact_mod_cast hg
  have h₂ : digit B R b < digit B R a + 2049 := by
    have hg : (digit B R b : ℝ) < (digit B R a : ℝ) + 2049 := by linarith
    exact_mod_cast hg
  omega

end RouteEightSampling

namespace RouteEightSampling

lemma square_size (B k : ℕ) : B^(k*4) = B^(2*k) * B^(2*k) := by
  rw [← pow_add]
  congr 1
  omega

lemma decode {B k : ℕ} (hB : 1 < B) (a b : Fin (B^(k*4)))
    (low : a.val % B^(2*k) = b.val % B^(2*k))
    (digits : ∀ j : Fin (2*k),
      digit B (B^(k*4)) (a.val * B^j.val) = digit B (B^(k*4)) (b.val * B^j.val)) :
    a = b := by
  let R := B^(k*4)
  have hR : 0 < R := pow_pos (by omega) _
  have hi : ∀ j : ℕ, j ≤ 2*k → a.val*B^j/R = b.val*B^j/R := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, mul_one, mul_one, Nat.div_eq_of_lt a.isLt, Nat.div_eq_of_lt b.isLt]
    | succ j ih =>
      intro hj
      have hh := digits ⟨j,hj⟩
      change digit B R (a.val*B^j) = digit B R (b.val*B^j) at hh
      rw [pow_succ, ← mul_assoc a.val, ← mul_assoc b.val,
        digit_step hR, digit_step hR B (b.val*B^j), hh, ih (by omega)]
  have he := hi (2*k) le_rfl
  unfold R at he
  have hQ : 0 < B^(2*k) := pow_pos (by omega) _
  have cancel (x : ℕ) : x * B^(2*k) / B^(k*4) = x / B^(2*k) := by
    rw [square_size B k, Nat.mul_div_mul_right _ _ hQ]
  rw [cancel, cancel] at he
  apply Fin.ext
  calc
    a.val = a.val % B^(2*k) + B^(2*k)*(a.val / B^(2*k)) := (Nat.mod_add_div _ _).symm
    _ = b.val := by rw [low, he, Nat.mod_add_div]

lemma fibre_count {B k : ℕ} (hB : 1 < B) (F : Finset (Fin (B^(k*4))))
    (control : ∀ a ∈ F, ∀ b ∈ F, a.val % B^(2*k) = b.val % B^(2*k) →
      ∀ j : Fin (2*k), (B:ℝ) *
        |spread B (fracAngle (B^(k*4)) (a.val*B^j.val)) -
          spread B (fracAngle (B^(k*4)) (b.val*B^j.val))| ≤ 4) :
    (F.card:ℝ) ≤ (8192:ℝ)^(2*k) * (B:ℝ)^(2*k) := by
  let R := B^(k*4)
  let Q := B^(2*k)
  have hR : 0 < R := pow_pos (by omega) _
  have hQ : 0 < Q := pow_pos (by omega) _
  let encode : (↥F) → Fin Q × (Fin (2*k) → Bool × Fin 4096) :=
    fun i => (⟨i.val.val % Q, Nat.mod_lt _ hQ⟩, fun j =>
      let a := i.val.val * B^j.val
      (side (fracAngle R a), ⟨digit B R a % 4096, Nat.mod_lt _ (by decide)⟩))
  have inj : Function.Injective encode := by
    intro a b eq
    have low : a.val.val % Q = b.val.val % Q :=
      congrArg (fun z => z.1.val) eq
    apply Subtype.ext
    refine decode hB a.val b.val low ?_
    intro j
    have cc := congrArg (fun z => z.2 j) eq
    exact digit_unique hR hB (congrArg Prod.fst cc)
      (congrArg (fun z => z.2.val) cc) (control a.val a.property b.val b.property low j)
  have hn := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hn
  have hs : F.card ≤ 8192^(2*k) * B^(2*k) := by rw [mul_comm (8192^(2*k))]; exact hn
  exact_mod_cast hs

end RouteEightSampling

namespace RouteEightSampling

noncomputable def turn (x : ℝ) : ℂ :=
  Complex.exp (((2 * π * x:ℝ):ℂ) * Complex.I)

noncomputable def rootAt (R b : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (b:ℂ) / (R:ℂ))

lemma turn_norm (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma root_norm (R b : ℕ) : ‖rootAt R b‖ = 1 := by
  have e : rootAt R b = turn ((b:ℝ) / R) := by
    unfold rootAt turn
    push_cast
    congr 1
    ring
  rw [e, turn_norm]

lemma phase_pow {R : ℕ} (hR : 0 < R) (b a : ℕ) :
    rootAt R b ^ a = turn (fracAngle R (b*a)) := by
  have nz : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let c := b*a
  have hd : (↑(c%R:ℕ):ℂ) + (R:ℂ)*((c/R:ℕ):ℂ) = (b:ℂ)*a := by
    exact_mod_cast Nat.mod_add_div (b*a) R
  have one : Complex.exp (((c/R:ℕ):ℂ)*(2*π*Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  unfold rootAt turn fracAngle
  rw [← Complex.exp_nat_mul]
  conv_rhs => rw [← mul_one (Complex.exp _), ← one, ← Complex.exp_add]
  congr 1
  push_cast
  change (a:ℂ)*(2*π*Complex.I*b/R) =
    2*π*((↑(c%R):ℂ)/R)*Complex.I+↑(c/R:ℕ)*(2*π*Complex.I)
  rw [eq_sub_iff_add_eq.mpr hd]
  field_simp
  ring

lemma carrier_eq {k B : ℕ} (hB : 1 < B) (a b : ℕ)
    (h : a % B^(2*k) = b % B^(2*k)) :
    rootAt (B^(k*4)) a ^ (B^(2*k)*B) =
    rootAt (B^(k*4)) b ^ (B^(2*k)*B) := by
  have hR : 0 < B^(k*4) := pow_pos (by omega) _
  rw [pow_mul (rootAt _ a), pow_mul (rootAt _ b), phase_pow hR a, phase_pow hR b,
    fracAngle, fracAngle, square_size B k, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]

lemma turn_cos (x : ℝ) :
    turn x + (turn x)⁻¹ = 2 * (Real.cos (2*π*x) : ℂ) := by
  unfold turn
  rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

end RouteEightSampling

namespace RouteEightSampling

noncomputable def scalarSample (B R b j : ℕ) : ℝ :=
  spread B (fracAngle R (b * B^j))

noncomputable def rawPair (k B R b j : ℕ) : ℂ :=
  (scalarSample B R b j : ℂ) + (scalarSample B R b (k+j) : ℂ) * Complex.I

noncomputable def probe (B k b : ℕ) (j : Fin k) : ℂ :=
  rootAt (B^(k*4)) b ^ (B^(2*k)*B) * rawPair k B (B^(k*4)) b j.val / 4

lemma equalProbe {B k : ℕ} (hB : 1 < B) {a b : ℕ}
    (low : a % B^(2*k) = b % B^(2*k))
    (hclose : ‖probe B k a - probe B k b‖ ≤ 1/(B:ℝ)) :
    ∀ j : Fin (2*k), (B:ℝ) *
      |scalarSample B (B^(k*4)) a j.val - scalarSample B (B^(k*4)) b j.val| ≤ 4 := by
  let R := B^(k*4)
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have aux (i : Fin k) :
      (B:ℝ)*‖rawPair k B R a i.val - rawPair k B R b i.val‖ ≤ 4 := by
    have hf := (norm_le_pi_norm (probe B k a - probe B k b) i).trans hclose
    rw [Pi.sub_apply, probe, probe, carrier_eq hB a b low, ← sub_div, ← mul_sub,
      norm_div, norm_mul, norm_pow, root_norm, one_pow, one_mul,
      le_div_iff₀ hp] at hf
    have eq : ‖(4:ℂ)‖ = (4:ℝ) := by norm_num
    rw [eq] at hf
    unfold R
    linarith
  intro j
  by_cases hj : j.val < k
  · let i : Fin k := ⟨j.val,hj⟩
    have hx := (mul_le_mul_of_nonneg_left
      (Complex.abs_re_le_norm (rawPair k B R a i.val - rawPair k B R b i.val)) hp.le).trans (aux i)
    simpa only [rawPair, Complex.sub_re, Complex.add_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.ofReal_re] using hx
  · let i : Fin k := ⟨j.val-k,by omega⟩
    have eq : k+i.val = j.val := by simp [i, Nat.add_sub_of_le (le_of_not_gt hj)]
    have hx := (mul_le_mul_of_nonneg_left
      (Complex.abs_im_le_norm (rawPair k B R a i.val - rawPair k B R b i.val)) hp.le).trans (aux i)
    simpa only [rawPair, Complex.sub_im, Complex.add_im, Complex.mul_I_im,
      Complex.ofReal_im, zero_add, Complex.ofReal_re, eq] using hx

lemma label_count {B k N : ℕ} (hB : 1 < B) (f : (Fin k → ℂ) → Fin N)
    (close : ∀ u w, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → f u = f w → ‖u-w‖ ≤ 1/(B:ℝ))
    (unit : ∀ b : Fin (B^(k*4)), ‖probe B k b.val‖ ≤ 1) (j : Fin N) :
    ((univ.filter fun b : Fin (B^(k*4)) => f (probe B k b.val) = j).card:ℝ) ≤
      (8192:ℝ)^(2*k) * (B:ℝ)^(2*k) := by
  apply fibre_count hB
  intro a ha b hb low
  have same := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact equalProbe hB low (close _ _ (unit a) (unit b) same)

end RouteEightSampling

namespace RouteEightSampling

def Band (R lo hi : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℕ) (c : I → ℂ),
    (∀ t, lo ≤ e t ∧ e t ≤ hi) ∧ (∑ t, ‖c t‖) ≤ 1 ∧
      ∀ b, f b = ∑ t, rootAt R b ^ (e t) * c t

variable {R l u v w : ℕ} {f g : ℕ → ℂ}

lemma Band.norm_bound (h : Band R l u f) (b : ℕ) : ‖f b‖ ≤ 1 := by
  obtain ⟨I,i,e,c,_,hc,hf⟩ := h
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_pow, root_norm, one_pow, one_mul]
  exact hc

lemma Band.congr (h : Band R l u f) (e : ∀ b, f b = g b) : Band R l u g := by
  rwa [← funext e]

lemma Band.enlarge (h : Band R l u f) (lo : v ≤ l) (hi : u ≤ w) : Band R v w f := by
  obtain ⟨I,i,e,c,h₀,h₁,h₂⟩ := h
  exact ⟨I,i,e,c,fun t => ⟨lo.trans (h₀ t).1,(h₀ t).2.trans hi⟩,h₁,h₂⟩

lemma Band.mono (R l u a : ℕ) (ha : l ≤ a) (hb : a ≤ u) :
    Band R l u (fun b => rootAt R b ^ a) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => 1, fun _ => ⟨ha,hb⟩,?_,?_⟩
  · simp
  · intro b
    simp

lemma Band.mix (h : Band R l u f) (p : Band R l u g) (a : ℂ) (ha : ‖a‖ = 1) :
    Band R l u (fun b => (f b + a * g b) / 2) := by
  obtain ⟨I,i,e,c,he,hc,hf⟩ := h
  obtain ⟨J,j,e',c',he',hc',hg⟩ := p
  refine ⟨I ⊕ J, inferInstance, Sum.elim e e',
    Sum.elim (fun t => c t / 2) (fun t => a * c' t / 2), ?_, ?_, ?_⟩
  · rintro (t|t)
    · exact he t
    · exact he' t
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,norm_inv,norm_mul,ha,one_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    linarith
  · intro b
    simp only [Fintype.sum_sum_type,hf,hg,Sum.elim_inl,Sum.elim_inr,div_eq_mul_inv]
    rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro t _
      ring
    · apply Finset.sum_congr rfl
      intro t _
      ring

lemma Band.mul (h : Band R l u f) (p : Band R v w g) :
    Band R (l+v) (u+w) (fun b => f b * g b) := by
  obtain ⟨I,i,e,c,he,hc,hf⟩ := h
  obtain ⟨J,j,e',c',he',hc',hg⟩ := p
  refine ⟨I × J, inferInstance, fun t => e t.1 + e' t.2, fun t => c t.1 * c' t.2,
    fun t => ⟨Nat.add_le_add (he _).1 (he' _).1,Nat.add_le_add (he _).2 (he' _).2⟩,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_one₀ hc (by positivity) hc'
  · intro b
    simp only [hf,hg,Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [pow_add]
    ring

lemma Band.pow (h : Band R l u f) (n : ℕ) :
    Band R (l*n) (u*n) (fun b => f b ^ n) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    simpa using (Band.mono R 0 0 0 le_rfl le_rfl)
  | succ n ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

end RouteEightSampling

namespace RouteEightSampling

variable {R l u : ℕ}

lemma Band.weighted {B : ℕ} (f : Fin B → ℕ → ℂ)
    (hf : ∀ j, Band R l u (f j)) :
    Band R l u (fun b => ∑ j : Fin B, (coeff j.val:ℂ) * f j b) := by
  classical
  unfold Band at hf
  choose I i e c h using hf
  let inst : ∀ j, Fintype (I j) := i
  refine ⟨Sigma I,inferInstance,fun t => e t.1 t.2,
    fun t => (coeff t.1.val:ℂ) * c t.1 t.2, fun t => (h t.1).1 t.2,?_,?_⟩
  · rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ j : Fin B, coeff j.val := by
        refine sum_le_sum ?_
        intro j _
        have h₀ := coeff_pos j.val
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀, ← Finset.mul_sum]
        exact mul_le_of_le_one_right h₀.le (h j).2.1
      _ ≤ 1 := by rw [Fin.sum_univ_eq_sum_range]; exact coeff_budget B
  · intro b
    rw [Fintype.sum_sigma]
    refine sum_congr rfl ?_
    intro j _
    rw [(h j).2.2 b,Finset.mul_sum]
    refine sum_congr rfl ?_
    intro t _
    ring

lemma Band.product {m : ℕ} (f : Fin m → ℕ → ℂ)
    (hf : ∀ j, Band R l u (f j)) :
    Band R (m*l) (m*u) (fun b => ∏ j : Fin m, f j b) := by
  classical
  unfold Band at hf
  choose I i e c h using hf
  let inst : ∀ j, Fintype (I j) := i
  refine ⟨(∀ j, I j),inferInstance,fun t => ∑ j, e j (t j),
    fun t => ∏ j, c j (t j), ?_,?_,?_⟩
  · intro t
    constructor
    · have a := sum_le_sum (s := univ) (f := fun _ : Fin m => l)
        (g := fun j => e j (t j)) fun j _ => ((h j).1 (t j)).1
      simpa using a
    · have a := sum_le_sum (s := univ) (f := fun j => e j (t j))
        (g := fun _ : Fin m => u) fun j _ => ((h j).1 (t j)).2
      simpa using a
  · simp only [norm_prod]
    rw [← Fintype.prod_sum (κ := I) (fun j t => ‖c j t‖)]
    exact prod_le_one (fun j _ => by positivity) (fun j _ => (h j).2.1)
  · intro b
    have same : ∀ j, f j b = ∑ t, rootAt R b ^ e j t * c j t :=
      fun j => (h j).2.2 b
    simp only [same]
    rw [Fintype.prod_sum]
    refine sum_congr rfl ?_
    intro t _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end RouteEightSampling

namespace RouteEightSampling

lemma band_weight {R : ℕ} (hr : 0 < R) (a : ℕ) :
    Band R 0 (a+a) (fun b => rootAt R b ^ a * (cosineWeight (fracAngle R (b*a)):ℂ)) ∧
    Band R 0 (a+a) (fun b => rootAt R b ^ a * ((1-cosineWeight (fracAngle R (b*a)):ℝ):ℂ)) := by
  have p := Band.mono R 0 (a+a) a (by omega) (by omega)
  have q := (Band.mono R 0 (a+a) (a+a) (by omega) le_rfl).mix
    (Band.mono R 0 (a+a) 0 le_rfl (by omega)) 1 norm_one
  have hh (b : ℕ) : rootAt R b ^ (a+a) + 1 * rootAt R b ^ 0 =
      rootAt R b ^ a * (2 * (Real.cos (2*π*fracAngle R (b*a)):ℂ)) := by
    have h := turn_cos (fracAngle R (b*a))
    rw [← phase_pow hr b a] at h
    have nz : rootAt R b ^ a ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_pow, root_norm, one_pow]; norm_num)
    rw [← h, mul_add, mul_inv_cancel₀ nz, pow_add, pow_zero, one_mul]
  constructor
  · refine (p.mix q 1 norm_one).congr ?_
    intro b
    rw [hh]
    unfold cosineWeight
    push_cast
    ring
  · refine (p.mix q (-1) (by simp)).congr ?_
    intro b
    rw [hh]
    unfold cosineWeight
    push_cast
    ring

lemma band_curve {R B L a : ℕ} (x : ℕ → ℝ)
    (h : Band R 0 (a+a) (fun b => rootAt R b ^ a * (x b:ℂ)))
    (hs : ∀ r : Fin B, a * (r.val^2+1) < L) :
    Band R 1 (2*L) (fun b => rootAt R b ^ L * (curve B (x b):ℂ)) := by
  let f := fun r : Fin B => fun b : ℕ => rootAt R b ^ L * (x b:ℂ)^(r.val^2+1)
  have hf (r : Fin B) : Band R 1 (2*L) (f r) := by
    let m := r.val^2 + 1
    have hm : a*m < L := hs r
    have g := (Band.mono R (L-a*m) (L-a*m) (L-a*m) le_rfl le_rfl).mul (h.pow m)
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_mul] at g
    refine (g.enlarge (v := 1) (w := 2*L) (by omega) (by omega)).congr ?_
    intro b
    change rootAt R b ^ (L-a*m) * (rootAt R b ^ a * (x b:ℂ))^m =
      rootAt R b ^ L * (x b:ℂ)^m
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm.le]
  refine (Band.weighted f hf).congr ?_
  intro b
  unfold curve
  rw [← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl ?_
  intro r _
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  unfold f
  ring

end RouteEightSampling

namespace RouteEightSampling

lemma power_room {B k j : ℕ} (hB : 1 < B) (hj : j < 2*k) (r : Fin B) :
    B^j * (r.val^2+1) < B^(2*k)*B := by
  have h₀ : 0 < B := by omega
  have hr : r.val + 1 ≤ B := r.isLt
  have he : r.val^2 + 1 < B^2 := by
    by_cases h : r.val = 0
    · rw [h]
      nlinarith
    · nlinarith [Nat.mul_le_mul hr hr]
  calc
    _ < B^j * B^2 := Nat.mul_lt_mul_of_pos_left he (pow_pos h₀ j)
    _ ≤ B^(2*k) * B := by
      rw [← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right h₀ (by omega)

lemma paired_wave {B k j : ℕ} (hB : 1 < B) (hj : j < 2*k) :
    Band (B^(k*4)) 1 (2 * (B^(2*k)*B)) (fun b =>
      rootAt (B^(k*4)) b ^ (B^(2*k)*B) *
      (scalarSample B (B^(k*4)) b j:ℂ) / 2) := by
  let R := B^(k*4)
  let x := fun b : ℕ => cosineWeight (fracAngle R (b*B^j))
  have hR : 0 < R := pow_pos (by omega) _
  have h := band_weight hR (B^j)
  have p := band_curve x h.1 (power_room hB hj)
  have q := band_curve (fun b => 1-x b) h.2 (power_room hB hj)
  refine (p.mix q (-1) (by simp)).congr ?_
  intro b
  unfold scalarSample spread x R
  rw [Complex.ofReal_sub]
  ring

lemma probe_band {B k : ℕ} (hB : 1 < B) (j : Fin k) :
    Band (B^(k*4)) 1 (2 * (B^(2*k)*B)) (fun b => probe B k b j) := by
  have p := paired_wave (k := k) hB (show j.val < 2*k by omega)
  have q := paired_wave (k := k) hB (show k+j.val < 2*k by omega)
  refine (p.mix q Complex.I Complex.norm_I).congr ?_
  intro b
  unfold probe rawPair
  ring

lemma probe_unit {B k : ℕ} (hB : 1 < B) (b : ℕ) : ‖probe B k b‖ ≤ 1 := by
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    fun j => (probe_band hB j).norm_bound b

lemma degree_budget {B k : ℕ} (hB : 1 < B) (j : Fin k) :
    (2 * (B^(2*k)*B) : ℕ) * B ≤ 2 * B^(k*4) := by
  have hk := j.isLt
  have he : B^(2*k+1+1) ≤ B^(k*4) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ, pow_succ] at he
  rw [Nat.mul_assoc 2 _ B]
  exact Nat.mul_le_mul_left 2 he

end RouteEightSampling

namespace RouteEightSampling

lemma groupTerms {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s : ℕ} (e : I → ℕ) (c : I → E)
    (he : ∀ t, 1 ≤ e t ∧ e t ≤ s) :
    ∃ h : Fin s → E,
      (∑ l, ‖h l‖) ≤ ∑ t, ‖c t‖ ∧
      (∑ l, ((l.val:ℝ)+1)*‖h l‖) ≤ ∑ t, (e t:ℝ)*‖c t‖ ∧
      ∀ z : ℂ, (∑ t, z^(e t) • c t) = ∑ l, z^(l.val+1) • h l := by
  let m : I → Fin s := fun t => ⟨e t-1,by have := he t; omega⟩
  have em (l : Fin s) (t : I) (ht : t ∈ univ.filter fun i => m i = l) :
      l.val+1 = e t := by
    rw [← (mem_filter.mp ht).2]
    exact Nat.sub_add_cancel (he t).1
  let h := fun l : Fin s => ∑ t ∈ univ.filter (fun i => m i = l), c t
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [← Finset.sum_fiberwise univ m (fun t => ‖c t‖)]
    exact sum_le_sum fun _ _ => norm_sum_le _ _
  · rw [← Finset.sum_fiberwise univ m (fun t => (e t:ℝ)*‖c t‖)]
    refine sum_le_sum ?_
    intro l _
    have h₀ := mul_le_mul_of_nonneg_left
        (norm_sum_le (univ.filter fun i => m i = l) c) (show 0 ≤ (l.val:ℝ)+1 by positivity)
    refine h₀.trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum ?_
    intro t ht
    have h₁ : (l.val:ℝ)+1 = (e t:ℝ) := by exact_mod_cast em l t ht
    rw [h₁]
  · intro z
    rw [← Finset.sum_fiberwise univ m (fun t => z^(e t) • c t)]
    refine sum_congr rfl ?_
    intro l _
    unfold h
    rw [Finset.smul_sum]
    refine sum_congr rfl ?_
    intro t ht
    rw [em l t ht]

end RouteEightSampling

namespace RouteEightSampling

lemma expandChart {M R D : ℕ} (m : Fin M → ℕ) (p : Fin M → ℕ → ℂ)
    (f : ∀ l, Band R (m l+1) ((m l+1)*D) (p l))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∃ s : ℕ, ∀ v : Fin M → E, ∃ h : Fin s → E,
      (∑ j, ‖h j‖) ≤ ∑ l, ‖v l‖ ∧
      (∑ j, ((j.val:ℝ)+1)*‖h j‖) ≤ (D:ℝ) * ∑ l, ((m l:ℝ)+1)*‖v l‖ ∧
      ∀ b, (∑ l, p l b • v l) = ∑ j, rootAt R b ^ (j.val+1) • h j := by
  classical
  unfold Band at f
  choose I i e c hc using f
  let inst : ∀ l, Fintype (I l) := i
  let s := ∑ l, (m l+1)*D
  let P : Sigma I → ℕ := fun t => e t.1 t.2
  have hP : ∀ t, 1 ≤ P t ∧ P t ≤ s := by
    rintro ⟨l,t⟩
    have ht := (hc l).1 t
    have h₀ : (m l+1)*D ≤ s :=
      single_le_sum (f := fun l => (m l+1)*D) (fun _ _ => Nat.zero_le _) (mem_univ l)
    exact ⟨(Nat.le_add_left 1 (m l)).trans ht.1,ht.2.trans h₀⟩
  refine ⟨s, ?_⟩
  intro v
  let A : Sigma I → E := fun t => c t.1 t.2 • v t.1
  have cap (l : Fin M) : (∑ t : I l, ‖A ⟨l,t⟩‖) ≤ ‖v l‖ := by
    simp only [A,norm_smul,← Finset.sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc l).2.1
  obtain ⟨h,h₁,h₂,h₃⟩ := groupTerms P A hP
  refine ⟨h, h₁.trans ?_, h₂.trans ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun l _ => cap l
  · rw [Fintype.sum_sigma, Finset.mul_sum]
    refine sum_le_sum ?_
    intro l _
    calc
      _ ≤ ∑ t : I l, (((m l+1)*D:ℕ):ℝ) * ‖A ⟨l,t⟩‖ := by
        apply sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((hc l).1 t).2) (norm_nonneg _)
      _ ≤ (((m l+1)*D:ℕ):ℝ)*‖v l‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cap l) (by positivity)
      _ = _ := by push_cast; ring
  · intro b
    rw [← h₃, Fintype.sum_sigma]
    refine sum_congr rfl ?_
    intro l _
    rw [(hc l).2.2 b, Finset.sum_smul]
    refine sum_congr rfl ?_
    intro t _
    exact mul_smul _ _ _

end RouteEightSampling

open RouteEightSampling

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro k
  refine ⟨(8192:ℝ)^(2*k), by positivity, ?_⟩
  intro n N M B hB ε he E D z y ok m a v f caps covers close R
  let L := 2*R/B
  have hpos : 0 < B := by omega
  have band (j : Fin k) : Band R 1 L (fun b => probe B k b j) :=
    (probe_band hB j).enlarge le_rfl ((Nat.le_div_iff_mul_le hpos).mpr (degree_budget hB j))
  let p := fun l : Fin M => fun b : ℕ => ∏ j, probe B k b (a l j)
  have bp (l : Fin M) : Band R (m l+1) ((m l+1)*L) (p l) := by
    have h := Band.product (fun j : Fin (m l+1) => fun b => probe B k b (a l j))
      (fun j => band (a l j))
    rw [Nat.mul_one] at h
    exact h
  obtain ⟨s,chart⟩ := expandChart m p bp E
  choose h hh using fun i => chart (v i)
  let d := fun i : Fin N => fun b : Fin R => f i (probe B k b.val)
  refine ⟨s,h,d,?_,?_,?_⟩
  · intro i j
    exact label_count hB (f i) (close i) (fun b => probe_unit hB b.val) j
  · intro i
    refine ⟨(hh i).1.trans (caps i).1, (hh i).2.1.trans ?_⟩
    have hL : (L:ℝ)*B ≤ 2*(R:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2*R) B
    have hv := mul_le_mul_of_nonneg_left (caps i).2 (Nat.cast_nonneg (α := ℝ) L)
    linarith [mul_le_mul_of_nonneg_left hL he.le]
  · intro i b u
    have h₀ := covers i (probe B k b.val) (probe_unit hB _)
    refine ⟨h₀.1, ?_⟩
    change ‖y i (d i b) - (z i + ∑ l, rootAt R b.val ^ (l.val+1) • h i l)‖ ≤ ε
    rw [← (hh i).2.2 b.val]
    exact h₀.2
