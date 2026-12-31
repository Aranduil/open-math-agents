import OMAStatements.S_oeis_a239273_c2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

-- Reduction oeis-a239273-c2.R1 of A239273: Number of domicule tilings of a 2n X 2n square grid.
-- Credit: @minimumnz

namespace OMA.R_oeis_a239273_c2_R1

open OMA.S_oeis_a239273_c2
open Filter
open scoped Topology

/- A local test for the square asymptotic.
The first task only compares integers from five consecutive boards.
The second is a finite certificate from four boards. After evaluating their
counts, every comparison in the certificate is rational. -/

def H1 : Prop :=
  let p := fun i => tilingCount (i+3) * tilingCount (i+1)^3
  let q := fun i => tilingCount i * tilingCount (i+2)^3
  ∀ i : ℕ, 4 ≤ i →
    max (p (i+1)) (q (i+1)) ^ 3 * min (p i) (q i) ≤
    min (p (i+1)) (q (i+1)) ^ 3 * max (p i) (q i)

def H2 : Prop :=
  let a := fun i => (tilingCount i : ℝ)
  let D := fun i => a i * a (i+2) / (a (i+1))^2
  let F := fun i => (D i)^(2*i+1) * (a i / a (i+1))^2
  let C := fun i => a i ^ 2 * (F i)^i / (D i)^(i^2)
  ∃ k : ℕ, 4 ≤ k ∧
    let t := D (k+1) / D k
    let r := max t t⁻¹
    let cert := fun (u : ℕ → ℝ) (n : ℕ) (m e : ℝ) =>
      (m-e)^8 * r^n ≤ u (k+1)^4 ∧ u (k+1)^4 * r^n ≤ (m+e)^8
    cert C (2*k^2+12*k+19) 1.43791803 (1 / 10^8) ∧
    cert D 2 9.6027320273133 (1 / 10^13) ∧
    cert F (4*k+12) 6.93196613224 (1 / 10^11)

-- The three squared estimates above come from interpolating log A at i,i+1,i+2.

/-- A tail bound in terms of the first unused increment at any base point. -/
lemma tail_bound (u : ℕ → ℝ) {K : ℕ}
    (h : ∀ i : ℕ, K ≤ i → 2 * |u (i+2) - u (i+1)| ≤ |u (i+1) - u i|) :
    ∃ v : ℝ, Tendsto u atTop (𝓝 v) ∧
      ∀ i : ℕ, K ≤ i → |v - u i| ≤ 2 * |u (i+1) - u i| := by
  have geo (i : ℕ) (hi : K ≤ i) (n : ℕ) :
      dist (u (n+i)) (u (n+1+i)) ≤ 2 * |u (i+1) - u i| / 2 / 2 ^ n := by
    rw [Real.dist_eq, abs_sub_comm, show n+1+i = n+i+1 by omega]
    induction n with
    | zero => simp
    | succ n ih =>
      have step := h (n+i) (by omega)
      rw [show n.succ+i = n+i+1 by omega, pow_succ, div_mul_eq_div_div]
      linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (f := fun n => u (n+K)) (geo K le_rfl))
  have hu := (tendsto_add_atTop_iff_nat K).mp hv
  refine ⟨v, hu, fun i hi => ?_⟩
  have hb := dist_le_of_le_geometric_two_of_tendsto₀
    (geo i hi) ((tendsto_add_atTop_iff_nat i).mpr hu)
  simpa only [zero_add, Real.dist_eq, abs_sub_comm (u i)] using hb

/-- A geometric bound survives multiplication by any positive weight
whose successive ratios are at most three halves. -/
lemma weighted_limit (d u w : ℕ → ℝ) {K : ℕ}
    (hd : ∀ i : ℕ, K ≤ i → 3 * |d (i+2) - d (i+1)| ≤ |d (i+1) - d i|)
    (hs : ∀ i : ℕ, u (i+1) - u i = w i * (d (i+1) - d i))
    (hw : ∀ i : ℕ, K ≤ i → 0 ≤ w i ∧ 2 * w (i+1) ≤ 3 * w i) :
    ∃ v : ℝ, Tendsto u atTop (𝓝 v) ∧
      ∀ i : ℕ, K ≤ i → |v - u i| ≤ 2 * |u (i+1) - u i| := by
  apply tail_bound u
  intro i hi
  obtain ⟨hw0,hw1⟩ := hw i hi
  rw [hs (i+1), hs i, abs_mul, abs_mul, abs_of_nonneg hw0,
      abs_of_nonneg (hw (i+1) (by omega)).1]
  linarith only [mul_le_mul_of_nonneg_right hw1 (abs_nonneg (d (i+2) - d (i+1))),
    mul_le_mul_of_nonneg_left (hd i hi) hw0]


/-- Geometric tails with a prescribed nonnegative weight. B satisfies the
backwards sum identity with all denominators cleared. The second estimate
uses the already known signed increment at the starting index. -/
lemma moment (u d w B : ℕ → ℝ) {v : ℝ} {i : ℕ} (ht : Tendsto u atTop (𝓝 v))
    (hd : ∀ j : ℕ, i ≤ j → 3 * |d (j+2) - d (j+1)| ≤ |d (j+1) - d j|)
    (hu : ∀ j : ℕ, i ≤ j → u (j+1) - u j = w j * (d (j+1) - d j))
    (hp : ∀ j : ℕ, i ≤ j → 0 ≤ w j ∧ 0 ≤ B j)
    (hb : ∀ j : ℕ, 3 * B j = 12 * w j + B (j+1)) :
    4 * |v - u i| ≤ B i * |d (i+1) - d i| ∧
    4 * |v - u (i+1)| ≤ (B i - 4*w i) * |d (i+1) - d i| := by
  have step (j : ℕ) (hj : i ≤ j) :
      4 * |u (j+1) - u j| + B (j+1) * |d (j+2) - d (j+1)| ≤ B j * |d (j+1) - d j| := by
    rw [hu j hj, abs_mul, abs_of_nonneg (hp j hj).1]
    linarith only [congrArg (fun t => t * |d (j+1) - d j|) (hb j),
      mul_le_mul_of_nonneg_left (hd j hj) (hp (j+1) (by omega)).2]
  have bound (k : ℕ) (hk : i ≤ k) :
      4 * |v - u k| ≤ B k * |d (k+1) - d k| := by
    apply le_of_tendsto ((ht.sub (tendsto_const_nhds (x := u k))).abs.const_mul 4)
    filter_upwards [eventually_ge_atTop k] with j hj
    have tmp : 4 * |u j - u k| + B j * |d (j+1) - d j| ≤ B k * |d (k+1) - d k| := by
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        linarith only [ih, step j (hk.trans hj), abs_sub_le (u (j+1)) (u j) (u k)]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (hp j (hk.trans hj)).2 (abs_nonneg _))) tmp
  refine ⟨bound i le_rfl, ?_⟩
  have t := step i le_rfl
  rw [hu i le_rfl, abs_mul, abs_of_nonneg (hp i le_rfl).1] at t
  linarith only [t, bound (i+1) (by omega)]


/-- The interpolation argument is independent of any particular matching problem.
The three coefficients describe twice the logarithm for squared estimates. -/
lemma quadratic_limits (a d f c : ℕ → ℝ) {K : ℕ} (hk : 4 ≤ K)
    (hf : ∀ i : ℕ, f i = (2*(i:ℝ)+1) * d i + (a i - a (i+1)))
    (hc : ∀ i : ℕ, c i = a i + (i:ℝ) * f i - (i:ℝ)^2 * d i)
    (hd : ∀ i : ℕ, d i = (a i + a (i+2) - 2 * a (i+1)) / 2)
    (h : ∀ i : ℕ, K ≤ i → 3 * |d (i+2) - d (i+1)| ≤ |d (i+1) - d i|) :
    ∃ C D F : ℝ,
      Tendsto (fun i : ℕ => a i - (C + (i:ℝ)^2 * D - (i:ℝ) * F)) atTop (𝓝 0) ∧
      ∀ i : ℕ, K ≤ i →
      4 * |C - c (i+1)| ≤ (2*(i:ℝ)^2 + 12*i + 19) * |d (i+1) - d i| ∧
      4 * |D - d (i+1)| ≤ 2 * |d (i+1) - d i| ∧
      4 * |F - f (i+1)| ≤ (4*(i:ℝ) + 12) * |d (i+1) - d i| ∧
      4 * |a i - (C + (i:ℝ)^2 * D - (i:ℝ) * F)| ≤ 27 * |d (i+1) - d i| := by
  have fs (i : ℕ) : f (i+1) - f i = (2*(i:ℝ)+3) * (d (i+1) - d i) := by
    rw [hf (i+1), hf i, hd i, Nat.cast_add, Nat.cast_one]
    ring
  have cs (i : ℕ) :
      c (i+1) - c i = ((i:ℝ)+1)*((i:ℝ)+2) * (d (i+1) - d i) := by
    rw [hc (i+1), hc i, Nat.cast_add, Nat.cast_one, show f (i+1) =
      (2*(i:ℝ)+3) * (d (i+1) - d i) + f i from sub_eq_iff_eq_add.mp (fs i), hf i]
    ring
  obtain ⟨D, dt, _⟩ := weighted_limit d d (fun _ => 1) h
    (fun i => (one_mul _).symm) (by intros; norm_num)
  obtain ⟨F, ft, _⟩ := weighted_limit d f (fun i => 2*(i:ℝ)+3) h fs (by
    intro i hi
    have : (4:ℝ) ≤ i := by exact_mod_cast hk.trans hi
    push_cast
    constructor <;> linarith)
  obtain ⟨C, ct, _⟩ := weighted_limit d c (fun i => ((i:ℝ)+1)*((i:ℝ)+2)) h cs (by
    intro i hi
    have : (4:ℝ) ≤ i := by exact_mod_cast hk.trans hi
    push_cast
    constructor
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr this) (show 0 ≤ (i:ℝ) by positivity)])
  have bounds (i : ℕ) (hi : K ≤ i) :
      4 * |C - c (i+1)| ≤ (2*(i:ℝ)^2 + 12*i + 19) * |d (i+1) - d i| ∧
      4 * |D - d (i+1)| ≤ 2 * |d (i+1) - d i| ∧
      4 * |F - f (i+1)| ≤ (4*(i:ℝ) + 12) * |d (i+1) - d i| ∧
      4 * |a i - (C + (i:ℝ)^2 * D - (i:ℝ) * F)| ≤ 27 * |d (i+1) - d i| := by
    have ht := fun (j : ℕ) (hj : i ≤ j) => h j (hi.trans hj)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have b := moment c d (fun j => ((j:ℝ)+1)*(j+2))
        (fun j => 6*(j:ℝ)^2+24*j+27) ct ht (fun j _ => cs j)
        (by intros; constructor <;> positivity) (by intro j; push_cast; ring)
      linarith only [b.2]
    · have b := moment d d (fun _ => 1) (fun _ => 6) dt ht
        (fun j _ => (one_mul _).symm) (by intros; norm_num) (by intros; norm_num)
      linarith only [b.2]
    · have b := moment f d (fun j => 2*(j:ℝ)+3) (fun j => 12*(j:ℝ)+24)
        ft ht (fun j _ => fs j) (by intros; constructor <;> positivity)
        (by intro j; push_cast; ring)
      linarith only [b.2]
    · let u : ℕ → ℝ := fun j => c j + (i:ℝ)^2 * d j - (i:ℝ) * f j
      have tu : Tendsto u atTop (𝓝 (C + (i:ℝ)^2 * D - (i:ℝ) * F)) :=
        (ct.add (dt.const_mul ((i:ℝ)^2))).sub (ft.const_mul (i:ℝ))
      have e := (moment u d
        (fun j => ((j:ℝ)-i+1)*((j:ℝ)-i+2))
        (fun j => 6*((j:ℝ)-i)^2+24*((j:ℝ)-i)+27) tu ht (by
          intro j _
          dsimp only [u]
          linarith only [cs j, congrArg (fun t => (i:ℝ)*t) (fs j)])
        (by
          intro j hj
          have hp : 0 ≤ (j:ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hj)
          constructor <;> positivity)
        (by intro j; push_cast; ring)).1
      rw [show u i = a i by dsimp only [u]; rw [hc]; ring, abs_sub_comm] at e
      simpa using e
  refine ⟨C, D, F, ?_, bounds⟩
  have td := (((tendsto_add_atTop_iff_nat 1).mpr dt).sub dt).abs
  have lim := td.const_mul ((27:ℝ)/4)
  rw [sub_self, abs_zero, mul_zero] at lim
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_ge_atTop K] with i hi
  rw [Real.norm_eq_abs]
  linarith only [(bounds i hi).2.2.2]


/-- Loss incurred when replacing a positive ratio by its larger orientation. -/
lemma log_span {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.log (max p q) - Real.log (min p q) = |Real.log p - Real.log q| := by
  rcases le_total p q with he|he
  · rw [max_eq_right he, min_eq_left he, abs_of_nonpos (sub_nonpos.mpr
      (Real.log_le_log hp he))]
    ring
  · rw [max_eq_left he, min_eq_right he, abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log hq he))]

lemma log_contract {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s)
    (h : max r s ^ 3 * min p q ≤ min r s ^ 3 * max p q) :
    3 * |Real.log r - Real.log s| ≤ |Real.log p - Real.log q| := by
  have h1 := lt_min hp hq
  have h2 := lt_min hr hs
  have h3 : 0 < max p q := hp.trans_le (le_max_left _ _)
  have h4 : 0 < max r s := hr.trans_le (le_max_left _ _)
  have h5 := Real.log_le_log (mul_pos (pow_pos h4 3) h1) h
  rw [Real.log_mul (pow_pos h4 3).ne' h1.ne', Real.log_mul (pow_pos h2 3).ne' h3.ne',
    Real.log_pow, Real.log_pow] at h5
  rw [← log_span hr hs, ← log_span hp hq]
  push_cast at h5
  linarith

/-- Finite enclosure using a positive factor r in both directions. -/
lemma certify {x y z v m e : ℝ} (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 0 < m-e) (hm' : 0 < m+e)
    (h : 4 * |v - Real.log x| ≤ n * |Real.log y - Real.log z|)
    (ht : let r := max (y/z) (y/z)⁻¹
          (m-e)^8 * r^n ≤ x^4 ∧ x^4 * r^n ≤ (m+e)^8) :
    |Real.exp (v/2) - m| ≤ e := by
  let r := max (y/z) (y/z)⁻¹
  have tp := div_pos hy hz
  have rp : 0 < r := tp.trans_le (le_max_left _ _)
  have lr : Real.log r = |Real.log y - Real.log z| := by
    rcases le_total (y/z) (y/z)⁻¹ with he|he
    · have hl := Real.log_le_log tp he
      rw [Real.log_inv, Real.log_div hy.ne' hz.ne'] at hl
      rw [show r = (y/z)⁻¹ from max_eq_right he, Real.log_inv, Real.log_div hy.ne' hz.ne',
        abs_of_nonpos (show Real.log y - Real.log z ≤ 0 by linarith)]
    · have hl := Real.log_le_log (inv_pos.mpr tp) he
      rw [Real.log_inv, Real.log_div hy.ne' hz.ne'] at hl
      rw [show r = y/z from max_eq_left he, Real.log_div hy.ne' hz.ne',
        abs_of_nonneg (show 0 ≤ Real.log y - Real.log z by linarith)]
  have lo := Real.log_le_log (mul_pos (pow_pos hm 8) (pow_pos rp n)) ht.1
  have hi := Real.log_le_log (mul_pos (pow_pos hx 4) (pow_pos rp n)) ht.2
  rw [Real.log_mul (pow_pos hm 8).ne' (pow_pos rp n).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, lr] at lo
  rw [Real.log_mul (pow_pos hx 4).ne' (pow_pos rp n).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, lr] at hi
  push_cast at lo hi
  have t := le_abs_self (v - Real.log x)
  have s := neg_le_abs (v - Real.log x)
  have lower : m-e ≤ Real.exp (v/2) := by
    rw [← Real.log_le_log_iff hm (Real.exp_pos _), Real.log_exp]
    linarith
  have upper : Real.exp (v/2) ≤ m+e := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) hm', Real.log_exp]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- General matching-count criterion. Contracting the absolute third log
difference by three is sufficient. The three error bounds use only four
consecutive counts. The last bound controls the log of the relative error. -/
lemma from_third_ratios (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) {K : ℕ} (hk : 4 ≤ K)
    (h :
      let p := fun i => a (i+3) * a (i+1)^3
      let q := fun i => a i * a (i+2)^3
      ∀ i : ℕ, K ≤ i →
        max (p (i+1)) (q (i+1)) ^ 3 * min (p i) (q i) ≤
        min (p (i+1)) (q (i+1)) ^ 3 * max (p i) (q i)) :
    let D := fun i => a i * a (i+2) / (a (i+1))^2
    let F := fun i => (D i)^(2*i+1) * (a i / a (i+1))^2
    let C := fun i => a i ^ 2 * (F i)^i / (D i)^(i^2)
    ∃ c d f : ℝ,
      Tendsto (fun i : ℕ => a i /
        (Real.exp (c/2) * Real.exp (d/2) ^ (i^2) / Real.exp (f/2) ^ i)) atTop (𝓝 1) ∧
      ∀ i : ℕ, K ≤ i →
        4 * |c - Real.log (C (i+1))| ≤ (2*(i:ℝ)^2 + 12*i + 19) *
          |Real.log (D (i+1)) - Real.log (D i)| ∧
        4 * |d - Real.log (D (i+1))| ≤ 2 * |Real.log (D (i+1)) - Real.log (D i)| ∧
        4 * |f - Real.log (F (i+1))| ≤ (4*(i:ℝ) + 12) *
          |Real.log (D (i+1)) - Real.log (D i)| ∧
        4 * |2 * Real.log (a i) - (c + (i:ℝ)^2*d - (i:ℝ)*f)| ≤
          27 * |Real.log (D (i+1)) - Real.log (D i)| := by
  intro D F C
  let p := fun i => a (i+3) * a (i+1)^3
  let q := fun i => a i * a (i+2)^3
  have dp (i : ℕ) : 0 < D i := div_pos (mul_pos (ha _) (ha _)) (pow_pos (ha _) _)
  have fp (i : ℕ) : 0 < F i :=
    mul_pos (pow_pos (dp _) _) (pow_pos (div_pos (ha _) (ha _)) _)
  have ld (i : ℕ) :
      Real.log (D i) = (2 * Real.log (a i) + 2 * Real.log (a (i+2)) -
        2 * (2 * Real.log (a (i+1)))) / 2 := by
    dsimp only [D]
    rw [Real.log_div (mul_pos (ha _) (ha _)).ne' (pow_pos (ha _) _).ne',
      Real.log_mul (ha _).ne' (ha _).ne', Real.log_pow]
    push_cast
    ring
  have lf (i : ℕ) :
      Real.log (F i) = (2*(i:ℝ)+1) * Real.log (D i) +
        (2 * Real.log (a i) - 2 * Real.log (a (i+1))) := by
    dsimp only [F]
    rw [Real.log_mul (pow_pos (dp _) _).ne' (pow_pos (div_pos (ha _) (ha _)) _).ne',
      Real.log_pow, Real.log_pow, Real.log_div (ha _).ne' (ha _).ne']
    push_cast
    ring
  have lc (i : ℕ) :
      Real.log (C i) = 2 * Real.log (a i) + (i:ℝ) * Real.log (F i) -
        (i:ℝ)^2 * Real.log (D i) := by
    dsimp only [C]
    rw [Real.log_div (mul_pos (pow_pos (ha _) _) (pow_pos (fp _) _)).ne'
        (pow_pos (dp _) _).ne',
      Real.log_mul (pow_pos (ha _) _).ne' (pow_pos (fp _) _).ne', Real.log_pow,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have step (i : ℕ) :
      Real.log (D (i+1)) - Real.log (D i) = Real.log (p i) - Real.log (q i) := by
    dsimp only [p, q]
    rw [ld (i+1), ld i, Real.log_mul (ha _).ne' (pow_pos (ha _) _).ne',
      Real.log_mul (ha _).ne' (pow_pos (ha _) _).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have bound (i : ℕ) (hi : K ≤ i) :
      3 * |Real.log (D (i+2)) - Real.log (D (i+1))| ≤
        |Real.log (D (i+1)) - Real.log (D i)| := by
    rw [step (i+1), step i]
    exact log_contract (mul_pos (ha _) (pow_pos (ha _) _))
      (mul_pos (ha _) (pow_pos (ha _) _)) (mul_pos (ha _) (pow_pos (ha _) _))
      (mul_pos (ha _) (pow_pos (ha _) _)) (h i hi)
  obtain ⟨c, d, f, ht, he⟩ := quadratic_limits (fun i => 2 * Real.log (a i))
    (fun i => Real.log (D i)) (fun i => Real.log (F i)) (fun i => Real.log (C i))
    hk lf lc ld bound
  refine ⟨c, d, f, ?_, he⟩
  have hx := (Real.continuous_exp.tendsto _).comp (ht.div_const 2)
  rw [zero_div, Real.exp_zero] at hx
  refine hx.congr' (Eventually.of_forall fun i => ?_)
  change Real.exp ((2 * Real.log (a i) - (c + (i:ℝ)^2*d - (i:ℝ)*f)) / 2) = _
  rw [show (2 * Real.log (a i) - (c + (i:ℝ)^2*d - (i:ℝ)*f)) / 2 =
      Real.log (a i) - (c/2 + ((i^2:ℕ):ℝ)*(d/2) - (i:ℝ)*(f/2)) by push_cast; ring,
    Real.exp_sub, Real.exp_log (ha i), Real.exp_sub, Real.exp_add, Real.exp_nat_mul,
    Real.exp_nat_mul]

-- Adapted by moving the horizontal pairing inside the lemma for the corrected board.
-- Original pairing and positivity proof by @Stewasev, lines 11 to 42.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1f3ac73de08a4cfbc6353a206c3c44e817e99107/proofs/oeis-a239273.R1.H2.R1.H2.lean#L39-L42 (via LTS Wiki)
private lemma tilingCount_pos (n : ℕ) : 0 < tilingCount n := by
  let Tiling :=
    {mate : Cell n → Cell n // Function.Involutive mate ∧
      ∀ u, mate u ≠ u ∧
        Nat.dist (mate u).1.val u.1.val ≤ 1 ∧ Nat.dist (mate u).2.val u.2.val ≤ 1}

  let horizMate (u : Cell n) : Cell n :=
    (u.1, ⟨if u.2.val % 2 = 0 then u.2.val + 1 else u.2.val - 1, by
      have h := u.2.isLt
      split_ifs <;> omega⟩)

  let horizTiling : Tiling :=
    ⟨horizMate, by
      refine ⟨fun u => ?_, fun u => ?_⟩
      · refine Prod.ext rfl (Fin.ext ?_)
        simp only [horizMate]
        have h := u.2.isLt
        split_ifs <;> omega
      · refine ⟨?_, ?_, ?_⟩
        · intro heq
          have h2 := congrArg (fun p : Cell n => p.2.val) heq
          simp only [horizMate] at h2
          have h := u.2.isLt
          split_ifs at h2 <;> omega
        · simp [horizMate, Nat.dist]
        · simp only [horizMate, Nat.dist]
          have h := u.2.isLt
          split_ifs <;> omega⟩
  change 0 < Nat.card Tiling
  have : Nonempty Tiling := ⟨horizTiling⟩
  exact Nat.card_pos

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239273_c2.main := by
  intro hg hw
  let a := fun i => (tilingCount i : ℝ)
  let D := fun i => a i * a (i+2) / (a (i+1))^2
  let F := fun i => (D i)^(2*i+1) * (a i / a (i+1))^2
  let C := fun i => a i ^ 2 * (F i)^i / (D i)^(i^2)
  have ha (i : ℕ) : 0 < a i := Nat.cast_pos.mpr (tilingCount_pos i)
  have hd (i : ℕ) : 0 < D i := div_pos (mul_pos (ha _) (ha _)) (pow_pos (ha _) _)
  have hf (i : ℕ) : 0 < F i :=
    mul_pos (pow_pos (hd _) _) (pow_pos (div_pos (ha _) (ha _)) _)
  have hc (i : ℕ) : 0 < C i :=
    div_pos (mul_pos (pow_pos (ha _) _) (pow_pos (hf _) _)) (pow_pos (hd _) _)
  have h := from_third_ratios a ha (K := 4) le_rfl (by
    intro p q i hi
    dsimp only [p, q, a]
    exact_mod_cast hg i hi)
  obtain ⟨c, d, f, ht, he⟩ := h
  obtain ⟨k, hk, h₁, h₂, h₃⟩ := hw
  obtain ⟨e₁, e₂, e₃, _⟩ := he k hk
  refine ⟨Real.exp (c/2), Real.exp (d/2), Real.exp (f/2), ?_, ?_, ?_, ht⟩
  · exact certify (2*k^2+12*k+19) (hc (k+1)) (hd (k+1)) (hd k) (by norm_num) (by norm_num)
      (by push_cast; exact e₁) h₁
  · exact certify 2 (hd (k+1)) (hd (k+1)) (hd k) (by norm_num) (by norm_num)
      (by push_cast; exact e₂) h₂
  · exact certify (4*k+12) (hf (k+1)) (hd (k+1)) (hd k) (by norm_num) (by norm_num)
      (by push_cast; exact e₃) h₃

end OMA.R_oeis_a239273_c2_R1
