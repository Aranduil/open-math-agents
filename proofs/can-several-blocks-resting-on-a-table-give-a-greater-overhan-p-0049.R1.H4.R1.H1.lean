import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Upper bounds for a block of a balanced stack from the moments of its rows

The step proved is H1 of the imported reduction. It gives upper bounds only. For a balanced
stack of N ≥ 12 blocks with at least two blocks on each of layers 1, 2 and 3, a block on layer
h ≥ 2 has its right end at most 1 + (h-2)/4 + (log N - log 2)/2. If N ≤ 31 or h ≤ 9, the right
end is also at most one of the listed values with its harmonic extension, or log N - 39/50.

First bound: exponential moments of the contacts below the block, with Hoeffding's lemma on
each block. Second bound: for each row, the moment Φ(z) = Σ W max (P-z) 0 behind a cut z is
bounded from the row below. The bounds for Φ(z) and Φ(z) + Φ(z+1) are tables on a grid, which
the kernel computes for 12 ≤ N ≤ 582. From N = 583 on the first bound is enough.

Scope. Nothing is claimed about the largest possible overhang, and the question whether several
blocks on the table can beat one stays open.
-/

namespace Overhang

open Finset
open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049

section

open Real

-- A finite weighted version of Hoeffding's lemma on a unit interval.
theorem tilt {ι : Type} [Fintype ι] (f x : ι → ℝ) (c b : ℝ)
    (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (hp : 0 < ∑ i, f i)
    (hx : ∀ i, f i ≠ 0 → x i ∈ Set.Icc (c - 1/2) (c + 1/2)) :
    ∑ i, f i * exp (b*x i) ≤ (∑ i, f i) *
      exp (b * ((∑ i, f i * x i) / ∑ i, f i) + b^2/8) := by
  let M := fun t : ℝ => ∑ i, f i * exp (t * x i)
  let J := fun t : ℝ => ∑ i, f i * exp (t * x i) * x i
  let K := fun t : ℝ => ∑ i, f i * exp (t * x i) * x i * x i
  have pos (t) : 0 < M t := by
    obtain ⟨i,hu⟩ : ∃ i, 0 < f i := by
      by_contra! h
      exact hp.not_ge (Finset.sum_nonpos fun j _ => h j)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hf j) (exp_pos _).le)
      ⟨i,Finset.mem_univ _,mul_pos hu (exp_pos _)⟩
  have term (t : ℝ) (i) : HasDerivAt (fun z => f i * exp (z * x i))
      (f i * exp (t * x i) * x i) t := by
    simpa [mul_assoc] using (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (f i))
  have dm (t) : HasDerivAt M (J t) t := HasDerivAt.fun_sum fun i _ => term t i
  have dj (t) : HasDerivAt J (K t) t :=
    HasDerivAt.fun_sum fun i _ => (term t i).mul_const (x i)
  have var (t) : K t - 2*c*J t + c^2*M t ≤ (1/4)*M t := by
    unfold K J M
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : f i = 0
    · simp [h]
    have h1 := mul_nonneg (sub_nonneg.mpr (hx i h).1) (sub_nonneg.mpr (hx i h).2)
    linarith only [mul_nonneg (mul_nonneg (hf i) (exp_pos (t * x i)).le) h1]
  have dp (t : ℝ) := ((dj t).fun_div (dm t) (pos t).ne').fun_sub
    ((hasDerivAt_id' t).div_const 4)
  have mono : Antitone (fun t => J t / M t - t / 4) := by
    apply antitone_of_deriv_nonpos (fun t => (dp t).differentiableAt)
    intro t
    rw [(dp t).deriv, sub_nonpos, div_le_iff₀ (sq_pos_of_pos (pos t))]
    linarith only [mul_le_mul_of_nonneg_right (var t) (pos t).le, sq_nonneg (J t - c*M t)]
  let m := J 0 / M 0
  have dl (t : ℝ) := (((dm t).log (pos t).ne').fun_sub
    ((hasDerivAt_id' t).mul_const m)).fun_sub (((hasDerivAt_id' t).pow 2).div_const 8)
  have anti : AntitoneOn (fun t => log (M t) - t*m - t^2/8) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t _ => (dl t).continuousAt.continuousWithinAt)
      (fun t _ => (dl t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dl t).deriv]
    have h := mono (show 0 ≤ t from interior_subset ht)
    dsimp [m] at *
    norm_num at h ⊢
    linarith
  have h := anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hb) hb
  have m0 : M 0 = ∑ i, f i := by simp [M]
  have j0 : J 0 = ∑ i, f i * x i := by simp [J]
  have g : log (M b) ≤ log (M 0) + (b*m + b^2/8) := by linarith
  have l := (log_le_iff_le_exp (pos b)).mp g
  rw [exp_add, exp_log (pos 0)] at l
  unfold m at l
  rw [m0, j0] at l
  exact l

-- Compare the two sets of contact loads with the same force and moment.
theorem transfer {ι : Type} [Fintype ι] (f x g y : ι → ℝ) (c b a : ℝ)
    (hb : 0 ≤ b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hp : 0 < ∑ i, f i)
    (hx : ∀ i, f i ≠ 0 → x i ∈ Set.Icc (c - 1/2) (c + 1/2))
    (hw : ∑ i, g i = ∑ i, f i) (hm : ∑ i, g i * y i = ∑ i, f i * x i) :
    ∑ i, f i * exp (b*x i - a) ≤ ∑ i, g i * exp (b*y i - (a-b^2/8)) := by
  let m := (∑ i, f i * x i) / ∑ i, f i
  have bal : m * ∑ i, f i = ∑ i, f i * x i := div_mul_cancel₀ _ hp.ne'
  have mean : ∑ i, g i * (b*y i - b*m + 1) = ∑ i, f i := by
    simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_left_comm (g _) b]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hm, hw, mul_comm _ m, bal]; ring
  calc
    _ = (∑ i, f i * exp (b*x i)) * exp (-a) := by
      simp only [Finset.sum_mul, sub_eq_add_neg, exp_add, mul_assoc]
    _ ≤ ((∑ i, f i) * exp (b*m+b^2/8)) * exp (-a) :=
      mul_le_mul_of_nonneg_right (tilt f x c b hb hf hp hx) (exp_pos _).le
    _ = (∑ i, g i * (b*y i - b*m + 1)) * exp (b*m + b^2/8 - a) := by
      rw [mean, mul_assoc, ← exp_add, sub_eq_add_neg]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hg i)
      calc
        _ ≤ exp (b*y i - b*m) * exp (b*m + b^2/8 - a) :=
          mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring

/-- Exponential moment of the contacts of one block, and of the load on it. -/
theorem row {N : ℕ} {s : Stack N} {F p : Fin N → Option (Fin N) → ℝ}
    (nn : ∀ i j, 0 ≤ F i j)
    (touch : ∀ i j, F i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      p i j ∈ supportInterval s.x (some i) ∧ p i j ∈ supportInterval s.x j)
    (force : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (moment : ∀ i, ∑ j, F i j * p i j = s.x i + ∑ k, F k (some i) * p k (some i))
    (b : ℝ) (hb : 0 ≤ b) (i : Fin N) :
    exp (b*s.x i - (s.layer i:ℝ)*b^2/8) +
      ∑ k, F k (some i) * exp (b*p k (some i) - (s.layer i:ℝ)*b^2/8) ≤
    ∑ j, F i j * exp (b*p i j - (supportLayer s.layer j:ℝ)*b^2/8) := by
  let f : Option (Fin N) → ℝ := fun j => j.elim 1 (fun k => F k (some i))
  let x : Option (Fin N) → ℝ := fun j => j.elim (s.x i) (fun k => p k (some i))
  have n (j) : 0 ≤ f j := by cases j; exact zero_le_one; exact nn _ _
  have hp : 0 < ∑ j, f j := by
    rw [Fintype.sum_option]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => n _)
  have h (j) (hj : f j ≠ 0) : x j ∈ Set.Icc (s.x i - 1/2) (s.x i + 1/2) := by
    cases j with
    | none => change s.x i ∈ _; constructor <;> linarith
    | some k => exact (touch k (some i) hj).2.2
  have hw : ∑ j, F i j = ∑ j, f j := by rw [force, Fintype.sum_option f]; rfl
  have hm : ∑ j, F i j * p i j = ∑ j, f j * x j := by
    rw [moment, Fintype.sum_option (fun j => f j * x j)]
    simp [f,x]
  have t := transfer f x (F i) (p i) _ b ((s.layer i:ℝ)*b^2/8) hb n (nn i) hp h hw hm
  rw [Fintype.sum_option] at t
  refine le_trans (le_of_eq ?_) (le_trans t (le_of_eq ?_))
  · simp [f, x]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : F i j = 0
  · simp [hz]
  rw [(touch i j hz).1, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- The rows below block `i` receive the contacts of `i` and add their own blocks. -/
theorem below {N : ℕ} {s : Stack N} {F p : Fin N → Option (Fin N) → ℝ}
    (nn : ∀ i j, 0 ≤ F i j)
    (touch : ∀ i j, F i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      p i j ∈ supportInterval s.x (some i) ∧ p i j ∈ supportInterval s.x j)
    (force : ∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i))
    (moment : ∀ i, ∑ j, F i j * p i j = s.x i + ∑ k, F k (some i) * p k (some i))
    (b : ℝ) (hb : 0 ≤ b) (i : Fin N) :
    ∑ k with s.layer k < s.layer i, exp (b*s.x k - (s.layer k:ℝ)*b^2/8) +
      ∑ k, F i (some k) * exp (b*p i (some k) - (s.layer k:ℝ)*b^2/8) ≤ N := by
  let T := fun i j => F i j * exp (b*p i j - (supportLayer s.layer j:ℝ)*b^2/8)
  let S := univ.filter fun k => s.layer k < s.layer i
  have tn (a j) : 0 ≤ T a j := mul_nonneg (nn a j) (exp_pos _).le
  have rows : ∑ k ∈ S, (exp (b*s.x k - (s.layer k:ℝ)*b^2/8) + ∑ a, T a (some k)) ≤
      ∑ k ∈ S, ∑ j, T k j :=
    Finset.sum_le_sum fun k _ => row nn touch force moment b hb k
  have inner (a) (ha : s.layer a ≤ s.layer i) :
      ∑ k ∈ S, T a (some k) = ∑ k, T a (some k) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    by_cases hz : F a (some k) = 0
    · simp [T, hz]
    have := (touch a (some k) hz).1
    simp only [supportLayer] at this
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hk
  have up : ∑ k ∈ S, ∑ a, T a (some k) ≥ ∑ k, T i (some k) + ∑ a ∈ S, ∑ k, T a (some k) := by
    have hi : i ∉ S := by simp [S]
    calc
      _ = ∑ a ∈ insert i S, ∑ k ∈ S, T a (some k) := by
        rw [Finset.sum_insert hi, inner i le_rfl]
        congr 1
        exact Finset.sum_congr rfl fun a ha => (inner a (Finset.mem_filter.mp ha).2.le).symm
      _ ≤ ∑ a, ∑ k ∈ S, T a (some k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun a _ _ => Finset.sum_nonneg fun k _ => tn _ _
      _ = _ := Finset.sum_comm
  have table : ∑ i, F i none = (N : ℝ) := by
    have tot := Finset.sum_congr (show (Finset.univ : Finset (Fin N)) = Finset.univ from rfl)
      (fun i _ => force i)
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib] at tot
    rw [Finset.sum_comm (f := fun i k => F k (some i))] at tot
    simpa using tot
  have ht : ∑ k ∈ S, T k none ≤ ∑ k, F k none := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ => nn k none)
    by_cases hz : F k none = 0
    · simp [T,hz]
    have hp : p k none ≤ 0 := (touch k none hz).2.2
    simp only [T, supportLayer, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact mul_le_of_le_one_right (nn _ _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb hp))
  simp_rw [Fintype.sum_option, Finset.sum_add_distrib] at rows
  change ∑ k ∈ S, exp (b*s.x k - (s.layer k:ℝ)*b^2/8) + ∑ k, T i (some k) ≤ N
  linarith

/-- The block `i`, its load and one supporting block take at least twice the share of `i`. -/
theorem share (w v q x l : ℝ) (hw : 1 ≤ w) (hv : v * w = 1) (hq : 2*x - 1 + v ≤ 2*q) :
    2 * exp (2*x - l/2) ≤ exp (2*(q - 1/2) - (l-1)/2) + w * exp (2*q - (l-1)/2) := by
  have hE := exp_pos (2*x - l/2)
  have v0 : 0 < v := by
    by_contra! h
    nlinarith
  have h1 : exp (2*x - l/2) * (v + 1/2) ≤ exp (2*q - (l-1)/2) := by
    calc
      _ ≤ exp (2*x - l/2) * exp (v - 1/2) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (v - 1/2)]) hE.le
      _ = exp (2*x - l/2 + (v - 1/2)) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have half : (3/5:ℝ) ≤ exp (-(1/2)) := by
    have sq : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
    have e1 := exp_one_lt_d9
    have pos := exp_pos (1/2:ℝ)
    have small : exp (1/2:ℝ) ≤ 5/3 := by nlinarith
    rw [exp_neg, le_inv_comm₀ (by norm_num) pos]
    linarith
  have h2 : exp (2*x - l/2) * (3/5 * v) ≤ exp (2*(q - 1/2) - (l-1)/2) := by
    calc
      _ ≤ exp (2*x - l/2) * (exp (-(1/2)) * exp (v - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hE.le
        exact mul_le_mul half (by linarith [add_one_le_exp (v - 1)]) v0.le (exp_pos _).le
      _ = exp (2*x - l/2 + (-(1/2) + (v - 1))) := by rw [exp_add, exp_add (-(1/2))]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have h3 : 2 ≤ 3/5*v + w*(v + 1/2) := by nlinarith [sq_nonneg (w - 1), mul_pos v0 v0]
  calc
    _ ≤ exp (2*x - l/2) * (3/5*v + w*(v + 1/2)) := by nlinarith
    _ = exp (2*x - l/2) * (3/5 * v) + w * (exp (2*x - l/2) * (v + 1/2)) := by ring
    _ ≤ _ := add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- A block above the first layer takes at most half of the exponential moment. -/
theorem half_moment {N : ℕ} {s : Stack N} (hs : IsBalanced s) (i : Fin N) (hi : 2 ≤ s.layer i) :
    2 * exp (2*s.x i - (s.layer i:ℝ)/2) ≤ N := by
  obtain ⟨_, F, p, nn, touch, force, moment⟩ := hs
  have main := below nn touch force moment 2 (by norm_num) i
  have table : F i none = 0 := by
    by_contra h
    have := (touch i none h).1
    simp only [supportLayer] at this
    omega
  let w := ∑ k, F i (some k)
  let m := ∑ k, F i (some k) * p i (some k)
  have hw : w = 1 + ∑ k, F k (some i) := by
    have := force i
    rwa [Fintype.sum_option, table, zero_add] at this
  have hm : m = s.x i + ∑ k, F k (some i) * p k (some i) := by
    have := moment i
    rwa [Fintype.sum_option, table, zero_mul, zero_add] at this
  have w1 : 1 ≤ w := by linarith [Finset.sum_nonneg fun k (_ : k ∈ univ) => nn k (some i)]
  have w0 : 0 < w := by linarith
  have load : (w - 1) * (s.x i - 1/2) ≤ m - s.x i := by
    rw [hw, hm, add_sub_cancel_left, add_sub_cancel_left, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    by_cases hz : F k (some i) = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (touch k (some i) hz).2.2.1 (nn _ _)
  let q := m / w
  have qw : q * w = m := div_mul_cancel₀ _ w0.ne'
  have hv : w⁻¹ * w = 1 := inv_mul_cancel₀ w0.ne'
  have hq : 2*s.x i - 1 + w⁻¹ ≤ 2*q := by
    apply le_of_mul_le_mul_right _ w0
    nlinarith
  obtain ⟨k, hk, far⟩ : ∃ k, F i (some k) ≠ 0 ∧ q ≤ p i (some k) := by
    by_contra! h
    have le (k) : F i (some k) * p i (some k) ≤ F i (some k) * q := by
      by_cases hz : F i (some k) = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (h k hz).le (nn _ _)
    obtain ⟨k, hk⟩ : ∃ k, 0 < F i (some k) := by
      by_contra! h
      exact w0.not_ge (Finset.sum_nonpos fun k _ => h k)
    have lt : m < ∑ k, F i (some k) * q :=
      Finset.sum_lt_sum (fun k _ => le k)
        ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left (h k hk.ne') hk⟩
    rw [← Finset.sum_mul] at lt
    linarith [mul_comm q w]
  have layer (k) (hz : F i (some k) ≠ 0) : (s.layer k:ℝ) = s.layer i - 1 := by
    have : s.layer i = s.layer k + 1 := (touch i (some k) hz).1
    rw [this]; push_cast; ring
  have support : exp (2*(q - 1/2) - ((s.layer i:ℝ)-1)/2) ≤
      ∑ k with s.layer k < s.layer i, exp (2*s.x k - (s.layer k:ℝ)*2^2/8) := by
    have mem : k ∈ univ.filter fun k => s.layer k < s.layer i := by
      have : s.layer i = s.layer k + 1 := (touch i (some k) hk).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine le_trans (exp_le_exp.mpr ?_) (Finset.single_le_sum
      (f := fun k => exp (2*s.x k - (s.layer k:ℝ)*2^2/8)) (fun k _ => (exp_pos _).le) mem)
    have : p i (some k) ≤ s.x k + 1/2 := (touch i (some k) hk).2.2.2
    rw [layer k hk]
    linarith
  have jensen : w * exp (2*q - ((s.layer i:ℝ)-1)/2) ≤
      ∑ k, F i (some k) * exp (2*p i (some k) - (s.layer k:ℝ)*2^2/8) := by
    calc
      _ = ∑ k, F i (some k) * (2*p i (some k) - 2*q + 1) * exp (2*q - ((s.layer i:ℝ)-1)/2) := by
        rw [← Finset.sum_mul]
        congr 1
        have : ∑ k, F i (some k) * (2*p i (some k) - 2*q + 1) = 2*m + (1-2*q)*w := by
          simp only [m, w, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        linarith
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hz : F i (some k) = 0
        · simp [hz]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (nn _ _)
        calc
          _ ≤ exp (2*p i (some k) - 2*q) * exp (2*q - ((s.layer i:ℝ)-1)/2) :=
            mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
          _ = _ := by rw [← exp_add, layer k hz]; congr 1; ring
  linarith [share w w⁻¹ q (s.x i) (s.layer i) w1 hv hq]

end

/-! ## Rows

`a j` is the left end of block `j`, `W j` its load with its own weight, `P j` its centre of pressure.
-/

/-- `S` is one row: at least `r` blocks, total load at most `m`. -/
def Row {ι : Type} (S : Finset ι) (a W P : ι → ℝ) (m r : ℕ) : Prop :=
  r ≤ S.card ∧ ∑ j ∈ S, W j ≤ m ∧
  (∀ j ∈ S, 1 ≤ W j ∧ 1/2 ≤ W j * (P j - a j) ∧ W j * (P j - a j) ≤ W j - 1/2) ∧
  ∀ j ∈ S, ∀ k ∈ S, j ≠ k → 1 ≤ |a j - a k|

/-- Two cuts at distance 1. -/
noncomputable def g (z q y : ℝ) : ℝ := (1-q) * max (y-z) 0 + q * max (y-z-1) 0

/-- The moment of a row behind the cuts. -/
noncomputable def cut {ι : Type} (S : Finset ι) (W P : ι → ℝ) (z q : ℝ) : ℝ := ∑ j ∈ S, W j * g z q (P j)

/-- The largest moment that a row can pass up. -/
noncomputable def pass {ι : Type} (S : Finset ι) (a W P : ι → ℝ) (z q : ℝ) : ℝ :=
  ∑ j ∈ S, (W j * (g z q (a j) + (g z q (a j + 1) - g z q (a j)) * (P j - a j)) -
    (g z q (a j) + g z q (a j + 1))/2)

/-- Largest possible load of row `k`, with two blocks on each of rows 1, 2 and 3. -/
def mass (N k : ℕ) : ℕ := if k ≤ 4 then N - 2*(k-1) else N - 2 - k

/-- Rows `1` to `h` of a balanced stack of `N` blocks. -/
def Tower {ι : Type} (S : ℕ → Finset ι) (a W P : ι → ℝ) (N h : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ h → Row (S k) a W P (mass N k) (if k ≤ 3 then 2 else 1)) ∧
  (∀ j ∈ S 1, P j ≤ 0) ∧
  ∀ k, 1 ≤ k → k < h → ∀ z q, 0 ≤ q → q ≤ 1 → cut (S (k+1)) W P z q ≤ pass (S k) a W P z q

noncomputable def C (n : ℕ) : ℝ := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)

noncomputable def E : List (ℕ × ℝ) := [
  (12, 77/40), (14, 1019/500), (16, 2143/1000), (18, 1117/500),
  (20, 1159/500), (22, 479/200), (23, 243/100), (24, 493/200),
  (25, 25269/10000), (26, 25689/10000), (27, 26067/10000), (28, 26431/10000),
  (29, 13381/5000), (30, 6771/2500), (31, 27401/10000), (32, 13857/5000),
  (33, 28019/10000), (34, 28313/10000), (35, 5719/2000), (36, 7217/2500),
  (37, 364/125), (38, 29389/10000), (39, 14783/5000), (40, 7453/2500),
  (41, 15147/5000), (42, 30529/10000), (43, 123/40), (44, 6193/2000),
  (45, 1247/400), (46, 15687/5000), (47, 7891/2500), (48, 317/100),
  (53, 33/10), (70, 3669/1000), (95, 4), (131, 9/2)]

/-- Swap a double sum over the contacts between two rows. -/
theorem swap {n : ℕ} (X : Fin n → Fin n → ℝ) (p q : Fin n → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ u j, X u j ≠ 0 → (p u ↔ q j)) :
    ∑ u with p u, ∑ j, X u j = ∑ j with q j, ∑ u, X u j := by
  rw [sum_filter, sum_filter]
  have l : ∀ u, (if p u then ∑ j, X u j else 0) = ∑ j, if p u then X u j else 0 := by
    intro u; split <;> simp
  have r : ∀ j, (if q j then ∑ u, X u j else 0) = ∑ u, if q j then X u j else 0 := by
    intro j; split <;> simp
  simp_rw [l, r]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
  by_cases z : X u j = 0
  · simp [z]
  · simp [h u j z]

theorem hinge_chord {a p : ℝ} (z : ℝ) (h0 : a ≤ p) (h1 : p ≤ a + 1) :
    max (p-z) 0 ≤ max (a-z) 0 + (max (a+1-z) 0 - max (a-z) 0) * (p-a) := by
  have a1 := le_max_left (a-z) 0
  have a0 := le_max_right (a-z) 0
  have b1 := le_max_left (a+1-z) 0
  have b0 := le_max_right (a+1-z) 0
  have t0 := sub_nonneg.mpr h0
  have t1 := sub_nonneg.mpr h1
  apply max_le
  · linarith [mul_le_mul_of_nonneg_left a1 t1, mul_le_mul_of_nonneg_left b1 t0]
  · linarith [mul_nonneg a0 t1, mul_nonneg b0 t0]

theorem hinge_jensen {ι : Type} [Fintype ι] (f p : ι → ℝ) (P z : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hP : ∑ i, f i * p i = (∑ i, f i) * P) :
    (∑ i, f i) * max (P-z) 0 ≤ ∑ i, f i * max (p i-z) 0 := by
  rcases le_total (P-z) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact sum_nonneg fun i _ => mul_nonneg (hf i) (le_max_right _ _)
  · rw [max_eq_left h]
    calc
      _ = ∑ i, f i * (p i - z) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hf i)

theorem g_chord {a p : ℝ} (z q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (h0 : a ≤ p) (h1 : p ≤ a + 1) :
    g z q p ≤ g z q a + (g z q (a+1) - g z q a) * (p-a) := by
  simp only [g, sub_sub]
  linarith [mul_le_mul_of_nonneg_left (hinge_chord z h0 h1) (sub_nonneg.mpr q1),
    mul_le_mul_of_nonneg_left (hinge_chord (z+1) h0 h1) q0]

theorem g_jensen {ι : Type} [Fintype ι] (f p : ι → ℝ) (P z q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hf : ∀ i, 0 ≤ f i) (hP : ∑ i, f i * p i = (∑ i, f i) * P) :
    (∑ i, f i) * g z q P ≤ ∑ i, f i * g z q (p i) := by
  have e : ∑ i, f i * g z q (p i) =
      (1-q) * ∑ i, f i * max (p i-z) 0 + q * ∑ i, f i * max (p i-(z+1)) 0 := by
    simp only [g, sub_sub, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  simp only [g, sub_sub]
  linarith [mul_le_mul_of_nonneg_left (hinge_jensen f p P z hf hP) (sub_nonneg.mpr q1),
    mul_le_mul_of_nonneg_left (hinge_jensen f p P (z+1) hf hP) q0]

theorem g_nonneg {z q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (y : ℝ) : 0 ≤ g z q y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr q1) (le_max_right _ _)) (mul_nonneg q0 (le_max_right _ _))

/-- No row below an occupied one is empty, so few blocks are left for the rows from `k` on. -/
theorem count {N : ℕ} (l : Fin N → ℕ) (h : ℕ) (pos : ∀ j, 1 ≤ l j)
    (full : ∀ k, 1 ≤ k → k ≤ h → ∃ j, l j = k)
    (h1 : 2 ≤ (univ.filter fun k => l k = 1).card)
    (h2 : 2 ≤ (univ.filter fun k => l k = 2).card)
    (h3 : 2 ≤ (univ.filter fun k => l k = 3).card) (k : ℕ) (k1 : 1 ≤ k) (kh : k ≤ h) :
    (univ.filter fun j => k ≤ l j).card ≤ mass N k := by
  have cons (k) : (univ.filter fun j => k ≤ l j).card =
      (univ.filter fun j => l j = k).card + (univ.filter fun j => k + 1 ≤ l j).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    · rw [disjoint_filter]; intro j _ _; omega
  have all : (univ.filter fun j => 1 ≤ l j).card = N := by simp [pos]
  have c1 := cons 1
  have c2 := cons 2
  have c3 := cons 3
  norm_num at c1 c2 c3
  have high : ∀ k, 4 ≤ k → k ≤ h → (univ.filter fun j => k ≤ l j).card + k + 2 ≤ N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; omega
    | succ k hk ih =>
      intro hh
      obtain ⟨j, hj⟩ := full k (by omega) (by omega)
      have : 0 < (univ.filter fun j => l j = k).card :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      have := cons k
      have := ih (by omega)
      omega
  unfold mass
  by_cases h4 : 4 ≤ k
  · have := high k h4 kh
    split <;> omega
  · obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals norm_num; omega

/-- Part A: a balanced stack gives a tower, and the target is behind the cut at its left end. -/
theorem tower {N : ℕ} {s : Stack N} (hs : IsBalanced s) (i : Fin N)
    (h1 : 2 ≤ (univ.filter fun k => s.layer k = 1).card)
    (h2 : 2 ≤ (univ.filter fun k => s.layer k = 2).card)
    (h3 : 2 ≤ (univ.filter fun k => s.layer k = 3).card) :
    ∃ W P : Fin N → ℝ,
      Tower (fun k => univ.filter fun j => s.layer j = k) (fun j => s.x j - 1/2) W P N (s.layer i) ∧
      1/2 ≤ cut (univ.filter fun j => s.layer j = s.layer i) W P (s.x i - 1/2) 0 := by
  obtain ⟨⟨lay, gap⟩, F, p, nn, touch, force, moment⟩ := hs
  let W := fun j => ∑ k, F j k
  let P := fun j => (∑ k, F j k * p j k) / W j
  have W1 (j) : 1 ≤ W j := by
    have := force j
    change W j = _ at this
    linarith [sum_nonneg fun k (_ : k ∈ univ) => nn k (some j)]
  have WP (j) : W j * P j = ∑ k, F j k * p j k := mul_div_cancel₀ _ (by linarith [W1 j])
  have off (j) (hj : 2 ≤ s.layer j) : F j none = 0 := by
    by_contra h
    have := (touch j none h).1
    simp only [supportLayer] at this
    omega
  have step (u j) (h : F u (some j) ≠ 0) : s.layer u = s.layer j + 1 := (touch u (some j) h).1
  -- the part of the load that comes from above, measured from the left end
  have lever (j) : W j * (P j - (s.x j - 1/2)) =
      1/2 + ∑ u, F u (some j) * (p u (some j) - (s.x j - 1/2)) := by
    have f : W j = _ := force j
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [WP, moment, f]
    ring
  have inside (u j) : 0 ≤ F u (some j) * (p u (some j) - (s.x j - 1/2)) ∧
      F u (some j) * (p u (some j) - (s.x j - 1/2)) ≤ F u (some j) := by
    by_cases h : F u (some j) = 0
    · simp [h]
    have c : p u (some j) ∈ Set.Icc (s.x j - 1/2) (s.x j + 1/2) := (touch u (some j) h).2.2
    exact ⟨mul_nonneg (nn _ _) (by linarith [c.1]),
      mul_le_of_le_one_right (nn _ _) (by linarith [c.2])⟩
  have low (j) : 1/2 ≤ W j * (P j - (s.x j - 1/2)) := by
    rw [lever]; linarith [sum_nonneg fun u (_ : u ∈ univ) => (inside u j).1]
  have high (j) : W j * (P j - (s.x j - 1/2)) ≤ W j - 1/2 := by
    have f : W j = _ := force j
    rw [lever, f]; linarith [sum_le_sum fun u (_ : u ∈ univ) => (inside u j).2]
  have load (k) (hk : 1 ≤ k) : ∑ j with s.layer j = k, W j =
      ((univ.filter fun j => k ≤ s.layer j).card : ℝ) := by
    have A : ∑ j with k ≤ s.layer j, W j = ((univ.filter fun j => k ≤ s.layer j).card : ℝ) +
        ∑ j with k ≤ s.layer j, ∑ u, F u (some j) := by
      rw [sum_congr rfl fun j _ => force j, sum_add_distrib]
      simp
    have B : ∑ u with k + 1 ≤ s.layer u, W u = ∑ j with k ≤ s.layer j, ∑ u, F u (some j) := by
      rw [← swap (fun u j => F u (some j)) (fun u => k + 1 ≤ s.layer u) (fun j => k ≤ s.layer j)
        fun u j h => by have := step u j h; omega]
      refine sum_congr rfl fun u hu => ?_
      have := (mem_filter.mp hu).2
      change ∑ k, F u k = _
      rw [Fintype.sum_option, off u (by omega), zero_add]
    have D : ∑ j with k ≤ s.layer j, W j =
        ∑ j with s.layer j = k, W j + ∑ j with k + 1 ≤ s.layer j, W j := by
      rw [← sum_union (disjoint_filter.mpr fun j _ _ => by omega)]
      congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    linarith
  have full : ∀ d, d < s.layer i → ∃ j, s.layer j = s.layer i - d := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨i, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, F u (some j) ≠ 0 := by
        by_contra! z
        have w : W u = _ := Fintype.sum_option (F u)
        rw [off u (by omega)] at w
        simp only [z, sum_const_zero] at w
        linarith [W1 u]
      exact ⟨j, by have := step u j hj; omega⟩
  have full' (k) (k1 : 1 ≤ k) (kh : k ≤ s.layer i) : ∃ j, s.layer j = k := by
    obtain ⟨j, hj⟩ := full (s.layer i - k) (by omega)
    exact ⟨j, by omega⟩
  refine ⟨W, P, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k k1 kh
    refine ⟨?_, ?_, fun j _ => ⟨W1 j, low j, high j⟩, ?_⟩
    · split
      · obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        all_goals assumption
      · obtain ⟨j, hj⟩ := full' k k1 kh
        exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    · rw [load k k1]
      exact_mod_cast count s.layer _ (fun j => (lay j).1) full' h1 h2 h3 k k1 kh
    · intro j hj k hk ne
      have := gap j k ne ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
      simpa using this
  · intro j hj
    have hj := (mem_filter.mp hj).2
    apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [W1 j])
    apply sum_nonpos
    intro k _
    by_cases z : F j k = 0
    · simp [z]
    cases k with
    | none => exact mul_nonpos_of_nonneg_of_nonpos (nn _ _) (touch j none z).2.2
    | some k =>
      have := step j k z
      have := (lay k).1
      omega
  · intro k k1 _ z q q0 q1
    let G := fun y => g z q y
    let c := fun u j => F u (some j) *
      (G (s.x j - 1/2) + (G (s.x j - 1/2 + 1) - G (s.x j - 1/2)) * (p u (some j) - (s.x j - 1/2)))
    have up : cut (univ.filter fun j => s.layer j = k + 1) W P z q ≤
        ∑ u with s.layer u = k + 1, ∑ j, c u j := by
      apply sum_le_sum
      intro u hu
      have hu := (mem_filter.mp hu).2
      have none0 := off u (by omega)
      refine (g_jensen (F u) (p u) (P u) z q q0 q1 (nn u) (WP u).symm).trans ?_
      rw [Fintype.sum_option, none0, zero_mul, zero_add]
      apply sum_le_sum
      intro j _
      by_cases h : F u (some j) = 0
      · simp [c, h]
      have t : p u (some j) ∈ Set.Icc (s.x j - 1/2) (s.x j + 1/2) := (touch u (some j) h).2.2
      exact mul_le_mul_of_nonneg_left (g_chord z q q0 q1 t.1 (by linarith [t.2])) (nn _ _)
    refine up.trans (le_of_eq ?_)
    rw [swap c (fun u => s.layer u = k + 1) (fun j => s.layer j = k) fun u j h => by
      have := step u j (left_ne_zero_of_mul h); omega]
    refine sum_congr rfl fun j _ => ?_
    have f : W j = _ := force j
    have l := lever j
    have e : ∑ u, c u j = (∑ u, F u (some j)) * G (s.x j - 1/2) +
        (G (s.x j - 1/2 + 1) - G (s.x j - 1/2)) *
          ∑ u, F u (some j) * (p u (some j) - (s.x j - 1/2)) := by
      simp only [c, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [e]
    change _ = W j * (G (s.x j - 1/2) + (G (s.x j - 1/2 + 1) - G (s.x j - 1/2)) *
      (P j - (s.x j - 1/2))) - (G (s.x j - 1/2) + G (s.x j - 1/2 + 1))/2
    linear_combination (-(G (s.x j - 1/2 + 1) - G (s.x j - 1/2))) * l - G (s.x j - 1/2) * f
  · have pos (j) : 0 ≤ W j * g (s.x i - 1/2) 0 (P j) :=
      mul_nonneg (by linarith [W1 j]) (g_nonneg le_rfl zero_le_one _)
    refine le_trans ?_ (single_le_sum (fun j _ => pos j) (mem_filter.mpr ⟨mem_univ i, rfl⟩))
    refine (low i).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [W1 i]))
    simp only [g]
    linarith [le_max_left (P i - (s.x i - 1/2)) 0]

namespace Calc

/-! ## The program that the kernel runs

A table is a list of pairs for `y = HI, HI - 1/G, HI - 2/G, ...`: bounds for `Phi y` and for `Phi y + Phi (y+1)`
in units of `1/(G*u)`. Only `Nat` functions with fast kernel reduction are used.
-/

/-- one grid point `y` of a row: bounds for `Phi y`, `Phi' (y+1)`, `Phi y + Phi' (y+1)`, a single block at `y` and at
`y - 1/G`; `Phi'` is without at least one block -/
structure Rc where
  a : ℕ
  b : ℕ
  d : ℕ
  f : ℕ
  g : ℕ

def mx (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)
def mn (a b : ℕ) : ℕ := Nat.sub a (Nat.sub a b)

/-- lower to slopes `d0`, `d1` and extend to length `n` -/
noncomputable def caps (d0 d1 : ℕ) (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) :=
  Nat.rec (fun _ _ _ => []) (fun _ ih T c0 c1 =>
    List.rec ((Nat.add c0 d0, Nat.add c1 d1) :: ih [] (Nat.add c0 d0) (Nat.add c1 d1))
      (fun x xs _ => (mn x.1 (Nat.add c0 d0), mn x.1 (Nat.add c1 d1)) ::
        ih xs (mn x.1 (Nat.add c0 d0)) (mn x.1 (Nat.add c1 d1))) T) n

/-- records from the caps `K` at `y`, `K'` at `y+1` and the old table -/
noncomputable def recs (two : Bool) (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List Rc :=
  Nat.rec (fun _ _ _ => []) (fun _ ih K K' T =>
    ⟨(K.headD (0,0)).1, (K'.headD (0,0)).2,
      List.rec (Nat.add (K.headD (0,0)).1 (K'.headD (0,0)).2)
        (fun x _ _ => mn x.2 (Nat.add (K.headD (0,0)).1 (K'.headD (0,0)).2)) T,
      Bool.rec (K.headD (0,0)).1 (K.headD (0,0)).2 two,
      Bool.rec (K.tail.headD (0,0)).1 (K.tail.headD (0,0)).2 two⟩ :: ih K.tail K'.tail T.tail) n

section
variable (G u mu GG a0 f0 : ℕ)

def pr (j a b d : ℕ) : ℕ :=
  Nat.add (Nat.mul (mn j (Nat.sub G j)) d)
    (Nat.add (Nat.mul (Nat.sub G (Nat.add j j)) a) (Nat.mul (Nat.sub (Nat.add j j) G) b))
def kF (j : ℕ) (x : Rc) : ℕ :=
  Nat.add (Nat.mul 4 (pr G j x.a x.b x.d)) (Nat.add mu (Nat.mul (Nat.mul 2 (Nat.mul G u)) j))
def kH3 (j : ℕ) (x : Rc) : ℕ :=
  Nat.add (Nat.mul 4 (pr G j x.a x.b x.d)) (Nat.add mu (Nat.mul (Nat.mul 14 (Nat.mul G u)) j))
def kH2 (j : ℕ) (f : ℕ) : ℕ :=
  Nat.add (Nat.mul 4 (Nat.mul (Nat.sub G j) f))
    (Nat.add (Nat.add mu (Nat.mul 16 GG)) (Nat.mul (Nat.mul 6 (Nat.mul G u)) j))
def kA (j : ℕ) (x : Rc) : ℕ :=
  Nat.add (mx (Nat.mul (Nat.sub G j) (Nat.mul 4 x.f))
      (Nat.add (Nat.mul (Nat.sub G (Nat.succ j)) (Nat.mul 4 x.g)) (Nat.mul 2 (Nat.mul G u))))
    (Nat.add (Nat.sub x.g x.f) (Nat.add (Nat.mul (Nat.mul 2 (Nat.mul G u)) j) (Nat.mul 6 GG)))
def kh (j h : ℕ) (x x' : Rc) : ℕ := mx h (mx (kH2 G u mu GG j x.b) (kH3 G u mu j x'))
def kmA (j mA : ℕ) (x : Rc) : ℕ :=
  mx mA (mx (Nat.add (kF G u mu j x) (Nat.mul (Nat.mul 4 (Nat.mul G u)) j)) (kA G u GG j x))
def kmD (j h' mD : ℕ) (x x' : Rc) : ℕ :=
  mx mD (mx (Nat.add (kF G u mu j x) h') (Nat.add (Nat.mul 2 GG)
    (mx (Nat.add f0 (kH2 G u mu GG j x'.f)) (Nat.add a0 (kH3 G u mu j x')))))

/-- all positions `j/G` of the first two blocks for one `z` -/
noncomputable def go (w : ℕ) : ℕ → List Rc → List Rc → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (fun _ _ _ _ mA mD => (mA, mD)) (fun _ ih j L L' h mA mD =>
    List.rec (0,0) (fun x xs _ => List.rec (0,0) (fun x' xs' _ =>
      ih (Nat.succ j) xs xs' (kh G u mu GG j h x x') (kmA G u mu GG j mA x)
        (kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x')) L') L) w

/-- divide by `4 G`, rounded up -/
def up (x : ℕ) : ℕ := Nat.div (Nat.add x (Nat.sub (Nat.mul 4 G) 1)) (Nat.mul 4 G)
end

/-- the pair for one `z` -/
def fin2 (G GG : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  (up G (Nat.sub r.1 (Nat.mul 8 GG)), mx (up G (Nat.sub r.1 (Nat.mul 8 GG))) (up G (Nat.sub r.2 (Nat.mul 26 GG))))

def R0 : Rc := ⟨0,0,0,0,0⟩

noncomputable def outer (G u mu GG : ℕ) (n : ℕ) : List Rc → List Rc → List (ℕ × ℕ) :=
  Nat.rec (fun _ _ => []) (fun _ ih L L' =>
    fin2 G GG (go G u mu GG (Nat.mul (Nat.mul 4 G) (L.headD R0).a) (Nat.mul (Nat.mul 4 G) (L.headD R0).f)
      (Nat.succ G) 0 L L' 0 0 0) :: ih L.tail L'.tail) n

/-- shift by 1 -/
def sh {α : Type} (G : ℕ) (x : α) (L : List α) : List α := List.replicate G (L.headD x) ++ L

noncomputable def capt (G u Z m : ℕ) (T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  caps (Nat.mul m u) (Nat.mul (Nat.sub m 1) u) (Nat.succ (Nat.add Z G)) T (T.headD (0,0)).1 (T.headD (0,0)).1

noncomputable def recT (G u Z m : ℕ) (two : Bool) (T : List (ℕ × ℕ)) : List Rc :=
  recs two (Nat.add Z G) (capt G u Z m T) (sh G (0,0) (capt G u Z m T)) T

/-- the table of the next row, `Z` entries -/
noncomputable def step (G u Z m : ℕ) (two : Bool) (T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  outer G u (Nat.mul m u) (Nat.mul G (Nat.mul G u)) Z (recT G u Z m two T) (sh G R0 (recT G u Z m two T))

noncomputable def allLe : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
  List.rec (fun T => T.isEmpty) (fun x _ ih T =>
    List.rec false (fun y ys _ => and (Nat.ble x.1 y.1) (and (Nat.ble x.2 y.2) (ih ys))) T)

/-- the chord between the entries `i` and `i+1` is below one half at `l/1000` before `i+1` -/
def low (G u i l : ℕ) (T : List (ℕ × ℕ)) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.sub 1000 l) (T.getD (Nat.succ i) (0,0)).1) (Nat.mul l (T.getD i (0,0)).1))
    (Nat.mul 500 (Nat.mul G u))

/-- `n` more rows from row `k`; `all`: the stopping rule has to end the calculation -/
noncomputable def loop (G u Z N i l : ℕ) (all : Bool) (n : ℕ) : ℕ → List (ℕ × ℕ) → Bool :=
  Nat.rec (fun _ _ => Bool.not all) (fun _ ih k T =>
    and (low G u i l (step G u Z (mass N k) (Nat.ble k 3) T))
      (or (and (Nat.ble 4 k) (allLe (step G u Z (mass N k) (Nat.ble k 3) T) T))
        (ih (Nat.succ k) (step G u Z (mass N k) (Nat.ble k 3) T)))) n

noncomputable def run (G u HI len N i l : ℕ) (all : Bool) (n : ℕ) : Bool :=
  loop G u (Nat.succ (Nat.mul len G)) N i l all n 1 (List.replicate (Nat.succ (Nat.mul HI G)) (0,0))

/-! ## The runs of the program -/

set_option maxRecDepth 100000 in
theorem run_12 : run 6 100 3 5 12 12 550 true 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_13 : run 7 100 3 5 13 14 744 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_14 : run 6 100 3 5 14 11 228 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_15 : run 8 100 3 5 15 15 570 true 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_16 : run 6 100 3 5 16 11 858 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_17 : run 9 100 3 5 17 16 551 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_18 : run 7 100 3 5 18 12 638 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_19 : run 10 100 3 5 19 17 603 true 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_20 : run 9 100 3 5 20 15 862 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_21 : run 13 100 3 5 21 21 443 true 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_22 : run 11 100 3 5 22 17 345 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_23 : run 14 100 3 5 23 21 20 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_24 : run 19 100 3 5 24 29 835 true 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_25 : run 11 100 3 5 25 16 795 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_26 : run 11 100 3 5 26 15 257 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_27 : run 12 100 3 5 27 16 280 true 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_28 : run 13 100 3 5 28 17 360 true 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_29 : run 15 100 3 5 29 19 143 true 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_30 : run 19 100 3 5 30 24 459 true 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_31 : run 30 100 3 5 31 37 203 true 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_32 : run 12 100 3 5 32 14 256 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_33 : run 12 100 3 5 33 14 622 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_34 : run 12 100 3 5 34 14 975 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_35 : run 12 100 3 5 35 13 314 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_36 : run 11 100 3 5 36 12 754 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_37 : run 11 100 3 5 37 11 32 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_38 : run 11 100 3 5 38 11 327 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_39 : run 12 100 3 5 39 12 479 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_40 : run 12 100 3 5 40 12 774 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_42 : run 11 100 3 5 42 10 323 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_45 : run 15 100 3 5 45 13 125 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_48 : run 13 100 3 5 48 11 786 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_51 : run 15 100 3 5 51 12 703 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_53 : run 18 100 3 5 53 14 773 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_60 : run 20 100 4 5 60 33 185 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_64 : run 15 100 4 5 64 24 545 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_67 : run 18 100 4 5 67 28 221 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_69 : run 18 100 4 5 69 28 624 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_96 : run 20 100 4 5 96 26 380 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_160 : run 22 100 4 5 160 21 227 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_441 : run 20 100 4 5 441 7 54 false 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem run_582 : run 17 100 4 5 582 2 480 false 8 = true := by decide +kernel


/-! ## One row, single cuts -/

noncomputable def Phi {ι : Type} (R : Finset ι) (W P : ι → ℝ) (y : ℝ) : ℝ := ∑ j ∈ R, W j * max (P j - y) 0

noncomputable def tau (a w p z : ℝ) : ℝ :=
  w * (max (a-z) 0 + (max (a+1-z) 0 - max (a-z) 0) * (p-a)) - (max (a-z) 0 + max (a+1-z) 0)/2

theorem cut_zero {ι : Type} (S : Finset ι) (W P : ι → ℝ) (y : ℝ) : cut S W P y 0 = Phi S W P y := by
  simp [cut, Phi, g]

theorem pass_zero {ι : Type} (S : Finset ι) (a W P : ι → ℝ) (z : ℝ) :
    pass S a W P z 0 = ∑ j ∈ S, tau (a j) (W j) (P j) z := by
  simp [pass, tau, g]

/-- a block: load at least 1, pressure inside -/
def Blk (a w p : ℝ) : Prop := 1 ≤ w ∧ 1/2 ≤ w * (p - a) ∧ w * (p - a) ≤ w - 1/2

theorem Blk.pos {a w p : ℝ} (h : Blk a w p) : a < p := by
  obtain ⟨h1, h2, _⟩ := h
  by_contra hc
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ w) (by linarith : (0:ℝ) ≤ a - p)]

theorem tau_left {a w p z : ℝ} (h : a + 1 ≤ z) : tau a w p z = 0 := by
  unfold tau
  rw [max_eq_right (by linarith : a - z ≤ 0), max_eq_right (by linarith : a + 1 - z ≤ 0)]; ring

theorem tau_mid {a w p z : ℝ} (h : a ≤ z) (h' : z ≤ a + 1) :
    tau a w p z = (1 - (z - a)) * (w * (p - a) - 1/2) := by
  unfold tau
  rw [max_eq_right (by linarith : a - z ≤ 0), max_eq_left (by linarith : 0 ≤ a + 1 - z)]; ring

theorem tau_right {a w p z : ℝ} (h : z ≤ a) : tau a w p z = w * (p - z) - (a + 1/2 - z) := by
  unfold tau
  rw [max_eq_left (by linarith : 0 ≤ a - z), max_eq_left (by linarith : 0 ≤ a + 1 - z)]; ring

/-- what is used about a sum of positive parts -/
structure Nice (f : ℝ → ℝ) (m : ℝ) : Prop where
  conv : ∀ x y l, 0 ≤ l → l ≤ 1 → f ((1-l)*x + l*y) ≤ (1-l) * f x + l * f y
  anti : ∀ x y, x ≤ y → f y ≤ f x
  lip : ∀ x y, x ≤ y → f x ≤ f y + m * (y - x)
  nonneg : ∀ x, 0 ≤ f x

theorem nice_zero : Nice (fun _ => 0) 0 :=
  ⟨by intros; simp, by intros; simp, by intros; simp, by intros; simp⟩

section
variable {ι : Type} {R S : Finset ι} {a W P : ι → ℝ}

theorem Phi_nice {m : ℝ} (h : ∀ j ∈ R, 1 ≤ W j) (hm : ∑ j ∈ R, W j ≤ m) : Nice (Phi R W P) m := by
  constructor
  · intro x y l h0 h1
    unfold Phi
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hw := h j hj
    have : max (P j - ((1-l)*x + l*y)) 0 ≤ (1-l) * max (P j - x) 0 + l * max (P j - y) 0 := by
      have a1 := le_max_left (P j - x) 0
      have a2 := le_max_right (P j - x) 0
      have b1 := le_max_left (P j - y) 0
      have b2 := le_max_right (P j - y) 0
      have h1' : 0 ≤ 1 - l := by linarith
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left a1 h1', mul_le_mul_of_nonneg_left b1 h0]
      · positivity
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ W j)]
  · intro x y hxy
    refine Finset.sum_le_sum fun j hj => ?_
    have hw := h j hj
    exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by linarith)
  · intro x y hxy
    have : Phi R W P x ≤ Phi R W P y + (∑ j ∈ R, W j) * (y - x) := by
      unfold Phi
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hw := h j hj
      have : max (P j - x) 0 ≤ max (P j - y) 0 + (y - x) := by
        apply max_le
        · linarith [le_max_left (P j - y) 0]
        · linarith [le_max_right (P j - y) 0]
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ W j)]
    nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : (0:ℝ) ≤ y - x)]
  · intro x
    exact Finset.sum_nonneg fun j hj => mul_nonneg (by linarith [h j hj]) (le_max_right _ _)

theorem Phi_sub (h : ∀ j ∈ S, 1 ≤ W j) (hR : R ⊆ S) (y : ℝ) : Phi R W P y ≤ Phi S W P y :=
  Finset.sum_le_sum_of_subset_of_nonneg hR fun j hj _ =>
    mul_nonneg (by linarith [h j hj]) (le_max_right _ _)

/-- the first block of the right part, both cuts -/
theorem first_right {a w p z s : ℝ} (h : Blk a w p) (hz : z ≤ a) (hs : s = max 0 (z + 1 - a)) :
    tau a w p z + tau a w p (z+1) ≤
      w * max (p - z) 0 + (1-s) * (w * max (p - (z+1-s)) 0) - (2 - 3/2*s) := by
  have hp := h.pos
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : max (p - z) 0 = p - z := max_eq_left (by linarith)
  rcases le_total a (z+1) with c | c
  · have hs' : s = z + 1 - a := by rw [hs]; exact max_eq_right (by linarith)
    subst hs'
    rw [tau_right hz, tau_mid c (by linarith), e1, max_eq_left (by linarith)]
    linarith [show (1 - (z + 1 - a)) * (w * (p - a) - 1 / 2) = (1 - (z + 1 - a)) * (w * (p - (z + 1 - (z + 1 - a)))) -
      (1 - (z + 1 - a))/2 by ring]
  · have hs' : s = 0 := by rw [hs]; exact max_eq_left (by linarith)
    subst hs'
    rw [tau_right hz, tau_right c, e1, max_eq_left (by linarith)]
    linarith [show (1-(0:ℝ)) * (w * (p - (z+1-0))) = w * (p - (z+1)) by ring]

/-- a later block of the right part, both cuts -/
theorem later_right {a w p z s : ℝ} (h : Blk a w p) (h1 : s ≤ 1) (hz : z + 2 - s ≤ a) :
    tau a w p z + tau a w p (z+1) ≤
      w * max (p - z) 0 + (1-s) * (w * max (p - (z+1-s)) 0) + s * (w * max (p - (z+2-s)) 0) - (4 - 2*s) := by
  have hp := h.pos
  rw [tau_right (by linarith : z ≤ a), tau_right (by linarith : z + 1 ≤ a), max_eq_left (by linarith : 0 ≤ p - z),
    max_eq_left (by linarith : 0 ≤ p - (z+1-s)), max_eq_left (by linarith : 0 ≤ p - (z+2-s))]
  linarith [show (1-s) * (w * (p - (z+1-s))) + s * (w * (p - (z+2-s))) = w * (p - (z+1)) by ring]

theorem Phi_insert [DecidableEq ι] {b : ι} (hb : b ∈ R) (y : ℝ) :
    Phi R W P y = W b * max (P b - y) 0 + Phi (R.erase b) W P y :=
  (Finset.add_sum_erase R (fun j => W j * max (P j - y) 0) hb).symm

/-- all blocks begin at `z + 1 - s0` or later -/
theorem right [DecidableEq ι] (hR : ∀ j ∈ R, Blk (a j) (W j) (P j)) (hd : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → 1 ≤ |a j - a k|)
    (ne : R.Nonempty) {z s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 ≤ 1) (hz : ∀ j ∈ R, z + 1 - s0 ≤ a j) :
    ∃ s, 0 ≤ s ∧ s ≤ s0 ∧
      ((∃ b, R = {b} ∧ (∑ j ∈ R, tau (a j) (W j) (P j) z) + ∑ j ∈ R, tau (a j) (W j) (P j) (z+1) ≤
          Phi R W P z + (1-s) * Phi R W P (z+1-s) - (2 - 3/2*s)) ∨
       (∃ Q, Q ⊂ R ∧ Q.Nonempty ∧ (∑ j ∈ R, tau (a j) (W j) (P j) z) + ∑ j ∈ R, tau (a j) (W j) (P j) (z+1) ≤
          Phi R W P z + (1-s) * Phi R W P (z+1-s) + s * Phi Q W P (z+2-s) - (6 - 7/2*s))) := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image R a ne
  have hzb := hz b hb
  refine ⟨max 0 (z + 1 - a b), le_max_left _ _, max_le h0 (by linarith), ?_⟩
  set s := max 0 (z + 1 - a b) with hs
  have s0' : 0 ≤ s := le_max_left _ _
  have s1' : s ≤ 1 := max_le zero_le_one (by linarith)
  have hsb : z + 1 - a b ≤ s := le_max_right _ _
  have fb := first_right (hR b hb) (by linarith : z ≤ a b) hs
  have later : ∀ j ∈ R.erase b, tau (a j) (W j) (P j) z + tau (a j) (W j) (P j) (z+1) ≤
      W j * max (P j - z) 0 + (1-s) * (W j * max (P j - (z+1-s)) 0) + s * (W j * max (P j - (z+2-s)) 0) - (4 - 2*s) := by
    intro j hj
    obtain ⟨hjb, hj⟩ := Finset.mem_erase.1 hj
    have h2 := hd j hj b hb hjb
    rw [abs_of_nonneg (by linarith [hmin j hj])] at h2
    exact later_right (hR j hj) s1' (by linarith)
  have hsum := Finset.sum_le_sum later
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have e1 := (Finset.add_sum_erase R (fun j => tau (a j) (W j) (P j) z) hb).symm
  have e2 := (Finset.add_sum_erase R (fun j => tau (a j) (W j) (P j) (z+1)) hb).symm
  rw [e1, e2, Phi_insert hb z, Phi_insert hb (z+1-s)]
  rcases Finset.eq_empty_or_nonempty (R.erase b) with e | e
  · left
    refine ⟨b, ?_, ?_⟩
    · rw [← Finset.insert_erase hb, e]; rfl
    · rw [e]; simp only [Phi, Finset.sum_empty]; linarith
  · right
    refine ⟨R.erase b, Finset.erase_ssubset hb, e, ?_⟩
    have hc : (1:ℝ) ≤ ((R.erase b).card : ℝ) := by exact_mod_cast e.card_pos
    have := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 4 - 2*s)
    simp only [Phi] at *
    linarith

/-- one cut, all blocks begin at `z + 1 - t` or later -/
theorem right_one (hR : ∀ j ∈ R, Blk (a j) (W j) (P j)) (ne : R.Nonempty) {z t : ℝ} (h1 : t ≤ 1)
    (hz : ∀ j ∈ R, z + 1 - t ≤ a j) :
    ∑ j ∈ R, tau (a j) (W j) (P j) z ≤ Phi R W P z - (3/2 - t) := by
  have hj : ∀ j ∈ R, tau (a j) (W j) (P j) z ≤ W j * max (P j - z) 0 - (3/2 - t) := fun j hj => by
    have := (hR j hj).pos
    have := hz j hj
    rw [tau_right (by linarith), max_eq_left (by linarith)]
    linarith
  have := Finset.sum_le_sum hj
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  have hc : (1:ℝ) ≤ (R.card : ℝ) := by exact_mod_cast ne.card_pos
  have := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 3/2 - t)
  simp only [Phi]
  linarith

/-- the straddling block, with the convexity of the others -/
theorem straddle {t z : ℝ} (hS : ∀ j ∈ S, 1 ≤ W j) (hR : R ⊆ S) (h0 : 0 ≤ t) (h1 : t ≤ 1) {b : ι} (hb : b ∈ S)
    (hbR : b ∉ R) (hp : z - t ≤ P b) :
    (1-t) * (W b * (P b - (z - t))) + Phi R W P z ≤ (1-t) * Phi S W P (z-t) + t * Phi R W P (z-t+1) := by
  classical
  have hn := Phi_nice (P := P) (fun j hj => hS j (hR hj)) (le_refl (∑ j ∈ R, W j))
  have c := hn.conv (z-t) (z-t+1) t h0 h1
  rw [show (1-t)*(z-t) + t*(z-t+1) = z by ring] at c
  have : W b * (P b - (z-t)) + Phi R W P (z-t) ≤ Phi S W P (z-t) := by
    have h := Phi_sub (P := P) hS (Finset.insert_subset hb hR) (z-t)
    rw [show Phi (insert b R) W P (z-t) = W b * max (P b - (z-t)) 0 + Phi R W P (z-t) from Finset.sum_insert hbR,
      max_eq_left (by linarith)] at h
    exact h
  nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - t)]
end

/-- the function of the first two blocks in the main case -/
noncomputable def Fr (f h : ℝ → ℝ) (z t : ℝ) : ℝ := (1-t) * f (z-t) + t * h (z-t+1) - (1-t)/2
/-- right part with one block -/
noncomputable def H1 (f : ℝ → ℝ) (z s : ℝ) : ℝ := (1-s) * f (z+1-s) - (2 - 3/2*s)
/-- right part with at least two blocks -/
noncomputable def H2 (f h : ℝ → ℝ) (z s : ℝ) : ℝ := (1-s) * f (z+1-s) + s * h (z+2-s) - (6 - 7/2*s)

/-- The case list for a row: `V1` for one cut at `z`, `V2` for the two cuts `z` and `z+1`. -/
inductive Cases {ι : Type} (S : Finset ι) (W P : ι → ℝ) (r : ℕ) (z V1 V2 : ℝ) : Prop
  | none : V1 ≤ 0 → V2 ≤ 0 → Cases S W P r z V1 V2
  | one (T : Finset ι) (t : ℝ) : T ⊆ S → (2 ≤ r → T ⊂ S) → 0 ≤ t → t ≤ 1 →
      V1 ≤ (1-t) * (Phi T W P (z-t) - 1/2) → V2 ≤ (1-t) * (Phi T W P (z-t) - 1/2) → Cases S W P r z V1 V2
  | two (R : Finset ι) (t s : ℝ) : R ⊂ S → 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ t →
      V1 ≤ Fr (Phi S W P) (Phi R W P) z t - (3/2 - t) →
      (V2 ≤ Fr (Phi S W P) (Phi R W P) z t + H1 (Phi R W P) z s ∨
        ∃ Q, Q ⊂ S ∧ V2 ≤ Fr (Phi S W P) (Phi R W P) z t + H2 (Phi S W P) (Phi Q W P) z s) → Cases S W P r z V1 V2
  | rightOne (T : Finset ι) (s : ℝ) : T ⊆ S → (2 ≤ r → T ⊂ S) → 0 ≤ s → s ≤ 1 →
      V1 ≤ (1-0) * (Phi T W P (z-0) - 1/2) → V2 ≤ Phi T W P z + H1 (Phi T W P) z s → Cases S W P r z V1 V2
  | rightTwo (Q : Finset ι) (s : ℝ) : Q ⊂ S → 0 ≤ s → s ≤ 1 →
      V1 ≤ Fr (Phi S W P) (Phi Q W P) z 0 - (3/2 - 0) →
      V2 ≤ Phi S W P z + H2 (Phi S W P) (Phi Q W P) z s → Cases S W P r z V1 V2

theorem cases_row {ι : Type} {S : Finset ι} {a W P : ι → ℝ} {m r : ℕ} (h : Row S a W P m r) (hr : r ≤ 2) (z : ℝ) :
    Cases S W P r z (∑ j ∈ S, tau (a j) (W j) (P j) z)
      ((∑ j ∈ S, tau (a j) (W j) (P j) z) + ∑ j ∈ S, tau (a j) (W j) (P j) (z+1)) := by
  classical
  obtain ⟨hcard, -, hB, hd⟩ := h
  have hB : ∀ j ∈ S, Blk (a j) (W j) (P j) := hB
  have hW : ∀ j ∈ S, 1 ≤ W j := fun j hj => (hB j hj).1
  set T := S.filter (fun j => z < a j + 1) with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have e1 : ∑ j ∈ S, tau (a j) (W j) (P j) z = ∑ j ∈ T, tau (a j) (W j) (P j) z := by
    symm
    refine Finset.sum_subset hTS fun j hj hj' => tau_left ?_
    by_contra hc
    exact hj' (Finset.mem_filter.2 ⟨hj, by linarith⟩)
  have e2 : ∑ j ∈ S, tau (a j) (W j) (P j) (z+1) = ∑ j ∈ T, tau (a j) (W j) (P j) (z+1) := by
    symm
    refine Finset.sum_subset hTS fun j hj hj' => tau_left ?_
    by_contra hc
    exact hj' (Finset.mem_filter.2 ⟨hj, by linarith⟩)
  rw [e1, e2]
  have single : ∀ b, T = {b} → 2 ≤ r → T ⊂ S := fun b hb h2 => by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hTS, fun e => ?_⟩
    rw [← e, hb, Finset.card_singleton] at hcard
    omega
  rcases T.eq_empty_or_nonempty with e | ne
  · rw [e]; exact .none (by simp) (by simp)
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image T a ne
  have hbS := hTS hb
  have hbz : z < a b + 1 := (Finset.mem_filter.1 hb).2
  have hdT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → 1 ≤ |a j - a k| := fun j hj k hk => hd j (hTS hj) k (hTS hk)
  have hBT : ∀ j ∈ T, Blk (a j) (W j) (P j) := fun j hj => hB j (hTS hj)
  rcases le_or_gt (a b) z with c | c
  · -- a block over the cut
    have hsep : ∀ j ∈ T.erase b, z + 1 - (z - a b) ≤ a j := fun j hj => by
      obtain ⟨hjb, hj⟩ := Finset.mem_erase.1 hj
      have h2 := hdT j hj b hb hjb
      rw [abs_of_nonneg (by linarith [hmin j hj])] at h2
      linarith
    have m1 := tau_mid (w := W b) (p := P b) c hbz.le
    have m2 := tau_left (w := W b) (p := P b) (by linarith : a b + 1 ≤ z + 1)
    have s1 := (Finset.add_sum_erase T (fun j => tau (a j) (W j) (P j) z) hb).symm
    have s2 := (Finset.add_sum_erase T (fun j => tau (a j) (W j) (P j) (z+1)) hb).symm
    rw [s1, s2, m1, m2]
    rcases (T.erase b).eq_empty_or_nonempty with e | e
    · have hTb : T = {b} := by rw [← Finset.insert_erase hb, e]; rfl
      have hP : Phi T W P (z - (z - a b)) = W b * (P b - a b) := by
        rw [hTb]; simp only [Phi, Finset.sum_singleton]
        rw [max_eq_left (by linarith [(hB b hbS).pos])]; ring
      refine .one T (z - a b) hTS (single b hTb) (by linarith) (by linarith) ?_ ?_ <;> rw [e, hP] <;> simp
    · have hRS : T.erase b ⊂ S := lt_of_lt_of_le (Finset.erase_ssubset hb) hTS
      have hBR : ∀ j ∈ T.erase b, Blk (a j) (W j) (P j) := fun j hj => hBT j (Finset.mem_of_mem_erase hj)
      have st := straddle (P := P) (t := z - a b) (z := z) hW hRS.1 (by linarith) (by linarith) hbS
        (Finset.notMem_erase b T) (by linarith [(hB b hbS).pos])
      rw [show z - (z - a b) = a b by ring] at st
      have r1 := right_one hBR e (by linarith : z - a b ≤ 1) hsep
      obtain ⟨s, s0, s1, H⟩ := right hBR
        (fun j hj k hk => hdT j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk)) e
        (by linarith : 0 ≤ z - a b) (by linarith) hsep
      refine .two (T.erase b) (z - a b) s hRS (by linarith) (by linarith) s0 s1 ?_ ?_
      · unfold Fr; rw [show z - (z - a b) = a b by ring]; linarith
      · rcases H with ⟨_, -, H⟩ | ⟨Q, hQ, -, H⟩
        · left; unfold Fr H1; rw [show z - (z - a b) = a b by ring]; linarith
        · right
          refine ⟨Q, hQ.trans hRS, ?_⟩
          have := mul_le_mul_of_nonneg_left (Phi_sub (P := P) hW hRS.1 (z+1-s)) (by linarith : 0 ≤ 1 - s)
          unfold Fr H2; rw [show z - (z - a b) = a b by ring]; linarith
  · -- all blocks to the right of the cut
    have hz : ∀ j ∈ T, z + 1 - 1 ≤ a j := fun j hj => by linarith [hmin j hj]
    obtain ⟨s, s0, s1, H⟩ := right hBT hdT ne zero_le_one le_rfl hz
    have r1 := right_one hBT ne le_rfl hz
    have hTz := Phi_sub (P := P) hW hTS z
    rcases H with ⟨b', hb', H⟩ | ⟨Q, hQ, hQ0, H⟩
    · refine .rightOne T s hTS (single b' hb') s0 s1 ?_ ?_
      · rw [show z - 0 = z by ring]; linarith
      · unfold H1; linarith
    · refine .rightTwo Q s (lt_of_lt_of_le hQ hTS) s0 s1 ?_ ?_
      · have hT2 : (∑ j ∈ T, tau (a j) (W j) (P j) z) ≤ Phi T W P z - 2 := by
          have e : (T.erase b).Nonempty := by
            by_contra hc
            rw [Finset.not_nonempty_iff_eq_empty] at hc
            have hTb : T = {b} := by rw [← Finset.insert_erase hb, hc]; rfl
            rw [hTb, Finset.ssubset_singleton_iff] at hQ
            exact hQ0.ne_empty hQ
          have r2 := right_one (z := z) (t := 0) (fun j hj => hBT j (Finset.mem_of_mem_erase hj)) e zero_le_one
            (fun j hj => by
              obtain ⟨hjb, hj⟩ := Finset.mem_erase.1 hj
              have h2 := hdT j hj b hb hjb
              rw [abs_of_nonneg (by linarith [hmin j hj])] at h2
              linarith)
          rw [← Finset.add_sum_erase T (fun j => tau (a j) (W j) (P j) z) hb, Phi_insert hb z,
            tau_right (by linarith : z ≤ a b), max_eq_left (by linarith [(hB b hbS).pos] : 0 ≤ P b - z)]
          linarith
        unfold Fr; rw [show z - 0 = z by ring]; linarith
      · have := mul_le_mul_of_nonneg_left (Phi_sub (P := P) hW hTS (z+1-s)) (by linarith : 0 ≤ 1 - s)
        unfold H2; linarith

/-! ## From the grid to all positions -/

theorem mx_eq (a b : ℕ) : mx a b = max a b := by unfold mx; simp only [Nat.add_eq, Nat.sub_eq]; omega
theorem mn_eq (a b : ℕ) : mn a b = min a b := by unfold mn; simp only [Nat.sub_eq]; omega

/-- the chord estimate -/
theorem chord {f h : ℝ → ℝ} {m m' : ℝ} (hf : Nice f m) (hh : Nice h m') {d y t l t0 : ℝ} (hd : 0 ≤ d) (l0 : 0 ≤ l)
    (l1 : l ≤ 1) (ht0 : 0 ≤ t0) (ht1 : t0 + d ≤ 1) (ht : t = t0 + l*d) :
    (1-t) * f (y-t) + t * h (y-t) ≤ (1-l) * ((1-t0) * f (y-t0) + t0 * h (y-t0)) +
      l * ((1-(t0+d)) * f (y-(t0+d)) + (t0+d) * h (y-(t0+d))) + m*d^2/4 := by
  have cf := hf.conv (y-t0) (y-(t0+d)) l l0 l1
  have ch := hh.conv (y-t0) (y-(t0+d)) l l0 l1
  rw [show (1-l)*(y-t0) + l*(y-(t0+d)) = y - t by rw [ht]; ring] at cf ch
  have lf := hf.lip (y-(t0+d)) (y-t0) (by linarith)
  have lh := hh.anti (y-(t0+d)) (y-t0) (by linarith)
  rw [show y - t0 - (y - (t0+d)) = d by ring] at lf
  have hld : l*d ≤ d := by nlinarith
  have t0' : 0 ≤ t := by rw [ht]; nlinarith [mul_nonneg l0 hd]
  have t1' : t ≤ 1 := by rw [ht]; linarith
  have a1 := mul_le_mul_of_nonneg_left cf (by linarith : 0 ≤ 1 - t)
  have a2 := mul_le_mul_of_nonneg_left ch t0'
  have q0 : 0 ≤ l*(1-l) := mul_nonneg l0 (by linarith)
  have q1 : l*(1-l) ≤ 1/4 := by nlinarith [sq_nonneg (l - 1/2)]
  set f0 := f (y-t0); set f1 := f (y-(t0+d)); set h0 := h (y-t0); set h1 := h (y-(t0+d))
  have m0 : 0 ≤ m*d := by linarith [hf.anti (y-(t0+d)) (y-t0) (by linarith)]
  have b1 : l*(1-l)*d*(f1 - f0 - (h1 - h0)) ≤ l*(1-l)*d*(m*d) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg q0 hd)
  have b2 : l*(1-l)*(d*(m*d)) ≤ 1/4*(d*(m*d)) := mul_le_mul_of_nonneg_right q1 (mul_nonneg hd m0)
  have e : (1-t)*((1-l)*f0 + l*f1) + t*((1-l)*h0 + l*h1) = (1-l)*((1-t0)*f0 + t0*h0) +
      l*((1-(t0+d))*f1 + (t0+d)*h1) + l*(1-l)*d*(f1 - f0 - (h1 - h0)) := by rw [ht]; ring
  nlinarith

/-- a position in units of `1/G` -/
theorem cell {G : ℕ} (hG : 0 < G) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ (j : ℕ) (l : ℝ), j + 1 ≤ G ∧ 0 ≤ l ∧ l ≤ 1 ∧ t * G = j + l := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rcases eq_or_lt_of_le h1 with h | h
  · refine ⟨G - 1, 1, by omega, zero_le_one, le_rfl, ?_⟩
    rw [h, Nat.cast_sub hG]; simp
  · have h2 : 0 ≤ t * G := by positivity
    refine ⟨⌊t*G⌋₊, t*G - ⌊t*G⌋₊, ?_, by linarith [Nat.floor_le h2], by linarith [Nat.lt_floor_add_one (t*G)], by ring⟩
    exact Nat.succ_le_of_lt ((Nat.floor_lt h2).2 (by nlinarith))

/-- the chord estimate in units of `1/(4 G U)`, `U = G u` -/
theorem chordU {f h : ℝ → ℝ} {m m' : ℝ} (hf : Nice f m) (hh : Nice h m') {G u : ℕ} (hG : 0 < G) {y t l : ℝ} {j : ℕ}
    (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l) {X : ℕ → ℝ}
    (hX : ∀ i ≤ G, 4 * (((G:ℝ)-i) * (f (y - i/G) * (G*u)) + i * (h (y - i/G) * (G*u))) ≤ X i) :
    ((1-t) * f (y-t) + t * h (y-t)) * (4*G*(G*u)) ≤ (1-l) * X j + l * X (j+1) + m*u := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hj' : (j:ℝ) + 1 ≤ G := by exact_mod_cast hj
  have hU : (0:ℝ) ≤ 4*G*(G*u) := by positivity
  have c := chord hf hh (d := 1/G) (y := y) (t := t) (l := l) (t0 := j/G) (by positivity) l0 l1 (by positivity)
    (by rw [← add_div, div_le_one hG']; exact hj') (by field_simp; exact ht)
  have x0 := hX j (by omega)
  have x1 := hX (j+1) hj
  rw [show (j:ℝ)/G + 1/G = ((j+1:ℕ):ℝ)/G by push_cast; ring] at c
  have c := mul_le_mul_of_nonneg_right c hU
  have e : ∀ (i : ℕ) (p q : ℝ), ((1-(i:ℝ)/G)*p + i/G*q)*(4*G*(G*u)) = 4*(((G:ℝ)-i)*(p*(G*u)) + i*(q*(G*u))) := by
    intro i p q; field_simp
  have s3 : ∀ p q r K : ℝ, ((1-l)*p + l*q + r)*K = (1-l)*(p*K) + l*(q*K) + r*K := by intros; ring
  rw [s3, e, e,
    show m*(1/(G:ℝ))^2/4*(4*G*(G*u)) = m*u by field_simp] at c
  linarith [mul_le_mul_of_nonneg_left x0 (by linarith : 0 ≤ 1-l), mul_le_mul_of_nonneg_left x1 l0]

theorem pr_ge {G j a b d : ℕ} {x y : ℝ} (hj : j ≤ G) (ha : x ≤ a) (hb : y ≤ b) (hd : x + y ≤ d) :
    ((G:ℝ)-j) * x + j * y ≤ pr G j a b d := by
  have hj' : (j:ℝ) ≤ G := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := by positivity
  have e : pr G j a b d = min j (G-j) * d + ((G-(j+j)) * a + (j+j-G) * b) := by
    rw [← mn_eq]; rfl
  rw [e]
  rcases le_total (j+j) G with h | h
  · rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    have h' : (j:ℝ)+j ≤ G := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hd j0, mul_le_mul_of_nonneg_left ha (by linarith : (0:ℝ) ≤ G-(j+j))]
  · rw [min_eq_right (by omega), Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h, Nat.cast_sub hj]
    have h' : (G:ℝ) ≤ j+j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hd (by linarith : (0:ℝ) ≤ G-j),
      mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ (j+j)-G)]

/-- what one record says about a row; `U` is the unit, `e` the grid step -/
structure Val {ι : Type} (S : Finset ι) (W P : ι → ℝ) (r : ℕ) (U e : ℝ) (x : Rc) (y : ℝ) : Prop where
  a : Phi S W P y * U ≤ x.a
  b : ∀ R, R ⊂ S → Phi R W P (y+1) * U ≤ x.b
  d : ∀ R, R ⊂ S → Phi S W P y * U + Phi R W P (y+1) * U ≤ x.d
  f : ∀ T, T ⊆ S → (2 ≤ r → T ⊂ S) → Phi T W P y * U ≤ x.f
  g : ∀ T, T ⊆ S → (2 ≤ r → T ⊂ S) → Phi T W P (y-e) * U ≤ x.g

/-- what the program compares for one `z` -/
structure Cell (G u mu a0 f0 : ℕ) (x x' : ℕ → Rc) (hb : ℕ → ℕ) (mA mD : ℕ) : Prop where
  h1 : ∀ j ≤ G, kH2 G u mu (G*(G*u)) j (x j).b ≤ hb j
  h2 : ∀ j ≤ G, kH3 G u mu j (x' j) ≤ hb j
  h3 : ∀ j, j + 1 ≤ G → hb j ≤ hb (j+1)
  d1 : ∀ j ≤ G, kF G u mu j (x j) + hb j ≤ mD
  d2 : ∀ j ≤ G, 2*(G*(G*u)) + (f0 + kH2 G u mu (G*(G*u)) j (x' j).f) ≤ mD
  d3 : ∀ j ≤ G, 2*(G*(G*u)) + (a0 + kH3 G u mu j (x' j)) ≤ mD
  a1 : ∀ j ≤ G, kF G u mu j (x j) + 4*(G*u)*j ≤ mA
  a2 : ∀ j ≤ G, kA G u (G*(G*u)) j (x j) ≤ mA

section
variable {ι : Type} {S : Finset ι} {a W P : ι → ℝ} {m r : ℕ} {G u : ℕ}

theorem nice_row (h : Row S a W P m r) {R : Finset ι} (hR : R ⊆ S) : Nice (Phi R W P) m := by
  refine Phi_nice (fun j hj => (h.2.2.1 j (hR hj)).1) (le_trans ?_ h.2.1)
  exact Finset.sum_le_sum_of_subset_of_nonneg hR fun j hj _ => by linarith [(h.2.2.1 j hj).1]

theorem Nice.shift {f : ℝ → ℝ} {m : ℝ} (h : Nice f m) : Nice (fun y => f (y+1)) m := by
  refine ⟨fun x y l h0 h1 => ?_, fun x y hxy => h.anti _ _ (by linarith), fun x y hxy => ?_, fun x => h.nonneg _⟩
  · rw [show (1-l)*x + l*y + 1 = (1-l)*(x+1) + l*(y+1) by ring]; exact h.conv _ _ _ h0 h1
  · have := h.lip (x+1) (y+1) (by linarith)
    rwa [show y + 1 - (x+1) = y - x by ring] at this

/-- the pair with weights `1-t`, `t` at `y - t` -/
theorem pairU (h : Row S a W P m r) (hG : 0 < G) {x : ℕ → Rc} {y t l e : ℝ} {j : ℕ}
    (hx : ∀ i ≤ G, Val S W P r (G*u) e (x i) (y - i/G)) (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l)
    {R : Finset ι} (hR : R ⊂ S) :
    ((1-t) * Phi S W P (y-t) + t * Phi R W P (y-t+1)) * (4*G*(G*u)) ≤
      (1-l) * (4 * pr G j (x j).a (x j).b (x j).d) +
      l * (4 * pr G (j+1) (x (j+1)).a (x (j+1)).b (x (j+1)).d) + m*u := by
  have := chordU (nice_row h (Finset.Subset.refl S)) (nice_row h hR.1).shift (u := u) hG hj l0 l1 ht (y := y)
    (X := fun i => 4 * (pr G i (x i).a (x i).b (x i).d : ℝ)) (fun i hi => by
      have v := hx i hi
      exact mul_le_mul_of_nonneg_left (pr_ge hi v.a (v.b R hR) (v.d R hR)) (by norm_num))
  exact this

/-- one function with weight `1-t` at `y - t` -/
theorem oneU (h : Row S a W P m r) (hG : 0 < G) {b : ℕ → ℕ} {y t l : ℝ} {j : ℕ} {R : Finset ι} (hR : R ⊆ S)
    (hx : ∀ i ≤ G, Phi R W P (y - i/G) * (G*u) ≤ b i) (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l) :
    ((1-t) * Phi R W P (y-t)) * (4*G*(G*u)) ≤
      (1-l) * (4 * (((G:ℝ)-j) * b j)) + l * (4 * (((G:ℝ)-(j+1:ℕ)) * b (j+1))) + m*u := by
  have := chordU (nice_row h hR) nice_zero (u := u) hG hj l0 l1 ht (y := y)
    (X := fun i => 4 * (((G:ℝ)-i) * b i)) (fun i hi => by
      have hi' : (i:ℝ) ≤ G := by exact_mod_cast hi
      have := mul_le_mul_of_nonneg_left (hx i hi) (by linarith : (0:ℝ) ≤ G - i)
      simp only [zero_mul, mul_zero, add_zero]
      linarith)
  simpa using this
end

theorem kF_cast (G u mu j : ℕ) (x : Rc) :
    (kF G u mu j x : ℝ) = 4 * pr G j x.a x.b x.d + (mu + 2*(G*u)*j) := by
  have : kF G u mu j x = 4 * pr G j x.a x.b x.d + (mu + 2*(G*u)*j) := rfl
  rw [this]; push_cast; ring
theorem kH3_cast (G u mu j : ℕ) (x : Rc) :
    (kH3 G u mu j x : ℝ) = 4 * pr G j x.a x.b x.d + (mu + 14*(G*u)*j) := by
  have : kH3 G u mu j x = 4 * pr G j x.a x.b x.d + (mu + 14*(G*u)*j) := rfl
  rw [this]; push_cast; ring
theorem kH2_cast {G j : ℕ} (hj : j ≤ G) (u mu f : ℕ) :
    (kH2 G u mu (G*(G*u)) j f : ℝ) = 4 * (((G:ℝ)-j) * f) + (mu + 16*(G*(G*u)) + 6*(G*u)*j) := by
  have : kH2 G u mu (G*(G*u)) j f = 4 * ((G-j) * f) + (mu + 16*(G*(G*u)) + 6*(G*u)*j) := rfl
  rw [this]; push_cast [Nat.cast_sub hj]; ring
theorem kA_ge {G j : ℕ} (hj : j + 1 ≤ G) (u : ℕ) (x : Rc) :
    ∃ q : ℝ, 0 ≤ q ∧ (x.g:ℝ) - x.f ≤ q ∧
      4*(((G:ℝ)-j)*x.f) + q + 2*(G*u)*j + 6*(G*(G*u)) ≤ kA G u (G*(G*u)) j x ∧
      4*(((G:ℝ)-j-1)*x.g) + 2*(G*u) + q + 2*(G*u)*j + 6*(G*(G*u)) ≤ kA G u (G*(G*u)) j x := by
  have e : kA G u (G*(G*u)) j x = max ((G-j)*(4*x.f)) ((G-(j+1))*(4*x.g) + 2*(G*u)) +
      ((x.g-x.f) + (2*(G*u)*j + 6*(G*(G*u)))) := by rw [← mx_eq]; rfl
  refine ⟨((x.g - x.f : ℕ):ℝ), Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · have : x.g ≤ (x.g - x.f) + x.f := by omega
    have : (x.g:ℝ) ≤ ((x.g - x.f : ℕ):ℝ) + x.f := by exact_mod_cast this
    linarith
  · have := le_max_left ((G-j)*(4*x.f)) ((G-(j+1))*(4*x.g) + 2*(G*u))
    have h : (G-j)*(4*x.f) + ((x.g-x.f) + (2*(G*u)*j + 6*(G*(G*u)))) ≤ kA G u (G*(G*u)) j x := by rw [e]; omega
    have h : (((G-j)*(4*x.f) + ((x.g-x.f) + (2*(G*u)*j + 6*(G*(G*u)))) : ℕ):ℝ) ≤ kA G u (G*(G*u)) j x := by
      exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_add] at h
    push_cast [Nat.cast_sub (by omega : j ≤ G)] at h
    linarith
  · have := le_max_right ((G-j)*(4*x.f)) ((G-(j+1))*(4*x.g) + 2*(G*u))
    have h : ((G-(j+1))*(4*x.g) + 2*(G*u)) + ((x.g-x.f) + (2*(G*u)*j + 6*(G*(G*u)))) ≤ kA G u (G*(G*u)) j x := by
      rw [e]; omega
    have h : ((((G-(j+1))*(4*x.g) + 2*(G*u)) + ((x.g-x.f) + (2*(G*u)*j + 6*(G*(G*u)))) : ℕ):ℝ) ≤
      kA G u (G*(G*u)) j x := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at h
    push_cast [Nat.cast_sub hj] at h
    linarith

/-- the running maximum of the right parts, for `s ≤ t` -/
theorem mix {G : ℕ} {hb : ℕ → ℕ} (h : ∀ j, j + 1 ≤ G → hb j ≤ hb (j+1)) {i j : ℕ} {l n : ℝ} (hj : j + 1 ≤ G)
    (l0 : 0 ≤ l) (l1 : l ≤ 1) (n0 : 0 ≤ n) (n1 : n ≤ 1) (hij : (i:ℝ) + n ≤ j + l) :
    (1-n) * (hb i : ℝ) + n * hb (i+1) ≤ (1-l) * hb j + l * hb (j+1) := by
  have mono : ∀ q p, p ≤ q → q ≤ G → hb p ≤ hb q := by
    intro q; induction q with
    | zero => intro p hp _; rw [Nat.le_zero.1 hp]
    | succ q ih =>
      intro p hp hq
      rcases Nat.lt_or_ge p (q+1) with c | c
      · exact (ih p (by omega) (by omega)).trans (h q hq)
      · rw [le_antisymm hp c]
  have s1 : (hb j : ℝ) ≤ hb (j+1) := by exact_mod_cast h j hj
  rcases lt_trichotomy i j with c | c | c
  · have a1 : (hb i : ℝ) ≤ hb j := by exact_mod_cast mono j i c.le (by omega)
    have a2 : (hb (i+1) : ℝ) ≤ hb j := by exact_mod_cast mono j (i+1) c (by omega)
    nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1-n), mul_le_mul_of_nonneg_left a2 n0,
      mul_le_mul_of_nonneg_left s1 l0]
  · subst c
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : n ≤ l) (by linarith : (0:ℝ) ≤ hb (i+1) - hb i)]
  · have c' : (j:ℝ) + 1 ≤ i := by exact_mod_cast c
    have hi : i = j + 1 := by
      have : (i:ℝ) ≤ j + 1 := by linarith
      have : i ≤ j + 1 := by exact_mod_cast this
      omega
    have : n = 0 := by linarith
    have : l = 1 := by linarith
    subst_vars; simp

section
variable {ι : Type} {S : Finset ι} {a W P : ι → ℝ} {m r : ℕ} {G u : ℕ} {x x' : ℕ → Rc} {hb : ℕ → ℕ} {mA mD : ℕ} {z : ℝ}

theorem one_sound (h : Row S a W P m r) (hG : 0 < G)
    (hx : ∀ i ≤ G, Val S W P r (G*u) (1/G) (x i) (z - i/G))
    (c : ∀ j ≤ G, kA G u (G*(G*u)) j (x j) ≤ mA) {T : Finset ι} {t : ℝ} (hT : T ⊆ S) (hT' : 2 ≤ r → T ⊂ S)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ((1-t) * (Phi T W P (z-t) - 1/2)) * (4*G*(G*u)) ≤ mA - 8*(G*(G*u)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨j, l, hj, l0, l1, ht⟩ := cell hG t0 t1
  have hj' : (j:ℝ) + 1 ≤ G := by exact_mod_cast hj
  have v := hx j (by omega)
  have cv := (nice_row h hT).conv (z - j/G) (z - j/G - 1/G) l l0 l1
  rw [show (1-l)*(z - j/G) + l*(z - j/G - 1/G) = z - t by field_simp; linarith] at cv
  have cv := mul_le_mul_of_nonneg_right cv (by positivity : (0:ℝ) ≤ G*u)
  have b0 := mul_le_mul_of_nonneg_left (v.f T hT hT') (by linarith : 0 ≤ 1 - l)
  have b1 := mul_le_mul_of_nonneg_left (v.g T hT hT') l0
  obtain ⟨q, q0, q1, k0, k1⟩ := kA_ge hj u (x j)
  have hc : (kA G u (G*(G*u)) j (x j) : ℝ) ≤ mA := by exact_mod_cast c j (by omega)
  set f0 : ℝ := (((x j).f : ℕ) : ℝ)
  set g0 : ℝ := (((x j).g : ℕ) : ℝ)
  have key : Phi T W P (z-t) * (G*u) ≤ (1-l)*f0 + l*g0 := by linarith
  have e : ((1-t) * (Phi T W P (z-t) - 1/2)) * (4*G*(G*u)) =
      4*((G - j - l) * (Phi T W P (z-t) * (G*u) - (G*u)/2)) := by
    rw [show (G:ℝ) - j - l = (1-t)*G by linarith]; ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ (G:ℝ) - j - l)
  have qq : 4*(l*(1-l))*(g0 - f0) ≤ q := by
    have w0 : 0 ≤ 4*(l*(1-l)) := by nlinarith
    have w1 : 4*(l*(1-l)) ≤ 1 := by nlinarith [sq_nonneg (l - 1/2)]
    nlinarith [mul_le_mul_of_nonneg_left q1 w0, mul_le_mul_of_nonneg_right w1 q0]
  have k0' := mul_le_mul_of_nonneg_left (k0.trans hc) (by linarith : 0 ≤ 1 - l)
  have k1' := mul_le_mul_of_nonneg_left (k1.trans hc) l0
  have id : ((G:ℝ) - j - l)*((1-l)*f0 + l*g0) = (1-l)*((G-j)*f0) + l*((G-j-1)*g0) + l*(1-l)*(g0-f0) := by ring
  rw [id] at k
  nlinarith

theorem F_sound (h : Row S a W P m r) (hG : 0 < G)
    (hx : ∀ i ≤ G, Val S W P r (G*u) (1/G) (x i) (z - i/G)) {R : Finset ι} (hR : R ⊂ S) {t l : ℝ} {j : ℕ}
    (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l) :
    Fr (Phi S W P) (Phi R W P) z t * (4*G*(G*u)) ≤
      (1-l) * kF G u (m*u) j (x j) + l * kF G u (m*u) (j+1) (x (j+1)) - 2*(G*(G*u)) := by
  have p := pairU h hG hx hj l0 l1 ht hR
  rw [kF_cast, kF_cast]
  have e : Fr (Phi S W P) (Phi R W P) z t * (4*G*(G*u)) =
      ((1-t) * Phi S W P (z-t) + t * Phi R W P (z-t+1)) * (4*G*(G*u)) - 2*(G*(G*u)) + 2*(G*u)*(t*G) := by
    unfold Fr; ring
  rw [e, ht]
  push_cast
  linarith

theorem H1_sound (h : Row S a W P m r) (hG : 0 < G) {b : ℕ → ℕ} {R : Finset ι} (hR : R ⊆ S)
    (hx : ∀ i ≤ G, Phi R W P (z + 1 - i/G) * (G*u) ≤ b i) {t l : ℝ} {j : ℕ}
    (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l) :
    H1 (Phi R W P) z t * (4*G*(G*u)) ≤
      (1-l) * kH2 G u (m*u) (G*(G*u)) j (b j) + l * kH2 G u (m*u) (G*(G*u)) (j+1) (b (j+1)) - 24*(G*(G*u)) := by
  have p := oneU h hG hR hx hj l0 l1 ht
  rw [kH2_cast (by omega), kH2_cast hj]
  have e : H1 (Phi R W P) z t * (4*G*(G*u)) =
      ((1-t) * Phi R W P (z+1-t)) * (4*G*(G*u)) - 8*(G*(G*u)) + 6*(G*u)*(t*G) := by
    unfold H1; ring
  rw [e, ht]
  push_cast at *
  linarith

theorem H2_sound (h : Row S a W P m r) (hG : 0 < G)
    (hx : ∀ i ≤ G, Val S W P r (G*u) (1/G) (x' i) (z + 1 - i/G)) {R : Finset ι} (hR : R ⊂ S) {t l : ℝ} {j : ℕ}
    (hj : j + 1 ≤ G) (l0 : 0 ≤ l) (l1 : l ≤ 1) (ht : t * G = j + l) :
    H2 (Phi S W P) (Phi R W P) z t * (4*G*(G*u)) ≤
      (1-l) * kH3 G u (m*u) j (x' j) + l * kH3 G u (m*u) (j+1) (x' (j+1)) - 24*(G*(G*u)) := by
  have p := pairU h hG hx hj l0 l1 ht hR
  rw [kH3_cast, kH3_cast]
  have e : H2 (Phi S W P) (Phi R W P) z t * (4*G*(G*u)) =
      ((1-t) * Phi S W P (z+1-t) + t * Phi R W P (z+1-t+1)) * (4*G*(G*u)) - 24*(G*(G*u)) + 14*(G*u)*(t*G) := by
    unfold H2; rw [show z + 2 - t = z + 1 - t + 1 by ring]; ring
  rw [e, ht]
  push_cast
  linarith

theorem conv_le {l p q M : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hp : p ≤ M) (hq : q ≤ M) : (1-l)*p + l*q ≤ M := by
  nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1-l), mul_le_mul_of_nonneg_left hq l0]

theorem cell_sound (h : Row S a W P m r) (hG : 0 < G)
    (hx : ∀ i ≤ G, Val S W P r (G*u) (1/G) (x i) (z - i/G))
    (hx' : ∀ i ≤ G, Val S W P r (G*u) (1/G) (x' i) (z + 1 - i/G))
    (c : Cell G u (m*u) (4*G*(x 0).a) (4*G*(x 0).f) x x' hb mA mD) {V1 V2 : ℝ} (hc : Cases S W P r z V1 V2) :
    (V1 * (4*G*(G*u)) ≤ 0 ∨ V1 * (4*G*(G*u)) ≤ mA - 8*(G*(G*u))) ∧
    (V2 * (4*G*(G*u)) ≤ 0 ∨ V2 * (4*G*(G*u)) ≤ mA - 8*(G*(G*u)) ∨ V2 * (4*G*(G*u)) ≤ mD - 26*(G*(G*u))) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have K0 : (0:ℝ) ≤ 4*G*(G*u) := by positivity
  have mul := fun {p q : ℝ} (hpq : p ≤ q) => mul_le_mul_of_nonneg_right hpq K0
  have two1 : ∀ R, R ⊂ S → ∀ t, 0 ≤ t → t ≤ 1 → V1 ≤ Fr (Phi S W P) (Phi R W P) z t - (3/2 - t) →
      V1 * (4*G*(G*u)) ≤ mA - 8*(G*(G*u)) := by
    intro R hR t t0 t1 hV
    obtain ⟨j, l, hj, l0, l1, ht⟩ := cell hG t0 t1
    have F := F_sound h hG hx hR hj l0 l1 ht
    have k0 : (kF G u (m*u) j (x j) : ℝ) + 4*(G*u)*j ≤ mA := by exact_mod_cast c.a1 j (by omega)
    have k1 : (kF G u (m*u) (j+1) (x (j+1)) : ℝ) + 4*(G*u)*((j+1:ℕ):ℝ) ≤ mA := by exact_mod_cast c.a1 (j+1) hj
    push_cast at k1
    have k := conv_le l0 l1 k0 k1
    have e : (3/2 - t)*(4*G*(G*u)) = 6*(G*(G*u)) - 4*(G*u)*(t*G) := by ring
    have := mul hV
    rw [sub_mul, e, ht] at this
    linarith
  cases hc with
  | none h1 h2 => exact ⟨.inl (by nlinarith), .inl (by nlinarith)⟩
  | one T t hT hT' t0 t1 h1 h2 =>
    have := one_sound h hG hx c.a2 hT hT' t0 t1
    exact ⟨.inr ((mul h1).trans this), .inr (.inl ((mul h2).trans this))⟩
  | two R t s hR t0 t1 s0 s1 h1 h2 =>
    refine ⟨.inr (two1 R hR t t0 t1 h1), .inr (.inr ?_)⟩
    obtain ⟨j, l, hj, l0, l1, ht⟩ := cell hG t0 t1
    obtain ⟨i, n, hi, n0, n1, hs⟩ := cell hG s0 (s1.trans t1)
    have F := F_sound h hG hx hR hj l0 l1 ht
    have M := mix c.h3 hj l0 l1 n0 n1 (by rw [← ht, ← hs]; exact mul_le_mul_of_nonneg_right s1 hG'.le)
    have k0 : (kF G u (m*u) j (x j) : ℝ) + hb j ≤ mD := by exact_mod_cast c.d1 j (by omega)
    have k1 : (kF G u (m*u) (j+1) (x (j+1)) : ℝ) + hb (j+1) ≤ mD := by exact_mod_cast c.d1 (j+1) hj
    have k := conv_le l0 l1 k0 k1
    have fin : ∀ H : ℝ, H * (4*G*(G*u)) ≤ (1-n) * hb i + n * hb (i+1) - 24*(G*(G*u)) →
        V2 ≤ Fr (Phi S W P) (Phi R W P) z t + H → V2 * (4*G*(G*u)) ≤ mD - 26*(G*(G*u)) := by
      intro H hH hV
      have := mul hV
      rw [add_mul] at this
      linarith
    rcases h2 with h2 | ⟨Q, hQ, h2⟩
    · refine fin _ ?_ h2
      have H := H1_sound (b := fun i => (x i).b) h hG hR.1 (fun i hi => by
        have := (hx i hi).b R hR
        rwa [show z - i/G + 1 = z + 1 - i/G by ring] at this) hi n0 n1 hs
      have q0 : (kH2 G u (m*u) (G*(G*u)) i (x i).b : ℝ) ≤ hb i := by exact_mod_cast c.h1 i (by omega)
      have q1 : (kH2 G u (m*u) (G*(G*u)) (i+1) (x (i+1)).b : ℝ) ≤ hb (i+1) := by exact_mod_cast c.h1 (i+1) hi
      nlinarith [mul_le_mul_of_nonneg_left q0 (by linarith : 0 ≤ 1-n), mul_le_mul_of_nonneg_left q1 n0]
    · refine fin _ ?_ h2
      have H := H2_sound h hG hx' hQ hi n0 n1 hs
      have q0 : (kH3 G u (m*u) i (x' i) : ℝ) ≤ hb i := by exact_mod_cast c.h2 i (by omega)
      have q1 : (kH3 G u (m*u) (i+1) (x' (i+1)) : ℝ) ≤ hb (i+1) := by exact_mod_cast c.h2 (i+1) hi
      nlinarith [mul_le_mul_of_nonneg_left q0 (by linarith : 0 ≤ 1-n), mul_le_mul_of_nonneg_left q1 n0]
  | rightOne T s hT hT' s0 s1 h1 h2 =>
    refine ⟨.inr ((mul h1).trans (one_sound h hG hx c.a2 hT hT' le_rfl zero_le_one)), .inr (.inr ?_)⟩
    obtain ⟨i, n, hi, n0, n1, hs⟩ := cell hG s0 s1
    have H := H1_sound (b := fun i => (x' i).f) h hG hT (fun i hi => (hx' i hi).f T hT hT') hi n0 n1 hs
    have q0 : (2:ℝ)*(G*(G*u)) + (4*G*(x 0).f + kH2 G u (m*u) (G*(G*u)) i (x' i).f) ≤ mD := by
      exact_mod_cast c.d2 i (by omega)
    have q1 : (2:ℝ)*(G*(G*u)) + (4*G*(x 0).f + kH2 G u (m*u) (G*(G*u)) (i+1) (x' (i+1)).f) ≤ mD := by
      exact_mod_cast c.d2 (i+1) hi
    have k := conv_le n0 n1 q0 q1
    have f0 := (hx 0 (Nat.zero_le _)).f T hT hT'
    rw [show z - ((0:ℕ):ℝ)/G = z by simp] at f0
    have := mul h2
    rw [add_mul, show Phi T W P z * (4*G*(G*u)) = 4*G*(Phi T W P z * (G*u)) by ring] at this
    have := mul_le_mul_of_nonneg_left f0 (by positivity : (0:ℝ) ≤ 4*G)
    linarith
  | rightTwo Q s hQ s0 s1 h1 h2 =>
    refine ⟨.inr (two1 Q hQ 0 le_rfl zero_le_one h1), .inr (.inr ?_)⟩
    obtain ⟨i, n, hi, n0, n1, hs⟩ := cell hG s0 s1
    have H := H2_sound h hG hx' hQ hi n0 n1 hs
    have q0 : (2:ℝ)*(G*(G*u)) + (4*G*(x 0).a + kH3 G u (m*u) i (x' i)) ≤ mD := by exact_mod_cast c.d3 i (by omega)
    have q1 : (2:ℝ)*(G*(G*u)) + (4*G*(x 0).a + kH3 G u (m*u) (i+1) (x' (i+1))) ≤ mD := by
      exact_mod_cast c.d3 (i+1) hi
    have k := conv_le n0 n1 q0 q1
    have f0 := (hx 0 (Nat.zero_le _)).a
    rw [show z - ((0:ℕ):ℝ)/G = z by simp] at f0
    have := mul h2
    rw [add_mul, show Phi S W P z * (4*G*(G*u)) = 4*G*(Phi S W P z * (G*u)) by ring] at this
    have := mul_le_mul_of_nonneg_left f0 (by positivity : (0:ℝ) ≤ 4*G)
    linarith
end

/-! ## The program computes such bounds -/

section lists
variable {α : Type}

theorem headD_eq (L : List α) (d : α) : L.headD d = L.getD 0 d := by cases L <;> rfl
theorem tail_getD (L : List α) (i : ℕ) (d : α) : L.tail.getD i d = L.getD (i+1) d := by cases L <;> simp
theorem tail_zero (L : List α) (d : α) : L.getD (0+1) d = L.tail.headD d := by rw [headD_eq, tail_getD]
theorem drop_getD (L : List α) (i j : ℕ) (d : α) : (L.drop i).getD j d = L.getD (i+j) d := by
  simp [List.getD, List.getElem?_drop]
theorem sh_getD (G : ℕ) (x : α) (L : List α) (i : ℕ) (d : α) :
    (sh G x L).getD i d = if i < G then L.headD x else L.getD (i-G) d := by
  unfold sh List.getD
  rw [List.getElem?_append, List.length_replicate]
  split_ifs with h
  · simp [h]
  · rfl
end lists

theorem recs_spec (two : Bool) : ∀ (n : ℕ) (K K' T : List (ℕ × ℕ)), (recs two n K K' T).length = n ∧
    ∀ i < n, (recs two n K K' T).getD i R0 = ⟨(K.getD i (0,0)).1, (K'.getD i (0,0)).2,
      if i < T.length then mn (T.getD i (0,0)).2 ((K.getD i (0,0)).1 + (K'.getD i (0,0)).2)
        else (K.getD i (0,0)).1 + (K'.getD i (0,0)).2,
      bif two then (K.getD i (0,0)).2 else (K.getD i (0,0)).1,
      bif two then (K.getD (i+1) (0,0)).2 else (K.getD (i+1) (0,0)).1⟩ := by
  intro n
  induction n with
  | zero => intro K K' T; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro K K' T
    obtain ⟨l, h⟩ := ih K.tail K'.tail T.tail
    constructor
    · change (recs two n K.tail K'.tail T.tail).length + 1 = n + 1
      rw [l]
    · intro i hi
      cases i with
      | zero =>
        rw [tail_zero K, ← headD_eq K, ← headD_eq K', ← headD_eq T]
        cases T with
        | nil => cases two <;> rfl
        | cons x xs => rw [if_pos (by simp)]; cases two <;> rfl
      | succ i =>
        change (recs two n K.tail K'.tail T.tail).getD i R0 = _
        rw [h i (by omega)]
        simp only [tail_getD, List.length_tail]
        congr 1
        by_cases c : i + 1 < T.length
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]

theorem caps_spec {d0 d1 G : ℕ} {U : ℝ} {f0 f1 : ℝ → ℝ} (l0 : ∀ y, f0 y * U ≤ f0 (y + 1/G) * U + d0)
    (l1 : ∀ y, f1 y * U ≤ f1 (y + 1/G) * U + d1) : ∀ (n : ℕ) (T : List (ℕ × ℕ)) (c0 c1 : ℕ) (y : ℝ),
    (∀ i < T.length, f0 (y - i/G) * U ≤ (T.getD i (0,0)).1 ∧ f1 (y - i/G) * U ≤ (T.getD i (0,0)).1) →
    f0 (y + 1/G) * U ≤ c0 → f1 (y + 1/G) * U ≤ c1 →
    ∀ i < n, f0 (y - i/G) * U ≤ ((caps d0 d1 n T c0 c1).getD i (0,0)).1 ∧
      f1 (y - i/G) * U ≤ ((caps d0 d1 n T c0 c1).getD i (0,0)).2 := by
  intro n
  induction n with
  | zero => intro T c0 c1 y _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro T c0 c1 y hT h0 h1 i hi
    have k0 : f0 y * U ≤ ((c0 + d0 : ℕ):ℝ) := by push_cast; linarith [l0 y]
    have k1 : f1 y * U ≤ ((c1 + d1 : ℕ):ℝ) := by push_cast; linarith [l1 y]
    have ey : y - 1/G + 1/G = y := by ring
    have es : ∀ i : ℕ, y - ((i+1:ℕ):ℝ)/G = y - 1/G - i/G := by intro i; push_cast; ring
    cases T with
    | nil =>
      cases i with
      | zero => simpa [caps] using And.intro k0 k1
      | succ i =>
        have := ih [] (c0+d0) (c1+d1) (y - 1/G) (by simp) (by rw [ey]; exact k0) (by rw [ey]; exact k1) i (by omega)
        rw [es]; exact this
    | cons x xs =>
      have hx := hT 0 (by simp)
      simp only [Nat.cast_zero, zero_div, sub_zero, List.getD_cons_zero] at hx
      have m0 : f0 y * U ≤ (mn x.1 (c0+d0) : ℝ) := by rw [mn_eq, Nat.cast_min]; exact le_min hx.1 k0
      have m1 : f1 y * U ≤ (mn x.1 (c1+d1) : ℝ) := by rw [mn_eq, Nat.cast_min]; exact le_min hx.2 k1
      cases i with
      | zero => simpa [caps] using And.intro m0 m1
      | succ i =>
        have := ih xs (mn x.1 (c0+d0)) (mn x.1 (c1+d1)) (y - 1/G) (fun k hk => by
          have := hT (k+1) (by simpa using hk)
          rw [es, List.getD_cons_succ] at this; exact this) (by rw [ey]; exact m0) (by rw [ey]; exact m1) i (by omega)
        rw [es]; exact this

/-- the conclusions of `Cell` for `w` positions from `j` on -/
theorem go_spec (G u mu GG a0 f0 : ℕ) : ∀ (w j : ℕ) (L L' : List Rc) (h mA mD : ℕ), w ≤ L.length → w ≤ L'.length →
    mA ≤ (go G u mu GG a0 f0 w j L L' h mA mD).1 ∧ mD ≤ (go G u mu GG a0 f0 w j L L' h mA mD).2 ∧
    ∃ hb : ℕ → ℕ, ∀ i < w, h ≤ hb i ∧ (i + 1 < w → hb i ≤ hb (i+1)) ∧
      kH2 G u mu GG (j+i) (L.getD i R0).b ≤ hb i ∧ kH3 G u mu (j+i) (L'.getD i R0) ≤ hb i ∧
      kF G u mu (j+i) (L.getD i R0) + hb i ≤ (go G u mu GG a0 f0 w j L L' h mA mD).2 ∧
      2*GG + (f0 + kH2 G u mu GG (j+i) (L'.getD i R0).f) ≤ (go G u mu GG a0 f0 w j L L' h mA mD).2 ∧
      2*GG + (a0 + kH3 G u mu (j+i) (L'.getD i R0)) ≤ (go G u mu GG a0 f0 w j L L' h mA mD).2 ∧
      kF G u mu (j+i) (L.getD i R0) + 4*(G*u)*(j+i) ≤ (go G u mu GG a0 f0 w j L L' h mA mD).1 ∧
      kA G u GG (j+i) (L.getD i R0) ≤ (go G u mu GG a0 f0 w j L L' h mA mD).1 := by
  intro w
  induction w with
  | zero => intro j L L' h mA mD _ _; exact ⟨le_rfl, le_rfl, fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ w ih =>
    intro j L L' h mA mD hL hL'
    match L, L', hL, hL' with
    | x :: xs, x' :: xs', hL, hL' =>
      have e : go G u mu GG a0 f0 (w+1) j (x::xs) (x'::xs') h mA mD =
        go G u mu GG a0 f0 w (j+1) xs xs' (kh G u mu GG j h x x') (kmA G u mu GG j mA x)
          (kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x') := rfl
      rw [e]
      obtain ⟨iA, iD, hb, H⟩ := ih (j+1) xs xs' (kh G u mu GG j h x x') (kmA G u mu GG j mA x)
        (kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x') (by simpa using hL) (by simpa using hL')
      have eh : kh G u mu GG j h x x' = max h (max (kH2 G u mu GG j x.b) (kH3 G u mu j x')) := by
        rw [← mx_eq, ← mx_eq]; rfl
      have eA : kmA G u mu GG j mA x = max mA (max (kF G u mu j x + 4*(G*u)*j) (kA G u GG j x)) := by
        rw [← mx_eq, ← mx_eq]; rfl
      have eD : kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x' =
          max mD (max (kF G u mu j x + kh G u mu GG j h x x') (2*GG +
            max (f0 + kH2 G u mu GG j x'.f) (a0 + kH3 G u mu j x'))) := by
        rw [← mx_eq, ← mx_eq, ← mx_eq]; rfl
      generalize go G u mu GG a0 f0 w (j+1) xs xs' (kh G u mu GG j h x x') (kmA G u mu GG j mA x)
        (kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x') = res at *
      generalize kmD G u mu GG a0 f0 j (kh G u mu GG j h x x') mD x x' = vD at *
      generalize kmA G u mu GG j mA x = vA at *
      generalize kh G u mu GG j h x x' = vh at *
      refine ⟨by omega, by omega, fun i => if i = 0 then vh else hb (i-1), fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, if_true, Nat.zero_add, one_ne_zero, if_false, Nat.sub_self]
        refine ⟨by omega, fun hw => (H 0 (by omega)).1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      | succ i =>
        simp only [List.getD_cons_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        have := H i (by omega)
        rw [show j + 1 + i = j + (i + 1) by ring] at this
        exact ⟨by omega, fun hw => this.2.1 (by omega), this.2.2⟩

theorem outer_spec (G u mu GG : ℕ) : ∀ (n : ℕ) (L L' : List Rc), (outer G u mu GG n L L').length = n ∧
    ∀ i < n, (outer G u mu GG n L L').getD i (0,0) = fin2 G GG (go G u mu GG (4*G*(L.getD i R0).a)
      (4*G*(L.getD i R0).f) (G+1) 0 (L.drop i) (L'.drop i) 0 0 0) := by
  intro n
  induction n with
  | zero => intro L L'; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro L L'
    obtain ⟨l, h⟩ := ih L.tail L'.tail
    constructor
    · change (outer G u mu GG n L.tail L'.tail).length + 1 = n + 1
      rw [l]
    · intro i hi
      cases i with
      | zero => rw [← headD_eq, ← headD_eq L]; rfl
      | succ i =>
        change (outer G u mu GG n L.tail L'.tail).getD i (0,0) = _
        rw [h i (by omega), tail_getD]; simp [List.drop_tail]

/-! ## One step, all layers -/

/-- the table `T` holds for the row `S` -/
def TV {ι : Type} (G u HI : ℕ) (W P : ι → ℝ) (S : Finset ι) (T : List (ℕ × ℕ)) : Prop :=
  ∀ i < T.length, Phi S W P (HI - i/G) * (G*u) ≤ (T.getD i (0,0)).1 ∧
    (Phi S W P (HI - i/G) + Phi S W P (HI - i/G + 1)) * (G*u) ≤ (T.getD i (0,0)).2

theorem up_ge {G N : ℕ} (hG : 0 < G) {X : ℝ} (h : X * (4*G) ≤ N) : X ≤ up G N := by
  have hG' : (0:ℝ) < 4*G := by positivity
  have e : up G N = (N + (4*G - 1)) / (4*G) := rfl
  have h1 : N ≤ 4*G * up G N := by
    have := Nat.div_add_mod (N + (4*G-1)) (4*G)
    have := Nat.mod_lt (N + (4*G-1)) (by omega : 4*G > 0)
    rw [e]; omega
  have h2 : (N:ℝ) ≤ 4*G * up G N := by exact_mod_cast h1
  nlinarith

theorem sub_ge {X : ℝ} {p q : ℕ} (h : X ≤ 0 ∨ X ≤ (p:ℝ) - q) : X ≤ ((p - q : ℕ):ℝ) := by
  rcases h with h | h
  · exact h.trans (Nat.cast_nonneg _)
  · have : p ≤ (p - q) + q := by omega
    have : (p:ℝ) ≤ ((p - q : ℕ):ℝ) + q := by exact_mod_cast this
    linarith

theorem step_sound {ι : Type} {S S' : Finset ι} {a W P : ι → ℝ} {m G u Z HI : ℕ} {two : Bool}
    (h : Row S a W P m (if two then 2 else 1)) (hG : 0 < G) {T : List (ℕ × ℕ)} (hT0 : 0 < T.length)
    (hv : TV G u HI W P S T) (link : ∀ z, Phi S' W P z ≤ ∑ j ∈ S, tau (a j) (W j) (P j) z) :
    TV G u HI W P S' (step G u Z m two T) ∧ (step G u Z m two T).length = Z := by
  classical
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have U0 : (0:ℝ) ≤ G*u := by positivity
  set r := if two then 2 else 1 with hr
  have hW : ∀ j ∈ S, 1 ≤ W j := fun j hj => (h.2.2.1 j hj).1
  have nS := nice_row h (Finset.Subset.refl S)
  have hd0 : (0:ℝ) ≤ 1/G := by positivity
  have head := hv 0 hT0
  rw [show (HI:ℝ) - ((0:ℕ):ℝ)/G = HI by simp] at head
  -- a row without one block
  have nR : ∀ R, R ⊂ S → Nice (Phi R W P) ((m-1:ℕ):ℝ) := by
    intro R hR
    refine Phi_nice (fun j hj => hW j (hR.1 hj)) ?_
    obtain ⟨b, hb, hbR⟩ := Finset.exists_of_ssubset hR
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hb hR.1)
      (fun j hj _ => by linarith [hW j hj] : ∀ j ∈ S, j ∉ insert b R → 0 ≤ W j)
    rw [Finset.sum_insert hbR] at this
    have h1 : m ≤ (m-1) + 1 := by omega
    have h1 : (m:ℝ) ≤ ((m-1:ℕ):ℝ) + 1 := by exact_mod_cast h1
    linarith [h.2.1, hW b hb]
  have lip : ∀ {f : ℝ → ℝ} {k : ℕ}, Nice f k → ∀ y, f y * (G*u) ≤ f (y + 1/G) * (G*u) + ((k*u:ℕ):ℝ) := by
    intro f k hf y
    have := mul_le_mul_of_nonneg_right (hf.lip y (y+1/G) (by linarith)) U0
    rw [show (f (y+1/G) + (k:ℝ)*(y+1/G-y)) * (G*u) = f (y+1/G)*(G*u) + k*u by field_simp; ring] at this
    push_cast; exact this
  -- the capped table
  have caps_ok : ∀ R, R ⊂ S → ∀ i < Z+G+1, Phi S W P (HI - i/G) * (G*u) ≤ ((capt G u Z m T).getD i (0,0)).1 ∧
      Phi R W P (HI - i/G) * (G*u) ≤ ((capt G u Z m T).getD i (0,0)).2 := by
    intro R hR
    have sub := fun y => mul_le_mul_of_nonneg_right (Phi_sub (P := P) hW hR.1 y) U0
    have c0 : Phi S W P (HI + 1/G) * (G*u) ≤ (T.headD (0,0)).1 := by
      rw [headD_eq]
      exact (mul_le_mul_of_nonneg_right (nS.anti _ _ (by linarith)) U0).trans head.1
    exact caps_spec (lip nS) (lip (nR R hR)) (Z+G+1) T _ _ HI
      (fun i hi => ⟨(hv i hi).1, (sub _).trans (hv i hi).1⟩) c0 ((sub _).trans c0)
  have capS : ∀ i < Z+G+1, Phi S W P (HI - i/G) * (G*u) ≤ ((capt G u Z m T).getD i (0,0)).1 := by
    intro i hi
    rcases S.eq_empty_or_nonempty with e | ⟨b, hb⟩
    · rw [e]; simp [Phi]
    · exact (caps_ok _ (Finset.erase_ssubset hb) i hi).1
  have mono : ∀ R, R ⊆ S → ∀ y y', y ≤ y' → Phi R W P y' * (G*u) ≤ Phi R W P y * (G*u) := fun R hR y y' hy =>
    mul_le_mul_of_nonneg_right ((nice_row h hR).anti y y' hy) U0
  -- the records
  obtain ⟨rl, rs⟩ := recs_spec two (Z+G) (capt G u Z m T) (sh G (0,0) (capt G u Z m T)) T
  have rec_ok : ∀ i < Z+G, Val S W P r (G*u) (1/G) ((recT G u Z m two T).getD i R0) (HI - i/G) := by
    intro i hi
    have hb : ∀ R, R ⊂ S → Phi R W P (HI - i/G + 1) * (G*u) ≤ ((sh G (0,0) (capt G u Z m T)).getD i (0,0)).2 := by
      intro R hR
      rw [sh_getD]
      split_ifs with c
      · rw [headD_eq]
        have := (caps_ok R hR 0 (by omega)).2
        refine (mono R hR.1 _ _ ?_).trans this
        have c' : (i:ℝ) ≤ G := by exact_mod_cast c.le
        have : (i:ℝ)/G ≤ 1 := (div_le_one hG').2 c'
        simp; linarith
      · have := (caps_ok R hR (i-G) (by omega)).2
        rw [Nat.cast_sub (by omega)] at this
        rwa [show (HI:ℝ) - i/G + 1 = HI - (i-G)/G by field_simp; ring]
    have single : ∀ T', T' ⊆ S → (2 ≤ r → T' ⊂ S) → ∀ k < Z+G+1, Phi T' W P (HI - k/G) * (G*u) ≤
        ((bif two then ((capt G u Z m T).getD k (0,0)).2 else ((capt G u Z m T).getD k (0,0)).1 : ℕ):ℝ) := by
      intro T' hT hT' k hk
      cases two with
      | true => exact (caps_ok T' (hT' (by simp [hr])) k hk).2
      | false => exact (mul_le_mul_of_nonneg_right (Phi_sub hW hT _) U0).trans (capS k hk)
    rw [show recT G u Z m two T = recs two (Z+G) (capt G u Z m T) (sh G (0,0) (capt G u Z m T)) T from rfl, rs i hi]
    refine ⟨capS i (by omega), hb, ?_, fun T' h1 h2 => single T' h1 h2 i (by omega), fun T' h1 h2 => ?_⟩
    · intro R hR
      have ab : Phi S W P (HI - i/G) * (G*u) + Phi R W P (HI - i/G + 1) * (G*u) ≤
          ((((capt G u Z m T).getD i (0,0)).1 + ((sh G (0,0) (capt G u Z m T)).getD i (0,0)).2 : ℕ):ℝ) := by
        push_cast; linarith [capS i (by omega), hb R hR]
      dsimp only
      split_ifs with c
      · rw [mn_eq, Nat.cast_min]
        refine le_min ?_ ab
        have := (hv i c).2
        have := mul_le_mul_of_nonneg_right (Phi_sub (P := P) hW hR.1 (HI - i/G + 1)) U0
        linarith
      · exact ab
    · have := single T' h1 h2 (i+1) (by omega)
      rwa [show (HI:ℝ) - ((i+1:ℕ):ℝ)/G = HI - i/G - 1/G by push_cast; ring] at this
  obtain ⟨ol, os⟩ := outer_spec G u (m*u) (G*(G*u)) Z (recT G u Z m two T) (sh G R0 (recT G u Z m two T))
  refine ⟨fun n hn => ?_, ol⟩
  have hn : n < Z := by rw [← ol]; exact hn
  rw [show step G u Z m two T = outer G u (m*u) (G*(G*u)) Z (recT G u Z m two T) (sh G R0 (recT G u Z m two T)) from rfl,
    os n hn]
  set L := recT G u Z m two T with hL
  have Ll : L.length = Z + G := rl
  set z : ℝ := HI - n/G with hz
  have hx : ∀ i ≤ G, Val S W P r (G*u) (1/G) ((L.drop n).getD i R0) (z - i/G) := by
    intro i hi
    have := rec_ok (n+i) (by omega)
    rw [drop_getD]
    rwa [show (HI:ℝ) - ((n+i:ℕ):ℝ)/G = z - i/G by rw [hz]; push_cast; ring] at this
  have hx' : ∀ i ≤ G, Val S W P r (G*u) (1/G) (((sh G R0 L).drop n).getD i R0) (z + 1 - i/G) := by
    intro i hi
    rw [drop_getD, sh_getD]
    split_ifs with c
    · have v := rec_ok 0 (by omega)
      rw [show (HI:ℝ) - ((0:ℕ):ℝ)/G = HI by simp, ← headD_eq] at v
      have hy : (HI:ℝ) ≤ z + 1 - i/G := by
        have c' : (n:ℝ) + i ≤ G := by exact_mod_cast c.le
        have : ((n:ℝ) + i)/G ≤ 1 := (div_le_one hG').2 c'
        rw [add_div] at this
        rw [hz]; linarith
      exact ⟨(mono S (Finset.Subset.refl S) _ _ hy).trans v.a,
        fun R hR => (mono R hR.1 _ _ (by linarith)).trans (v.b R hR),
        fun R hR => (add_le_add (mono S (Finset.Subset.refl S) _ _ hy) (mono R hR.1 _ _ (by linarith))).trans (v.d R hR),
        fun T' h1 h2 => (mono T' h1 _ _ hy).trans (v.f T' h1 h2),
        fun T' h1 h2 => (mono T' h1 _ _ (by linarith)).trans (v.g T' h1 h2)⟩
    · have := rec_ok (n+i-G) (by omega)
      rwa [Nat.cast_sub (by omega), show (HI:ℝ) - (((n+i:ℕ):ℝ) - G)/G = z + 1 - i/G by
        rw [hz]; push_cast; field_simp; ring] at this
  obtain ⟨-, -, hb, H⟩ := go_spec G u (m*u) (G*(G*u)) (4*G*(L.getD n R0).a) (4*G*(L.getD n R0).f) (G+1) 0 (L.drop n)
    ((sh G R0 L).drop n) 0 0 0 (by rw [List.length_drop]; omega)
    (by rw [List.length_drop]; simp only [sh, List.length_append, List.length_replicate]; omega)
  simp only [Nat.zero_add] at H
  set res := go G u (m*u) (G*(G*u)) (4*G*(L.getD n R0).a) (4*G*(L.getD n R0).f) (G+1) 0 (L.drop n)
    ((sh G R0 L).drop n) 0 0 0
  have cl : Cell G u (m*u) (4*G*((L.drop n).getD 0 R0).a) (4*G*((L.drop n).getD 0 R0).f)
      (fun i => (L.drop n).getD i R0) (fun i => ((sh G R0 L).drop n).getD i R0) hb res.1 res.2 := by
    rw [drop_getD, Nat.add_zero]
    exact ⟨fun j hj => (H j (by omega)).2.2.1, fun j hj => (H j (by omega)).2.2.2.1,
      fun j hj => (H j (by omega)).2.1 (by omega), fun j hj => (H j (by omega)).2.2.2.2.1,
      fun j hj => (H j (by omega)).2.2.2.2.2.1, fun j hj => (H j (by omega)).2.2.2.2.2.2.1,
      fun j hj => (H j (by omega)).2.2.2.2.2.2.2.1, fun j hj => (H j (by omega)).2.2.2.2.2.2.2.2⟩
  obtain ⟨c1, c2⟩ := cell_sound h hG hx hx' cl (cases_row h (by rw [hr]; split_ifs <;> omega) z)
  have K0 : (0:ℝ) ≤ 4*G*(G*u) := by positivity
  have l1 := mul_le_mul_of_nonneg_right (link z) K0
  have l2 := mul_le_mul_of_nonneg_right (link (z+1)) K0
  have e1 : (fin2 G (G*(G*u)) res).1 = up G (res.1 - 8*(G*(G*u))) := rfl
  have e2 : (fin2 G (G*(G*u)) res).2 = max (up G (res.1 - 8*(G*(G*u)))) (up G (res.2 - 26*(G*(G*u)))) := by
    rw [← mx_eq]; rfl
  rw [e1, e2]
  constructor
  · refine up_ge hG (sub_ge ?_)
    push_cast
    rcases c1 with c | c
    · left; linarith
    · right; linarith
  · rw [Nat.cast_max]
    rcases c2 with c | c | c
    · refine le_max_of_le_left (up_ge hG (sub_ge (.inl ?_)))
      linarith
    · refine le_max_of_le_left (up_ge hG (sub_ge (.inr ?_)))
      push_cast; linarith
    · refine le_max_of_le_right (up_ge hG (sub_ge (.inr ?_)))
      push_cast; linarith

theorem allLe_spec : ∀ T T' : List (ℕ × ℕ), allLe T T' = true → T.length = T'.length ∧
    ∀ i, (T.getD i (0,0)).1 ≤ (T'.getD i (0,0)).1 ∧ (T.getD i (0,0)).2 ≤ (T'.getD i (0,0)).2 := by
  intro T
  induction T with
  | nil =>
    intro T' h
    cases T' with
    | nil => exact ⟨rfl, fun i => ⟨le_rfl, le_rfl⟩⟩
    | cons => exact absurd h (by simp [allLe])
  | cons x xs ih =>
    intro T' h
    cases T' with
    | nil => exact absurd h (by simp [allLe])
    | cons y ys =>
      have h : (Nat.ble x.1 y.1 && (Nat.ble x.2 y.2 && allLe xs ys)) = true := h
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨l, H⟩ := ih ys h.2.2
      refine ⟨by simp [l], fun i => ?_⟩
      cases i with
      | zero => exact ⟨h.1, h.2.1⟩
      | succ i => exact H i

theorem low_spec {ι : Type} {S : Finset ι} {W P : ι → ℝ} {G u HI i l : ℕ} {m : ℝ} {T : List (ℕ × ℕ)} (hG : 0 < G)
    (hu : 0 < u) (hn : Nice (Phi S W P) m) (hv : TV G u HI W P S T) (hi : i + 1 < T.length) (hl : l ≤ 1000)
    (h : low G u i l T = true) {z : ℝ} (hz : 1/2 ≤ Phi S W P z) : z < HI - (i + 1 - l/1000)/G := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hl' : (l:ℝ) ≤ 1000 := by exact_mod_cast hl
  have h : (1000 - l) * (T.getD (i+1) (0,0)).1 + l * (T.getD i (0,0)).1 < 500 * (G*u) := by
    simpa [low, Nat.blt_eq] using h
  have h : (((1000 - l) * (T.getD (i+1) (0,0)).1 + l * (T.getD i (0,0)).1 : ℕ):ℝ) < ((500 * (G*u) : ℕ):ℝ) := by
    exact_mod_cast h
  push_cast [Nat.cast_sub hl] at h
  by_contra hc
  have hc := hn.anti _ _ (not_lt.1 hc)
  have c := hn.conv (HI - ((i+1:ℕ):ℝ)/G) (HI - (i:ℝ)/G) (l/1000) (by positivity) (by linarith)
  rw [show (1-(l:ℝ)/1000)*(HI - ((i+1:ℕ):ℝ)/G) + l/1000*(HI - (i:ℝ)/G) = HI - (i + 1 - l/1000)/G by
    push_cast; ring] at c
  have a1 := (hv (i+1) hi).1
  have a0 := (hv i (by omega)).1
  have U0 : (0:ℝ) < G*u := by positivity
  have c := mul_le_mul_of_nonneg_right (hz.trans (hc.trans c)) U0.le
  have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1000 - l)
  have b0 := mul_le_mul_of_nonneg_left a0 (by positivity : (0:ℝ) ≤ l)
  nlinarith

/-! ## All rows of a tower -/

theorem mass_layer {N k k' : ℕ} (h : 4 ≤ k) (h' : k ≤ k') : mass N k' ≤ mass N k := by
  unfold mass; split_ifs <;> omega
theorem mass_mono {N N' k : ℕ} (h : N ≤ N') : mass N k ≤ mass N' k := by
  unfold mass; split_ifs <;> omega

theorem _root_.Overhang.Row.mono {ι : Type} {S : Finset ι} {a W P : ι → ℝ} {m m' r : ℕ} (h : Row S a W P m r) (hm : m ≤ m') :
    Row S a W P m' r :=
  ⟨h.1, h.2.1.trans (by exact_mod_cast hm), h.2.2⟩

section
variable {ι : Type} {S : ℕ → Finset ι} {a W P : ι → ℝ} {N h : ℕ}

theorem row_two {k : ℕ} (hr : Row (S k) a W P (mass N k) (if k ≤ 3 then 2 else 1)) :
    Row (S k) a W P (mass N k) (if Nat.ble k 3 then 2 else 1) := by
  simpa [Nat.ble_eq] using hr

theorem loop_sound {G u Z HI i l : ℕ} {all : Bool} (hG : 0 < G) (hu : 0 < u) (hi : i + 1 < Z) (hl : l ≤ 1000)
    (rows : ∀ k, 1 ≤ k → k ≤ h → Row (S k) a W P (mass N k) (if k ≤ 3 then 2 else 1))
    (link : ∀ k, 1 ≤ k → k < h → ∀ z, Phi (S (k+1)) W P z ≤ ∑ j ∈ S k, tau (a j) (W j) (P j) z) :
    ∀ (n k : ℕ) (T : List (ℕ × ℕ)), 1 ≤ k → 0 < T.length → TV G u HI W P (S k) T →
      loop G u Z N i l all n k T = true → ∀ k', k < k' → k' ≤ h → (all = false → k' ≤ k + n) →
      ∀ z, 1/2 ≤ Phi (S k') W P z → z < HI - (i + 1 - l/1000)/G := by
  intro n
  induction n with
  | zero =>
    intro k T _ _ _ hr k' h1 _ h3
    have : all = false := by simpa [loop] using hr
    have := h3 this
    omega
  | succ n ih =>
    intro k T hk hT0 hv hr k' h1 h2 h3 z hz
    have e : loop G u Z N i l all (n+1) k T = (low G u i l (step G u Z (mass N k) (Nat.ble k 3) T) &&
      ((Nat.ble 4 k && allLe (step G u Z (mass N k) (Nat.ble k 3) T) T) ||
        loop G u Z N i l all n (k+1) (step G u Z (mass N k) (Nat.ble k 3) T))) := rfl
    rw [e] at hr
    obtain ⟨v', l'⟩ := step_sound (Z := Z) (row_two (rows k hk (by omega))) hG hT0 hv (link k hk (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hr
    obtain ⟨hlow, hr⟩ := hr
    have done : ∀ k'', 1 ≤ k'' → k'' ≤ h → TV G u HI W P (S k'') (step G u Z (mass N k) (Nat.ble k 3) T) →
        1/2 ≤ Phi (S k'') W P z → z < HI - (i + 1 - l/1000)/G := fun k'' q1 q2 q3 q4 =>
      low_spec hG hu (nice_row (rows k'' q1 q2) (Finset.Subset.refl _)) q3 (by rw [l']; exact hi) hl hlow q4
    rcases hr with ⟨hk4, hle⟩ | hr
    · obtain ⟨len, le⟩ := allLe_spec _ _ hle
      have two : Nat.ble k 3 = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      have all_rows : ∀ q, k + 1 ≤ q → q ≤ h → TV G u HI W P (S q) (step G u Z (mass N k) (Nat.ble k 3) T) := by
        intro q hq
        induction q, hq using Nat.le_induction with
        | base => exact fun _ => v'
        | succ q hq iq =>
          intro hqh
          have old : TV G u HI W P (S q) T := by
            intro i hi
            have := iq (by omega) i (by rw [len]; exact hi)
            exact ⟨this.1.trans (by exact_mod_cast (le i).1), this.2.trans (by exact_mod_cast (le i).2)⟩
          have rq : Row (S q) a W P (mass N k) (if Nat.ble k 3 then 2 else 1) := by
            have := (rows q (by omega) (by omega)).mono (mass_layer hk4 (by omega : k ≤ q))
            rw [if_neg (by omega)] at this
            rw [two]; exact this
          exact (step_sound (Z := Z) rq hG hT0 old (link q (by omega) (by omega))).1
      exact done k' (by omega) h2 (all_rows k' (by omega) h2) hz
    · rcases Nat.eq_or_lt_of_le h1 with c | c
      · subst c
        exact done _ (by omega) h2 v' hz
      · exact ih (k+1) _ (by omega) (by rw [l']; omega) v' hr k' (by omega) h2 (fun q => by have := h3 q; omega) z hz

theorem run_sound {G u HI len N2 i l n : ℕ} {all : Bool} (t : Tower S a W P N h) (hN : N ≤ N2) (hh : 2 ≤ h)
    (hG : 0 < G) (hu : 0 < u) (hi : i < len*G) (hl : l ≤ 1000) (hn : all = false → h ≤ n + 1)
    (hr : run G u HI len N2 i l all n = true) {z : ℝ} (hz : 1/2 ≤ cut (S h) W P z 0) :
    z < HI - (i + 1 - l/1000)/G := by
  obtain ⟨rows, start, link⟩ := t
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine loop_sound (N := N2) (HI := HI) (Z := len*G+1) hG hu (by omega) hl
    (fun k h1 h2 => (rows k h1 h2).mono (mass_mono hN))
    (fun k h1 h2 z => ?_) n 1 _ le_rfl (by simp) ?_ hr h (by omega) le_rfl (fun q => by have := hn q; omega) z
    (by rw [← cut_zero]; exact hz)
  · have := link k h1 h2 z 0 le_rfl zero_le_one
    rwa [cut_zero, pass_zero] at this
  · intro i hi
    have hi : i < HI*G + 1 := by simpa using hi
    have zero : ∀ y, 0 ≤ y → Phi (S 1) W P y = 0 := fun y hy =>
      Finset.sum_eq_zero fun j hj => by rw [max_eq_right (by linarith [start j hj]), mul_zero]
    have h0 : 0 ≤ (HI:ℝ) - i/G := by
      have : (i:ℝ) ≤ HI*G := by exact_mod_cast Nat.lt_succ_iff.1 hi
      rw [sub_nonneg, div_le_iff₀ hG']; exact this
    rw [zero _ h0, zero _ (by linarith)]
    simp

theorem C_diff (b k : ℕ) : C (b+k) = C b + ∑ q ∈ range k, (1/2:ℝ)/((b:ℝ)+q+1) := by
  unfold C
  rw [Finset.sum_range_add]
  push_cast; rfl

theorem C_mono {p q : ℕ} (h : p ≤ q) : C p ≤ C q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [C_diff]
  have : 0 ≤ ∑ q ∈ range k, (1/2:ℝ)/((p:ℝ)+q+1) := Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem C_ge (b k : ℕ) : C b + k * ((1/2:ℝ)/((b:ℝ)+k)) ≤ C (b+k) := by
  rw [C_diff]
  have : ∑ q ∈ range k, (1/2:ℝ)/((b:ℝ)+k) ≤ ∑ q ∈ range k, (1/2:ℝ)/((b:ℝ)+q+1) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have : (q:ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hq
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- one run settles `b + k ≤ N ≤ N2` -/
theorem settle (G u HI len N2 i l n b k : ℕ) (all : Bool) (v s : ℝ) (t : Tower S a W P N h) (hh : 2 ≤ h) {z : ℝ}
    (hz : 1/2 ≤ cut (S h) W P z 0) (h1 : b + k ≤ N) (h2 : N ≤ N2) (hn : all = false → h ≤ n + 1)
    (hr : run G u HI len N2 i l all n = true) (side : 0 < G ∧ 0 < u ∧ i < len*G ∧ l ≤ 1000)
    (mem : (b, v) ∈ E) (hs : C b + s ≤ C (b+k)) (num : (HI:ℝ) - (i + 1 - l/1000)/G + 1 ≤ v + s) :
    ∃ b ∈ E, b.1 ≤ N ∧ z + 1 ≤ b.2 + (C N - C b.1) := by
  have := run_sound t h2 hh side.1 side.2.1 side.2.2.1 side.2.2.2 hn hr hz
  have := C_mono h1
  exact ⟨(b, v), mem, by simp only; omega, by simp only; linarith⟩
end

/-- Part B: the finite calculation. -/
theorem table {ι : Type} {S : ℕ → Finset ι} {a W P : ι → ℝ} {N h : ℕ} (t : Tower S a W P N h)
    (hN : 12 ≤ N) (hN' : N ≤ 582) (hh : 2 ≤ h) (small : N ≤ 31 ∨ h ≤ 9)
    (z : ℝ) (hz : 1/2 ≤ cut (S h) W P z 0) :
    ∃ b ∈ E, b.1 ≤ N ∧ z + 1 ≤ b.2 + (C N - C b.1) := by
  rcases Nat.lt_or_ge 12 N with c | c
  swap
  · exact settle 6 100 3 5 12 12 550 5 12 0 true (77/40) _ t hh hz (by omega) c (by simp) run_12
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 13 N with c | c
  swap
  · exact settle 7 100 3 5 13 14 744 6 12 1 true (77/40) _ t hh hz (by omega) c (by simp) run_13
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 14 N with c | c
  swap
  · exact settle 6 100 3 5 14 11 228 6 14 0 true (1019/500) _ t hh hz (by omega) c (by simp) run_14
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 15 N with c | c
  swap
  · exact settle 8 100 3 5 15 15 570 6 14 1 true (1019/500) _ t hh hz (by omega) c (by simp) run_15
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 16 N with c | c
  swap
  · exact settle 6 100 3 5 16 11 858 7 16 0 true (2143/1000) _ t hh hz (by omega) c (by simp) run_16
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 17 N with c | c
  swap
  · exact settle 9 100 3 5 17 16 551 7 16 1 true (2143/1000) _ t hh hz (by omega) c (by simp) run_17
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 18 N with c | c
  swap
  · exact settle 7 100 3 5 18 12 638 7 18 0 true (1117/500) _ t hh hz (by omega) c (by simp) run_18
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 19 N with c | c
  swap
  · exact settle 10 100 3 5 19 17 603 7 18 1 true (1117/500) _ t hh hz (by omega) c (by simp) run_19
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 20 N with c | c
  swap
  · exact settle 9 100 3 5 20 15 862 8 20 0 true (1159/500) _ t hh hz (by omega) c (by simp) run_20
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 21 N with c | c
  swap
  · exact settle 13 100 3 5 21 21 443 8 20 1 true (1159/500) _ t hh hz (by omega) c (by simp) run_21
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 22 N with c | c
  swap
  · exact settle 11 100 3 5 22 17 345 9 22 0 true (479/200) _ t hh hz (by omega) c (by simp) run_22
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 23 N with c | c
  swap
  · exact settle 14 100 3 5 23 21 20 9 23 0 true (243/100) _ t hh hz (by omega) c (by simp) run_23
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 24 N with c | c
  swap
  · exact settle 19 100 3 5 24 29 835 9 24 0 true (493/200) _ t hh hz (by omega) c (by simp) run_24
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 25 N with c | c
  swap
  · exact settle 11 100 3 5 25 16 795 10 25 0 true (25269/10000) _ t hh hz (by omega) c (by simp) run_25
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 26 N with c | c
  swap
  · exact settle 11 100 3 5 26 15 257 10 26 0 true (25689/10000) _ t hh hz (by omega) c (by simp) run_26
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 27 N with c | c
  swap
  · exact settle 12 100 3 5 27 16 280 10 27 0 true (26067/10000) _ t hh hz (by omega) c (by simp) run_27
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 28 N with c | c
  swap
  · exact settle 13 100 3 5 28 17 360 11 28 0 true (26431/10000) _ t hh hz (by omega) c (by simp) run_28
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 29 N with c | c
  swap
  · exact settle 15 100 3 5 29 19 143 11 29 0 true (13381/5000) _ t hh hz (by omega) c (by simp) run_29
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 30 N with c | c
  swap
  · exact settle 19 100 3 5 30 24 459 11 30 0 true (6771/2500) _ t hh hz (by omega) c (by simp) run_30
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 31 N with c | c
  swap
  · exact settle 30 100 3 5 31 37 203 12 31 0 true (27401/10000) _ t hh hz (by omega) c (by simp) run_31
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 32 N with c | c
  swap
  · exact settle 12 100 3 5 32 14 256 8 32 0 false (13857/5000) _ t hh hz (by omega) c (by omega) run_32
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 33 N with c | c
  swap
  · exact settle 12 100 3 5 33 14 622 8 33 0 false (28019/10000) _ t hh hz (by omega) c (by omega) run_33
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 34 N with c | c
  swap
  · exact settle 12 100 3 5 34 14 975 8 34 0 false (28313/10000) _ t hh hz (by omega) c (by omega) run_34
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 35 N with c | c
  swap
  · exact settle 12 100 3 5 35 13 314 8 35 0 false (5719/2000) _ t hh hz (by omega) c (by omega) run_35
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 36 N with c | c
  swap
  · exact settle 11 100 3 5 36 12 754 8 36 0 false (7217/2500) _ t hh hz (by omega) c (by omega) run_36
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 37 N with c | c
  swap
  · exact settle 11 100 3 5 37 11 32 8 37 0 false (364/125) _ t hh hz (by omega) c (by omega) run_37
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 38 N with c | c
  swap
  · exact settle 11 100 3 5 38 11 327 8 38 0 false (29389/10000) _ t hh hz (by omega) c (by omega) run_38
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 39 N with c | c
  swap
  · exact settle 12 100 3 5 39 12 479 8 39 0 false (14783/5000) _ t hh hz (by omega) c (by omega) run_39
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 40 N with c | c
  swap
  · exact settle 12 100 3 5 40 12 774 8 40 0 false (7453/2500) _ t hh hz (by omega) c (by omega) run_40
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 42 N with c | c
  swap
  · exact settle 11 100 3 5 42 10 323 8 41 0 false (15147/5000) _ t hh hz (by omega) c (by omega) run_42
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 45 N with c | c
  swap
  · exact settle 15 100 3 5 45 13 125 8 43 0 false (123/40) _ t hh hz (by omega) c (by omega) run_45
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 48 N with c | c
  swap
  · exact settle 13 100 3 5 48 11 786 8 46 0 false (15687/5000) _ t hh hz (by omega) c (by omega) run_48
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 51 N with c | c
  swap
  · exact settle 15 100 3 5 51 12 703 8 48 1 false (317/100) _ t hh hz (by omega) c (by omega) run_51
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 53 N with c | c
  swap
  · exact settle 18 100 3 5 53 14 773 8 48 4 false (317/100) _ t hh hz (by omega) c (by omega) run_53
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 60 N with c | c
  swap
  · exact settle 20 100 4 5 60 33 185 8 53 1 false (33/10) _ t hh hz (by omega) c (by omega) run_60
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 64 N with c | c
  swap
  · exact settle 15 100 4 5 64 24 545 8 53 8 false (33/10) _ t hh hz (by omega) c (by omega) run_64
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 67 N with c | c
  swap
  · exact settle 18 100 4 5 67 28 221 8 53 12 false (33/10) _ t hh hz (by omega) c (by omega) run_67
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 69 N with c | c
  swap
  · exact settle 18 100 4 5 69 28 624 8 53 15 false (33/10) _ t hh hz (by omega) c (by omega) run_69
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 96 N with c | c
  swap
  · exact settle 20 100 4 5 96 26 380 8 70 0 false (3669/1000) _ t hh hz (by omega) c (by omega) run_96
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 160 N with c | c
  swap
  · exact settle 22 100 4 5 160 21 227 8 95 2 false (4) _ t hh hz (by omega) c (by omega) run_160
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  rcases Nat.lt_or_ge 441 N with c | c
  swap
  · exact settle 20 100 4 5 441 7 54 8 131 30 false (9/2) _ t hh hz (by omega) c (by omega) run_441
      (by norm_num) (by simp [E]) ((C_diff _ _).ge) (by norm_num [Finset.sum_range_succ])
  · exact settle 17 100 4 5 582 2 480 8 131 311 false (9/2) _ t hh hz (by omega) hN' (by omega) run_582
      (by norm_num) (by simp [E]) (C_ge _ _) (by norm_num [Finset.sum_range_succ])

end Calc

/-- Part B: the finite calculation. -/
theorem table {ι : Type} {S : ℕ → Finset ι} {a W P : ι → ℝ} {N h : ℕ} (t : Tower S a W P N h)
    (hN : 12 ≤ N) (hN' : N ≤ 582) (hh : 2 ≤ h) (small : N ≤ 31 ∨ h ≤ 9)
    (z : ℝ) (hz : 1/2 ≤ cut (S h) W P z 0) :
    ∃ b ∈ E, b.1 ≤ N ∧ z + 1 ≤ b.2 + (C N - C b.1) := by
  exact Calc.table t hN hN' hh small z hz

theorem height_bound : ∀ (N : ℕ) (s : Stack N) (i : Fin N),
    12 ≤ N → 2 ≤ s.layer i → IsBalanced s →
    2 ≤ (univ.filter fun k => s.layer k = 1).card →
    2 ≤ (univ.filter fun k => s.layer k = 2).card →
    2 ≤ (univ.filter fun k => s.layer k = 3).card →
    s.x i + 1/2 ≤ 1 + ((s.layer i:ℝ)-2)/4 + (Real.log N - Real.log 2)/2 := by
  intro N s i hN hi hs _ _ _
  have h := half_moment hs i hi
  have n0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have l := Real.log_le_log (Real.exp_pos _) (show Real.exp (2*s.x i - (s.layer i:ℝ)/2) ≤ N/2 by linarith)
  rw [Real.log_exp, Real.log_div n0.ne' two_ne_zero] at l
  linarith

/-- For large `N` the bound with the logarithm is enough. -/
theorem large {N h : ℕ} (hN : 583 ≤ N) (hh : h ≤ 9) :
    1 + ((h:ℝ)-2)/4 + (Real.log N - Real.log 2)/2 ≤ Real.log N - 39/50 := by
  have hl : (353/50:ℝ) ≤ Real.log (2*N) := by
    have n : (1166:ℝ) ≤ 2*N := by exact_mod_cast (show 1166 ≤ 2*N by omega)
    rw [Real.le_log_iff_exp_le (by linarith)]
    refine le_trans ?_ n
    have e : Real.exp (353/50) = Real.exp 1 ^ 7 * Real.exp (3/100) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have small : Real.exp (3/100) ≤ 100/97 := by
      have h := Real.add_one_le_exp (-(3/100):ℝ)
      rw [Real.exp_neg] at h
      have pos := Real.exp_pos (3/100:ℝ)
      rw [le_inv_comm₀ (by norm_num) pos] at h
      norm_num at h ⊢
      exact h
    rw [e]
    calc
      _ ≤ (2.7182818286:ℝ) ^ 7 * (100/97) ^ 2 := by
        gcongr
        exact Real.exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Real.log_mul two_ne_zero n0] at hl
  have : (h:ℝ) ≤ 9 := by exact_mod_cast hh
  linarith

theorem h1 : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H1 := by
  intro N s i C' E' hN hi hs h1 h2 h3
  have hb := height_bound N s i hN hi hs h1 h2 h3
  refine ⟨hb, fun small => ?_⟩
  by_cases big : 583 ≤ N
  · exact .inl ⟨by omega, hb.trans (large big (by omega))⟩
  · obtain ⟨W, P, t, ht⟩ := tower hs i h1 h2 h3
    obtain ⟨b, hb, h, hz⟩ := table t hN (by omega) hi small _ ht
    exact .inr ⟨b, hb, h, by simp only [C] at hz; linarith⟩

end Overhang

theorem OMA.solution : OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1_H4_R1.H1 :=
  Overhang.h1
