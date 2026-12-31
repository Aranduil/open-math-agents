import OMAStatements.S_mo_188119
import Mathlib.Analysis.InnerProductSpace.PiL2

open OMA.S_mo_188119
open scoped InnerProductSpace

namespace OMA.P_mo_188119

variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def act (Q : Matrix ι ι ℝ) (x : PiLp 2 (fun _ : ι => H)) : PiLp 2 (fun _ : ι => H) :=
  WithLp.toLp 2 fun i => ∑ j, Q i j • x j

lemma act_mul (Q R : Matrix ι ι ℝ) (x : PiLp 2 (fun _ : ι => H)) :
    act (Q * R) x = act Q (act R x) := by
  ext i
  change (∑ j, (Q * R) i j • x j) = ∑ k, Q i k • ∑ j, R k j • x j
  simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

lemma act_one [DecidableEq ι] (x : PiLp 2 (fun _ : ι => H)) :
    act (1 : Matrix ι ι ℝ) x = x := by
  ext i
  change (∑ j, (1 : Matrix ι ι ℝ) i j • x j) = x i
  simp [Matrix.one_apply, ite_smul]

lemma act_sub (Q : Matrix ι ι ℝ) (x y : PiLp 2 (fun _ : ι => H)) :
    act Q (x - y) = act Q x - act Q y := by
  ext i
  simp [act, PiLp.toLp_apply, smul_sub, Finset.sum_sub_distrib]

lemma corr (Q : Matrix ι ι ℝ) (x y : PiLp 2 (fun _ : ι => H)) :
    ⟪x, act Q y⟫_ℝ = ∑ i, ∑ j, Q i j * ⟪x i, y j⟫_ℝ := by
  simp [PiLp.inner_apply, act, PiLp.toLp_apply, inner_sum, real_inner_smul_right]

lemma sums (Q : Matrix ι ι ℝ) (s : Q.transpose = Q) (r : ∀ i, ∑ j, Q i j = 1)
    (a : ι → ℝ) :
    (∑ i, ∑ j, Q i j * a i) = ∑ i, a i := by
  simp_rw [← Finset.sum_mul, r, one_mul]

lemma balance (Q : Matrix ι ι ℝ) (s : Q.transpose = Q) (b : ι → ι → ℝ) :
    (∑ i, ∑ j, Q i j * b i j) = ∑ i, ∑ j, Q i j * b j i := by
  rw [Finset.sum_comm]
  have hs (i j : ι) : Q j i = Q i j := congrArg (fun M : Matrix ι ι ℝ => M i j) s
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]

lemma weighted (Q : Matrix ι ι ℝ) (s : Q.transpose = Q) (r : ∀ i, ∑ j, Q i j = 1)
    (x : PiLp 2 (fun _ : ι => H)) (c : ℝ) :
    (∑ i, ∑ j, Q i j * (‖x i‖ ^ 2 + c * ⟪x i, x j⟫_ℝ + ‖x j‖ ^ 2)) =
      2 * ⟪x, x⟫_ℝ + c * ⟪x, act Q x⟫_ℝ := by
  have hr := sums Q s r (fun i => ‖x i‖ ^ 2)
  have hc : (∑ i, ∑ j, Q i j * ‖x j‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 :=
    (balance Q s (fun _ j => ‖x j‖ ^ 2)).trans hr
  simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ c, ← Finset.mul_sum]
  rw [hr, hc, corr Q, PiLp.inner_apply]
  simp_rw [real_inner_self_eq_norm_sq]
  ring

end OMA.P_mo_188119

open OMA.P_mo_188119

theorem OMA.solution : type_of% @OMA.S_mo_188119.main := by
  intro H _ _ m P hs hp hr f n
  let V := PiLp 2 (fun _ : Fin m => H)
  let U (k : ℕ) (x : V) := act (P ^ k) x
  let T (x : V) := act P x
  let D (k : ℕ) (x : V) := ⟪x, x⟫_ℝ - ⟪x, U k x⟫_ℝ
  have h1 (x : V) : U 1 x = T x := by simp [U, T]
  have hstep (k : ℕ) (x : V) : U (k + 1) x = U k (T x) := by
    simp only [U, T, pow_succ, act_mul]
  have hstep' (k : ℕ) (x : V) : U (k + 1) x = T (U k x) := by
    simp only [U, T, pow_succ', act_mul]
  have hsym (x y : V) : ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ := by
    rw [real_inner_comm y (T x)]
    change ⟪x, act P y⟫_ℝ = ⟪y, act P x⟫_ℝ
    rw [corr, corr, balance P hs (fun i j => ⟪x i, y j⟫_ℝ)]
    simp_rw [real_inner_comm (x _) (y _)]
  have hplus (x : V) : 0 ≤ ⟪x, x⟫_ℝ + ⟪x, T x⟫_ℝ := by
    have h : 0 ≤ ∑ i, ∑ j, P i j * ‖x i + x j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _)
    simp_rw [norm_add_sq_real] at h
    rw [weighted P hs hr] at h
    change 0 ≤ ⟪x, x⟫_ℝ + ⟪x, act P x⟫_ℝ
    linarith
  have hsub (x y : V) : T (x - y) = T x - T y := act_sub P x y
  have hdec (x : V) : D 1 (T x) ≤ D 1 x := by
    have h := hplus (x - T x)
    rw [hsub] at h
    simp only [inner_sub_left, inner_sub_right] at h
    simp only [D, h1]
    rw [hsym x (T x), real_inner_comm x (T x)] at h
    linarith
  have hU2 (x : V) : U 2 x = T (T x) := (hstep 1 x).trans (h1 (T x))
  have htwo (x : V) : D 2 x ≤ 2 * D 1 x := by
    have h : 0 ≤ ⟪x - T x, x - T x⟫_ℝ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right] at h
    simp only [D, hU2, h1, hsym x (T x)]
    rw [real_inner_comm x (T x)] at h
    linarith
  have hsplit (k : ℕ) (x : V) : D (k + 2) x = D 2 x + D k (T x) := by
    dsimp only [D]
    rw [show U (k + 2) x = T (U k (T x)) from
      (hstep' (k + 1) x).trans (congrArg T (hstep k x)),
      hU2, hsym x (T x), hsym x (U k (T x))]
    ring
  have bound (k : ℕ) : ∀ x : V, D k x ≤ (k : ℝ) * D 1 x := by
    induction k using Nat.twoStepInduction with
    | zero =>
      intro x
      simp [D, U, act_one]
    | one => simp
    | more k ih _ =>
      intro x
      rw [hsplit, Nat.cast_add, Nat.cast_ofNat]
      calc
        D 2 x + D k (T x) ≤ 2 * D 1 x + (k : ℝ) * D 1 x :=
          add_le_add (htwo x) ((ih (T x)).trans (mul_le_mul_of_nonneg_left (hdec x) (Nat.cast_nonneg k)))
        _ = _ := by ring
  have rowpow (k : ℕ) : ∀ i, ∑ j, (P ^ k) i j = 1 := by
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hr, mul_one]
      exact ih i
  have energy (k : ℕ) :
      (∑ i, ∑ j, (P ^ k) i j * ‖f i - f j‖ ^ 2) = 2 * D k (WithLp.toLp 2 f) := by
    let x : V := WithLp.toLp 2 f
    have h := weighted (P ^ k) (by rw [Matrix.transpose_pow, hs]) (rowpow k) x (-2)
    change (∑ i, ∑ j, (P ^ k) i j * ‖x i - x j‖ ^ 2) = _
    simp_rw [norm_sub_sq_real, sub_eq_add_neg, ← neg_mul] 
    rw [h]
    simp only [D, U]
    ring
  rw [energy n, ← pow_one P, energy 1]
  linarith [bound n (WithLp.toLp 2 f)]
