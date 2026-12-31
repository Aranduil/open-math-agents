import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Author: Xavier Butler (with AI research assistance).

namespace OssermanH2

open scoped BigOperators
open Matrix Module Submodule



-- === 1. Basic dot product, block decompositions, and curvature recovery ===

def vdot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

lemma vdot_comm {n : ℕ} (x y : Fin n → ℝ) : vdot x y = vdot y x := by
  simp only [vdot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vdot_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vdot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma vdot_self_eq_zero {n : ℕ} {x : Fin n → ℝ} (h : vdot x x = 0) : x = 0 := by
  funext i
  have h1 : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).1 h i (Finset.mem_univ i)
  exact mul_self_eq_zero.1 h1

lemma vdot_add_left {n : ℕ} (x y z : Fin n → ℝ) : vdot (x + y) z = vdot x z + vdot y z := by
  simp only [vdot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma vdot_add_right {n : ℕ} (x y z : Fin n → ℝ) : vdot x (y + z) = vdot x y + vdot x z := by
  simp only [vdot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vdot_sub_left {n : ℕ} (x y z : Fin n → ℝ) : vdot (x - y) z = vdot x z - vdot y z := by
  simp only [vdot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma vdot_sub_right {n : ℕ} (x y z : Fin n → ℝ) : vdot x (y - z) = vdot x y - vdot x z := by
  simp only [vdot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma vdot_smul_left {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : vdot (a • x) y = a * vdot x y := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vdot_smul_right {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) : vdot x (a • y) = a * vdot x y := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vdot_neg_left {n : ℕ} (x y : Fin n → ℝ) : vdot (-x) y = -vdot x y := by
  simp only [vdot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma vdot_neg_right {n : ℕ} (x y : Fin n → ℝ) : vdot x (-y) = -vdot x y := by
  simp only [vdot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma vdot_zero_left {n : ℕ} (y : Fin n → ℝ) : vdot 0 y = 0 := by simp [vdot]
lemma vdot_zero_right {n : ℕ} (x : Fin n → ℝ) : vdot x 0 = 0 := by simp [vdot]

lemma vdot_sum_left {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Fin n → ℝ) (b : Fin n → ℝ) :
    vdot (∑ s ∈ S, f s) b = ∑ s ∈ S, vdot (f s) b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vdot_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vdot_add_left, ih]

lemma vdot_sum_right {n : ℕ} {ι : Type*} (a : Fin n → ℝ) (S : Finset ι) (f : ι → Fin n → ℝ) :
    vdot a (∑ s ∈ S, f s) = ∑ s ∈ S, vdot a (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vdot_zero_right]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, vdot_add_right, ih]

lemma vdot_mulVec_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    vdot (A.mulVec x) y = vdot x (A.transpose.mulVec y) := by
  simp only [vdot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma vdot_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (x y : Fin n → ℝ) : vdot (A.mulVec x) y = vdot x (A.mulVec y) := by
  rw [vdot_mulVec_left, hA]

lemma vdot_mulVec_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    (x y : Fin n → ℝ) : vdot (A.mulVec x) y = -vdot x (A.mulVec y) := by
  rw [vdot_mulVec_left, hA, Matrix.neg_mulVec, vdot_neg_right]

lemma vdot_mulVec_orth {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.transpose * A = 1)
    (x y : Fin n → ℝ) : vdot (A.mulVec x) (A.mulVec y) = vdot x y := by
  rw [vdot_mulVec_left, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

lemma quad_eq_vdot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    ∑ i, ∑ j, A i j * x i * y j = vdot x (A.mulVec y) := by
  simp only [vdot, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma matrix_eq_of_mulVec_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, A.mulVec x = B.mulVec x) : A = B := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

lemma cauchy_schwarz_sq {n : ℕ} (x y : Fin n → ℝ) :
    vdot x y ^ 2 ≤ vdot x x * vdot y y := by
  by_cases hx : vdot x x = 0
  · rw [vdot_self_eq_zero hx]; simp [vdot]
  · have hpos : 0 < vdot x x := lt_of_le_of_ne (vdot_self_nonneg x) (Ne.symm hx)
    have hnn : 0 ≤ vdot (vdot x x • y - vdot x y • x) (vdot x x • y - vdot x y • x) :=
      vdot_self_nonneg _
    have hexp : vdot (vdot x x • y - vdot x y • x) (vdot x x • y - vdot x y • x) =
        vdot x x * (vdot x x * vdot y y - vdot x y ^ 2) := by
      simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right]
      rw [vdot_comm y x]; ring
    rw [hexp] at hnn
    nlinarith

lemma cauchy_schwarz_eq_smul {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0)
    (heq : vdot x y ^ 2 = vdot x x * vdot y y) :
    y = (vdot x y / vdot x x) • x := by
  have hx0 : vdot x x ≠ 0 := fun h => hx (vdot_self_eq_zero h)
  have h0 : vdot (vdot x x • y - vdot x y • x) (vdot x x • y - vdot x y • x) = 0 := by
    have hexp : vdot (vdot x x • y - vdot x y • x) (vdot x x • y - vdot x y • x) =
        vdot x x * (vdot x x * vdot y y - vdot x y ^ 2) := by
      simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right]
      rw [vdot_comm y x]; ring
    rw [hexp, heq, sub_self, mul_zero]
  have hv := vdot_self_eq_zero h0
  funext i
  have hi := congrFun hv i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  field_simp [hx0]; linarith

lemma symm_eq_of_quad_eq {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.transpose = M) (hN : N.transpose = N)
    (hq : ∀ x : Fin n → ℝ, vdot x (M.mulVec x) = vdot x (N.mulVec x)) : M = N := by
  ext i j
  have hMi : M j i = M i j := congrFun (congrFun hM i) j
  have hNi : N j i = N i j := congrFun (congrFun hN i) j
  have ev : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      vdot (Pi.single a (1 : ℝ)) (A.mulVec (Pi.single b (1 : ℝ))) = A a b := by
    intro A a b
    rw [← quad_eq_vdot]
    rw [Finset.sum_eq_single a (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
    rw [Finset.sum_eq_single b (fun q _ hq' => by simp [Pi.single_eq_of_ne hq']) (by simp)]
    simp
  have h1 := hq (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := hq (Pi.single i (1 : ℝ))
  have h3 := hq (Pi.single j (1 : ℝ))
  simp only [Matrix.mulVec_add, vdot_add_left, vdot_add_right, ev] at h1 h2 h3
  linarith

lemma matrix_eq_zero_of_mul_transpose_trace_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (htr : (X * X.transpose).trace = 0) : X = 0 := by
  have hsum : ∑ i : Fin m, ∑ j : Fin n, X i j * X i j = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] using htr
  ext i j
  have hi : ∑ k : Fin n, X i k * X i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg _).1 hsum i (Finset.mem_univ i)
  have hij : X i j * X i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 hij

lemma exists_smul_of_forall_exists_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) (h : ∀ v : V, ∃ c : ℝ, f v = c • v) :
    ∃ c : ℝ, ∀ v : V, f v = c • v := by
  by_cases h0 : ∀ v : V, v = 0
  · exact ⟨0, fun v => by rw [h0 v, map_zero, smul_zero]⟩
  · have hne : ∃ v : V, v ≠ 0 := Classical.not_forall.1 h0
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨c₀, hc₀⟩ := h v₀
    refine ⟨c₀, fun v => ?_⟩
    by_cases hdep : ∃ a : ℝ, v = a • v₀
    · obtain ⟨a, rfl⟩ := hdep
      rw [map_smul, hc₀, smul_comm]
    · obtain ⟨c₁, hc₁⟩ := h v
      obtain ⟨c₂, hc₂⟩ := h (v + v₀)
      have hlin : (c₂ - c₁) • v + (c₂ - c₀) • v₀ = 0 := by
        have hsum : c₂ • v + c₂ • v₀ = c₁ • v + c₀ • v₀ := by
          rw [← smul_add, ← hc₂, map_add, hc₁, hc₀]
        calc (c₂ - c₁) • v + (c₂ - c₀) • v₀
            = (c₂ • v + c₂ • v₀) - (c₁ • v + c₀ • v₀) := by rw [sub_smul, sub_smul]; abel
          _ = 0 := by rw [hsum, sub_self]
      have h21 : c₂ - c₁ = 0 := by
        by_contra hne21
        apply hdep
        refine ⟨-((c₂ - c₀) / (c₂ - c₁)), ?_⟩
        have h1 : (c₂ - c₁) • v = -((c₂ - c₀) • v₀) := eq_neg_of_add_eq_zero_left hlin
        have h2 := congrArg ((c₂ - c₁)⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hne21, one_smul, smul_neg] at h2
        rw [h2, neg_smul, div_eq_inv_mul]
      have h20 : c₂ - c₀ = 0 := by
        rw [h21, zero_smul, zero_add] at hlin
        exact (smul_eq_zero.1 hlin).resolve_right hv₀
      have hc10 : c₁ = c₀ := by linarith
      rw [hc₁, hc10]

lemma no_skew_orth_odd {n : ℕ} (hn : Odd n) (J : Matrix (Fin n) (Fin n) ℝ)
    (hsq : J * J = -1) : False := by
  have hd : J.det * J.det = (-1 : ℝ) ^ n := by
    have h1 : (J * J).det = (-1 : Matrix (Fin n) (Fin n) ℝ).det := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    exact h1
  have hneg : (-1 : ℝ) ^ n = -1 := hn.neg_one_pow
  rw [hneg] at hd
  nlinarith [sq_nonneg J.det]

-- === 2. Householder orthogonal extension and O(n) rotation of Clifford families ===

noncomputable def householder {n : ℕ} (u : Fin n → ℝ) (i0 : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  if u = Pi.single i0 1 then 1
  else
    let w := u - Pi.single i0 1
    1 - (2 / vdot w w) • Matrix.of (fun i j => w i * w j)

lemma householder_symm {n : ℕ} (u : Fin n → ℝ) (i0 : Fin n) :
    (householder u i0).transpose = householder u i0 := by
  unfold householder
  split_ifs
  · exact Matrix.transpose_one
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ite_false]; ring

lemma householder_sq {n : ℕ} {u : Fin n → ℝ} (i0 : Fin n) :
    householder u i0 * householder u i0 = 1 := by
  unfold householder
  split_ifs with heq
  · simp
  · set w : Fin n → ℝ := u - Pi.single i0 (1 : ℝ)
    have hw : vdot w w ≠ 0 := fun h => heq (sub_eq_zero.1 (vdot_self_eq_zero h))
    set W : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => w i * w j)
    have hWW : W * W = vdot w w • W := by
      ext i j
      simp only [Matrix.mul_apply, W, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vdot]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h1 : (1 - (2 / vdot w w) • W) * (1 - (2 / vdot w w) • W) =
        1 - (2 * (2 / vdot w w)) • W + ((2 / vdot w w) * (2 / vdot w w) * vdot w w) • W := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
        hWW, smul_smul, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have hcoef : (2 / vdot w w) * (2 / vdot w w) * vdot w w = 2 * (2 / vdot w w) := by
      field_simp [hw]
    rw [hcoef, sub_add_cancel]

lemma householder_mulVec_single {n : ℕ} {u : Fin n → ℝ} (hu : vdot u u = 1) (i0 : Fin n) :
    (householder u i0).mulVec (Pi.single i0 1) = u := by
  unfold householder
  split_ifs with heq
  · rw [Matrix.one_mulVec, heq]
  · set e0 : Fin n → ℝ := Pi.single i0 1
    set w := u - e0
    have hw : vdot w w ≠ 0 := fun h => heq (sub_eq_zero.1 (vdot_self_eq_zero h))
    have he0 : vdot e0 e0 = 1 := by
      simp only [vdot, e0]
      rw [Finset.sum_eq_single i0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    have hue : vdot u e0 = u i0 := by
      simp only [vdot, e0]
      rw [Finset.sum_eq_single i0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    have hwe : vdot w e0 = u i0 - 1 := by
      simp only [w, vdot_sub_left, hue, he0]
    have hww : vdot w w = 2 * (1 - u i0) := by
      simp only [w, vdot_sub_left, vdot_sub_right, hu, he0, vdot_comm e0 u, hue]; ring
    have hne : 1 - u i0 ≠ 0 := by intro h; apply hw; rw [hww, h, mul_zero]
    funext i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hmv : (Matrix.of fun a b => w a * w b).mulVec e0 i = w i * (u i0 - 1) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc ∑ j, w i * w j * e0 j = w i * vdot w e0 := by
            simp only [vdot, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = w i * (u i0 - 1) := by rw [hwe]
    rw [hmv, hww]
    simp only [w, Pi.sub_apply]
    field_simp [hne]; ring

lemma exists_orth_first_row {n : ℕ} (i0 : Fin n) {u : Fin n → ℝ} (hu : vdot u u = 1) :
    ∃ O : Matrix (Fin n) (Fin n) ℝ,
      O * O.transpose = 1 ∧ O.transpose * O = 1 ∧ ∀ j, O i0 j = u j := by
  refine ⟨householder u i0, ?_, ?_, ?_⟩
  · rw [householder_symm, householder_sq]
  · rw [householder_symm, householder_sq]
  · intro j
    have hv := congrFun (householder_mulVec_single hu i0) j
    have hsym := householder_symm u i0
    have h1 : (householder u i0).mulVec (Pi.single i0 1) j = householder u i0 j i0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    rw [h1] at hv
    have h2 : householder u i0 i0 j = householder u i0 j i0 := congrFun (congrFun hsym j) i0
    rw [h2, hv]

def rotClifford {m n : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun s => ∑ t, O s t • P t

lemma rotClifford_symm {m n : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) (hp1 : ∀ s, (P s).transpose = P s) (s : Fin m) :
    (rotClifford O P s).transpose = rotClifford O P s := by
  simp only [rotClifford, Matrix.transpose_sum, Matrix.transpose_smul, hp1]

lemma rotClifford_mul {m n : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hp2 : ∀ s, P s * P s = 1) (hp3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s))
    (s₁ s₂ : Fin m) :
    rotClifford O P s₁ * rotClifford O P s₂ + rotClifford O P s₂ * rotClifford O P s₁ =
      (2 * (O * O.transpose) s₁ s₂) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : rotClifford O P s₁ * rotClifford O P s₂ =
      ∑ a, ∑ b, (O s₁ a * O s₂ b) • (P a * P b) := by
    simp only [rotClifford, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  have h2 : rotClifford O P s₂ * rotClifford O P s₁ =
      ∑ a, ∑ b, (O s₁ a * O s₂ b) • (P b * P a) := by
    simp only [rotClifford, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hrow : ∀ a : Fin m,
      (∑ b, (O s₁ a * O s₂ b) • (P a * P b)) + (∑ b, (O s₁ a * O s₂ b) • (P b * P a)) =
        (2 * (O s₁ a * O s₂ a)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro a
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ b : Fin m,
        (O s₁ a * O s₂ b) • (P a * P b) + (O s₁ a * O s₂ b) • (P b * P a) =
        (O s₁ a * O s₂ b) • (P a * P b + P b * P a) := fun b => (smul_add _ _ _).symm
    simp_rw [hpt]
    rw [Finset.sum_eq_single a]
    · rw [hp2 a, ← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), smul_smul, mul_comm (2 : ℝ)]
    · intro b _ hba; rw [hp3 a b (Ne.symm hba), neg_add_cancel, smul_zero]
    · simp
  simp_rw [hrow, ← Finset.sum_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]

lemma rotClifford_sq {m n : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : O * O.transpose = 1)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hp2 : ∀ s, P s * P s = 1) (hp3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s)) (s : Fin m) :
    rotClifford O P s * rotClifford O P s = 1 := by
  have h := rotClifford_mul O P hp2 hp3 s s
  rw [hO, Matrix.one_apply_eq, mul_one] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  linarith

lemma rotClifford_anti {m n : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : O * O.transpose = 1)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hp2 : ∀ s, P s * P s = 1) (hp3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s))
    {s t : Fin m} (hst : s ≠ t) :
    rotClifford O P s * rotClifford O P t = -(rotClifford O P t * rotClifford O P s) := by
  have h := rotClifford_mul O P hp2 hp3 s t
  rw [hO, Matrix.one_apply_ne hst, mul_zero, zero_smul] at h
  exact eq_neg_of_add_eq_zero_left h

lemma rotClifford_sum_sq {m n : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO : O.transpose * O = 1)
    (P : Fin m → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ s, vdot z ((rotClifford O P s).mulVec z) ^ 2 = ∑ t, vdot z ((P t).mulVec z) ^ 2 := by
  have hv : ∀ s, vdot z ((rotClifford O P s).mulVec z) =
      ∑ t, O s t * vdot z ((P t).mulVec z) := by
    intro s
    simp only [rotClifford, Matrix.sum_mulVec, Matrix.smul_mulVec, vdot_sum_right]
    exact Finset.sum_congr rfl fun t _ => vdot_smul_right _ _ _
  simp_rw [hv, sq, Finset.sum_mul, Finset.mul_sum]
  calc ∑ s, ∑ t₁, ∑ t₂, O s t₁ * vdot z ((P t₁).mulVec z) * (O s t₂ * vdot z ((P t₂).mulVec z))
      = ∑ t₁, ∑ t₂, (∑ s, O s t₁ * O s t₂) * (vdot z ((P t₁).mulVec z) * vdot z ((P t₂).mulVec z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ t₁, ∑ t₂, (O.transpose * O) t₁ t₂ * (vdot z ((P t₁).mulVec z) * vdot z ((P t₂).mulVec z)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ t₁, vdot z ((P t₁).mulVec z) * vdot z ((P t₁).mulVec z) := by
        rw [hO]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_eq_single t₁]
        · simp
        · intro t₂ _ hne; rw [Matrix.one_apply_ne (Ne.symm hne), zero_mul]
        · simp

-- === 3. Curvature tensor recovery (Kform -> R) ===

def Kform (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * R i j k l

lemma pair_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

lemma rev_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R l k j i := by
  have ps := pair_symm h1 h2 h3
  rw [ps i j k l, h1 k l i j, h2 l k i j]; ring

lemma Kform_diag {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (x : Fin 16 → ℝ) :
    Kform R x x = 0 := by
  have hs : Kform R x x = -Kform R x x := by
    simp only [Kform]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h1 j i k l]; ring
  linarith

lemma polar_B {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (x u v : Fin 16 → ℝ) :
    (Kform R x (u + v) - Kform R x (u - v)) / 4 =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l := by
  have hrs := rev_symm h1 h2 h3
  have hswap : ∑ i, ∑ j, ∑ k, ∑ l, v i * x j * x k * u l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hrs i j k l]; ring
  have hexp : Kform R x (u + v) - Kform R x (u - v) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, v i * x j * x k * u l * R i j k l) := by
    simp only [Kform, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hswap]; ring

lemma polar_A {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (w z u v : Fin 16 → ℝ) :
    ((Kform R (w + z) (u + v) - Kform R (w + z) (u - v)) / 4 -
      (Kform R (w - z) (u + v) - Kform R (w - z) (u - v)) / 4) / 4 =
      (1 / 2) * ∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * (R i j k l + R i k j l) := by
  rw [polar_B h1 h2 h3, polar_B h1 h2 h3]
  have hswap : ∑ i, ∑ j, ∑ k, ∑ l, u i * z j * w k * v l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * R i k j l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hexp : (∑ i, ∑ j, ∑ k, ∑ l, u i * (w + z) j * (w + z) k * v l * R i j k l) -
      (∑ i, ∑ j, ∑ k, ∑ l, u i * (w - z) j * (w - z) k * v l * R i j k l) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * R i j k l) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * z j * w k * v l * R i j k l) := by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hswap]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma polar_eval {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    ((Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) + (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) + (Pi.single l (1 : ℝ) : Fin 16 → ℝ)) -
        Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) + (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) - (Pi.single l (1 : ℝ) : Fin 16 → ℝ))) / 4 -
      (Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) - (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) + (Pi.single l (1 : ℝ) : Fin 16 → ℝ)) -
        Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) - (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) - (Pi.single l (1 : ℝ) : Fin 16 → ℝ))) / 4) / 4 =
      (R i j k l + R i k j l) / 2 := by
  rw [polar_A h1 h2 h3]
  have hsum : ∑ i', ∑ j', ∑ k', ∑ l',
      (Pi.single i (1 : ℝ) : Fin 16 → ℝ) i' * (Pi.single j (1 : ℝ) : Fin 16 → ℝ) j' *
        (Pi.single k (1 : ℝ) : Fin 16 → ℝ) k' * (Pi.single l (1 : ℝ) : Fin 16 → ℝ) l' *
        (R i' j' k' l' + R i' k' j' l') =
      R i j k l + R i k j l := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single k (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single l (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    simp
  rw [hsum]; ring

lemma curv_eq_of_K_eq {R1 R2 : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (a1 : ∀ i j k l, R1 i j k l = -R1 j i k l) (a2 : ∀ i j k l, R1 i j k l = -R1 i j l k)
    (a3 : ∀ i j k l, R1 i j k l + R1 j k i l + R1 k i j l = 0)
    (b1 : ∀ i j k l, R2 i j k l = -R2 j i k l) (b2 : ∀ i j k l, R2 i j k l = -R2 i j l k)
    (b3 : ∀ i j k l, R2 i j k l + R2 j k i l + R2 k i j l = 0)
    (hK : ∀ x y, Kform R1 x y = Kform R2 x y) (i j k l : Fin 16) :
    R1 i j k l = R2 i j k l := by
  have e1 : (R1 i j k l + R1 i k j l) / 2 = (R2 i j k l + R2 i k j l) / 2 := by
    rw [← polar_eval a1 a2 a3 i j k l, ← polar_eval b1 b2 b3 i j k l]
    simp only [hK]
  have e2 : (R1 j i k l + R1 j k i l) / 2 = (R2 j i k l + R2 j k i l) / 2 := by
    rw [← polar_eval a1 a2 a3 j i k l, ← polar_eval b1 b2 b3 j i k l]
    simp only [hK]
  linarith [a1 i j k l, a1 k i j l, a3 i j k l, b1 i j k l, b1 k i j l, b3 i j k l]

-- === 4. From Kform identities to Left (8-Clifford) and Right (Cayley plane) disjuncts ===

lemma kronecker_bianchi (i j k l : Fin 16) :
    ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
    ((if j = l then 1 else 0) * (if k = i then 1 else 0) -
      (if k = l then 1 else 0) * (if j = i then 1 else 0)) +
    ((if k = l then 1 else 0) * (if i = j then 1 else 0) -
      (if i = l then 1 else 0) * (if k = j then 1 else 0)) = 0 := by
  have h1 : (if k = i then (1 : ℝ) else 0) = (if i = k then 1 else 0) := by
    by_cases h : i = k <;> simp [h, eq_comm]
  have h2 : (if j = i then (1 : ℝ) else 0) = (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [h, eq_comm]
  have h3 : (if k = j then (1 : ℝ) else 0) = (if j = k then 1 else 0) := by
    by_cases h : j = k <;> simp [h, eq_comm]
  rw [h1, h2, h3]; ring

lemma Kform_std (x y : Fin 16 → ℝ) :
    Kform (fun i j k l =>
      (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) x y =
      vdot x x * vdot y y - vdot x y ^ 2 := by
  simp only [Kform, vdot, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · calc ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))
        = ∑ i, ∑ j, y i * x j * x j * y i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Ne.symm hli]
            · simp
          · intro k _ hkj; simp [Ne.symm hkj]
          · simp
      _ = (∑ j, x j * x j) * (∑ i, y i * y i) := by
          rw [Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  · rw [sq, Finset.sum_mul]
    calc ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          ((if j = l then (1 : ℝ) else 0) * (if i = k then 1 else 0))
        = ∑ i, ∑ j, y i * x j * x i * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hlj; simp [Ne.symm hlj]
            · simp
          · intro k _ hki; simp [Ne.symm hki]
          · simp
      _ = ∑ i, x i * y i * ∑ j, x j * y j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

lemma R_eq_left_of_Kform {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) (hJsk : ∀ s, (J s).transpose = -J s)
    (hK : ∀ x y, Kform R x y = vdot x x * vdot y y - vdot x y ^ 2 -
      ∑ s, vdot y ((J s).mulVec x) ^ 2) :
    ∀ i j k l, R i j k l =
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
      1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  let RL : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
    1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))
  have hJ : ∀ s i j, J s j i = -J s i j := fun s i j => congrFun (congrFun (hJsk s) i) j
  have r1 : ∀ i j k l, RL i j k l = -RL j i k l := by
    intro i j k l
    have hsum : ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        -∑ s, (J s j l * J s i k - J s i l * J s j k - 2 * (J s j i * J s k l)) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hJ s i j]; ring
    simp only [RL, hsum]; ring
  have r2 : ∀ i j k l, RL i j k l = -RL i j l k := by
    intro i j k l
    have hsum : ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        -∑ s, (J s i k * J s j l - J s j k * J s i l - 2 * (J s i j * J s l k)) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hJ s k l]; ring
    simp only [RL, hsum]; ring
  have r3 : ∀ i j k l, RL i j k l + RL j k i l + RL k i j l = 0 := by
    intro i j k l
    have hsum : (∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) +
        (∑ s, (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l))) +
        (∑ s, (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hJ s i k, hJ s i j, hJ s j k]; ring
    have hstd := kronecker_bianchi i j k l
    simp only [RL]
    linarith
  have hKRL : ∀ x y, Kform RL x y =
      vdot x x * vdot y y - vdot x y ^ 2 - ∑ s, vdot y ((J s).mulVec x) ^ 2 := by
    intro x y
    have hsp : Kform RL x y =
        Kform (fun i j k l =>
          (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) x y -
        1 / 3 * ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
      let g : Fin 8 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun s i j k l =>
        y i * x j * x k * y l *
          (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))
      have hcomm : ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, g s i j k l =
          ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, g s i j k l := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 16))) (t := (Finset.univ : Finset (Fin 8)))]
      have hmul : ∑ i, ∑ j, ∑ k, ∑ l,
          y i * x j * x k * y l *
            (1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
          1 / 3 * ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, g s i j k l := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun s _ => by simp only [g]; ring
      simp only [Kform, RL]
      have hsub1 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
          1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
            ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
              (if j = l then 1 else 0) * (if i = k then 1 else 0))) -
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
            (1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsub1, hmul, hcomm]
    rw [hsp, Kform_std]
    have hterm : ∀ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        3 * vdot y ((J s).mulVec x) ^ 2 := by
      intro s
      have h0 : vdot x ((J s).mulVec x) = 0 := by
        have := vdot_mulVec_skew (hJsk s) x x
        rw [vdot_comm] at this; linarith
      have t1 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k) = 0 := by
        have : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k) =
            vdot y ((J s).mulVec y) * vdot x ((J s).mulVec x) := by
          rw [← quad_eq_vdot, ← quad_eq_vdot, Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.sum_comm]; arg 2; ext j; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => by ring
        rw [this, h0, mul_zero]
      have t2 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k) =
          -(vdot y ((J s).mulVec x) ^ 2) := by
        rw [sq, ← quad_eq_vdot]
        have : (∑ i, ∑ k, J s i k * y i * x k) * (∑ l, ∑ j, J s l j * y l * x j) =
            -∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs =>
            rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => ?_
          rw [hJ s l j]; ring
        linarith
      have t3 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l) =
          -(vdot y ((J s).mulVec x) ^ 2) := by
        rw [sq, ← quad_eq_vdot]
        have : (∑ i, ∑ j, J s i j * y i * x j) * (∑ l, ∑ k, J s l k * y l * x k) =
            -∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hJ s l k]; ring
        linarith
      have hsp' : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k)) -
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k)) -
          2 * (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hsp', t1, t2, t3]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  exact curv_eq_of_K_eq h1 h2 h3 r1 r2 r3 (fun x y => by rw [hK x y, hKRL x y])

lemma S9_sum_sq_eq {S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ}
    (hS1 : ∀ s, (S s).transpose = S s)
    (hquad : ∀ x : Fin 16 → ℝ, ∑ s, vdot x ((S s).mulVec x) ^ 2 = vdot x x ^ 2)
    (x y : Fin 16 → ℝ) :
    ∑ s, vdot x ((S s).mulVec x) * vdot y ((S s).mulVec y) +
      2 * ∑ s, vdot y ((S s).mulVec x) ^ 2 =
      vdot x x * vdot y y + 2 * vdot x y ^ 2 := by
  have hexp : ∀ t : ℝ, ∑ s, vdot (x + t • y) ((S s).mulVec (x + t • y)) ^ 2 =
      vdot (x + t • y) (x + t • y) ^ 2 := fun t => hquad (x + t • y)
  have h1 := hexp 1
  have hm1 := hexp (-1)
  have h0x := hquad x
  have h0y := hquad y
  have hstep : ∀ (s : Fin 9) (t : ℝ),
      vdot (x + t • y) ((S s).mulVec (x + t • y)) =
        vdot x ((S s).mulVec x) + 2 * t * vdot y ((S s).mulVec x) +
          t ^ 2 * vdot y ((S s).mulVec y) := by
    intro s t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, vdot_add_left, vdot_add_right,
      vdot_smul_left, vdot_smul_right]
    have hsym : vdot x ((S s).mulVec y) = vdot y ((S s).mulVec x) := by
      rw [← vdot_mulVec_symm (hS1 s) x y, vdot_comm]
    rw [hsym]; ring
  have hnorm : ∀ t : ℝ, vdot (x + t • y) (x + t • y) =
      vdot x x + 2 * t * vdot x y + t ^ 2 * vdot y y := by
    intro t
    simp only [vdot_add_left, vdot_add_right, vdot_smul_left, vdot_smul_right, vdot_comm y x]
    ring
  simp_rw [hstep, hnorm] at h1 hm1
  have hadd : (∑ s, (vdot x ((S s).mulVec x) + 2 * 1 * vdot y ((S s).mulVec x) +
        1 ^ 2 * vdot y ((S s).mulVec y)) ^ 2) +
      (∑ s, (vdot x ((S s).mulVec x) + 2 * (-1) * vdot y ((S s).mulVec x) +
        (-1) ^ 2 * vdot y ((S s).mulVec y)) ^ 2) =
      2 * (∑ s, vdot x ((S s).mulVec x) ^ 2) + 2 * (∑ s, vdot y ((S s).mulVec y) ^ 2) +
      4 * (∑ s, vdot x ((S s).mulVec x) * vdot y ((S s).mulVec y)) +
      8 * (∑ s, vdot y ((S s).mulVec x) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  linarith

lemma R_eq_right_of_Kform {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s)
    (hquad : ∀ x : Fin 16 → ℝ, ∑ s, vdot x ((S s).mulVec x) ^ 2 = vdot x x ^ 2)
    (hK : ∀ x y, Kform R x y = vdot x x * vdot y y - ∑ s, vdot y ((S s).mulVec x) ^ 2) :
    ∀ i j k l, R i j k l =
      2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k) := by
  let RR : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
    1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k)
  have hS : ∀ s i j, S s j i = S s i j := fun s i j => congrFun (congrFun (hS1 s) i) j
  have r1 : ∀ i j k l, RR i j k l = -RR j i k l := by
    intro i j k l
    have hsum : ∑ s, (S s i l * S s j k - S s j l * S s i k) =
        -∑ s, (S s j l * S s i k - S s i l * S s j k) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [RR, hsum]; ring
  have r2 : ∀ i j k l, RR i j k l = -RR i j l k := by
    intro i j k l
    have hsum : ∑ s, (S s i l * S s j k - S s j l * S s i k) =
        -∑ s, (S s i k * S s j l - S s j k * S s i l) := by
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [RR, hsum]; ring
  have r3 : ∀ i j k l, RR i j k l + RR j k i l + RR k i j l = 0 := by
    intro i j k l
    have hsum : (∑ s, (S s i l * S s j k - S s j l * S s i k)) +
        (∑ s, (S s j l * S s k i - S s k l * S s j i)) +
        (∑ s, (S s k l * S s i j - S s i l * S s k j)) = 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hS s i k, hS s i j, hS s j k]; ring
    have hstd := kronecker_bianchi i j k l
    simp only [RR]; linarith
  have hKRR : ∀ x y, Kform RR x y =
      vdot x x * vdot y y - ∑ s, vdot y ((S s).mulVec x) ^ 2 := by
    intro x y
    have hsp : Kform RR x y =
        2 / 3 * Kform (fun i j k l =>
          (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) x y +
        1 / 3 * ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (S s i l * S s j k - S s j l * S s i k) := by
      let g : Fin 9 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun s i j k l =>
        y i * x j * x k * y l * (S s i l * S s j k - S s j l * S s i k)
      have hcomm : ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, g s i j k l =
          ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, g s i j k l := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 16))) (t := (Finset.univ : Finset (Fin 9)))]
      simp only [Kform, RR, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · have hmul : ∑ i, ∑ j, ∑ k, ∑ l,
            y i * x j * x k * y l * (1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k)) =
            1 / 3 * ∑ i, ∑ j, ∑ k, ∑ l, ∑ s, g s i j k l := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun s _ => by simp only [g]; ring
        rw [hmul, hcomm]
    rw [hsp, Kform_std]
    have hterm : ∀ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
        (S s i l * S s j k - S s j l * S s i k) =
        vdot x ((S s).mulVec x) * vdot y ((S s).mulVec y) - vdot y ((S s).mulVec x) ^ 2 := by
      intro s
      have t1 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (S s i l * S s j k) =
          vdot x ((S s).mulVec x) * vdot y ((S s).mulVec y) := by
        rw [mul_comm, ← quad_eq_vdot, ← quad_eq_vdot, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]; arg 2; ext j; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => by ring
      have t2 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (S s j l * S s i k) =
          vdot y ((S s).mulVec x) ^ 2 := by
        rw [sq, ← quad_eq_vdot, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs =>
          arg 2; ext k; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [hS s j l]; ring
      have hsub : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (S s i l * S s j k - S s j l * S s i k) =
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (S s i l * S s j k)) -
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (S s j l * S s i k)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, t1, t2]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hpol := S9_sum_sq_eq hS1 hquad x y
    linarith
  exact curv_eq_of_K_eq h1 h2 h3 r1 r2 r3 (fun x y => by rw [hK x y, hKRR x y])

-- === 5. Classification of Q in O(16) satisfying sum_s <S_s x, Q x>^2 = |x|^4 ===

lemma sub_ortho_finrank_add {n : ℕ} (U W : Submodule ℝ (Fin n → ℝ)) (hWU : W ≤ U) :
    let Wperp : Submodule ℝ (Fin n → ℝ) :=
      { carrier := { x ∈ U | ∀ w ∈ W, vdot x w = 0 }
        add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, fun w hw => by
          rw [vdot_add_left, ha.2 w hw, hb.2 w hw, add_zero]⟩
        zero_mem' := ⟨U.zero_mem, fun _ _ => vdot_zero_left _⟩
        smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, fun w hw => by
          rw [vdot_smul_left, ha.2 w hw, mul_zero]⟩ }
    Module.finrank ℝ W + Module.finrank ℝ Wperp = Module.finrank ℝ U := by
  intro Wperp
  have hdisj : Disjoint W Wperp := by
    rw [Submodule.disjoint_def]
    intro x hxW hxP
    exact vdot_self_eq_zero (hxP.2 x hxW)
  have hle : W ⊔ Wperp ≤ U := sup_le hWU (fun x hx => hx.1)
  let φ : U →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u =>
        { toFun := fun w => vdot u.1 w.1
          map_add' := fun w1 w2 => vdot_add_right u.1 w1.1 w2.1
          map_smul' := fun c w => by simp [vdot_smul_right] }
      map_add' := fun u1 u2 => by ext w; exact vdot_add_left u1.1 u2.1 w.1
      map_smul' := fun c u => by ext w; simp [vdot_smul_left] }
  have hker : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ Wperp := by
    refine LinearEquiv.finrank_eq
      { toFun := fun u => ⟨u.1.1, u.1.2, fun w hw => by
          have h0 : φ u.1 = 0 := u.2
          have := LinearMap.congr_fun h0 ⟨w, hw⟩
          exact this⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          show φ ⟨x.1, x.2.1⟩ = 0
          ext w; exact x.2.2 w.1 w.2⟩
        left_inv := fun u => by ext; rfl
        right_inv := fun x => by ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hrg_le : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ W := by
    have h1 := Submodule.finrank_le (LinearMap.range φ)
    rw [Subspace.dual_finrank_eq] at h1
    exact h1
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hsup : Module.finrank ℝ ↥(W ⊔ Wperp) = Module.finrank ℝ W + Module.finrank ℝ Wperp := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hdisj.eq_bot, finrank_bot, add_zero] at this
    exact this
  have hle2 : Module.finrank ℝ W + Module.finrank ℝ Wperp ≤ Module.finrank ℝ U := by
    rw [← hsup]; exact Submodule.finrank_mono hle
  omega

lemma four_dvd_finrank_of_quaternions {n : ℕ}
    (J1 J2 : Matrix (Fin n) (Fin n) ℝ)
    (h1T : J1.transpose = -J1) (h2T : J2.transpose = -J2)
    (h1sq : J1 * J1 = -1) (h2sq : J2 * J2 = -1) (h12 : J1 * J2 = -(J2 * J1)) :
    ∀ (d : ℕ) (U : Submodule ℝ (Fin n → ℝ)),
      Module.finrank ℝ U = d →
      (∀ x ∈ U, J1.mulVec x ∈ U) →
      (∀ x ∈ U, J2.mulVec x ∈ U) →
      4 ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U hd hU1 hU2
    by_cases h0 : d = 0
    · rw [h0]; exact dvd_zero 4
    · have hne : ∃ v ∈ U, v ≠ 0 := by
        by_contra hall
        have hall' : ∀ v ∈ U, v = 0 := fun v hv => by
          by_contra hv0; exact hall ⟨v, hv, hv0⟩
        have hbot : U = ⊥ := (Submodule.eq_bot_iff U).2 hall'
        rw [hbot, finrank_bot] at hd
        exact h0 hd.symm
      obtain ⟨v, hvU, hv0⟩ := hne
      let v0 := v
      let v1 := J1.mulVec v
      let v2 := J2.mulVec v
      let v3 := (J1 * J2).mulVec v
      have hnv : 0 < vdot v v := lt_of_le_of_ne (vdot_self_nonneg v) (fun h => hv0 (vdot_self_eq_zero h.symm))
      have h21 : J2 * J1 = -(J1 * J2) := by
        have := congrArg Neg.neg h12; simpa using this.symm
      have hJ12T : (J1 * J2).transpose = -(J1 * J2) := by
        rw [Matrix.transpose_mul, h1T, h2T, neg_mul_neg, h21]
      have hJ12sq : (J1 * J2) * (J1 * J2) = -1 := by
        calc J1 * J2 * (J1 * J2) = J1 * (J2 * J1) * J2 := by simp [Matrix.mul_assoc]
          _ = -(J1 * (J1 * J2) * J2) := by rw [h21]; simp [Matrix.mul_assoc]
          _ = -((J1 * J1) * (J2 * J2)) := by simp [Matrix.mul_assoc]
          _ = -1 := by rw [h1sq, h2sq, neg_mul_neg, one_mul]
      have hnorm : ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → A * A = -1 →
          vdot (A.mulVec v) (A.mulVec v) = vdot v v := by
        intro A hAT hAsq
        rw [vdot_mulVec_left, hAT, Matrix.neg_mulVec, vdot_neg_right, Matrix.mulVec_mulVec,
          hAsq, Matrix.neg_mulVec, Matrix.one_mulVec, vdot_neg_right, neg_neg]
      have horth_skew : ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
          vdot v (A.mulVec v) = 0 := by
        intro A hAT
        have h := vdot_mulVec_skew hAT v v
        rw [vdot_comm] at h; linarith
      have ho01 : vdot v0 v1 = 0 := horth_skew J1 h1T
      have ho02 : vdot v0 v2 = 0 := horth_skew J2 h2T
      have ho03 : vdot v0 v3 = 0 := horth_skew (J1 * J2) hJ12T
      have ho12 : vdot v1 v2 = 0 := by
        show vdot (J1.mulVec v) (J2.mulVec v) = 0
        rw [vdot_mulVec_left, h1T, Matrix.neg_mulVec, vdot_neg_right, Matrix.mulVec_mulVec]
        rw [horth_skew (J1 * J2) hJ12T, neg_zero]
      have ho13 : vdot v1 v3 = 0 := by
        show vdot (J1.mulVec v) ((J1 * J2).mulVec v) = 0
        rw [vdot_mulVec_left, h1T, Matrix.neg_mulVec, vdot_neg_right, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, h1sq, neg_mul, one_mul, Matrix.neg_mulVec, vdot_neg_right, neg_neg]
        exact horth_skew J2 h2T
      have ho23 : vdot v2 v3 = 0 := by
        show vdot (J2.mulVec v) ((J1 * J2).mulVec v) = 0
        rw [vdot_mulVec_left, h2T, Matrix.neg_mulVec, vdot_neg_right, Matrix.mulVec_mulVec]
        have h212 : J2 * (J1 * J2) = J1 := by
          rw [← Matrix.mul_assoc, h21, neg_mul, Matrix.mul_assoc, h2sq, mul_neg, mul_one, neg_neg]
        rw [h212, horth_skew J1 h1T, neg_zero]
      let f : Fin 4 → (Fin n → ℝ) := ![v0, v1, v2, v3]
      have hfU : ∀ i : Fin 4, f i ∈ U := by
        intro i; fin_cases i
        · exact hvU
        · exact hU1 v hvU
        · exact hU2 v hvU
        · show (J1 * J2).mulVec v ∈ U
          rw [← Matrix.mulVec_mulVec]; exact hU1 (J2.mulVec v) (hU2 v hvU)
      have hf_orth : ∀ i j : Fin 4, i ≠ j → vdot (f i) (f j) = 0 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f, vdot_comm]
      have hf_norm : ∀ i : Fin 4, vdot (f i) (f i) = vdot v v := by
        intro i; fin_cases i
        · rfl
        · exact hnorm J1 h1T h1sq
        · exact hnorm J2 h2T h2sq
        · exact hnorm (J1 * J2) hJ12T hJ12sq
      have hli : LinearIndependent ℝ f := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0' : vdot (∑ j : Fin 4, g j • f j) (f i) = 0 := by rw [hg, vdot_zero_left]
        have hsum : vdot (∑ j : Fin 4, g j • f j) (f i) = g i * vdot v v := by
          rw [vdot_sum_left, Finset.sum_eq_single i]
          · rw [vdot_smul_left, hf_norm i]
          · intro j _ hji; rw [vdot_smul_left, hf_orth j i hji, mul_zero]
          · simp
        rw [hsum] at h0'
        exact (mul_eq_zero.1 h0').resolve_right (ne_of_gt hnv)
      let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range f)
      have hWU : W ≤ U := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hfU i)
      have hWdim : Module.finrank ℝ W = 4 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hf0 : f 0 = v0 := rfl
      have hf1 : f 1 = v1 := rfl
      have hf2 : f 2 = v2 := rfl
      have hf3 : f 3 = v3 := rfl
      have hW1 : ∀ w ∈ W, J1.mulVec w ∈ W := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · change J1.mulVec v0 ∈ W
            exact Submodule.subset_span ⟨1, rfl⟩
          · change J1.mulVec v1 ∈ W
            have hmv : J1.mulVec v1 = -v0 := by
              show J1.mulVec (J1.mulVec v) = -v
              rw [Matrix.mulVec_mulVec, h1sq, Matrix.neg_mulVec, Matrix.one_mulVec]
            rw [hmv]; exact W.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
          · change J1.mulVec v2 ∈ W
            have hmv : J1.mulVec v2 = v3 := by
              show J1.mulVec (J2.mulVec v) = (J1 * J2).mulVec v
              rw [Matrix.mulVec_mulVec]
            rw [hmv]; exact Submodule.subset_span ⟨3, rfl⟩
          · change J1.mulVec v3 ∈ W
            have hmv : J1.mulVec v3 = -v2 := by
              show J1.mulVec ((J1 * J2).mulVec v) = -(J2.mulVec v)
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1sq, neg_mul, one_mul, Matrix.neg_mulVec]
            rw [hmv]; exact W.neg_mem (Submodule.subset_span ⟨2, rfl⟩)
        · rw [Matrix.mulVec_zero]; exact W.zero_mem
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
        · intro c x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem c hx
      have hW2 : ∀ w ∈ W, J2.mulVec w ∈ W := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · change J2.mulVec v0 ∈ W
            exact Submodule.subset_span ⟨2, rfl⟩
          · change J2.mulVec v1 ∈ W
            have hmv : J2.mulVec v1 = -v3 := by
              show J2.mulVec (J1.mulVec v) = -((J1 * J2).mulVec v)
              rw [Matrix.mulVec_mulVec, h21, Matrix.neg_mulVec]
            rw [hmv]; exact W.neg_mem (Submodule.subset_span ⟨3, rfl⟩)
          · change J2.mulVec v2 ∈ W
            have hmv : J2.mulVec v2 = -v0 := by
              show J2.mulVec (J2.mulVec v) = -v
              rw [Matrix.mulVec_mulVec, h2sq, Matrix.neg_mulVec, Matrix.one_mulVec]
            rw [hmv]; exact W.neg_mem (Submodule.subset_span ⟨0, rfl⟩)
          · change J2.mulVec v3 ∈ W
            have hmv : J2.mulVec v3 = v1 := by
              simp only [v3, v1, Matrix.mulVec_mulVec]
              have h212 : J2 * (J1 * J2) = J1 := by
                rw [← Matrix.mul_assoc, h21, neg_mul, Matrix.mul_assoc, h2sq, mul_neg, mul_one, neg_neg]
              rw [h212]
            rw [hmv]; exact Submodule.subset_span ⟨1, rfl⟩
        · rw [Matrix.mulVec_zero]; exact W.zero_mem
        · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
        · intro c x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem c hx
      let Wperp : Submodule ℝ (Fin n → ℝ) :=
        { carrier := { x ∈ U | ∀ w ∈ W, vdot x w = 0 }
          add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, fun w hw => by
            rw [vdot_add_left, ha.2 w hw, hb.2 w hw, add_zero]⟩
          zero_mem' := ⟨U.zero_mem, fun _ _ => vdot_zero_left _⟩
          smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, fun w hw => by
            rw [vdot_smul_left, ha.2 w hw, mul_zero]⟩ }
      have hsum := sub_ortho_finrank_add U W hWU
      change Module.finrank ℝ W + Module.finrank ℝ Wperp = Module.finrank ℝ U at hsum
      rw [hWdim, hd] at hsum
      have hWp1 : ∀ x ∈ Wperp, J1.mulVec x ∈ Wperp := by
        intro x hx
        refine ⟨hU1 x hx.1, fun w hw => ?_⟩
        rw [vdot_mulVec_skew h1T, hx.2 (J1.mulVec w) (hW1 w hw), neg_zero]
      have hWp2 : ∀ x ∈ Wperp, J2.mulVec x ∈ Wperp := by
        intro x hx
        refine ⟨hU2 x hx.1, fun w hw => ?_⟩
        rw [vdot_mulVec_skew h2T, hx.2 (J2.mulVec w) (hW2 w hw), neg_zero]
      have hlt : Module.finrank ℝ Wperp < d := by omega
      have hdvd := ih (Module.finrank ℝ Wperp) hlt Wperp rfl hWp1 hWp2
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k + 1, by omega⟩

lemma sixteen_dvd_finrank_of_S9_invariant (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (U : Submodule ℝ (Fin 16 → ℝ)) (hU : ∀ s, ∀ x ∈ U, (S s).mulVec x ∈ U) :
    16 ∣ Module.finrank ℝ U := by
  let U1 : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x ∈ U | (S 0).mulVec x = x }
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
      zero_mem' := ⟨U.zero_mem, Matrix.mulVec_zero _⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
  let U1m : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x ∈ U | (S 0).mulVec x = -x }
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2, neg_add]⟩
      zero_mem' := ⟨U.zero_mem, by rw [Matrix.mulVec_zero, neg_zero]⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2, smul_neg]⟩ }
  have h10 : S 0 * S 1 = -(S 1 * S 0) := hS3 0 1 (by decide)
  have hdimU : Module.finrank ℝ U = 2 * Module.finrank ℝ U1 := by
    have hdisj : Disjoint U1 U1m := by
      rw [Submodule.disjoint_def]; intro x hp hm
      have hxx : x = -x := hp.2.symm.trans hm.2
      funext i
      have hi := congrFun hxx i
      simp only [Pi.neg_apply] at hi
      change x i = 0; linarith
    have hsup : U1 ⊔ U1m = U := by
      refine le_antisymm (sup_le (fun _ h => h.1) (fun _ h => h.1)) fun x hx => ?_
      have hp : ((1 / 2 : ℝ) • (x + (S 0).mulVec x)) ∈ U1 := by
        refine ⟨U.smul_mem _ (U.add_mem hx (hU 0 x hx)), ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hS2 0, Matrix.one_mulVec, add_comm]
      have hm : ((1 / 2 : ℝ) • (x - (S 0).mulVec x)) ∈ U1m := by
        refine ⟨U.smul_mem _ (U.sub_mem hx (hU 0 x hx)), ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hS2 0, Matrix.one_mulVec,
          ← smul_neg, neg_sub]
      have heq : x = (1 / 2 : ℝ) • (x + (S 0).mulVec x) + (1 / 2 : ℝ) • (x - (S 0).mulVec x) := by
        funext i; simp; ring
      rw [heq]; exact Submodule.add_mem_sup hp hm
    have hswap1 : ∀ x ∈ U1, (S 1).mulVec x ∈ U1m := fun x hx =>
      ⟨hU 1 x hx.1, by rw [Matrix.mulVec_mulVec, h10, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx.2]⟩
    have hswap2 : ∀ x ∈ U1m, (S 1).mulVec x ∈ U1 := fun x hx =>
      ⟨hU 1 x hx.1, by rw [Matrix.mulVec_mulVec, h10, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx.2,
        Matrix.mulVec_neg, neg_neg]⟩
    have heqdim : Module.finrank ℝ U1 = Module.finrank ℝ U1m :=
      LinearEquiv.finrank_eq
        { toFun := fun x => ⟨(S 1).mulVec x.1, hswap1 x.1 x.2⟩
          invFun := fun y => ⟨(S 1).mulVec y.1, hswap2 y.1 y.2⟩
          left_inv := fun x => by ext; simp [Matrix.mulVec_mulVec, hS2 1]
          right_inv := fun y => by ext; simp [Matrix.mulVec_mulVec, hS2 1]
          map_add' := fun a b => by ext; simp [Matrix.mulVec_add]
          map_smul' := fun c a => by ext; simp [Matrix.mulVec_smul] }
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U1 U1m
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, ← heqdim] at hadd
    omega
  let J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ := fun k => S 1 * S ⟨k.val + 2, by omega⟩
  have hJU1 : ∀ k, ∀ x ∈ U1, (J k).mulVec x ∈ U1 := by
    intro k x hx
    refine ⟨by rw [show (J k).mulVec x = (S 1).mulVec ((S ⟨k.val + 2, by omega⟩).mulVec x) from
        (Matrix.mulVec_mulVec x (S 1) _).symm]; exact hU 1 _ (hU _ x hx.1), ?_⟩
    have hk0 : S 0 * S ⟨k.val + 2, by omega⟩ = -(S ⟨k.val + 2, by omega⟩ * S 0) :=
      hS3 0 ⟨k.val + 2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    show (S 0).mulVec ((S 1 * S ⟨k.val + 2, by omega⟩).mulVec x) =
      (S 1 * S ⟨k.val + 2, by omega⟩).mulVec x
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h10, neg_mul, Matrix.mul_assoc, hk0, mul_neg,
      neg_neg, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hx.2]
  have hJT : ∀ k, (J k).transpose = -(J k) := by
    intro k
    simp only [J, Matrix.transpose_mul, hS1]
    exact hS3 ⟨k.val + 2, by omega⟩ 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hJsq : ∀ k, J k * J k = -1 := by
    intro k
    have hk1 : S ⟨k.val + 2, by omega⟩ * S 1 = -(S 1 * S ⟨k.val + 2, by omega⟩) :=
      hS3 _ 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    calc (S 1 * S ⟨k.val + 2, by omega⟩) * (S 1 * S ⟨k.val + 2, by omega⟩)
        = S 1 * (S ⟨k.val + 2, by omega⟩ * S 1) * S ⟨k.val + 2, by omega⟩ := by simp [Matrix.mul_assoc]
      _ = -(S 1 * S 1 * (S ⟨k.val + 2, by omega⟩ * S ⟨k.val + 2, by omega⟩)) := by
          rw [hk1]; simp [Matrix.mul_assoc]
      _ = -1 := by rw [hS2 1, hS2 _, one_mul]
  have hJanti : ∀ k l, k ≠ l → J k * J l = -(J l * J k) := by
    intro k l hkl
    have hk1 : S ⟨k.val + 2, by omega⟩ * S 1 = -(S 1 * S ⟨k.val + 2, by omega⟩) :=
      hS3 _ 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hl1 : S ⟨l.val + 2, by omega⟩ * S 1 = -(S 1 * S ⟨l.val + 2, by omega⟩) :=
      hS3 _ 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hkl' : S ⟨k.val + 2, by omega⟩ * S ⟨l.val + 2, by omega⟩ =
        -(S ⟨l.val + 2, by omega⟩ * S ⟨k.val + 2, by omega⟩) :=
      hS3 _ _ (by intro h; apply hkl; ext; have := congrArg Fin.val h; dsimp at this; omega)
    calc (S 1 * S ⟨k.val + 2, by omega⟩) * (S 1 * S ⟨l.val + 2, by omega⟩)
        = S 1 * (S ⟨k.val + 2, by omega⟩ * S 1) * S ⟨l.val + 2, by omega⟩ := by simp [Matrix.mul_assoc]
      _ = -((S 1 * S 1) * (S ⟨k.val + 2, by omega⟩ * S ⟨l.val + 2, by omega⟩)) := by
          rw [hk1]; simp [Matrix.mul_assoc]
      _ = (S 1 * S 1) * (S ⟨l.val + 2, by omega⟩ * S ⟨k.val + 2, by omega⟩) := by
          rw [hkl', mul_neg, neg_neg]
      _ = -(S 1 * (S ⟨l.val + 2, by omega⟩ * S 1) * S ⟨k.val + 2, by omega⟩) := by
          rw [hl1]; simp [Matrix.mul_assoc]
      _ = -(J l * J k) := by simp [J, Matrix.mul_assoc]
  let T : Matrix (Fin 16) (Fin 16) ℝ := J 0 * J 1 * J 2
  have hTsq : T * T = 1 := by
    have h10' : J 1 * J 0 = -(J 0 * J 1) := hJanti 1 0 (by decide)
    have h20' : J 2 * J 0 = -(J 0 * J 2) := hJanti 2 0 (by decide)
    have h21' : J 2 * J 1 = -(J 1 * J 2) := hJanti 2 1 (by decide)
    calc T * T = J 0 * J 1 * (J 2 * J 0) * J 1 * J 2 := by simp [T, Matrix.mul_assoc]
      _ = -(J 0 * (J 1 * J 0) * J 2 * J 1 * J 2) := by rw [h20']; simp [Matrix.mul_assoc]
      _ = (J 0 * J 0) * J 1 * (J 2 * J 1) * J 2 := by rw [h10']; simp [Matrix.mul_assoc]
      _ = -((J 0 * J 0) * (J 1 * J 1) * (J 2 * J 2)) := by rw [h21']; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hJsq 0, hJsq 1, hJsq 2]; simp
  have hTcomm0 : T * J 0 = J 0 * T := by
    have h10' : J 1 * J 0 = -(J 0 * J 1) := hJanti 1 0 (by decide)
    have h20' : J 2 * J 0 = -(J 0 * J 2) := hJanti 2 0 (by decide)
    calc T * J 0 = J 0 * J 1 * (J 2 * J 0) := by simp [T, Matrix.mul_assoc]
      _ = -(J 0 * (J 1 * J 0) * J 2) := by rw [h20']; simp [Matrix.mul_assoc]
      _ = J 0 * (J 0 * J 1 * J 2) := by rw [h10']; simp [Matrix.mul_assoc]
  have hTcomm1 : T * J 1 = J 1 * T := by
    have h10' := hJanti 1 0 (by decide)
    have h21' := hJanti 2 1 (by decide)
    calc T * J 1 = J 0 * J 1 * (J 2 * J 1) := by simp [T, Matrix.mul_assoc]
      _ = -(J 0 * (J 1 * J 1) * J 2) := by rw [h21']; simp [Matrix.mul_assoc]
      _ = J 0 * J 2 := by rw [hJsq 1]; simp
      _ = -(J 1 * J 1) * (J 0 * J 2) := by rw [hJsq 1]; simp
      _ = -(J 1 * (J 1 * J 0) * J 2) := by simp [Matrix.mul_assoc]
      _ = J 1 * (J 0 * J 1 * J 2) := by rw [h10']; simp [Matrix.mul_assoc]
  have hTanti3 : T * J 3 = -(J 3 * T) := by
    have h23 := hJanti 2 3 (by decide)
    have h13 := hJanti 1 3 (by decide)
    have h03 := hJanti 0 3 (by decide)
    calc T * J 3 = J 0 * J 1 * (J 2 * J 3) := by simp [T, Matrix.mul_assoc]
      _ = -(J 0 * (J 1 * J 3) * J 2) := by rw [h23]; simp [Matrix.mul_assoc]
      _ = (J 0 * J 3) * J 1 * J 2 := by rw [h13]; simp [Matrix.mul_assoc]
      _ = -(J 3 * (J 0 * J 1 * J 2)) := by rw [h03]; simp [Matrix.mul_assoc]
  have hTU1 : ∀ x ∈ U1, T.mulVec x ∈ U1 := fun x hx => by
    have hmv : T.mulVec x = (J 0).mulVec ((J 1).mulVec ((J 2).mulVec x)) := by
      show (J 0 * J 1 * J 2).mulVec x = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmv]
    exact hJU1 0 _ (hJU1 1 _ (hJU1 2 x hx))
  let U2 : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x ∈ U1 | T.mulVec x = x }
      add_mem' := fun {a b} ha hb => ⟨U1.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
      zero_mem' := ⟨U1.zero_mem, Matrix.mulVec_zero _⟩
      smul_mem' := fun c {a} ha => ⟨U1.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
  let U2m : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x ∈ U1 | T.mulVec x = -x }
      add_mem' := fun {a b} ha hb => ⟨U1.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2, neg_add]⟩
      zero_mem' := ⟨U1.zero_mem, by rw [Matrix.mulVec_zero, neg_zero]⟩
      smul_mem' := fun c {a} ha => ⟨U1.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2, smul_neg]⟩ }
  have hdimU1 : Module.finrank ℝ U1 = 2 * Module.finrank ℝ U2 := by
    have hdisj : Disjoint U2 U2m := by
      rw [Submodule.disjoint_def]; intro x hp hm
      have hxx : x = -x := hp.2.symm.trans hm.2
      funext i
      have hi := congrFun hxx i
      simp only [Pi.neg_apply] at hi
      change x i = 0; linarith
    have hsup : U2 ⊔ U2m = U1 := by
      refine le_antisymm (sup_le (fun _ h => h.1) (fun _ h => h.1)) fun x hx => ?_
      have hp : ((1 / 2 : ℝ) • (x + T.mulVec x)) ∈ U2 := by
        refine ⟨U1.smul_mem _ (U1.add_mem hx (hTU1 x hx)), ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hTsq, Matrix.one_mulVec, add_comm]
      have hm : ((1 / 2 : ℝ) • (x - T.mulVec x)) ∈ U2m := by
        refine ⟨U1.smul_mem _ (U1.sub_mem hx (hTU1 x hx)), ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hTsq, Matrix.one_mulVec,
          ← smul_neg, neg_sub]
      have heq : x = (1 / 2 : ℝ) • (x + T.mulVec x) + (1 / 2 : ℝ) • (x - T.mulVec x) := by
        funext i; simp; ring
      rw [heq]; exact Submodule.add_mem_sup hp hm
    have hsw1 : ∀ x ∈ U2, (J 3).mulVec x ∈ U2m := fun x hx =>
      ⟨hJU1 3 x hx.1, by rw [Matrix.mulVec_mulVec, hTanti3, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx.2]⟩
    have hsw2 : ∀ x ∈ U2m, (J 3).mulVec x ∈ U2 := fun x hx =>
      ⟨hJU1 3 x hx.1, by rw [Matrix.mulVec_mulVec, hTanti3, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hx.2,
        Matrix.mulVec_neg, neg_neg]⟩
    have heqdim : Module.finrank ℝ U2 = Module.finrank ℝ U2m :=
      LinearEquiv.finrank_eq
        { toFun := fun x => ⟨(J 3).mulVec x.1, hsw1 x.1 x.2⟩
          invFun := fun y => ⟨-((J 3).mulVec y.1), U2.neg_mem (hsw2 y.1 y.2)⟩
          left_inv := fun x => by
            ext i; simp only [Matrix.mulVec_mulVec, hJsq 3, Matrix.neg_mulVec,
              Matrix.one_mulVec, Pi.neg_apply, neg_neg]
          right_inv := fun y => by
            ext i; simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hJsq 3, Matrix.neg_mulVec,
              Matrix.one_mulVec, Pi.neg_apply, neg_neg]
          map_add' := fun a b => by ext; simp [Matrix.mulVec_add]
          map_smul' := fun c a => by ext; simp [Matrix.mulVec_smul] }
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U2 U2m
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, ← heqdim] at hadd
    omega
  have hU2J0 : ∀ x ∈ U2, (J 0).mulVec x ∈ U2 := fun x hx =>
    ⟨hJU1 0 x hx.1, by rw [Matrix.mulVec_mulVec, hTcomm0, ← Matrix.mulVec_mulVec, hx.2]⟩
  have hU2J1 : ∀ x ∈ U2, (J 1).mulVec x ∈ U2 := fun x hx =>
    ⟨hJU1 1 x hx.1, by rw [Matrix.mulVec_mulVec, hTcomm1, ← Matrix.mulVec_mulVec, hx.2]⟩
  have h4 : 4 ∣ Module.finrank ℝ U2 :=
    four_dvd_finrank_of_quaternions (J 0) (J 1) (hJT 0) (hJT 1) (hJsq 0) (hJsq 1)
      (hJanti 0 1 (by decide)) (Module.finrank ℝ U2) U2 rfl hU2J0 hU2J1
  obtain ⟨k, hk⟩ := h4
  exact ⟨k, by omega⟩

lemma prod_S9_eq_pm_one (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s)) :
    let W := S 0 * S 1 * S 2 * S 3 * S 4 * S 5 * S 6 * S 7 * S 8
    (∀ s, W * S s = S s * W) ∧ (W = 1 ∨ W = -1) := by
  intro W
  have hswap_gen : ∀ (k : Fin 9) (l : List (Fin 9)),
      (∀ t ∈ l, t ≠ k) →
      (l.map S).prod * S k = ((-1 : ℝ) ^ l.length) • (S k * (l.map S).prod) := by
    intro k l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
        intro hne
        have ha : a ≠ k := hne a (by simp)
        have htl : ∀ t ∈ tl, t ≠ k := fun t ht => hne t (by simp [ht])
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        rw [Matrix.mul_assoc, ih htl, mul_smul_comm, ← Matrix.mul_assoc, hS3 a k ha, neg_mul,
          Matrix.mul_assoc, smul_neg, ← neg_smul, mul_neg_one]
  have hWcomm : ∀ s : Fin 9, W * S s = S s * W := by
    intro s
    have hsplit : ∀ k : Fin 9, ∃ l1 l2 : List (Fin 9),
        (l1 ++ [k] ++ l2) = [0, 1, 2, 3, 4, 5, 6, 7, 8] ∧
        (∀ t ∈ l1, t ≠ k) ∧ (∀ t ∈ l2, t ≠ k) ∧ l1.length + l2.length = 8 := by
      intro k; fin_cases k
      · exact ⟨[], [1, 2, 3, 4, 5, 6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0], [2, 3, 4, 5, 6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1], [3, 4, 5, 6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2], [4, 5, 6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2, 3], [5, 6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2, 3, 4], [6, 7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2, 3, 4, 5], [7, 8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2, 3, 4, 5, 6], [8], rfl, by decide, by decide, rfl⟩
      · exact ⟨[0, 1, 2, 3, 4, 5, 6, 7], [], rfl, by decide, by decide, rfl⟩
    obtain ⟨l1, l2, hcat, hl1, hl2, hlen⟩ := hsplit s
    have hWprod : W = (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).map S).prod := by
      simp [W, Matrix.mul_assoc]
    rw [hWprod, ← hcat]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    calc (l1.map S).prod * S s * (l2.map S).prod * S s
        = (l1.map S).prod * S s * ((l2.map S).prod * S s) := by simp [Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l2.length) • ((l1.map S).prod * (S s * S s) * (l2.map S).prod) := by
          rw [hswap_gen s l2 hl2]; simp [Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l2.length) • (((l1.map S).prod * S s) * S s * (l2.map S).prod) := by
          simp [Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ l2.length * (-1 : ℝ) ^ l1.length) •
            (S s * (l1.map S).prod * S s * (l2.map S).prod) := by
          rw [hswap_gen s l1 hl1]; simp [Matrix.mul_assoc, smul_smul]
      _ = S s * ((l1.map S).prod * S s * (l2.map S).prod) := by
          rw [← pow_add, add_comm l2.length l1.length, hlen]
          norm_num [Matrix.mul_assoc]
  have hWsq : W * W = 1 := by
    have hstep : ∀ l : List (Fin 9), l.Nodup →
        (l.map S).prod * (l.map S).prod =
          ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          have hne : ∀ t ∈ tl, t ≠ a := fun t ht h => hnd.1 (h ▸ ht)
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          calc S a * (tl.map S).prod * (S a * (tl.map S).prod)
              = S a * ((tl.map S).prod * S a) * (tl.map S).prod := by simp [Matrix.mul_assoc]
            _ = ((-1 : ℝ) ^ tl.length) • ((S a * S a) * ((tl.map S).prod * (tl.map S).prod)) := by
                rw [hswap_gen a tl hne]; simp [Matrix.mul_assoc]
            _ = ((-1 : ℝ) ^ tl.length * (-1 : ℝ) ^ (tl.length * (tl.length - 1) / 2)) •
                  (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
                rw [hS2 a, one_mul, ih hnd.2, smul_smul]
            _ = ((-1 : ℝ) ^ ((tl.length + 1) * tl.length / 2)) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
                rw [← pow_add]
                congr 2
                have h2 : 2 ∣ tl.length * (tl.length - 1) := by
                  rcases Nat.even_or_odd tl.length with ⟨k, hk⟩ | ⟨k, hk⟩
                  · exact ⟨k * (tl.length - 1), by rw [hk]; ring⟩
                  · exact ⟨tl.length * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
                have heq : (tl.length + 1) * tl.length =
                    2 * tl.length + tl.length * (tl.length - 1) := by
                  cases tl.length with
                  | zero => simp
                  | succ m => simp only [Nat.add_sub_cancel]; ring
                rw [heq, Nat.add_div_of_dvd_right (dvd_mul_right 2 tl.length),
                  Nat.mul_div_cancel_left _ (by omega)]
    have hWprod : W = (([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)).map S).prod := by
      simp [W, Matrix.mul_assoc]
    rw [hWprod, hstep _ (by decide)]
    have hpow : (-1 : ℝ) ^ ((9 : ℕ) * (9 - 1) / 2) = 1 := by norm_num
    simp only [List.length_cons, List.length_nil]
    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 from rfl, hpow, one_smul]
  refine ⟨hWcomm, ?_⟩
  let Ep : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x | W.mulVec x = x }
      add_mem' := fun {a b} ha hb => by
        change W.mulVec (a + b) = a + b; rw [Matrix.mulVec_add, ha, hb]
      zero_mem' := Matrix.mulVec_zero _
      smul_mem' := fun c {a} ha => by
        change W.mulVec (c • a) = c • a; rw [Matrix.mulVec_smul, ha] }
  have hEpInv : ∀ s, ∀ x ∈ Ep, (S s).mulVec x ∈ Ep := by
    intro s x hx
    change W.mulVec ((S s).mulVec x) = (S s).mulVec x
    rw [Matrix.mulVec_mulVec, hWcomm s, ← Matrix.mulVec_mulVec, hx]
  have hdvd := sixteen_dvd_finrank_of_S9_invariant S hS1 hS2 hS3 Ep hEpInv
  have hle : Module.finrank ℝ Ep ≤ 16 := by
    have := Submodule.finrank_le Ep
    simpa [Module.finrank_fin_fun] using this
  obtain ⟨k, hk⟩ := hdvd
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · right
    have hbot : Ep = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    apply matrix_eq_of_mulVec_eq
    intro x
    have hp : x + W.mulVec x ∈ Ep := by
      change W.mulVec (x + W.mulVec x) = x + W.mulVec x
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hWsq, Matrix.one_mulVec, add_comm]
    rw [hbot, Submodule.mem_bot] at hp
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    exact eq_neg_of_add_eq_zero_right hp
  · left
    have htop : Ep = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hk, mul_one, Module.finrank_fin_fun])
    apply matrix_eq_of_mulVec_eq
    intro x
    have hx : x ∈ Ep := by rw [htop]; trivial
    rw [Matrix.one_mulVec]; exact hx

lemma zero_of_anticomm_S9 (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (D : Matrix (Fin 16) (Fin 16) ℝ) (hD : ∀ s, D * S s = -(S s * D)) : D = 0 := by
  have hstep : ∀ l : List (Fin 9),
      D * (l.map S).prod = ((-1 : ℝ) ^ l.length) • ((l.map S).prod * D) := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        rw [← Matrix.mul_assoc, hD a, neg_mul, Matrix.mul_assoc, ih, mul_smul_comm,
          ← Matrix.mul_assoc, ← neg_smul, mul_neg_one]
  have hW := (prod_S9_eq_pm_one S hS1 hS2 hS3).2
  have hDW : D * (S 0 * S 1 * S 2 * S 3 * S 4 * S 5 * S 6 * S 7 * S 8) =
      -((S 0 * S 1 * S 2 * S 3 * S 4 * S 5 * S 6 * S 7 * S 8) * D) := by
    have h1 := hstep [0, 1, 2, 3, 4, 5, 6, 7, 8]
    have h9 : (-1 : ℝ) ^ (9 : ℕ) = -1 := by norm_num
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h1
    rw [h9, neg_one_smul] at h1
    simpa [Matrix.mul_assoc] using h1
  rcases hW with h1 | hm1
  · rw [h1, mul_one, one_mul] at hDW
    ext i j
    have hij := congrFun (congrFun hDW i) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linarith
  · rw [hm1, mul_neg, mul_one, neg_mul, one_mul, neg_neg] at hDW
    ext i j
    have hij := congrFun (congrFun hDW i) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linarith

lemma S9_trace_zero (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS2 : ∀ s, S s * S s = 1) (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s)) (j : Fin 9) :
    (S j).trace = 0 := by
  have hk : ∃ k : Fin 9, k ≠ j := by
    by_cases hj : j = 0
    · exact ⟨1, by subst hj; decide⟩
    · exact ⟨0, Ne.symm hj⟩
  obtain ⟨k, hkj⟩ := hk
  have h1 : (S k * S j * S k).trace = (S j).trace := by
    rw [Matrix.trace_mul_cycle, hS2 k, one_mul]
  have h2 : S k * S j * S k = -(S j) := by
    rw [hS3 k j hkj, neg_mul, Matrix.mul_assoc, hS2 k, mul_one]
  rw [h2, Matrix.trace_neg] at h1
  linarith

lemma classify_Q_diag_blocks (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (Q : Matrix (Fin 16) (Fin 16) ℝ) (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1)
    (hbessel : ∀ x : Fin 16 → ℝ,
      vdot x x • (Q.mulVec x) = ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) • (S s).mulVec x)
    (j : Fin 9) :
    ∃ lp lm : ℝ,
      ((1 / 2 : ℝ) • (1 + S j)) * Q * ((1 / 2 : ℝ) • (1 + S j)) = lp • ((1 / 2 : ℝ) • (1 + S j)) ∧
      ((1 / 2 : ℝ) • (1 - S j)) * Q * ((1 / 2 : ℝ) • (1 - S j)) = lm • ((1 / 2 : ℝ) • (1 - S j)) ∧
      lp ^ 2 = lm ^ 2 := by
  have htrS : (S j).trace = 0 := S9_trace_zero S hS2 hS3 j
  let Ep : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x | (S j).mulVec x = x }
      add_mem' := fun {a b} ha hb => by
        change (S j).mulVec (a + b) = a + b; rw [Matrix.mulVec_add, ha, hb]
      zero_mem' := Matrix.mulVec_zero _
      smul_mem' := fun c {a} ha => by
        change (S j).mulVec (c • a) = c • a; rw [Matrix.mulVec_smul, ha] }
  let Em : Submodule ℝ (Fin 16 → ℝ) :=
    { carrier := { x | (S j).mulVec x = -x }
      add_mem' := fun {a b} ha hb => by
        change (S j).mulVec (a + b) = -(a + b); rw [Matrix.mulVec_add, ha, hb, neg_add]
      zero_mem' := by change (S j).mulVec 0 = -0; rw [Matrix.mulVec_zero, neg_zero]
      smul_mem' := fun c {a} ha => by
        change (S j).mulVec (c • a) = -(c • a); rw [Matrix.mulVec_smul, ha, smul_neg] }
  have hprojp : ∀ x : Fin 16 → ℝ, (1 / 2 : ℝ) • (x + (S j).mulVec x) ∈ Ep := fun x => by
    change (S j).mulVec ((1 / 2 : ℝ) • (x + (S j).mulVec x)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hS2 j, Matrix.one_mulVec, add_comm]
  have hprojm : ∀ x : Fin 16 → ℝ, (1 / 2 : ℝ) • (x - (S j).mulVec x) ∈ Em := fun x => by
    change (S j).mulVec ((1 / 2 : ℝ) • (x - (S j).mulVec x)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hS2 j, Matrix.one_mulVec,
      ← smul_neg, neg_sub]
  let fp : Ep →ₗ[ℝ] Ep :=
    { toFun := fun x => ⟨(1 / 2 : ℝ) • (Q.mulVec x.1 + (S j * Q).mulVec x.1), by
        simpa [Matrix.mulVec_mulVec] using hprojp (Q.mulVec x.1)⟩
      map_add' := fun a b => by
        ext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      map_smul' := fun c a => by
        ext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  let fm : Em →ₗ[ℝ] Em :=
    { toFun := fun x => ⟨(1 / 2 : ℝ) • (Q.mulVec x.1 - (S j * Q).mulVec x.1), by
        simpa [Matrix.mulVec_mulVec] using hprojm (Q.mulVec x.1)⟩
      map_add' := fun a b => by
        ext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c a => by
        ext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  have hfp : ∀ x : Ep, ∃ c : ℝ, fp x = c • x := by
    intro x
    by_cases hx : x.1 = 0
    · exact ⟨0, by ext i; simp [fp, hx]⟩
    · have hnx : vdot x.1 x.1 ≠ 0 := fun h => hx (vdot_self_eq_zero h)
      refine ⟨vdot x.1 (Q.mulVec x.1) / vdot x.1 x.1, ?_⟩
      ext i
      have hb := hbessel x.1
      have hSj_hb : (S j).mulVec (vdot x.1 x.1 • Q.mulVec x.1) =
          ∑ s, vdot ((S s).mulVec x.1) (Q.mulVec x.1) • (S j * S s).mulVec x.1 := by
        rw [hb]
        have hmv_sum : ∀ (T : Finset (Fin 9)) (f : Fin 9 → Fin 16 → ℝ),
            (S j).mulVec (∑ s ∈ T, f s) = ∑ s ∈ T, (S j).mulVec (f s) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp [Matrix.mulVec_zero]
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
        rw [hmv_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hadd : vdot x.1 x.1 • (Q.mulVec x.1 + (S j * Q).mulVec x.1) =
          (2 * vdot x.1 (Q.mulVec x.1)) • x.1 := by
        have h1 : vdot x.1 x.1 • (Q.mulVec x.1 + (S j * Q).mulVec x.1) =
            vdot x.1 x.1 • Q.mulVec x.1 + (S j).mulVec (vdot x.1 x.1 • Q.mulVec x.1) := by
          rw [smul_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [h1, hSj_hb, hb, ← Finset.sum_add_distrib]
        rw [Finset.sum_eq_single j]
        · rw [x.2, hS2 j, Matrix.one_mulVec]
          funext k; simp; ring
        · intro s _ hsj
          rw [hS3 j s (Ne.symm hsj), Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, x.2,
            smul_neg, add_neg_cancel]
        · simp
      have hi := congrFun hadd i
      simp only [fp, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hnx]; linarith
  have hfm : ∀ x : Em, ∃ c : ℝ, fm x = c • x := by
    intro x
    by_cases hx : x.1 = 0
    · exact ⟨0, by ext i; simp [fm, hx]⟩
    · have hnx : vdot x.1 x.1 ≠ 0 := fun h => hx (vdot_self_eq_zero h)
      refine ⟨vdot x.1 (Q.mulVec x.1) / vdot x.1 x.1, ?_⟩
      ext i
      have hb := hbessel x.1
      have hSj_hb : (S j).mulVec (vdot x.1 x.1 • Q.mulVec x.1) =
          ∑ s, vdot ((S s).mulVec x.1) (Q.mulVec x.1) • (S j * S s).mulVec x.1 := by
        rw [hb]
        have hmv_sum : ∀ (T : Finset (Fin 9)) (f : Fin 9 → Fin 16 → ℝ),
            (S j).mulVec (∑ s ∈ T, f s) = ∑ s ∈ T, (S j).mulVec (f s) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp [Matrix.mulVec_zero]
          | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
        rw [hmv_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hsub : vdot x.1 x.1 • (Q.mulVec x.1 - (S j * Q).mulVec x.1) =
          (2 * vdot x.1 (Q.mulVec x.1)) • x.1 := by
        have h1 : vdot x.1 x.1 • (Q.mulVec x.1 - (S j * Q).mulVec x.1) =
            vdot x.1 x.1 • Q.mulVec x.1 - (S j).mulVec (vdot x.1 x.1 • Q.mulVec x.1) := by
          rw [smul_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [h1, hSj_hb, hb, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · rw [x.2, vdot_neg_left, hS2 j, Matrix.one_mulVec]
          funext k; simp; ring
        · intro s _ hsj
          rw [hS3 j s (Ne.symm hsj), Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, x.2,
            Matrix.mulVec_neg, neg_neg, sub_self]
        · simp
      have hi := congrFun hsub i
      simp only [fm, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hnx]; linarith
  obtain ⟨lp, hlp⟩ := exists_smul_of_forall_exists_smul fp hfp
  obtain ⟨lm, hlm⟩ := exists_smul_of_forall_exists_smul fm hfm
  have hlp' : ∀ x, (S j).mulVec x = x → (1 / 2 : ℝ) • (Q.mulVec x + (S j * Q).mulVec x) = lp • x :=
    fun x hx => congrArg Subtype.val (hlp ⟨x, hx⟩)
  have hlm' : ∀ x, (S j).mulVec x = -x → (1 / 2 : ℝ) • (Q.mulVec x - (S j * Q).mulVec x) = lm • x :=
    fun x hx => congrArg Subtype.val (hlm ⟨x, hx⟩)
  let Pp : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 + S j)
  let Pm : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 - S j)
  have hPp_sym : Pp.transpose = Pp := by
    simp [Pp, Matrix.transpose_add, Matrix.transpose_smul, hS1]
  have hPm_sym : Pm.transpose = Pm := by
    simp [Pm, Matrix.transpose_sub, Matrix.transpose_smul, hS1]
  have hPp_sq : Pp * Pp = Pp := by
    dsimp only [Pp]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hS2 j]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPm_sq : Pm * Pm = Pm := by
    dsimp only [Pm]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hS2 j]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPpPm : Pp + Pm = 1 := by
    ext a b; simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPpQPp : Pp * Q * Pp = lp • Pp := by
    apply matrix_eq_of_mulVec_eq
    intro x
    have hx_eq : Pp.mulVec x = (1 / 2 : ℝ) • (x + (S j).mulVec x) := by
      simp [Pp, Matrix.smul_mulVec, Matrix.add_mulVec]
    have hx : (S j).mulVec (Pp.mulVec x) = Pp.mulVec x := by
      rw [hx_eq]; exact hprojp x
    have h1 := hlp' (Pp.mulVec x) hx
    have h2 : Pp.mulVec (Q.mulVec (Pp.mulVec x)) =
        (1 / 2 : ℝ) • (Q.mulVec (Pp.mulVec x) + (S j * Q).mulVec (Pp.mulVec x)) := by
      simp only [Pp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      rw [Matrix.mulVec_mulVec]
    calc (Pp * Q * Pp).mulVec x = Pp.mulVec (Q.mulVec (Pp.mulVec x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = lp • Pp.mulVec x := by rw [h2, h1]
      _ = (lp • Pp).mulVec x := (Matrix.smul_mulVec lp Pp x).symm
  have hPmQPm : Pm * Q * Pm = lm • Pm := by
    apply matrix_eq_of_mulVec_eq
    intro x
    have hx_eq : Pm.mulVec x = (1 / 2 : ℝ) • (x - (S j).mulVec x) := by
      simp [Pm, Matrix.smul_mulVec, Matrix.sub_mulVec]
    have hx : (S j).mulVec (Pm.mulVec x) = -(Pm.mulVec x) := by
      rw [hx_eq]; exact hprojm x
    have h1 := hlm' (Pm.mulVec x) hx
    have h2 : Pm.mulVec (Q.mulVec (Pm.mulVec x)) =
        (1 / 2 : ℝ) • (Q.mulVec (Pm.mulVec x) - (S j * Q).mulVec (Pm.mulVec x)) := by
      simp only [Pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [Matrix.mulVec_mulVec]
    calc (Pm * Q * Pm).mulVec x = Pm.mulVec (Q.mulVec (Pm.mulVec x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = lm • Pm.mulVec x := by rw [h2, h1]
      _ = (lm • Pm).mulVec x := (Matrix.smul_mulVec lm Pm x).symm
  have htrPp : Pp.trace = 8 := by
    simp [Pp, Matrix.trace_smul, Matrix.trace_add, htrS]; norm_num
  have htrPm : Pm.trace = 8 := by
    simp [Pm, Matrix.trace_smul, Matrix.trace_sub, htrS]; norm_num
  let X : Matrix (Fin 16) (Fin 16) ℝ := Pp * Q * Pm
  have hXXT : X * X.transpose = (1 - lp ^ 2) • Pp := by
    have hXt : X.transpose = Pm * Q.transpose * Pp := by
      simp [X, Matrix.transpose_mul, hPp_sym, hPm_sym, Matrix.mul_assoc]
    have hPpm : Pm = 1 - Pp := eq_sub_of_add_eq' hPpPm
    have hsub1 : Pp * Q * (1 - Pp) * Q.transpose * Pp =
        Pp * (Q * Q.transpose) * Pp - (Pp * Q * Pp) * (Pp * Q * Pp).transpose := by
      rw [mul_sub, mul_one, sub_mul, sub_mul, Matrix.transpose_mul, Matrix.transpose_mul, hPp_sym]
      congr 1
      · simp [Matrix.mul_assoc]
      · calc Pp * Q * Pp * Q.transpose * Pp
            = Pp * Q * (Pp * Pp) * Q.transpose * Pp := by rw [hPp_sq]
          _ = Pp * Q * Pp * (Pp * (Q.transpose * Pp)) := by simp [Matrix.mul_assoc]
    calc X * X.transpose = Pp * Q * (Pm * Pm) * Q.transpose * Pp := by
          rw [hXt]; simp [X, Matrix.mul_assoc]
      _ = Pp * Q * Pm * Q.transpose * Pp := by rw [hPm_sq]
      _ = Pp * Q * (1 - Pp) * Q.transpose * Pp := by rw [hPpm]
      _ = Pp * (Q * Q.transpose) * Pp - (Pp * Q * Pp) * (Pp * Q * Pp).transpose := hsub1
      _ = Pp - (lp • Pp) * (lp • Pp).transpose := by rw [hQ2, mul_one, hPp_sq, hPpQPp]
      _ = (1 - lp ^ 2) • Pp := by
          rw [Matrix.transpose_smul, hPp_sym, smul_mul_assoc, mul_smul_comm, smul_smul, hPp_sq,
            sub_smul, one_smul, sq]
  have hXTX : X.transpose * X = (1 - lm ^ 2) • Pm := by
    have hXt : X.transpose = Pm * Q.transpose * Pp := by
      simp [X, Matrix.transpose_mul, hPp_sym, hPm_sym, Matrix.mul_assoc]
    have hPmp : Pp = 1 - Pm := eq_sub_of_add_eq hPpPm
    have hsub1 : Pm * Q.transpose * (1 - Pm) * Q * Pm =
        Pm * (Q.transpose * Q) * Pm - (Pm * Q * Pm).transpose * (Pm * Q * Pm) := by
      rw [mul_sub, mul_one, sub_mul, sub_mul, Matrix.transpose_mul, Matrix.transpose_mul, hPm_sym]
      congr 1
      · simp [Matrix.mul_assoc]
      · calc Pm * Q.transpose * Pm * Q * Pm
            = Pm * Q.transpose * (Pm * Pm) * Q * Pm := by rw [hPm_sq]
          _ = Pm * (Q.transpose * Pm) * (Pm * Q * Pm) := by simp [Matrix.mul_assoc]
    calc X.transpose * X = Pm * Q.transpose * (Pp * Pp) * Q * Pm := by
          rw [hXt]; simp [X, Matrix.mul_assoc]
      _ = Pm * Q.transpose * Pp * Q * Pm := by rw [hPp_sq]
      _ = Pm * Q.transpose * (1 - Pm) * Q * Pm := by rw [hPmp]
      _ = Pm * (Q.transpose * Q) * Pm - (Pm * Q * Pm).transpose * (Pm * Q * Pm) := hsub1
      _ = Pm - (lm • Pm).transpose * (lm • Pm) := by rw [hQ1, mul_one, hPm_sq, hPmQPm]
      _ = (1 - lm ^ 2) • Pm := by
          rw [Matrix.transpose_smul, hPm_sym, smul_mul_assoc, mul_smul_comm, smul_smul, hPm_sq,
            sub_smul, one_smul, sq]
  have htr_eq : (X * X.transpose).trace = (X.transpose * X).trace := Matrix.trace_mul_comm X X.transpose
  have hL : (X * X.transpose).trace = (1 - lp ^ 2) * 8 := by
    rw [hXXT, show ((1 - lp ^ 2) • Pp).trace = (1 - lp ^ 2) * Pp.trace from Matrix.trace_smul _ _, htrPp]
  have hR : (X.transpose * X).trace = (1 - lm ^ 2) * 8 := by
    rw [hXTX, show ((1 - lm ^ 2) • Pm).trace = (1 - lm ^ 2) * Pm.trace from Matrix.trace_smul _ _, htrPm]
  rw [hL, hR] at htr_eq
  exact ⟨lp, lm, hPpQPp, hPmQPm, by linarith⟩

lemma classify_Q_for_S9 (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (Q : Matrix (Fin 16) (Fin 16) ℝ) (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1)
    (hsum : ∀ x : Fin 16 → ℝ, ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) ^ 2 = vdot x x ^ 2) :
    (Q = 1 ∨ Q = -1) ∨ (∃ u : Fin 9 → ℝ, vdot u u = 1 ∧ Q = ∑ s, u s • S s) := by
  have hbessel : ∀ x : Fin 16 → ℝ,
      vdot x x • (Q.mulVec x) = ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) • (S s).mulVec x := by
    intro x
    apply sub_eq_zero.1
    apply vdot_self_eq_zero
    have horth : ∀ s t : Fin 9, vdot ((S s).mulVec x) ((S t).mulVec x) =
        if s = t then vdot x x else 0 := by
      intro s t
      rw [vdot_mulVec_symm (hS1 s), Matrix.mulVec_mulVec]
      split_ifs with hst
      · rw [hst, hS2 t, Matrix.one_mulVec]
      · have hsk : (S s * S t).transpose = -(S s * S t) := by
          rw [Matrix.transpose_mul, hS1, hS1, hS3 t s (Ne.symm hst)]
        have h := vdot_mulVec_skew hsk x x
        rw [vdot_comm] at h; linarith
    have hnormQ : vdot (Q.mulVec x) (Q.mulVec x) = vdot x x := vdot_mulVec_orth hQ1 x x
    have hcross : vdot (Q.mulVec x) (∑ s, vdot ((S s).mulVec x) (Q.mulVec x) • (S s).mulVec x) =
        ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) ^ 2 := by
      rw [vdot_sum_right]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [vdot_smul_right, vdot_comm (Q.mulVec x), sq]
    have hsqsum : vdot (∑ s, vdot ((S s).mulVec x) (Q.mulVec x) • (S s).mulVec x)
        (∑ t, vdot ((S t).mulVec x) (Q.mulVec x) • (S t).mulVec x) =
        vdot x x * ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) ^ 2 := by
      rw [vdot_sum_left]
      simp_rw [vdot_smul_left, vdot_sum_right, vdot_smul_right, horth, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · simp; ring
      · intro t _ hts; rw [if_neg (Ne.symm hts), mul_zero, mul_zero]
      · simp
    simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right, hnormQ,
      vdot_comm (∑ s, vdot ((S s).mulVec x) (Q.mulVec x) • (S s).mulVec x) (Q.mulVec x),
      hcross, hsqsum, hsum x]
    ring
  have htrS : ∀ j : Fin 9, (S j).trace = 0 := S9_trace_zero S hS2 hS3
  let c : ℝ := Q.trace / 16
  let u : Fin 9 → ℝ := fun j => (Q * S j).trace / 16
  have hdiag_vals : ∀ j : Fin 9,
      c * u j = 0 ∧ Q + S j * Q * S j = (2 * c) • 1 + (2 * u j) • S j := by
    intro j
    obtain ⟨lp, lm, hPpQPp, hPmQPm, hsq⟩ := classify_Q_diag_blocks S hS1 hS2 hS3 Q hQ1 hQ2 hbessel j
    let Pp : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 + S j)
    let Pm : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 - S j)
    have hPp_sq : Pp * Pp = Pp := by
      dsimp only [Pp]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hS2 j]
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hPm_sq : Pm * Pm = Pm := by
      dsimp only [Pm]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hS2 j]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have htrPp : Pp.trace = 8 := by simp [Pp, Matrix.trace_smul, Matrix.trace_add, htrS j]; norm_num
    have htrPm : Pm.trace = 8 := by simp [Pm, Matrix.trace_smul, Matrix.trace_sub, htrS j]; norm_num
    have htr1 : (Q * Pp).trace = 8 * lp := by
      have h1 : (Pp * Q * Pp).trace = (Q * Pp).trace := by
        rw [Matrix.trace_mul_cycle, hPp_sq, Matrix.trace_mul_comm]
      rw [← h1, hPpQPp, show (lp • Pp).trace = lp * Pp.trace from Matrix.trace_smul _ _, htrPp]; ring
    have htr2 : (Q * Pm).trace = 8 * lm := by
      have h1 : (Pm * Q * Pm).trace = (Q * Pm).trace := by
        rw [Matrix.trace_mul_cycle, hPm_sq, Matrix.trace_mul_comm]
      rw [← h1, hPmQPm, show (lm • Pm).trace = lm * Pm.trace from Matrix.trace_smul _ _, htrPm]; ring
    have htrQ : Q.trace = 8 * lp + 8 * lm := by
      have h1 : Q = Q * Pp + Q * Pm := by
        rw [← mul_add]
        have : Pp + Pm = 1 := by
          ext a b; simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [this, mul_one]
      rw [h1, Matrix.trace_add, htr1, htr2]
    have htrQS : (Q * S j).trace = 8 * lp - 8 * lm := by
      have h1 : Q * S j = Q * Pp - Q * Pm := by
        rw [← mul_sub]
        have : Pp - Pm = S j := by
          ext a b; simp only [Pp, Pm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [this]
      rw [h1, Matrix.trace_sub, htr1, htr2]
    have hcu : c * u j = 0 := by simp only [c, u, htrQ, htrQS]; nlinarith
    have hlp_eq : lp = c + u j := by simp only [c, u, htrQ, htrQS]; ring
    have hlm_eq : lm = c - u j := by simp only [c, u, htrQ, htrQS]; ring
    have hQconj : Q + S j * Q * S j = (2 * c) • 1 + (2 * u j) • S j := by
      have h1 : Q + S j * Q * S j = (2 : ℝ) • (Pp * Q * Pp + Pm * Q * Pm) := by
        have hsum : (2 : ℝ) • (Pp * Q * Pp + Pm * Q * Pm) =
            (1 / 2 : ℝ) • ((1 + S j) * Q * (1 + S j) + (1 - S j) * Q * (1 - S j)) := by
          have hp1 : Pp * Q * Pp = (1 / 4 : ℝ) • ((1 + S j) * Q * (1 + S j)) := by
            dsimp only [Pp]
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
          have hm1 : Pm * Q * Pm = (1 / 4 : ℝ) • ((1 - S j) * Q * (1 - S j)) := by
            dsimp only [Pm]
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
          rw [hp1, hm1]
          ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hsum]
        have hexp : (1 + S j) * Q * (1 + S j) + (1 - S j) * Q * (1 - S j) =
            (2 : ℝ) • (Q + S j * Q * S j) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
          ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hexp, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      rw [h1, hPpQPp, hPmQPm, hlp_eq, hlm_eq]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    exact ⟨hcu, hQconj⟩
  let D : Matrix (Fin 16) (Fin 16) ℝ := Q - c • 1 - ∑ s, u s • S s
  have hDanti : ∀ j : Fin 9, D * S j = -(S j * D) := by
    intro j
    have hQconj := (hdiag_vals j).2
    have hsumS : (∑ s, u s • S s) + S j * (∑ s, u s • S s) * S j = (2 * u j) • S j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_assoc, hS2 j, mul_one]
        ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      · intro s _ hsj
        rw [hS3 j s (Ne.symm hsj), neg_mul, Matrix.mul_assoc, hS2 j, mul_one, smul_neg,
          add_neg_cancel]
      · simp
    have hDconj : D + S j * D * S j = 0 := by
      have h1 : D + S j * D * S j =
          (Q + S j * Q * S j) - (c • 1 + S j * (c • 1) * S j) -
            ((∑ s, u s • S s) + S j * (∑ s, u s • S s) * S j) := by
        simp only [D, mul_sub, sub_mul]; abel
      rw [h1, hQconj, hsumS, mul_smul_comm, smul_mul_assoc, mul_one, hS2 j]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    have hmul : (D + S j * D * S j) * S j = 0 := by rw [hDconj, zero_mul]
    rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hS2 j, mul_one] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hD0 : D = 0 := zero_of_anticomm_S9 S hS1 hS2 hS3 D hDanti
  have hQeq : Q = c • 1 + ∑ s, u s • S s := by
    calc Q = D + (c • 1 + ∑ s, u s • S s) := by simp only [D]; abel
      _ = c • 1 + ∑ s, u s • S s := by rw [hD0, zero_add]
  by_cases hc : c = 0
  · right
    have hQsum : Q = ∑ s, u s • S s := by rw [hQeq, hc, zero_smul, zero_add]
    have hu1 : vdot u u = 1 := by
      have hQsq : Q.transpose * Q = vdot u u • 1 := by
        have hQT : Q.transpose = Q := by
          rw [hQsum, Matrix.transpose_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hS1 s]
        rw [hQT, hQsum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hpair : ∀ a b : Fin 9, a ≠ b →
            (u a * u b) • (S a * S b) + (u b * u a) • (S b * S a) = 0 := by
          intro a b hab; rw [hS3 a b hab, mul_comm (u a) (u b), smul_neg, neg_add_cancel]
        have h2 : (∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) • (S a * S b)) +
            (∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) • (S a * S b)) =
            (2 * vdot u u) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
          conv_rhs => rw [vdot]
          have hsw : ∑ a : Fin 9, ∑ b : Fin 9, (u a * u b) • (S a * S b) =
              ∑ a : Fin 9, ∑ b : Fin 9, (u b * u a) • (S b * S a) := Finset.sum_comm
          conv_lhs => arg 2; rw [hsw]
          rw [← Finset.sum_add_distrib]
          have hrow : ∀ a : Fin 9,
              (∑ b : Fin 9, (u a * u b) • (S a * S b)) +
                (∑ b : Fin 9, (u b * u a) • (S b * S a)) =
              (2 * (u a * u a)) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
            intro a
            rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
            · rw [hS2 a]
              ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            · intro b _ hba; exact hpair a b (Ne.symm hba)
            · simp
          simp_rw [hrow, ← Finset.sum_smul, Finset.mul_sum]
        ext p q
        have h2pq := congrFun (congrFun h2 p) q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2pq ⊢
        linarith
      rw [hQ1] at hQsq
      have h00 := congrFun (congrFun hQsq 0) 0
      simpa using h00.symm
    exact ⟨u, hu1, hQsum⟩
  · left
    have hu0 : ∀ s, u s = 0 := fun s => (mul_eq_zero.1 (hdiag_vals s).1).resolve_left hc
    have hQc : Q = c • 1 := by
      rw [hQeq, Finset.sum_eq_zero (fun s _ => by rw [hu0 s, zero_smul]), add_zero]
    have hc2 : c * c = 1 := by
      have h1 : Q.transpose * Q = (c * c) • 1 := by
        rw [hQc, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
          smul_smul, one_mul]
      rw [hQ1] at h1
      have h00 := congrFun (congrFun h1 0) 0
      simpa using h00.symm
    have hpm : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> [left; right] <;> linarith
    rcases hpm with hc1 | hcm1
    · left; rw [hQc, hc1, one_smul]
    · right; rw [hQc, hcm1, neg_one_smul]




-- === 6. Block decompositions on R^32 and R45 invariance ===

def join (x y : Fin 16 → ℝ) : Fin 32 → ℝ :=
  fun a => if h : a.val < 16 then x ⟨a.val, h⟩ else y ⟨a.val - 16, by omega⟩

def left16 (z : Fin 32 → ℝ) : Fin 16 → ℝ := fun i => z (Fin.castAdd 16 i)
def right16 (z : Fin 32 → ℝ) : Fin 16 → ℝ := fun i => z (Fin.natAdd 16 i)

lemma join_castAdd (x y : Fin 16 → ℝ) (i : Fin 16) : join x y (Fin.castAdd 16 i) = x i := by
  simp only [join, Fin.val_castAdd, i.isLt, dite_true, Fin.eta]

lemma join_natAdd (x y : Fin 16 → ℝ) (i : Fin 16) : join x y (Fin.natAdd 16 i) = y i := by
  have h : ¬ (16 + i.val < 16) := by omega
  simp only [join, Fin.val_natAdd, h, dite_false]
  congr 1; ext; simp

lemma join_left_right (z : Fin 32 → ℝ) : join (left16 z) (right16 z) = z := by
  funext a
  by_cases h : a.val < 16
  · simp only [join, h, dite_true, left16]; congr 1
  · simp only [join, h, dite_false, right16]; congr 1; ext; dsimp; omega

lemma sum_fin32 (f : Fin 32 → ℝ) :
    ∑ a : Fin 32, f a = ∑ i : Fin 16, f (Fin.castAdd 16 i) + ∑ i : Fin 16, f (Fin.natAdd 16 i) :=
  Fin.sum_univ_add (a := 16) (b := 16) f

lemma vdot_join (x1 y1 x2 y2 : Fin 16 → ℝ) :
    vdot (join x1 y1) (join x2 y2) = vdot x1 x2 + vdot y1 y2 := by
  simp only [vdot, sum_fin32, join_castAdd, join_natAdd]

lemma join_add (x1 y1 x2 y2 : Fin 16 → ℝ) :
    join x1 y1 + join x2 y2 = join (x1 + x2) (y1 + y2) := by
  funext a; by_cases h : a.val < 16 <;> simp [join, h]

lemma join_sub (x1 y1 x2 y2 : Fin 16 → ℝ) :
    join x1 y1 - join x2 y2 = join (x1 - x2) (y1 - y2) := by
  funext a; by_cases h : a.val < 16 <;> simp [join, h]

lemma join_smul (c : ℝ) (x y : Fin 16 → ℝ) :
    c • join x y = join (c • x) (c • y) := by
  funext a; by_cases h : a.val < 16 <;> simp [join, h]

lemma join_neg (x y : Fin 16 → ℝ) :
    -join x y = join (-x) (-y) := by
  funext a; by_cases h : a.val < 16 <;> simp [join, h]

def blockA (M : Matrix (Fin 32) (Fin 32) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => M (Fin.castAdd 16 i) (Fin.castAdd 16 j)

def blockB (M : Matrix (Fin 32) (Fin 32) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => M (Fin.castAdd 16 i) (Fin.natAdd 16 j)

def blockC (M : Matrix (Fin 32) (Fin 32) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => M (Fin.natAdd 16 i) (Fin.natAdd 16 j)

lemma blockA_symm {M : Matrix (Fin 32) (Fin 32) ℝ} (hM : M.transpose = M) :
    (blockA M).transpose = blockA M := by
  ext i j; exact congrFun (congrFun hM (Fin.castAdd 16 i)) (Fin.castAdd 16 j)

lemma blockC_symm {M : Matrix (Fin 32) (Fin 32) ℝ} (hM : M.transpose = M) :
    (blockC M).transpose = blockC M := by
  ext i j; exact congrFun (congrFun hM (Fin.natAdd 16 i)) (Fin.natAdd 16 j)

lemma block_mulVec_join {M : Matrix (Fin 32) (Fin 32) ℝ} (hM : M.transpose = M)
    (x y : Fin 16 → ℝ) :
    M.mulVec (join x y) =
      join ((blockA M).mulVec x + (blockB M).mulVec y)
           ((blockB M).transpose.mulVec x + (blockC M).mulVec y) := by
  funext a
  by_cases ha : a.val < 16
  · let i : Fin 16 := ⟨a.val, ha⟩
    have hai : a = Fin.castAdd 16 i := by ext; simp [i]
    rw [hai, join_castAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, Pi.add_apply,
      blockA, blockB, Matrix.of_apply]
  · let i : Fin 16 := ⟨a.val - 16, by omega⟩
    have hai : a = Fin.natAdd 16 i := by ext; simp [i]; omega
    rw [hai, join_natAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, Pi.add_apply,
      blockB, blockC, Matrix.transpose_apply, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : M (Fin.natAdd 16 i) (Fin.castAdd 16 j) = M (Fin.castAdd 16 j) (Fin.natAdd 16 i) :=
      congrFun (congrFun hM (Fin.castAdd 16 j)) (Fin.natAdd 16 i)
    rw [hsym]

lemma block_quad_join {M : Matrix (Fin 32) (Fin 32) ℝ} (hM : M.transpose = M)
    (x y : Fin 16 → ℝ) :
    vdot (join x y) (M.mulVec (join x y)) =
      vdot x ((blockA M).mulVec x) + 2 * vdot x ((blockB M).mulVec y) +
      vdot y ((blockC M).mulVec y) := by
  rw [block_mulVec_join hM, vdot_join, vdot_add_right, vdot_add_right]
  have hB : vdot y ((blockB M).transpose.mulVec x) = vdot x ((blockB M).mulVec y) := by
    rw [← vdot_mulVec_left, vdot_comm]
  rw [hB]; ring

lemma block_mul_A {M N : Matrix (Fin 32) (Fin 32) ℝ} (hN : N.transpose = N) :
    blockA (M * N) = blockA M * blockA N + blockB M * (blockB N).transpose := by
  ext i j
  simp only [blockA, blockB, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, sum_fin32]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsym : N (Fin.natAdd 16 k) (Fin.castAdd 16 j) = N (Fin.castAdd 16 j) (Fin.natAdd 16 k) :=
    congrFun (congrFun hN (Fin.castAdd 16 j)) (Fin.natAdd 16 k)
  rw [hsym]

lemma block_mul_B {M N : Matrix (Fin 32) (Fin 32) ℝ} :
    blockB (M * N) = blockA M * blockB N + blockB M * blockC N := by
  ext i j
  simp only [blockA, blockB, blockC, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, sum_fin32]

lemma block_mul_C {M N : Matrix (Fin 32) (Fin 32) ℝ} (hM : M.transpose = M) :
    blockC (M * N) = (blockB M).transpose * blockB N + blockC M * blockC N := by
  ext i j
  simp only [blockB, blockC, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, sum_fin32]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsym : M (Fin.natAdd 16 i) (Fin.castAdd 16 k) = M (Fin.castAdd 16 k) (Fin.natAdd 16 i) :=
    congrFun (congrFun hM (Fin.castAdd 16 k)) (Fin.natAdd 16 i)
  rw [hsym]

lemma extract_hX_hY_h22 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    {P : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ}
    (p1 : ∀ s, (P s).transpose = P s)
    (hquad : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((P s).mulVec (join x y)) ^ 2) :
    (∀ x, ∑ s, vdot (join x 0) ((P s).mulVec (join x 0)) ^ 2 = vdot x x ^ 2) ∧
    (∀ y, ∑ s, vdot (join 0 y) ((P s).mulVec (join 0 y)) ^ 2 = vdot y y ^ 2) ∧
    (∀ x y, 2 * vdot x x * vdot y y - 4 * Kform R x y =
      2 * ∑ s, vdot x ((blockA (P s)).mulVec x) * vdot y ((blockC (P s)).mulVec y) +
      4 * ∑ s, vdot x ((blockB (P s)).mulVec y) ^ 2) := by
  have hK0r : ∀ x, Kform R x 0 = 0 := fun x => by simp [Kform]
  have hK0l : ∀ y, Kform R 0 y = 0 := fun y => by simp [Kform]
  have hX : ∀ x, ∑ s, vdot (join x 0) ((P s).mulVec (join x 0)) ^ 2 = vdot x x ^ 2 := by
    intro x; have h := hquad x 0; rw [hK0r x, vdot_zero_left] at h; linarith
  have hY : ∀ y, ∑ s, vdot (join 0 y) ((P s).mulVec (join 0 y)) ^ 2 = vdot y y ^ 2 := by
    intro y; have h := hquad 0 y; rw [hK0l y, vdot_zero_left] at h; linarith
  refine ⟨hX, hY, fun x y => ?_⟩
  have hpos := hquad x y
  have hneg := hquad x (-y)
  have hKneg : Kform R x (-y) = Kform R x y := by
    simp only [Kform, Pi.neg_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hvn : vdot (-y) (-y) = vdot y y := by rw [vdot_neg_left, vdot_neg_right, neg_neg]
  rw [hKneg, hvn] at hneg
  have hAx : ∑ s, vdot x ((blockA (P s)).mulVec x) ^ 2 = vdot x x ^ 2 := by
    simpa [block_quad_join (p1 _), vdot_zero_left, vdot_zero_right] using hX x
  have hCy : ∑ s, vdot y ((blockC (P s)).mulVec y) ^ 2 = vdot y y ^ 2 := by
    simpa [block_quad_join (p1 _), vdot_zero_left, vdot_zero_right] using hY y
  have hterm : ∀ s,
      vdot (join x y) ((P s).mulVec (join x y)) ^ 2 +
      vdot (join x (-y)) ((P s).mulVec (join x (-y))) ^ 2 =
      2 * vdot x ((blockA (P s)).mulVec x) ^ 2 +
      2 * vdot y ((blockC (P s)).mulVec y) ^ 2 +
      4 * (vdot x ((blockA (P s)).mulVec x) * vdot y ((blockC (P s)).mulVec y)) +
      8 * vdot x ((blockB (P s)).mulVec y) ^ 2 := by
    intro s
    rw [block_quad_join (p1 s) x y, block_quad_join (p1 s) x (-y)]
    rw [Matrix.mulVec_neg, vdot_neg_right, Matrix.mulVec_neg, vdot_neg_left, vdot_neg_right, neg_neg]
    ring
  have hadd : (∑ s, vdot (join x y) ((P s).mulVec (join x y)) ^ 2) +
      (∑ s, vdot (join x (-y)) ((P s).mulVec (join x (-y))) ^ 2) =
      2 * (∑ s, vdot x ((blockA (P s)).mulVec x) ^ 2) +
      2 * (∑ s, vdot y ((blockC (P s)).mulVec y) ^ 2) +
      4 * (∑ s, vdot x ((blockA (P s)).mulVec x) * vdot y ((blockC (P s)).mulVec y)) +
      8 * (∑ s, vdot x ((blockB (P s)).mulVec y) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

noncomputable def R45 : Matrix (Fin 32) (Fin 32) ℝ :=
  Matrix.of fun a b =>
    if a.val < 16 then
      if b.val < 16 then (if a.val = b.val then 1 / Real.sqrt 2 else 0)
      else (if a.val = b.val - 16 then -(1 / Real.sqrt 2) else 0)
    else
      if b.val < 16 then (if a.val - 16 = b.val then 1 / Real.sqrt 2 else 0)
      else (if a.val - 16 = b.val - 16 then 1 / Real.sqrt 2 else 0)

lemma R45_mulVec_join (x y : Fin 16 → ℝ) :
    R45.mulVec (join x y) =
      join ((1 / Real.sqrt 2) • (x - y)) ((1 / Real.sqrt 2) • (x + y)) := by
  funext a
  by_cases ha : a.val < 16
  · let i : Fin 16 := ⟨a.val, ha⟩
    have hai : a = Fin.castAdd 16 i := by ext; simp [i]
    rw [hai, join_castAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, R45,
      Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, i.isLt, ite_true,
      show ∀ j : Fin 16, ¬(16 + j.val < 16) from fun j => by omega, ite_false,
      Nat.add_sub_cancel_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        simp [this]) (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        simp [this]) (by simp)]
    simp; ring
  · let i : Fin 16 := ⟨a.val - 16, by omega⟩
    have hai : a = Fin.natAdd 16 i := by ext; simp [i]; omega
    rw [hai, join_natAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, R45,
      Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd,
      show ∀ j : Fin 16, ¬(16 + j.val < 16) from fun j => by omega, ite_false,
      show ∀ j : Fin 16, j.val < 16 from fun j => j.isLt, ite_true,
      Nat.add_sub_cancel_left, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        simp [this]) (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        simp [this]) (by simp)]
    simp; ring

lemma R45_transpose_mulVec_join (x y : Fin 16 → ℝ) :
    R45.transpose.mulVec (join x y) =
      join ((1 / Real.sqrt 2) • (x + y)) ((1 / Real.sqrt 2) • (y - x)) := by
  funext a
  by_cases ha : a.val < 16
  · let i : Fin 16 := ⟨a.val, ha⟩
    have hai : a = Fin.castAdd 16 i := by ext; simp [i]
    rw [hai, join_castAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, R45,
      Matrix.transpose_apply, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, i.isLt, ite_true,
      show ∀ j : Fin 16, ¬(16 + j.val < 16) from fun j => by omega, ite_false,
      Nat.add_sub_cancel_left, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [this]) (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [this]) (by simp)]
    simp; ring
  · let i : Fin 16 := ⟨a.val - 16, by omega⟩
    have hai : a = Fin.natAdd 16 i := by ext; simp [i]; omega
    rw [hai, join_natAdd]
    simp only [Matrix.mulVec, dotProduct, sum_fin32, join_castAdd, join_natAdd, R45,
      Matrix.transpose_apply, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd,
      show ∀ j : Fin 16, ¬(16 + j.val < 16) from fun j => by omega, ite_false,
      show ∀ j : Fin 16, j.val < 16 from fun j => j.isLt, ite_true,
      Nat.add_sub_cancel_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [this]) (by simp)]
    rw [Finset.sum_eq_single i (fun j _ hji => by
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [this]) (by simp)]
    simp; ring

lemma R45_orth : R45.transpose * R45 = 1 ∧ R45 * R45.transpose = 1 := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h1 : R45.transpose * R45 = 1 := by
    apply matrix_eq_of_mulVec_eq
    intro z
    rw [← join_left_right z, ← Matrix.mulVec_mulVec, R45_mulVec_join, R45_transpose_mulVec_join,
      Matrix.one_mulVec]
    congr 1
    · funext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (left16 z i - right16 z i) +
              1 / Real.sqrt 2 * (left16 z i + right16 z i))
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (2 * left16 z i) := by ring
        _ = left16 z i := by rw [hsq]; ring
    · funext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (left16 z i + right16 z i) -
              1 / Real.sqrt 2 * (left16 z i - right16 z i))
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (2 * right16 z i) := by ring
        _ = right16 z i := by rw [hsq]; ring
  have h2 : R45 * R45.transpose = 1 := by
    apply matrix_eq_of_mulVec_eq
    intro z
    rw [← join_left_right z, ← Matrix.mulVec_mulVec, R45_transpose_mulVec_join, R45_mulVec_join,
      Matrix.one_mulVec]
    congr 1
    · funext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (left16 z i + right16 z i) -
              1 / Real.sqrt 2 * (right16 z i - left16 z i))
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (2 * left16 z i) := by ring
        _ = left16 z i := by rw [hsq]; ring
    · funext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      calc 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (left16 z i + right16 z i) +
              1 / Real.sqrt 2 * (right16 z i - left16 z i))
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (2 * right16 z i) := by ring
        _ = right16 z i := by rw [hsq]; ring
  exact ⟨h1, h2⟩

lemma Kform_R45 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (x y : Fin 16 → ℝ) :
    Kform R ((1 / Real.sqrt 2) • (x - y)) ((1 / Real.sqrt 2) • (x + y)) = Kform R x y := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h4 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) =
      (1 / 4 : ℝ) := by rw [hsq]; norm_num
  -- Notice: for each (i, j), (x + y) i * (x - y) j summed against skew-symmetric R_{ij..}
  -- equals (y i * x j - x i * y j)!
  have hskew_ij : ∀ (f : Fin 16 → Fin 16 → ℝ), (∀ i j, f i j = -f j i) →
      ∑ i, ∑ j, (x i + y i) * (x j - y j) * f i j = 2 * ∑ i, ∑ j, y i * x j * f i j := by
    intro f hf
    have hxx : ∑ i, ∑ j, x i * x j * f i j = 0 := by
      have hs : ∑ i, ∑ j, x i * x j * f i j = -∑ i, ∑ j, x i * x j * f i j := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hf j i]; ring
      linarith
    have hyy : ∑ i, ∑ j, y i * y j * f i j = 0 := by
      have hs : ∑ i, ∑ j, y i * y j * f i j = -∑ i, ∑ j, y i * y j * f i j := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hf j i]; ring
      linarith
    have hxy : ∑ i, ∑ j, x i * y j * f i j = -∑ i, ∑ j, y i * x j * f i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hf j i]; ring
    have hexp : ∑ i, ∑ j, (x i + y i) * (x j - y j) * f i j =
        (∑ i, ∑ j, x i * x j * f i j) - (∑ i, ∑ j, x i * y j * f i j) +
        (∑ i, ∑ j, y i * x j * f i j) - (∑ i, ∑ j, y i * y j * f i j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hxx, hyy, hxy]; ring
  have hskew_kl : ∀ (f : Fin 16 → Fin 16 → ℝ), (∀ k l, f k l = -f l k) →
      ∑ k, ∑ l, (x k - y k) * (x l + y l) * f k l = 2 * ∑ k, ∑ l, x k * y l * f k l := by
    intro f hf
    have hxx : ∑ k, ∑ l, x k * x l * f k l = 0 := by
      have hs : ∑ k, ∑ l, x k * x l * f k l = -∑ k, ∑ l, x k * x l * f k l := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hf l k]; ring
      linarith
    have hyy : ∑ k, ∑ l, y k * y l * f k l = 0 := by
      have hs : ∑ k, ∑ l, y k * y l * f k l = -∑ k, ∑ l, y k * y l * f k l := by
        conv_lhs => rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hf l k]; ring
      linarith
    have hyx : ∑ k, ∑ l, y k * x l * f k l = -∑ k, ∑ l, x k * y l * f k l := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hf l k]; ring
    have hexp : ∑ k, ∑ l, (x k - y k) * (x l + y l) * f k l =
        (∑ k, ∑ l, x k * x l * f k l) + (∑ k, ∑ l, x k * y l * f k l) -
        (∑ k, ∑ l, y k * x l * f k l) - (∑ k, ∑ l, y k * y l * f k l) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, hxx, hyy, hyx]; ring
  have hfact : Kform R ((1 / Real.sqrt 2) • (x - y)) ((1 / Real.sqrt 2) • (x + y)) =
      (1 / 4 : ℝ) * ∑ i, ∑ j, (x i + y i) * (x j - y j) *
        (∑ k, ∑ l, (x k - y k) * (x l + y l) * R i j k l) := by
    simp only [Kform, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have : (1 / Real.sqrt 2 * (x i + y i)) * (1 / Real.sqrt 2 * (x j - y j)) *
        (1 / Real.sqrt 2 * (x k - y k)) * (1 / Real.sqrt 2 * (x l + y l)) * R i j k l =
        ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2))) *
          ((x i + y i) * (x j - y j) * ((x k - y k) * (x l + y l) * R i j k l)) := by ring
    rw [this, h4]
  rw [hfact]
  have hinner : ∀ i j, ∑ k, ∑ l, (x k - y k) * (x l + y l) * R i j k l =
      2 * ∑ k, ∑ l, x k * y l * R i j k l := fun i j => hskew_kl (fun k l => R i j k l) (h2 i j)
  simp_rw [hinner]
  have hpull : ∑ i, ∑ j, (x i + y i) * (x j - y j) * (2 * ∑ k, ∑ l, x k * y l * R i j k l) =
      2 * ∑ i, ∑ j, (x i + y i) * (x j - y j) * (∑ k, ∑ l, x k * y l * R i j k l) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hpull]
  have houter := hskew_ij (fun i j => ∑ k, ∑ l, x k * y l * R i j k l) (fun i j => by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h1 i j k l]; ring)
  rw [houter]
  simp only [Kform]
  calc 1 / 4 * (2 * (2 * ∑ i, ∑ j, y i * x j * ∑ k, ∑ l, x k * y l * R i j k l))
      = ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * R i j k l := by
        have : ∀ a : ℝ, 1 / 4 * (2 * (2 * a)) = a := fun a => by ring
        rw [this]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma conj_R45_H2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (P : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (p1 : ∀ s, (P s).transpose = P s) (p2 : ∀ s, P s * P s = 1)
    (p3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s))
    (hquad : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((P s).mulVec (join x y)) ^ 2) :
    let P' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ := fun s => R45.transpose * P s * R45
    (∀ s, (P' s).transpose = P' s) ∧
    (∀ s, P' s * P' s = 1) ∧
    (∀ s t, s ≠ t → P' s * P' t = -(P' t * P' s)) ∧
    (∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((P' s).mulVec (join x y)) ^ 2) := by
  intro P'
  have ⟨hR1, hR2⟩ := R45_orth
  refine ⟨fun s => ?_, fun s => ?_, fun s t hst => ?_, fun x y => ?_⟩
  · simp [P', Matrix.transpose_mul, p1 s, Matrix.mul_assoc]
  · calc R45.transpose * P s * R45 * (R45.transpose * P s * R45)
        = R45.transpose * P s * (R45 * R45.transpose) * P s * R45 := by simp [Matrix.mul_assoc]
      _ = R45.transpose * (P s * P s) * R45 := by rw [hR2]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [p2 s, mul_one, hR1]
  · calc R45.transpose * P s * R45 * (R45.transpose * P t * R45)
        = R45.transpose * P s * (R45 * R45.transpose) * P t * R45 := by simp [Matrix.mul_assoc]
      _ = R45.transpose * (P s * P t) * R45 := by rw [hR2]; simp [Matrix.mul_assoc]
      _ = -(R45.transpose * (P t * P s) * R45) := by rw [p3 s t hst]; simp
      _ = -(R45.transpose * P t * (R45 * R45.transpose) * P s * R45) := by rw [hR2]; simp [Matrix.mul_assoc]
      _ = -(P' t * P' s) := by simp [P', Matrix.mul_assoc]
  · have hq := hquad ((1 / Real.sqrt 2) • (x - y)) ((1 / Real.sqrt 2) • (x + y))
    have hnorm : vdot ((1 / Real.sqrt 2) • (x - y)) ((1 / Real.sqrt 2) • (x - y)) +
        vdot ((1 / Real.sqrt 2) • (x + y)) ((1 / Real.sqrt 2) • (x + y)) = vdot x x + vdot y y := by
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      simp only [vdot_smul_left, vdot_smul_right, vdot_sub_left, vdot_sub_right,
        vdot_add_left, vdot_add_right, vdot_comm y x]
      have h2' : 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (vdot x x - vdot x y) - 1 / Real.sqrt 2 * (vdot x y - vdot y y)) +
          1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (vdot x x + vdot x y) + 1 / Real.sqrt 2 * (vdot x y + vdot y y)) =
          ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (2 * (vdot x x + vdot y y)) := by ring
      rw [h2', hsq]; ring
    rw [hnorm, Kform_R45 h1 h2] at hq
    rw [hq]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← R45_mulVec_join x y]
    simp only [P']
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vdot_mulVec_left]

-- === 7. Focal-cone subspace dichotomy (d = 0 or d = 8) ===

lemma no_norm_bilinear_2_9 {m : ℕ} (U V : Submodule ℝ (Fin m → ℝ))
    (hU : 2 ≤ Module.finrank ℝ U) (hV : Module.finrank ℝ V = 9)
    (β : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 9 → ℝ))
    (haddU : ∀ u1 u2 v, β (u1 + u2) v = β u1 v + β u2 v)
    (_hsmulU : ∀ (c : ℝ) u v, β (c • u) v = c • β u v)
    (haddV : ∀ u v1 v2, β u (v1 + v2) = β u v1 + β u v2)
    (hsmulV : ∀ (c : ℝ) u v, β u (c • v) = c • β u v)
    (hnorm : ∀ u ∈ U, ∀ v ∈ V, vdot (β u v) (β u v) = vdot u u * vdot v v) : False := by
  -- Pick two orthonormal vectors u1, u2 in U (finrank U >= 2)
  have hu1_ex : ∃ u1 ∈ U, u1 ≠ 0 := by
    by_contra h
    have h0 : ∀ u ∈ U, u = 0 := fun u hu => by by_contra hu0; exact h ⟨u, hu, hu0⟩
    have hbot : U = ⊥ := (Submodule.eq_bot_iff U).2 h0
    rw [hbot, finrank_bot] at hU; omega
  obtain ⟨u1', hu1'U, hu1'0⟩ := hu1_ex
  have hn1' : 0 < vdot u1' u1' :=
    lt_of_le_of_ne (vdot_self_nonneg _) (fun h => hu1'0 (vdot_self_eq_zero h.symm))
  let u1 := (1 / Real.sqrt (vdot u1' u1')) • u1'
  have hu1U : u1 ∈ U := U.smul_mem _ hu1'U
  have hu1_norm : vdot u1 u1 = 1 := by
    simp only [u1, vdot_smul_left, vdot_smul_right]
    have hsqne : Real.sqrt (vdot u1' u1') ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn1')
    field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hn1')]
  -- Pick nonzero u2' in U orthogonal to u1 (via W = span {u1}, finrank W <= 1 < 2 <= finrank U)
  let W : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ {u1}
  have hWU : W ≤ U := Submodule.span_le.2 (by rintro _ rfl; exact hu1U)
  let Wperp : Submodule ℝ (Fin m → ℝ) :=
    { carrier := { x ∈ U | ∀ w ∈ W, vdot x w = 0 }
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, fun w hw => by
        rw [vdot_add_left, ha.2 w hw, hb.2 w hw, add_zero]⟩
      zero_mem' := ⟨U.zero_mem, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, fun w hw => by
        rw [vdot_smul_left, ha.2 w hw, mul_zero]⟩ }
  have hWle : Module.finrank ℝ W ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({u1} : Set (Fin m → ℝ))
    simpa using this
  have hWadd := sub_ortho_finrank_add U W hWU
  change Module.finrank ℝ W + Module.finrank ℝ Wperp = Module.finrank ℝ U at hWadd
  have hWp_pos : 1 ≤ Module.finrank ℝ Wperp := by omega
  have hu2_ex : ∃ u2 ∈ Wperp, u2 ≠ 0 := by
    by_contra h
    have h0 : ∀ u ∈ Wperp, u = 0 := fun u hu => by by_contra hu0; exact h ⟨u, hu, hu0⟩
    have hbot : Wperp = ⊥ := (Submodule.eq_bot_iff Wperp).2 h0
    rw [hbot, finrank_bot] at hWp_pos; omega
  obtain ⟨u2', hu2'Wp, hu2'0⟩ := hu2_ex
  have hn2' : 0 < vdot u2' u2' :=
    lt_of_le_of_ne (vdot_self_nonneg _) (fun h => hu2'0 (vdot_self_eq_zero h.symm))
  let u2 := (1 / Real.sqrt (vdot u2' u2')) • u2'
  have hu2U : u2 ∈ U := U.smul_mem _ hu2'Wp.1
  have hu2_norm : vdot u2 u2 = 1 := by
    simp only [u2, vdot_smul_left, vdot_smul_right]
    have hsqne : Real.sqrt (vdot u2' u2') ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn2')
    field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hn2')]
  have hu12_orth : vdot u1 u2 = 0 := by
    rw [vdot_comm, show u2 = (1 / Real.sqrt (vdot u2' u2')) • u2' from rfl, vdot_smul_left,
      hu2'Wp.2 u1 (Submodule.subset_span rfl), mul_zero]
  -- Define f1, f2 : V -> (Fin 9 -> R)
  let f1 : V →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun v => β u1 v.1
      map_add' := fun a b => haddV u1 a.1 b.1
      map_smul' := fun c a => hsmulV c u1 a.1 }
  let f2 : V →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun v => β u2 v.1
      map_add' := fun a b => haddV u2 a.1 b.1
      map_smul' := fun c a => hsmulV c u2 a.1 }
  have hf1_inj : Function.Injective f1 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : vdot (β u1 v.1) (β u1 v.1) = 0 := by rw [show β u1 v.1 = f1 v from rfl, hv, vdot_zero_left]
    rw [hnorm u1 hu1U v.1 v.2, hu1_norm, one_mul] at h0
    ext; exact congrFun (vdot_self_eq_zero h0) _
  have hf1_bij : Function.Bijective f1 := by
    refine ⟨hf1_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker f1
    rw [LinearMap.ker_eq_bot.2 hf1_inj, finrank_bot, add_zero, hV] at hrn
    rw [hrn, Module.finrank_fin_fun]
  let e1 : V ≃ₗ[ℝ] (Fin 9 → ℝ) := LinearEquiv.ofBijective f1 hf1_bij
  let g : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) := f2.comp e1.symm.toLinearMap
  let J : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j => g (Pi.single j 1) i
  have hJmv : ∀ x : Fin 9 → ℝ, J.mulVec x = g x := by
    intro x
    have hx : x = ∑ j : Fin 9, x j • Pi.single j (1 : ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    funext i
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hJnorm : ∀ x : Fin 9 → ℝ, vdot (J.mulVec x) (J.mulVec x) = vdot x x := by
    intro x
    rw [hJmv x]
    set v := e1.symm x
    have hv1 : f1 v = x := e1.apply_symm_apply x
    show vdot (β u2 v.1) (β u2 v.1) = vdot x x
    rw [hnorm u2 hu2U v.1 v.2, hu2_norm, one_mul, ← hv1]
    show vdot v.1 v.1 = vdot (β u1 v.1) (β u1 v.1)
    rw [hnorm u1 hu1U v.1 v.2, hu1_norm, one_mul]
  have hJorth : ∀ x : Fin 9 → ℝ, vdot x (J.mulVec x) = 0 := by
    intro x
    rw [hJmv x]
    set v := e1.symm x
    have hv1 : f1 v = x := e1.apply_symm_apply x
    have hsum := hnorm (u1 + u2) (U.add_mem hu1U hu2U) v.1 v.2
    rw [haddU, vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm (β u2 v.1) (β u1 v.1),
      hnorm u1 hu1U v.1 v.2, hnorm u2 hu2U v.1 v.2, vdot_add_left, vdot_add_right, vdot_add_right,
      hu1_norm, hu2_norm, hu12_orth, vdot_comm u2 u1, hu12_orth] at hsum
    have hg_eq : g x = β u2 v.1 := rfl
    rw [hg_eq, ← hv1]
    show vdot (β u1 v.1) (β u2 v.1) = 0
    linarith
  have hJTJ : J.transpose * J = 1 := by
    apply symm_eq_of_quad_eq
    · simp [Matrix.transpose_mul]
    · exact Matrix.transpose_one
    · intro x
      rw [← Matrix.mulVec_mulVec, ← vdot_mulVec_left, Matrix.one_mulVec]
      exact hJnorm x
  have hJsk : J.transpose = -J := by
    ext i j
    have ev : ∀ a b : Fin 9, vdot (Pi.single a (1 : ℝ)) (J.mulVec (Pi.single b (1 : ℝ))) = J a b := by
      intro a b
      rw [← quad_eq_vdot]
      rw [Finset.sum_eq_single a (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
      rw [Finset.sum_eq_single b (fun q _ hq' => by simp [Pi.single_eq_of_ne hq']) (by simp)]
      simp
    have h1 := hJorth (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have h2 := hJorth (Pi.single i (1 : ℝ))
    have h3 := hJorth (Pi.single j (1 : ℝ))
    simp only [Matrix.mulVec_add, vdot_add_left, vdot_add_right, ev] at h1 h2 h3
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  have hJsq : J * J = -1 := by
    have : -(J * J) = 1 := by rw [← neg_mul, ← hJsk, hJTJ]
    exact eq_neg_of_add_eq_zero_left (by rw [← neg_neg (J * J)]; simp [this])
  exact no_skew_orth_odd ⟨4, rfl⟩ J hJsq

lemma no_skew_rank1_8 (T : Matrix (Fin 8) (Fin 8) ℝ) (a : Fin 8 → ℝ)
    (hsk : T.transpose = -T)
    (hnorm : ∀ x : Fin 8 → ℝ, vdot (T.mulVec x) (T.mulVec x) + vdot a x ^ 2 = vdot x x) :
    a = 0 := by
  by_contra ha0
  have hna : 0 < vdot a a :=
    lt_of_le_of_ne (vdot_self_nonneg a) (fun h => ha0 (vdot_self_eq_zero h.symm))
  let c : ℝ := vdot a a
  let w0 : Fin 8 → ℝ := (1 / Real.sqrt c) • a
  have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hna)
  have hsqne : Real.sqrt c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hna)
  have hw0 : vdot w0 w0 = 1 := by
    simp only [w0, vdot_smul_left, vdot_smul_right]
    change 1 / Real.sqrt c * (1 / Real.sqrt c * c) = 1
    field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hna)]
  -- Polarize hnorm: T^T * T = 1 - a a^T
  have hTT : T.transpose * T = 1 - Matrix.of (fun i j => a i * a j) := by
    apply symm_eq_of_quad_eq
    · simp [Matrix.transpose_mul]
    · ext i j; simp [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm]; ring
    · intro x
      rw [← Matrix.mulVec_mulVec, ← vdot_mulVec_left]
      have h1 : vdot x ((1 - Matrix.of (fun i j => a i * a j)).mulVec x) =
          vdot x x - vdot a x ^ 2 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, vdot_sub_right]
        congr 1
        simp only [vdot, Matrix.mulVec, dotProduct, Matrix.of_apply, sq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]; linarith [hnorm x]
  have hTT_mv : ∀ x : Fin 8 → ℝ, (T.transpose * T).mulVec x = x - vdot a x • a := by
    intro x
    rw [hTT, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, vdot,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hTT_w0 : (T.transpose * T).mulVec w0 = (1 - c) • w0 := by
    rw [hTT_mv w0]
    have haw0 : vdot a w0 = Real.sqrt c := by
      simp only [w0, vdot_smul_right]
      change 1 / Real.sqrt c * c = Real.sqrt c
      field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hna)]
    rw [haw0]
    funext i
    simp only [w0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsqc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hna)
    field_simp [hsqne]; rw [hsqc2]
  let z : Fin 8 → ℝ := T.mulVec w0
  have haz : vdot a z = 0 := by
    have h1 : vdot w0 (T.mulVec w0) = 0 := by
      have := vdot_mulVec_skew hsk w0 w0; rw [vdot_comm] at this; linarith
    have ha_eq : a = Real.sqrt c • w0 := by
      funext i; simp only [w0, Pi.smul_apply, smul_eq_mul]; field_simp [hsqne]
    rw [ha_eq, vdot_smul_left, h1, mul_zero]
  have hTT_z1 : (T.transpose * T).mulVec z = z := by
    rw [hTT_mv z, haz, zero_smul, sub_zero]
  have hTT_z2 : (T.transpose * T).mulVec z = (1 - c) • z := by
    have hcomm : (T.transpose * T) * T = T * (T.transpose * T) := by
      rw [hsk, neg_mul, mul_neg, neg_mul, Matrix.mul_assoc]
    calc (T.transpose * T).mulVec (T.mulVec w0)
        = ((T.transpose * T) * T).mulVec w0 := Matrix.mulVec_mulVec w0 _ _
      _ = (T * (T.transpose * T)).mulVec w0 := by rw [hcomm]
      _ = T.mulVec ((T.transpose * T).mulVec w0) := (Matrix.mulVec_mulVec w0 _ _).symm
      _ = (1 - c) • z := by rw [hTT_w0, Matrix.mulVec_smul]
  have hz0 : z = 0 := by
    have hcz : c • z = 0 := by
      have hsub : z - (1 - c) • z = 0 := by
        calc z - (1 - c) • z = (T.transpose * T).mulVec z - (1 - c) • z := by rw [hTT_z1]
          _ = (1 - c) • z - (1 - c) • z := by rw [hTT_z2]
          _ = 0 := sub_self _
      calc c • z = z - (1 - c) • z := by funext i; simp; ring
        _ = 0 := hsub
    exact (smul_eq_zero.1 hcz).resolve_left (ne_of_gt hna)
  have hc1 : c = 1 := by
    have h1 := hnorm w0
    change vdot z z + vdot a w0 ^ 2 = vdot w0 w0 at h1
    have haw0 : vdot a w0 = Real.sqrt c := by
      simp only [w0, vdot_smul_right]
      change 1 / Real.sqrt c * c = Real.sqrt c
      field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hna)]
    rw [hz0, vdot_zero_left, zero_add, haw0, Real.sq_sqrt (le_of_lt hna), hw0] at h1
    exact h1
  -- Rotate by Householder H sending e_0 -> w0: T' = H * T * H is skew, T' e_0 = 0,
  -- and its 7x7 bottom-right block J7 satisfies J7 * J7 = -1!
  let H : Matrix (Fin 8) (Fin 8) ℝ := householder w0 0
  have hHT : H.transpose = H := householder_symm w0 0
  have hH2 : H * H = 1 := householder_sq 0
  have hHe0 : H.mulVec (Pi.single 0 1) = w0 := householder_mulVec_single hw0 0
  let T' : Matrix (Fin 8) (Fin 8) ℝ := H * T * H
  have hT'sk : T'.transpose = -T' := by
    simp [T', Matrix.transpose_mul, hHT, hsk, Matrix.mul_assoc]
  have hT'e0 : T'.mulVec (Pi.single 0 1) = 0 := by
    show (H * T * H).mulVec (Pi.single 0 1) = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hHe0]
    change H.mulVec z = 0
    rw [hz0, Matrix.mulVec_zero]
  have hT'col0 : ∀ i : Fin 8, T' i 0 = 0 := fun i => by
    have := congrFun hT'e0 i; simpa [Matrix.mulVec_single] using this
  have hT'row0 : ∀ j : Fin 8, T' 0 j = 0 := fun j => by
    have h1 : T' j 0 = -T' 0 j := congrFun (congrFun hT'sk 0) j
    linarith [hT'col0 j]
  have hT'sq : ∀ x : Fin 8 → ℝ, x 0 = 0 → (T' * T').mulVec x = -x := by
    intro x hx0
    have hHx : vdot a (H.mulVec x) = 0 := by
      have ha_eq : a = w0 := by
        funext i; simp only [w0, hc1, Real.sqrt_one, div_one, one_smul]
      rw [ha_eq, ← hHe0, vdot_mulVec_symm hHT, Matrix.mulVec_mulVec, hH2, Matrix.one_mulVec]
      simp only [vdot]
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp [hx0]
    have h1 : (T'.transpose * T').mulVec x = x := by
      have hmul : T'.transpose * T' = H * (T.transpose * T) * H := by
        calc T'.transpose * T' = H * T.transpose * H * (H * T * H) := by
              simp [T', Matrix.transpose_mul, hHT, Matrix.mul_assoc]
          _ = H * T.transpose * (H * H) * T * H := by simp [Matrix.mul_assoc]
          _ = H * (T.transpose * T) * H := by rw [hH2]; simp [Matrix.mul_assoc]
      rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTT_mv, hHx, zero_smul, sub_zero,
        Matrix.mulVec_mulVec, hH2, Matrix.one_mulVec]
    rw [hT'sk, neg_mul, Matrix.neg_mulVec] at h1
    exact eq_neg_of_add_eq_zero_left (by rw [← neg_neg ((T' * T').mulVec x)]; simp [h1])
  let J7 : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => T' i.succ j.succ
  have hJ7sq : J7 * J7 = -1 := by
    ext i j
    have hv := congrFun (hT'sq (Pi.single j.succ 1) (by simp)) i.succ
    have hL : ((T' * T').mulVec (Pi.single j.succ 1)) i.succ = (J7 * J7) i j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j.succ (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
      rw [Pi.single_eq_same, mul_one, Matrix.mul_apply, Fin.sum_univ_succ, hT'col0, zero_mul,
        zero_add]
      simp only [Matrix.mul_apply, J7, Matrix.of_apply]
    rw [hL] at hv
    simpa [Pi.single_apply, Matrix.one_apply, Matrix.neg_apply] using hv
  exact no_skew_orth_odd ⟨3, rfl⟩ J7 hJ7sq

def Lsub : Submodule ℝ (Fin 32 → ℝ) :=
  { carrier := { z | ∀ i : Fin 16, z (Fin.natAdd 16 i) = 0 }
    add_mem' := fun {a b} ha hb i => by
      change a (Fin.natAdd 16 i) + b (Fin.natAdd 16 i) = 0
      rw [ha i, hb i, add_zero]
    zero_mem' := fun _ => rfl
    smul_mem' := fun c {a} ha i => by
      change c * a (Fin.natAdd 16 i) = 0
      rw [ha i, mul_zero] }

lemma mem_Lsub_join (x : Fin 16 → ℝ) : join x 0 ∈ Lsub := fun i => join_natAdd x 0 i

lemma eq_join_of_mem_Lsub {z : Fin 32 → ℝ} (hz : z ∈ Lsub) : z = join (left16 z) 0 := by
  conv_lhs => rw [← join_left_right z]
  congr 1; funext i; exact hz i

lemma finrank_Lsub : Module.finrank ℝ Lsub = 16 := by
  let e : (Fin 16 → ℝ) ≃ₗ[ℝ] Lsub :=
    { toFun := fun x => ⟨join x 0, mem_Lsub_join x⟩
      invFun := fun z => left16 z.1
      left_inv := fun x => by funext i; exact join_castAdd x 0 i
      right_inv := fun z => Subtype.ext (eq_join_of_mem_Lsub z.2).symm
      map_add' := fun x y => by ext a; by_cases h : a.val < 16 <;> simp [join, h]
      map_smul' := fun c x => by ext a; by_cases h : a.val < 16 <;> simp [join, h] }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

lemma d_dichotomy (P : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (p1 : ∀ s, (P s).transpose = P s) (p2 : ∀ s, P s * P s = 1)
    (p3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s))
    (hL : ∀ z ∈ Lsub, ∑ s, vdot z ((P s).mulVec z) ^ 2 = vdot z z ^ 2) :
    ∃ (O : Matrix (Fin 10) (Fin 10) ℝ),
      O * O.transpose = 1 ∧ O.transpose * O = 1 ∧
      let Q := rotClifford O P
      (∀ z ∈ Lsub, (Q 0).mulVec z = z) ∨
      (let Lp : Submodule ℝ (Fin 32 → ℝ) :=
        { carrier := { z ∈ Lsub | (Q 0).mulVec z = z }
          add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
          zero_mem' := ⟨Lsub.zero_mem, Matrix.mulVec_zero _⟩
          smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
       let πm : Lsub →ₗ[ℝ] (Fin 32 → ℝ) :=
        { toFun := fun z => (1 / 2 : ℝ) • (z.1 - (Q 0).mulVec z.1)
          map_add' := fun a b => by
            funext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul]; ring
          map_smul' := fun c a => by
            funext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
       Module.finrank ℝ Lp = 8 ∧ Module.finrank ℝ (LinearMap.range πm) = 8 ∧
       (∀ v ∈ Lp, ∀ w_ ∈ LinearMap.range πm,
         ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_)) := by
  let v0 : Fin 32 → ℝ := join (Pi.single 0 1) 0
  have hv0L : v0 ∈ Lsub := mem_Lsub_join _
  have hv0_norm : vdot v0 v0 = 1 := by
    rw [vdot_join, vdot_zero_left, add_zero]
    simp only [vdot]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  let u : Fin 10 → ℝ := fun s => vdot v0 ((P s).mulVec v0)
  have hu1 : vdot u u = 1 := by
    have h := hL v0 hv0L
    rw [hv0_norm, one_pow] at h
    simpa only [vdot, u, sq] using h
  obtain ⟨O, hO1, hO2, hOrow⟩ := exists_orth_first_row 0 hu1
  let Q := rotClifford O P
  have q1 : ∀ s, (Q s).transpose = Q s := rotClifford_symm O P p1
  have q2 : ∀ s, Q s * Q s = 1 := rotClifford_sq hO1 P p2 p3
  have q3 : ∀ s t, s ≠ t → Q s * Q t = -(Q t * Q s) := fun s t hst => rotClifford_anti hO1 P p2 p3 hst
  have hQL : ∀ z ∈ Lsub, ∑ s, vdot z ((Q s).mulVec z) ^ 2 = vdot z z ^ 2 := fun z hz => by
    rw [rotClifford_sum_sq hO2 P z]; exact hL z hz
  -- Bessel on v0: (Q 0) *ᵥ v0 = v0!
  have hQ0v0 : (Q 0).mulVec v0 = v0 := by
    have hQ0_eq : Q 0 = ∑ s, u s • P s := by
      simp only [Q, rotClifford]
      exact Finset.sum_congr rfl fun s _ => by rw [hOrow s]
    have hv0_q0 : vdot v0 ((Q 0).mulVec v0) = 1 := by
      rw [hQ0_eq, Matrix.sum_mulVec, vdot_sum_right]
      simp_rw [Matrix.smul_mulVec, vdot_smul_right]
      simpa only [u, vdot] using hu1
    have hdiff : vdot ((Q 0).mulVec v0 - v0) ((Q 0).mulVec v0 - v0) = 0 := by
      have hnorm : vdot ((Q 0).mulVec v0) ((Q 0).mulVec v0) = 1 := by
        rw [vdot_mulVec_symm (q1 0), Matrix.mulVec_mulVec, q2 0, Matrix.one_mulVec, hv0_norm]
      simp only [vdot_sub_left, vdot_sub_right, hnorm, hv0_norm, vdot_comm ((Q 0).mulVec v0) v0, hv0_q0]
      ring
    exact sub_eq_zero.1 (vdot_self_eq_zero hdiff)
  let Lp : Submodule ℝ (Fin 32 → ℝ) :=
    { carrier := { z ∈ Lsub | (Q 0).mulVec z = z }
      add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
      zero_mem' := ⟨Lsub.zero_mem, Matrix.mulVec_zero _⟩
      smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
  let πm : Lsub →ₗ[ℝ] (Fin 32 → ℝ) :=
    { toFun := fun z => (1 / 2 : ℝ) • (z.1 - (Q 0).mulVec z.1)
      map_add' := fun a b => by
        funext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c a => by
        funext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- Core Bessel norm identity on Lp x range πm!
  have hbeta_norm : ∀ v ∈ Lp, ∀ w_ ∈ LinearMap.range πm,
      ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_ := by
    intro v hv w_ hw_
    rcases hw_ with ⟨w, rfl⟩
    by_cases hv0 : v = 0
    · simp [hv0, vdot_zero_left]
    · have hnv : vdot v v ≠ 0 := fun h => hv0 (vdot_self_eq_zero h)
      -- Replace w by w' = w - (vdot v w / vdot v v) • v so vdot v w' = 0 and πm w' = πm w!
      let w' : Fin 32 → ℝ := w.1 - (vdot v w.1 / vdot v v) • v
      have hw'L : w' ∈ Lsub := Lsub.sub_mem w.2 (Lsub.smul_mem _ hv.1)
      have hvw' : vdot v w' = 0 := by
        simp only [w', vdot_sub_right, vdot_smul_right]; field_simp [hnv]; ring
      have hpm_eq : (1 / 2 : ℝ) • (w' - (Q 0).mulVec w') = πm w := by
        show (1 / 2 : ℝ) • (w' - (Q 0).mulVec w') = (1 / 2 : ℝ) • (w.1 - (Q 0).mulVec w.1)
        simp only [w', Matrix.mulVec_sub, Matrix.mulVec_smul, hv.2]
        congr 1; abel
      let wp : Fin 32 → ℝ := (1 / 2 : ℝ) • (w' + (Q 0).mulVec w')
      let wm : Fin 32 → ℝ := (1 / 2 : ℝ) • (w' - (Q 0).mulVec w')
      have hw'_split : w' = wp + wm := by funext i; simp [wp, wm]; ring
      have hQ0wp : (Q 0).mulVec wp = wp := by
        simp only [wp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, q2 0,
          Matrix.one_mulVec, add_comm]
      have hQ0wm : (Q 0).mulVec wm = -wm := by
        simp only [wm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, q2 0,
          Matrix.one_mulVec, ← smul_neg, neg_sub]
      have hpm_orth : vdot wp wm = 0 := by
        have h1 : vdot wp wm = vdot ((Q 0).mulVec wp) wm := by rw [hQ0wp]
        rw [vdot_mulVec_symm (q1 0), hQ0wm, vdot_neg_right] at h1
        linarith
      have hnorm_w' : vdot w' w' = vdot wp wp + vdot wm wm := by
        rw [hw'_split, vdot_add_left, vdot_add_right, vdot_add_right, hpm_orth, vdot_comm wm wp,
          hpm_orth]; ring
      have hQ0w' : vdot w' ((Q 0).mulVec w') = vdot wp wp - vdot wm wm := by
        rw [hw'_split, Matrix.mulVec_add, hQ0wp, hQ0wm, vdot_add_left, vdot_add_right,
          vdot_add_right, vdot_neg_right, vdot_neg_right, hpm_orth, vdot_comm wm wp, hpm_orth]
        ring
      have hQkv_eq : ∀ k : Fin 9, vdot w' ((Q k.succ).mulVec v) = vdot ((Q k.succ).mulVec v) wm := by
        intro k
        have hanti : (Q 0).mulVec ((Q k.succ).mulVec v) = -((Q k.succ).mulVec v) := by
          rw [Matrix.mulVec_mulVec, q3 0 k.succ (Fin.succ_ne_zero k).symm, Matrix.neg_mulVec,
            ← Matrix.mulVec_mulVec, hv.2]
        have horth_wp : vdot wp ((Q k.succ).mulVec v) = 0 := by
          have h1 : vdot wp ((Q k.succ).mulVec v) = vdot ((Q 0).mulVec wp) ((Q k.succ).mulVec v) := by
            rw [hQ0wp]
          rw [vdot_mulVec_symm (q1 0), hanti, vdot_neg_right] at h1
          linarith
        rw [hw'_split, vdot_add_left, horth_wp, zero_add, vdot_comm]
      -- Expand hQL (v + w') + hQL (v - w')!
      have hpos := hQL (v + w') (Lsub.add_mem hv.1 hw'L)
      have hneg := hQL (v - w') (Lsub.sub_mem hv.1 hw'L)
      have hvL := hQL v hv.1
      have hwL := hQL w' hw'L
      have hQv : ∀ k : Fin 9, vdot v ((Q k.succ).mulVec v) = 0 := by
        intro k
        have h1 : vdot v ((Q k.succ).mulVec v) = vdot ((Q 0).mulVec v) ((Q k.succ).mulVec v) := by
          rw [hv.2]
        rw [vdot_mulVec_symm (q1 0), Matrix.mulVec_mulVec, q3 0 k.succ (Fin.succ_ne_zero k).symm,
          Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv.2, vdot_neg_right] at h1
        linarith
      have hstep : ∀ s : Fin 10,
          vdot (v + w') ((Q s).mulVec (v + w')) ^ 2 + vdot (v - w') ((Q s).mulVec (v - w')) ^ 2 =
          2 * vdot v ((Q s).mulVec v) ^ 2 + 2 * vdot w' ((Q s).mulVec w') ^ 2 +
          4 * (vdot v ((Q s).mulVec v) * vdot w' ((Q s).mulVec w')) +
          8 * vdot w' ((Q s).mulVec v) ^ 2 := by
        intro s
        have ha : vdot (v + w') ((Q s).mulVec (v + w')) =
            vdot v ((Q s).mulVec v) + 2 * vdot w' ((Q s).mulVec v) + vdot w' ((Q s).mulVec w') := by
          simp only [Matrix.mulVec_add, vdot_add_left, vdot_add_right]
          have hs : vdot v ((Q s).mulVec w') = vdot w' ((Q s).mulVec v) := by
            rw [← vdot_mulVec_symm (q1 s), vdot_comm]
          rw [hs]; ring
        have hb : vdot (v - w') ((Q s).mulVec (v - w')) =
            vdot v ((Q s).mulVec v) - 2 * vdot w' ((Q s).mulVec v) + vdot w' ((Q s).mulVec w') := by
          simp only [Matrix.mulVec_sub, vdot_sub_left, vdot_sub_right]
          have hs : vdot v ((Q s).mulVec w') = vdot w' ((Q s).mulVec v) := by
            rw [← vdot_mulVec_symm (q1 s), vdot_comm]
          rw [hs]; ring
        rw [ha, hb]; ring
      have hsum_add : (∑ s, vdot (v + w') ((Q s).mulVec (v + w')) ^ 2) +
          (∑ s, vdot (v - w') ((Q s).mulVec (v - w')) ^ 2) =
          2 * (∑ s, vdot v ((Q s).mulVec v) ^ 2) + 2 * (∑ s, vdot w' ((Q s).mulVec w') ^ 2) +
          4 * (∑ s, vdot v ((Q s).mulVec v) * vdot w' ((Q s).mulVec w')) +
          8 * (∑ s, vdot w' ((Q s).mulVec v) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcross_sum : ∑ s : Fin 10, vdot v ((Q s).mulVec v) * vdot w' ((Q s).mulVec w') =
          vdot v v * (vdot wp wp - vdot wm wm) := by
        rw [Fin.sum_univ_succ, hv.2, hQ0w']
        have hzero : ∑ k : Fin 9, vdot v ((Q k.succ).mulVec v) * vdot w' ((Q k.succ).mulVec w') = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hQv k, zero_mul]
        rw [hzero, add_zero]
      have hsq_sum : ∑ s : Fin 10, vdot w' ((Q s).mulVec v) ^ 2 =
          ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) wm ^ 2 := by
        rw [Fin.sum_univ_succ, hv.2, vdot_comm w' v, hvw', zero_pow (by decide), zero_add]
        exact Finset.sum_congr rfl fun k _ => by rw [hQkv_eq k]
      have hnorm_pos : vdot (v + w') (v + w') = vdot v v + vdot w' w' := by
        simp only [vdot_add_left, vdot_add_right, vdot_comm w' v, hvw']; ring
      have hnorm_neg : vdot (v - w') (v - w') = vdot v v + vdot w' w' := by
        simp only [vdot_sub_left, vdot_sub_right, vdot_comm w' v, hvw']; ring
      rw [hnorm_pos] at hpos
      rw [hnorm_neg] at hneg
      rw [← hpm_eq]
      change ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) wm ^ 2 = vdot v v * vdot wm wm
      rw [hcross_sum, hsq_sum, hpos, hneg, hvL, hwL, hnorm_w'] at hsum_add
      have hlin : (vdot v v + (vdot wp wp + vdot wm wm)) ^ 2 +
          (vdot v v + (vdot wp wp + vdot wm wm)) ^ 2 -
          (2 * vdot v v ^ 2 + 2 * (vdot wp wp + vdot wm wm) ^ 2 +
            4 * (vdot v v * (vdot wp wp - vdot wm wm))) =
          8 * (vdot v v * vdot wm wm) := by ring
      linarith [hsum_add, hlin]
  -- Check ker πm ≃ Lp -> finrank Lp + finrank (range πm) = 16
  have hker_eq : Module.finrank ℝ (LinearMap.ker πm) = Module.finrank ℝ Lp := by
    refine LinearEquiv.finrank_eq
      { toFun := fun z => ⟨z.1.1, z.1.2, by
          have h0 : (1 / 2 : ℝ) • (z.1.1 - (Q 0).mulVec z.1.1) = 0 := z.2
          have hsub : z.1.1 - (Q 0).mulVec z.1.1 = 0 :=
            (smul_eq_zero.1 h0).resolve_left (by norm_num)
          exact (sub_eq_zero.1 hsub).symm⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          show (1 / 2 : ℝ) • (z.1 - (Q 0).mulVec z.1) = 0
          rw [z.2.2, sub_self, smul_zero]⟩
        left_inv := fun z => by ext; rfl
        right_inv := fun z => by ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hdim_sum : Module.finrank ℝ (LinearMap.range πm) + Module.finrank ℝ Lp = 16 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πm
    rw [hker_eq, finrank_Lsub] at hrn
    exact hrn
  refine ⟨O, hO1, hO2, ?_⟩
  by_cases hWm0 : Module.finrank ℝ (LinearMap.range πm) = 0
  · left
    have hbot : LinearMap.range πm = ⊥ := Submodule.finrank_eq_zero.1 hWm0
    intro z hz
    have hmem : πm ⟨z, hz⟩ ∈ LinearMap.range πm := ⟨⟨z, hz⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hsub : z - (Q 0).mulVec z = 0 := (smul_eq_zero.1 hmem).resolve_left (by norm_num)
    exact (sub_eq_zero.1 hsub).symm
  · right
    -- Both finrank (range πm) <= 9 and finrank Lp <= 9 by Bessel span!
    have hWm_le9 : Module.finrank ℝ (LinearMap.range πm) ≤ 9 := by
      let phi : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 32 → ℝ) :=
        { toFun := fun c => ∑ k : Fin 9, c k • (Q k.succ).mulVec v0
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
      have hsub : LinearMap.range πm ≤ LinearMap.range phi := by
        intro w_ hw_
        have hb : vdot v0 v0 • w_ =
            ∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ • (Q k.succ).mulVec v0 := by
          apply sub_eq_zero.1; apply vdot_self_eq_zero
          have horth : ∀ k l : Fin 9,
              vdot ((Q k.succ).mulVec v0) ((Q l.succ).mulVec v0) = if k = l then vdot v0 v0 else 0 := by
            intro k l
            rw [vdot_mulVec_symm (q1 _), Matrix.mulVec_mulVec]
            split_ifs with hkl
            · rw [hkl, q2 _, Matrix.one_mulVec]
            · have hsk : (Q k.succ * Q l.succ).transpose = -(Q k.succ * Q l.succ) := by
                rw [Matrix.transpose_mul, q1, q1, q3 l.succ k.succ (Fin.succ_injective _ |>.ne (Ne.symm hkl))]
              have h := vdot_mulVec_skew hsk v0 v0; rw [vdot_comm] at h; linarith
          have hcross : vdot w_ (∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ • (Q k.succ).mulVec v0) =
              ∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ ^ 2 := by
            rw [vdot_sum_right]
            exact Finset.sum_congr rfl fun k _ => by rw [vdot_smul_right, vdot_comm w_, sq]
          have hsqsum : vdot (∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ • (Q k.succ).mulVec v0)
              (∑ l : Fin 9, vdot ((Q l.succ).mulVec v0) w_ • (Q l.succ).mulVec v0) =
              vdot v0 v0 * ∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ ^ 2 := by
            rw [vdot_sum_left]
            simp_rw [vdot_smul_left, vdot_sum_right, vdot_smul_right, horth, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp; ring
            · intro l _ hlk; rw [if_neg (Ne.symm hlk), mul_zero, mul_zero]
            · simp
          have hbn := hbeta_norm v0 ⟨hv0L, hQ0v0⟩ w_ hw_
          simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right,
            vdot_comm (∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_ • (Q k.succ).mulVec v0) w_,
            hcross, hsqsum, hbn]
          ring
        rw [hv0_norm, one_smul] at hb
        exact ⟨fun k => vdot ((Q k.succ).mulVec v0) w_, hb.symm⟩
      exact le_trans (Submodule.finrank_mono hsub)
        (le_trans (LinearMap.finrank_range_le phi) (by rw [Module.finrank_fin_fun]))
    have hLp_le9 : Module.finrank ℝ Lp ≤ 9 := by
      have hw0_ex : ∃ w0 ∈ LinearMap.range πm, w0 ≠ 0 := by
        by_contra h
        have h0 : ∀ x ∈ LinearMap.range πm, x = 0 := fun x hx => by by_contra hx0; exact h ⟨x, hx, hx0⟩
        have hbot : LinearMap.range πm = ⊥ := (Submodule.eq_bot_iff _).2 h0
        rw [hbot, finrank_bot] at hWm0; exact hWm0 rfl
      obtain ⟨w0, hw0m, hw0ne⟩ := hw0_ex
      have hnw0 : vdot w0 w0 ≠ 0 := fun h => hw0ne (vdot_self_eq_zero h)
      let psi : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 32 → ℝ) :=
        { toFun := fun c => ∑ k : Fin 9, c k • (Q k.succ).mulVec w0
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
      have hsub : Lp ≤ LinearMap.range psi := by
        intro v hv
        have hb : vdot w0 w0 • v =
            ∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v • (Q k.succ).mulVec w0 := by
          apply sub_eq_zero.1; apply vdot_self_eq_zero
          have horth : ∀ k l : Fin 9,
              vdot ((Q k.succ).mulVec w0) ((Q l.succ).mulVec w0) = if k = l then vdot w0 w0 else 0 := by
            intro k l
            rw [vdot_mulVec_symm (q1 _), Matrix.mulVec_mulVec]
            split_ifs with hkl
            · rw [hkl, q2 _, Matrix.one_mulVec]
            · have hsk : (Q k.succ * Q l.succ).transpose = -(Q k.succ * Q l.succ) := by
                rw [Matrix.transpose_mul, q1, q1, q3 l.succ k.succ (Fin.succ_injective _ |>.ne (Ne.symm hkl))]
              have h := vdot_mulVec_skew hsk w0 w0; rw [vdot_comm] at h; linarith
          have hcross : vdot v (∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v • (Q k.succ).mulVec w0) =
              ∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v ^ 2 := by
            rw [vdot_sum_right]
            exact Finset.sum_congr rfl fun k _ => by rw [vdot_smul_right, vdot_comm v, sq]
          have hsqsum : vdot (∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v • (Q k.succ).mulVec w0)
              (∑ l : Fin 9, vdot ((Q l.succ).mulVec w0) v • (Q l.succ).mulVec w0) =
              vdot w0 w0 * ∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v ^ 2 := by
            rw [vdot_sum_left]
            simp_rw [vdot_smul_left, vdot_sum_right, vdot_smul_right, horth, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp; ring
            · intro l _ hlk; rw [if_neg (Ne.symm hlk), mul_zero, mul_zero]
            · simp
          have hbn : ∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v ^ 2 = vdot v v * vdot w0 w0 := by
            have := hbeta_norm v hv w0 hw0m
            rw [← this]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1; rw [vdot_mulVec_symm (q1 _), vdot_comm]
          simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right,
            vdot_comm (∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v • (Q k.succ).mulVec w0) v,
            hcross, hsqsum, hbn]
          ring
        refine ⟨fun k => (vdot w0 w0)⁻¹ * vdot ((Q k.succ).mulVec w0) v, ?_⟩
        show ∑ k : Fin 9, ((vdot w0 w0)⁻¹ * vdot ((Q k.succ).mulVec w0) v) • (Q k.succ).mulVec w0 = v
        have : ∑ k : Fin 9, ((vdot w0 w0)⁻¹ * vdot ((Q k.succ).mulVec w0) v) • (Q k.succ).mulVec w0 =
            (vdot w0 w0)⁻¹ • ∑ k : Fin 9, vdot ((Q k.succ).mulVec w0) v • (Q k.succ).mulVec w0 := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]
        rw [this, ← hb, smul_smul, inv_mul_cancel₀ hnw0, one_smul]
      exact le_trans (Submodule.finrank_mono hsub)
        (le_trans (LinearMap.finrank_range_le psi) (by rw [Module.finrank_fin_fun]))
    -- Exclude finrank (range πm) = 9 and finrank Lp = 9 via no_norm_bilinear_2_9!
    have hWm_ne9 : Module.finrank ℝ (LinearMap.range πm) ≠ 9 := by
      intro h9
      exact no_norm_bilinear_2_9 Lp (LinearMap.range πm) (by omega) h9
        (fun u v k => vdot ((Q k.succ).mulVec u) v)
        (fun u1 u2 v => by funext k; simp [Matrix.mulVec_add, vdot_add_left])
        (fun c u v => by funext k; simp [Matrix.mulVec_smul, vdot_smul_left])
        (fun u v1 v2 => by funext k; simp [vdot_add_right])
        (fun c u v => by funext k; simp [vdot_smul_right])
        (fun u hu v hv => by simpa [vdot, sq] using hbeta_norm u hu v hv)
    have hLp_ne9 : Module.finrank ℝ Lp ≠ 9 := by
      intro h9
      exact no_norm_bilinear_2_9 (LinearMap.range πm) Lp (by omega) h9
        (fun u v k => vdot ((Q k.succ).mulVec v) u)
        (fun u1 u2 v => by funext k; simp [vdot_add_right])
        (fun c u v => by funext k; simp [vdot_smul_right])
        (fun u v1 v2 => by funext k; simp [Matrix.mulVec_add, vdot_add_left])
        (fun c u v => by funext k; simp [Matrix.mulVec_smul, vdot_smul_left])
        (fun u hu v hv => by
          have := hbeta_norm v hv u hu
          simpa [vdot, sq, mul_comm] using this)
    have hLp8 : Module.finrank ℝ Lp = 8 := by omega
    have hWm8 : Module.finrank ℝ (LinearMap.range πm) = 8 := by omega
    exact ⟨hLp8, hWm8, hbeta_norm⟩




lemma Kform_zero_right (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x : Fin 16 → ℝ) :
    Kform R x 0 = 0 := by
  simp [Kform]

lemma vdot_left16_of_mem_Lsub {z : Fin 32 → ℝ} (hz : z ∈ Lsub) :
    vdot (left16 z) (left16 z) = vdot z z := by
  conv_rhs => rw [eq_join_of_mem_Lsub hz, vdot_join, vdot_zero_left, add_zero]

lemma orth_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A * A.transpose = 1) :
    A.transpose * A = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 fun h0 => by
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hinv : A.transpose = A⁻¹ := by
    rw [← Matrix.one_mul A.transpose, ← Matrix.nonsing_inv_mul A hdet, Matrix.mul_assoc, h,
      Matrix.mul_one]
  rw [hinv, Matrix.nonsing_inv_mul A hdet]

lemma blockA_one : blockA (1 : Matrix (Fin 32) (Fin 32) ℝ) = 1 := by
  ext i j; simp [blockA, Matrix.one_apply, Fin.ext_iff]

lemma blockB_one : blockB (1 : Matrix (Fin 32) (Fin 32) ℝ) = 0 := by
  ext i j; simp [blockB, Matrix.one_apply, Fin.ext_iff]; omega

lemma exists_smul_of_two_linear {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f g : V →ₗ[ℝ] W) (hg : Function.Injective g)
    (h : ∀ v : V, ∃ c : ℝ, f v = c • g v) :
    ∃ c : ℝ, ∀ v : V, f v = c • g v := by
  let e : V ≃ₗ[ℝ] LinearMap.range g := LinearEquiv.ofInjective g hg
  let f' : V →ₗ[ℝ] LinearMap.range g :=
    LinearMap.codRestrict (LinearMap.range g) f fun v => by
      obtain ⟨c, hc⟩ := h v
      exact ⟨c • v, by rw [map_smul, hc]⟩
  let hEnd : V →ₗ[ℝ] V := e.symm.toLinearMap.comp f'
  have hh : ∀ v : V, ∃ c : ℝ, hEnd v = c • v := by
    intro v
    obtain ⟨c, hc⟩ := h v
    refine ⟨c, ?_⟩
    apply hg
    have h1 : g (hEnd v) = f v := by
      change (e (e.symm (f' v))).1 = f v
      rw [e.apply_symm_apply]; rfl
    rw [h1, map_smul, hc]
  obtain ⟨c, hc⟩ := exists_smul_of_forall_exists_smul hEnd hh
  refine ⟨c, fun v => ?_⟩
  have h1 : g (hEnd v) = f v := by
    change (e (e.symm (f' v))).1 = f v
    rw [e.apply_symm_apply]; rfl
  rw [← h1, hc v, map_smul]

-- === 8. Finishing from (S_0..S_8, Q16) ===

def H2Conclusion (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) : Prop :=
  (∃ J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ,
    (∀ s, (J s).transpose = -J s) ∧
    (∀ s, J s * J s = -1) ∧
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
    ∀ i j k l, R i j k l =
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
      1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
  (∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ,
    (∀ s, (S s).transpose = S s) ∧
    (∀ s, S s * S s = 1) ∧
    (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
    ∀ i j k l, R i j k l =
      2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
      1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))

lemma finish_of_S9_Q {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (Q : Matrix (Fin 16) (Fin 16) ℝ) (hQ1 : Q.transpose * Q = 1) (hQ2 : Q * Q.transpose = 1)
    (hK : ∀ x y : Fin 16 → ℝ,
      Kform R x y = vdot x x * vdot y y - ∑ s, vdot ((S s).mulVec x) (Q.mulVec y) ^ 2) :
    H2Conclusion R := by
  have hsum : ∀ x : Fin 16 → ℝ, ∑ s, vdot ((S s).mulVec x) (Q.mulVec x) ^ 2 = vdot x x ^ 2 := by
    intro x
    have h0 := hK x x
    rw [Kform_diag h1 x] at h0
    nlinarith
  rcases classify_Q_for_S9 S hS1 hS2 hS3 Q hQ1 hQ2 hsum with (hQpm | ⟨u, hu1, hQu⟩)
  · right
    refine ⟨S, hS1, hS2, hS3, R_eq_right_of_Kform h1 h2 h3 S hS1 ?_ ?_⟩
    · intro x
      have hx := hsum x
      rcases hQpm with rfl | rfl
      · simpa [Matrix.one_mulVec, vdot_comm] using hx
      · simpa [Matrix.neg_mulVec, vdot_neg_right, vdot_comm] using hx
    · intro x y
      rw [hK x y]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases hQpm with rfl | rfl
      · simp [Matrix.one_mulVec, vdot_comm]
      · simp [Matrix.neg_mulVec, vdot_neg_right, vdot_comm]
  · left
    obtain ⟨O9, hO9_1, hO9_2, hO9_row⟩ := exists_orth_first_row 0 hu1
    let S' : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := rotClifford O9 S
    have hS'1 : ∀ s, (S' s).transpose = S' s := rotClifford_symm O9 S hS1
    have hS'2 : ∀ s, S' s * S' s = 1 := rotClifford_sq hO9_1 S hS2 hS3
    have hS'3 : ∀ s t, s ≠ t → S' s * S' t = -(S' t * S' s) :=
      fun _ _ hst => rotClifford_anti hO9_1 S hS2 hS3 hst
    have hS'0 : S' 0 = Q := by
      rw [hQu]; simp only [S', rotClifford, hO9_row]
    have hS'sum : ∀ x y : Fin 16 → ℝ,
        ∑ s, vdot ((S' s).mulVec x) (Q.mulVec y) ^ 2 =
          ∑ s, vdot ((S s).mulVec x) (Q.mulVec y) ^ 2 := by
      intro x y
      have h1' : ∀ s, vdot ((S' s).mulVec x) (Q.mulVec y) =
          ∑ t, O9 s t * vdot ((S t).mulVec x) (Q.mulVec y) := by
        intro s
        simp only [S', rotClifford, Matrix.sum_mulVec, Matrix.smul_mulVec, vdot_sum_left,
          vdot_smul_left]
      simp_rw [h1']
      let w : Fin 9 → ℝ := fun t => vdot ((S t).mulVec x) (Q.mulVec y)
      simpa [vdot, Matrix.mulVec, dotProduct, sq, w] using vdot_mulVec_orth hO9_2 w w
    let J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ := fun k => S' k.succ * S' 0
    have hJsk : ∀ k, (J k).transpose = -J k := by
      intro k
      simp only [J, Matrix.transpose_mul, hS'1, hS'3 0 k.succ (Fin.succ_ne_zero k).symm]
    have hJsq : ∀ k, J k * J k = -1 := by
      intro k
      calc J k * J k = S' k.succ * (S' 0 * S' k.succ) * S' 0 := by simp [J, Matrix.mul_assoc]
        _ = S' k.succ * (-(S' k.succ * S' 0)) * S' 0 := by
            rw [hS'3 0 k.succ (Fin.succ_ne_zero k).symm]
        _ = -((S' k.succ * S' k.succ) * (S' 0 * S' 0)) := by simp [Matrix.mul_assoc]
        _ = -1 := by rw [hS'2, hS'2, mul_one]
    have hJanti : ∀ k l, k ≠ l → J k * J l = -(J l * J k) := by
      intro k l hkl
      have hne : k.succ ≠ l.succ := fun h => hkl (Fin.succ_injective _ h)
      have h1' : J k * J l = -(S' k.succ * S' l.succ) := by
        calc J k * J l = S' k.succ * (S' 0 * S' l.succ) * S' 0 := by simp [J, Matrix.mul_assoc]
          _ = S' k.succ * (-(S' l.succ * S' 0)) * S' 0 := by
              rw [hS'3 0 l.succ (Fin.succ_ne_zero l).symm]
          _ = -(S' k.succ * S' l.succ * (S' 0 * S' 0)) := by simp [Matrix.mul_assoc]
          _ = -(S' k.succ * S' l.succ) := by rw [hS'2, mul_one]
      have h2' : J l * J k = -(S' l.succ * S' k.succ) := by
        calc J l * J k = S' l.succ * (S' 0 * S' k.succ) * S' 0 := by simp [J, Matrix.mul_assoc]
          _ = S' l.succ * (-(S' k.succ * S' 0)) * S' 0 := by
              rw [hS'3 0 k.succ (Fin.succ_ne_zero k).symm]
          _ = -(S' l.succ * S' k.succ * (S' 0 * S' 0)) := by simp [Matrix.mul_assoc]
          _ = -(S' l.succ * S' k.succ) := by rw [hS'2, mul_one]
      rw [h1', h2', hS'3 k.succ l.succ hne, neg_neg]
    refine ⟨J, hJsk, hJsq, hJanti, R_eq_left_of_Kform h1 h2 h3 J hJsk ?_⟩
    intro x y
    rw [hK x y, ← hS'sum x y, Fin.sum_univ_succ]
    have h0term : vdot ((S' 0).mulVec x) (Q.mulVec y) ^ 2 = vdot x y ^ 2 := by
      rw [hS'0, vdot_mulVec_orth hQ1 x y]
    have htail : ∀ k : Fin 8,
        vdot ((S' k.succ).mulVec x) (Q.mulVec y) ^ 2 = vdot y ((J k).mulVec x) ^ 2 := by
      intro k
      have hstep : vdot ((S' k.succ).mulVec x) (Q.mulVec y) = -vdot y ((J k).mulVec x) := by
        rw [← hS'0, ← vdot_mulVec_symm (hS'1 0), Matrix.mulVec_mulVec,
          hS'3 0 k.succ (Fin.succ_ne_zero k).symm, Matrix.neg_mulVec, vdot_neg_left, vdot_comm]
      rw [hstep, neg_sq]
    rw [h0term]; simp_rw [htail]; ring

-- === 9. Block orthogonal helpers and d = 8 extraction ===

def extendOrth9 (O9 : Matrix (Fin 9) (Fin 9) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun a b =>
    if ha : a = 0 then (if b = 0 then 1 else 0)
    else if hb : b = 0 then 0
    else O9 (a.pred ha) (b.pred hb)

lemma extendOrth9_orth {O9 : Matrix (Fin 9) (Fin 9) ℝ}
    (h1 : O9 * O9.transpose = 1) (h2 : O9.transpose * O9 = 1) :
    extendOrth9 O9 * (extendOrth9 O9).transpose = 1 ∧
      (extendOrth9 O9).transpose * extendOrth9 O9 = 1 := by
  constructor
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp [extendOrth9]
      · simp [extendOrth9, (Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp [extendOrth9, Fin.succ_ne_zero]
      · have hij := congrFun (congrFun h1 i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
        simp only [extendOrth9, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceDIte,
          Fin.pred_succ, mul_zero, zero_add]
        rw [hij]; simp [Fin.succ_inj]
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp [extendOrth9]
      · simp [extendOrth9, (Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j => ?_) b
      · simp [extendOrth9, Fin.succ_ne_zero]
      · have hij := congrFun (congrFun h2 i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
        simp only [extendOrth9, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceDIte, ite_false,
          Fin.pred_succ]
        rw [mul_zero, zero_add, hij]; simp [Fin.succ_inj]

lemma rotClifford_extendOrth9_zero (O9 : Matrix (Fin 9) (Fin 9) ℝ)
    (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ) :
    rotClifford (extendOrth9 O9) Q 0 = Q 0 := by
  simp only [rotClifford, Fin.sum_univ_succ, extendOrth9, Matrix.of_apply, ↓reduceDIte,
    ite_true, one_smul, Fin.succ_ne_zero, ite_false, zero_smul, Finset.sum_const_zero, add_zero]

lemma rotClifford_extendOrth9_succ (O9 : Matrix (Fin 9) (Fin 9) ℝ)
    (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ) (k : Fin 9) :
    rotClifford (extendOrth9 O9) Q k.succ = ∑ l : Fin 9, O9 k l • Q l.succ := by
  simp only [rotClifford, Fin.sum_univ_succ, extendOrth9, Matrix.of_apply, Fin.succ_ne_zero,
    ↓reduceDIte, zero_smul, zero_add, Fin.pred_succ]

lemma d8_universal_normal (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (Lp : Submodule ℝ (Fin 32 → ℝ)) (Wm : Submodule ℝ (Fin 32 → ℝ))
    (hLp8 : Module.finrank ℝ Lp = 8) (hWm8 : Module.finrank ℝ Wm = 8)
    (hbeta : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_) :
    ∃ (O9 : Matrix (Fin 9) (Fin 9) ℝ),
      O9 * O9.transpose = 1 ∧ O9.transpose * O9 = 1 ∧
      ∀ v ∈ Lp, ∀ w_ ∈ Wm, vdot ((rotClifford (extendOrth9 O9) Q 1).mulVec v) w_ = 0 := by
  have hv0_ex : ∃ v0 ∈ Lp, v0 ≠ 0 := by
    by_contra h
    have h0 : ∀ v ∈ Lp, v = 0 := fun v hv => by by_contra hv0; exact h ⟨v, hv, hv0⟩
    have hbot : Lp = ⊥ := (Submodule.eq_bot_iff Lp).2 h0
    rw [hbot, finrank_bot] at hLp8; omega
  obtain ⟨v0', hv0'Lp, hv0'0⟩ := hv0_ex
  have hnv0' : 0 < vdot v0' v0' :=
    lt_of_le_of_ne (vdot_self_nonneg _) (fun h => hv0'0 (vdot_self_eq_zero h.symm))
  let v0 : Fin 32 → ℝ := (1 / Real.sqrt (vdot v0' v0')) • v0'
  have hv0Lp : v0 ∈ Lp := Lp.smul_mem _ hv0'Lp
  have hv0_norm : vdot v0 v0 = 1 := by
    simp only [v0, vdot_smul_left, vdot_smul_right]
    have hsqne : Real.sqrt (vdot v0' v0') ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnv0')
    field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hnv0')]
  let f0 : Wm →ₗ[ℝ] (Fin 9 → ℝ) :=
    { toFun := fun w_ k => vdot ((Q k.succ).mulVec v0) w_.1
      map_add' := fun a b => by funext k; simp [vdot_add_right]
      map_smul' := fun c a => by funext k; simp [vdot_smul_right] }
  have hf0_inj : Function.Injective f0 := by
    rw [injective_iff_map_eq_zero]
    intro w_ hw_
    have h0 : ∑ k : Fin 9, vdot ((Q k.succ).mulVec v0) w_.1 ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := congrFun hw_ k
      change vdot ((Q k.succ).mulVec v0) w_.1 = 0 at hk
      rw [hk, zero_pow (by decide)]
    rw [hbeta v0 hv0Lp w_.1 w_.2, hv0_norm, one_mul] at h0
    exact Subtype.ext (vdot_self_eq_zero h0)
  have hIm_dim : Module.finrank ℝ (LinearMap.range f0) = 8 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f0
    rw [LinearMap.ker_eq_bot.2 hf0_inj, finrank_bot, add_zero, hWm8] at hrn
    exact hrn
  let Im0 : Submodule ℝ (Fin 9 → ℝ) := LinearMap.range f0
  let Im0perp : Submodule ℝ (Fin 9 → ℝ) :=
    { carrier := { u | u ∈ (⊤ : Submodule ℝ (Fin 9 → ℝ)) ∧ ∀ x ∈ Im0, vdot u x = 0 }
      add_mem' := fun {a b} ha hb => ⟨trivial, fun x hx => by
        rw [vdot_add_left, ha.2 x hx, hb.2 x hx, add_zero]⟩
      zero_mem' := ⟨trivial, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c {a} ha => ⟨trivial, fun x hx => by
        rw [vdot_smul_left, ha.2 x hx, mul_zero]⟩ }
  have hadd := sub_ortho_finrank_add (⊤ : Submodule ℝ (Fin 9 → ℝ)) Im0 le_top
  change Module.finrank ℝ Im0 + Module.finrank ℝ Im0perp =
    Module.finrank ℝ (⊤ : Submodule ℝ (Fin 9 → ℝ)) at hadd
  have hperp_dim : Module.finrank ℝ Im0perp = 1 := by
    rw [hIm_dim, finrank_top, Module.finrank_fin_fun] at hadd; omega
  have hu9_ex : ∃ u9 ∈ Im0perp, u9 ≠ 0 := by
    by_contra h
    have h0 : ∀ u ∈ Im0perp, u = 0 := fun u hu => by by_contra hu0; exact h ⟨u, hu, hu0⟩
    have hbot : Im0perp = ⊥ := (Submodule.eq_bot_iff Im0perp).2 h0
    rw [hbot, finrank_bot] at hperp_dim; omega
  obtain ⟨u9', hu9'p, hu9'0⟩ := hu9_ex
  have hnu9' : 0 < vdot u9' u9' :=
    lt_of_le_of_ne (vdot_self_nonneg _) (fun h => hu9'0 (vdot_self_eq_zero h.symm))
  let u9 : Fin 9 → ℝ := (1 / Real.sqrt (vdot u9' u9')) • u9'
  have hu9p : u9 ∈ Im0perp := Im0perp.smul_mem _ hu9'p
  have hu9_norm : vdot u9 u9 = 1 := by
    simp only [u9, vdot_smul_left, vdot_smul_right]
    have hsqne : Real.sqrt (vdot u9' u9') ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnu9')
    field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hnu9')]
  obtain ⟨O9, hO9_1, hO9_2, hO9_row⟩ := exists_orth_first_row 0 hu9_norm
  refine ⟨O9, hO9_1, hO9_2, ?_⟩
  let R' := rotClifford (extendOrth9 O9) Q
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hR'1 : ∀ w_ ∈ Wm, vdot ((R' 1).mulVec v0) w_ = 0 := by
    intro w_ hw_
    have h1 : R' 1 = ∑ l : Fin 9, u9 l • Q l.succ := by
      change rotClifford (extendOrth9 O9) Q (0 : Fin 9).succ = _
      rw [rotClifford_extendOrth9_succ]
      exact Finset.sum_congr rfl fun l _ => by rw [hO9_row l]
    rw [h1, Matrix.sum_mulVec, vdot_sum_left]
    simp_rw [Matrix.smul_mulVec, vdot_smul_left]
    exact hu9p.2 (f0 ⟨w_, hw_⟩) ⟨⟨w_, hw_⟩, rfl⟩
  have hbetaR : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_ := by
    intro v hv w_ hw_
    have hrow : ∀ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ =
        ∑ l : Fin 9, O9 k l * vdot ((Q l.succ).mulVec v) w_ := by
      intro k
      rw [show R' k.succ = ∑ l : Fin 9, O9 k l • Q l.succ from rotClifford_extendOrth9_succ O9 Q k,
        Matrix.sum_mulVec, vdot_sum_left]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.smul_mulVec, vdot_smul_left]
    simp_rw [hrow]
    let vec : Fin 9 → ℝ := fun l => vdot ((Q l.succ).mulVec v) w_
    have horth : vdot (O9.mulVec vec) (O9.mulVec vec) = vdot vec vec := vdot_mulVec_orth hO9_2 vec vec
    have hvec : vdot vec vec = vdot v v * vdot w_ w_ := by
      simpa [vdot, sq, vec] using hbeta v hv w_ hw_
    simpa [vdot, Matrix.mulVec, dotProduct, sq, vec] using horth.trans hvec
  let Phi : Wm →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun w_ j => vdot ((R' j.succ.succ).mulVec v0) w_.1
      map_add' := fun a b => by funext j; simp [vdot_add_right]
      map_smul' := fun c a => by funext j; simp [vdot_smul_right] }
  have hPhi_norm : ∀ w_ : Wm, vdot (Phi w_) (Phi w_) = vdot w_.1 w_.1 := by
    intro w_
    have hb := hbetaR v0 hv0Lp w_.1 w_.2
    rw [Fin.sum_univ_succ, h10, hR'1 w_.1 w_.2, zero_pow (by decide), zero_add, hv0_norm, one_mul] at hb
    simpa [vdot, sq, Phi] using hb
  have hPhi_inj : Function.Injective Phi := by
    rw [injective_iff_map_eq_zero]
    intro w_ hw_
    have h0 : vdot w_.1 w_.1 = 0 := by rw [← hPhi_norm w_, hw_, vdot_zero_left]
    exact Subtype.ext (vdot_self_eq_zero h0)
  have hPhi_bij : Function.Bijective Phi := by
    refine ⟨hPhi_inj, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Phi
    rw [LinearMap.ker_eq_bot.2 hPhi_inj, finrank_bot, add_zero, hWm8] at hrn
    rw [hrn, Module.finrank_fin_fun]
  let ePhi : Wm ≃ₗ[ℝ] (Fin 8 → ℝ) := LinearEquiv.ofBijective Phi hPhi_bij
  have horth_case : ∀ v ∈ Lp, vdot v v0 = 0 → vdot v v = 1 →
      ∀ w_ ∈ Wm, vdot ((R' 1).mulVec v) w_ = 0 := by
    intro v hv hvv0 hvv1
    let gL : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
      { toFun := fun x j => vdot ((R' j.succ.succ).mulVec v) (ePhi.symm x).1
        map_add' := fun a b => by funext j; simp [vdot_add_right]
        map_smul' := fun c a => by funext j; simp [vdot_smul_right] }
    let aL : (Fin 8 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => vdot ((R' 1).mulVec v) (ePhi.symm x).1
        map_add' := fun a b => by simp [vdot_add_right]
        map_smul' := fun c a => by simp [vdot_smul_right] }
    let T : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => gL (Pi.single j 1) i
    let a : Fin 8 → ℝ := fun j => aL (Pi.single j 1)
    have hTmv : ∀ x, T.mulVec x = gL x := by
      intro x
      have hx : x = ∑ j : Fin 8, x j • Pi.single j (1 : ℝ) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      funext i
      simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hamv : ∀ x, vdot a x = aL x := by
      intro x
      have hx : x = ∑ j : Fin 8, x j • Pi.single j (1 : ℝ) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp only [vdot, a, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hTnorm : ∀ x, vdot (T.mulVec x) (T.mulVec x) + vdot a x ^ 2 = vdot x x := by
      intro x
      rw [hTmv x, hamv x]
      set w_ := ePhi.symm x
      have hw_norm : vdot w_.1 w_.1 = vdot x x := by
        rw [← hPhi_norm w_]
        change vdot (ePhi w_) (ePhi w_) = vdot x x
        rw [ePhi.apply_symm_apply]
      have hb := hbetaR v hv w_.1 w_.2
      rw [Fin.sum_univ_succ, h10, hvv1, one_mul, hw_norm] at hb
      have h1 : vdot (gL x) (gL x) = ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec v) w_.1 ^ 2 := by
        simp [vdot, sq, gL, w_]
      rw [h1]; change _ + vdot ((R' 1).mulVec v) w_.1 ^ 2 = _; linarith
    have hTorth : ∀ x, vdot x (T.mulVec x) = 0 := by
      intro x
      rw [hTmv x]
      set w_ := ePhi.symm x
      have hx_eq : x = Phi w_ := (ePhi.apply_symm_apply x).symm
      have hb_sum := hbetaR (v0 + v) (Lp.add_mem hv0Lp hv) w_.1 w_.2
      have hb_v0 := hbetaR v0 hv0Lp w_.1 w_.2
      have hb_v := hbetaR v hv w_.1 w_.2
      have hnorm_sum : vdot (v0 + v) (v0 + v) = 2 := by
        rw [vdot_add_left, vdot_add_right, vdot_add_right, hv0_norm, hvv1, vdot_comm v0 v, hvv0]
        ring
      rw [hnorm_sum] at hb_sum
      rw [hv0_norm, one_mul] at hb_v0
      rw [hvv1, one_mul] at hb_v
      have hexp : ∑ k : Fin 9, vdot ((R' k.succ).mulVec (v0 + v)) w_.1 ^ 2 =
          (∑ k : Fin 9, vdot ((R' k.succ).mulVec v0) w_.1 ^ 2) +
          (∑ k : Fin 9, vdot ((R' k.succ).mulVec v) w_.1 ^ 2) +
          2 * ∑ k : Fin 9, vdot ((R' k.succ).mulVec v0) w_.1 * vdot ((R' k.succ).mulVec v) w_.1 := by
        simp only [Matrix.mulVec_add, vdot_add_left, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hcross0 : ∑ k : Fin 9, vdot ((R' k.succ).mulVec v0) w_.1 *
          vdot ((R' k.succ).mulVec v) w_.1 = 0 := by linarith
      rw [Fin.sum_univ_succ, h10, hR'1 w_.1 w_.2, zero_mul, zero_add] at hcross0
      have hgx : gL x = fun j => vdot ((R' j.succ.succ).mulVec v) w_.1 := rfl
      rw [hgx, hx_eq]; exact hcross0
    have hTsk : T.transpose = -T := by
      ext i j
      have ev : ∀ p q : Fin 8, vdot (Pi.single p (1 : ℝ)) (T.mulVec (Pi.single q (1 : ℝ))) = T p q := by
        intro p q
        rw [← quad_eq_vdot]
        rw [Finset.sum_eq_single p (fun a' _ ha' => by simp [Pi.single_eq_of_ne ha']) (by simp)]
        rw [Finset.sum_eq_single q (fun b' _ hb' => by simp [Pi.single_eq_of_ne hb']) (by simp)]
        simp
      have h1' := hTorth (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      have h2' := hTorth (Pi.single i (1 : ℝ))
      have h3' := hTorth (Pi.single j (1 : ℝ))
      simp only [Matrix.mulVec_add, vdot_add_left, vdot_add_right, ev] at h1' h2' h3'
      simp only [Matrix.transpose_apply, Matrix.neg_apply]
      linarith
    have ha0 : a = 0 := no_skew_rank1_8 T a hTsk hTnorm
    intro w_ hw_
    have h := hamv (ePhi ⟨w_, hw_⟩)
    rw [ha0, vdot_zero_left] at h
    have he : ePhi.symm (ePhi ⟨w_, hw_⟩) = ⟨w_, hw_⟩ := ePhi.symm_apply_apply _
    change 0 = vdot ((R' 1).mulVec v) (ePhi.symm (ePhi ⟨w_, hw_⟩)).1 at h
    rw [he] at h; exact h.symm
  intro v hv w_ hw_
  let v_perp : Fin 32 → ℝ := v - vdot v v0 • v0
  have hv_perp_Lp : v_perp ∈ Lp := Lp.sub_mem hv (Lp.smul_mem _ hv0Lp)
  have hv_perp_orth : vdot v_perp v0 = 0 := by
    simp only [v_perp, vdot_sub_left, vdot_smul_left, hv0_norm, mul_one, sub_self]
  have hvp0 : vdot ((R' 1).mulVec v_perp) w_ = 0 := by
    by_cases h0 : v_perp = 0
    · rw [h0, Matrix.mulVec_zero, vdot_zero_left]
    · have hnv : 0 < vdot v_perp v_perp :=
        lt_of_le_of_ne (vdot_self_nonneg _) (fun h => h0 (vdot_self_eq_zero h.symm))
      let u := (1 / Real.sqrt (vdot v_perp v_perp)) • v_perp
      have huLp : u ∈ Lp := Lp.smul_mem _ hv_perp_Lp
      have hu_orth : vdot u v0 = 0 := by simp [u, vdot_smul_left, hv_perp_orth]
      have hu_norm : vdot u u = 1 := by
        simp only [u, vdot_smul_left, vdot_smul_right]
        have hsqne : Real.sqrt (vdot v_perp v_perp) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnv)
        field_simp [hsqne]; rw [Real.sq_sqrt (le_of_lt hnv)]
      have hres := horth_case u huLp hu_orth hu_norm w_ hw_
      have hsqne : Real.sqrt (vdot v_perp v_perp) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnv)
      simp only [u, Matrix.mulVec_smul, vdot_smul_left] at hres
      exact (mul_eq_zero.1 hres).resolve_left (one_div_ne_zero hsqne)
  have hv_split : v = vdot v v0 • v0 + v_perp := by simp [v_perp]
  rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_smul, vdot_add_left, vdot_smul_left,
    hR'1 w_ hw_, hvp0, mul_zero, zero_add]

lemma d8_proportional_wp (R' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (r1 : ∀ s, (R' s).transpose = R' s) (r2 : ∀ s, R' s * R' s = 1)
    (r3 : ∀ s t, s ≠ t → R' s * R' t = -(R' t * R' s))
    (hL : ∀ z ∈ Lsub, ∑ s, vdot z ((R' s).mulVec z) ^ 2 = vdot z z ^ 2)
    (Lp : Submodule ℝ (Fin 32 → ℝ))
    (hLp_def : ∀ z, z ∈ Lp ↔ z ∈ Lsub ∧ (R' 0).mulVec z = z)
    (Wm : Submodule ℝ (Fin 32 → ℝ))
    (hWm_def : ∀ z, z ∈ Wm ↔ ∃ y ∈ Lsub, (1 / 2 : ℝ) • (y - (R' 0).mulVec y) = z)
    (hLp8 : Module.finrank ℝ Lp = 8)
    (hbeta : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_)
    (hR'1_zero : ∀ v ∈ Lp, ∀ w_ ∈ Wm, vdot ((R' 1).mulVec v) w_ = 0) :
    ∃ lam : ℝ, ∀ w ∈ Lsub, (∀ v ∈ Lp, vdot w v = 0) →
      (1 / 2 : ℝ) • (w + (R' 0).mulVec w) =
        lam • (R' 1).mulVec ((1 / 2 : ℝ) • (w - (R' 0).mulVec w)) := by
  let M : Submodule ℝ (Fin 32 → ℝ) :=
    { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
      add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
        rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, fun v hv => by
        rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }
  let fp : M →ₗ[ℝ] (Fin 32 → ℝ) :=
    { toFun := fun w => (1 / 2 : ℝ) • (w.1 + (R' 0).mulVec w.1)
      map_add' := fun a b => by
        funext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      map_smul' := fun c a => by
        funext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  let gm : M →ₗ[ℝ] (Fin 32 → ℝ) :=
    { toFun := fun w => (R' 1).mulVec ((1 / 2 : ℝ) • (w.1 - (R' 0).mulVec w.1))
      map_add' := fun a b => by
        rw [← Matrix.mulVec_add]
        congr 1; funext i
        simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      map_smul' := fun c a => by
        rw [← Matrix.mulVec_smul]
        congr 1; funext i
        simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring }
  have hgm_inj : Function.Injective gm := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hwm0 : (1 / 2 : ℝ) • (w.1 - (R' 0).mulVec w.1) = 0 := by
      have h1 : (R' 1).mulVec ((R' 1).mulVec ((1 / 2 : ℝ) • (w.1 - (R' 0).mulVec w.1))) =
          (R' 1).mulVec 0 := congrArg (R' 1).mulVec hw
      rw [Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hsub0 : w.1 - (R' 0).mulVec w.1 = 0 := (smul_eq_zero.1 hwm0).resolve_left (by norm_num)
    have hLp_mem : w.1 ∈ Lp := (hLp_def w.1).2 ⟨w.2.1, (sub_eq_zero.1 hsub0).symm⟩
    exact Subtype.ext (vdot_self_eq_zero (w.2.2 w.1 hLp_mem))
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hprop : ∀ w : M, ∃ c : ℝ, fp w = c • gm w := by
    intro w
    by_cases hw0 : w = 0
    · exact ⟨0, by rw [hw0, map_zero, map_zero, zero_smul]⟩
    · let wp : Fin 32 → ℝ := fp w
      let wm : Fin 32 → ℝ := (1 / 2 : ℝ) • (w.1 - (R' 0).mulVec w.1)
      have hwm_mem : wm ∈ Wm := (hWm_def wm).2 ⟨w.1, w.2.1, rfl⟩
      have hwm_ne0 : wm ≠ 0 := by
        intro h0; apply hw0; apply hgm_inj
        change (R' 1).mulVec wm = gm 0
        rw [h0, Matrix.mulVec_zero, map_zero]
      have hnwm : vdot wm wm ≠ 0 := fun h => hwm_ne0 (vdot_self_eq_zero h)
      have hw_split : w.1 = wp + wm := by
        funext i; simp only [wp, wm, fp, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hR0wp : (R' 0).mulVec wp = wp := by
        simp only [wp, fp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_mulVec, r2 0, Matrix.one_mulVec, add_comm]
      have hR0wm : (R' 0).mulVec wm = -wm := by
        simp only [wm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec]
        funext i; simp; ring
      let psi : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 32 → ℝ) :=
        { toFun := fun c => ∑ j : Fin 8, c j • (R' j.succ.succ).mulVec wm
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
      have horth_j : ∀ j l : Fin 8,
          vdot ((R' j.succ.succ).mulVec wm) ((R' l.succ.succ).mulVec wm) =
            if j = l then vdot wm wm else 0 := by
        intro j l
        rw [vdot_mulVec_symm (r1 _), Matrix.mulVec_mulVec]
        split_ifs with hjl
        · rw [hjl, r2 _, Matrix.one_mulVec]
        · have hne : l.succ.succ ≠ j.succ.succ := fun h =>
            hjl (Fin.succ_injective _ (Fin.succ_injective _ h)).symm
          have hsk : (R' j.succ.succ * R' l.succ.succ).transpose =
              -(R' j.succ.succ * R' l.succ.succ) := by
            rw [Matrix.transpose_mul, r1, r1, r3 _ _ hne]
          have h := vdot_mulVec_skew hsk wm wm; rw [vdot_comm] at h; linarith
      have hLp_le : Lp ≤ LinearMap.range psi := by
        intro v hv
        have hsum8 : ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v ^ 2 =
            vdot v v * vdot wm wm := by
          have hb := hbeta v hv wm hwm_mem
          rw [Fin.sum_univ_succ, h10, hR'1_zero v hv wm hwm_mem, zero_pow (by decide), zero_add] at hb
          rw [← hb]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; rw [vdot_mulVec_symm (r1 _), vdot_comm]
        have hbessel : vdot wm wm • v =
            ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v • (R' j.succ.succ).mulVec wm := by
          apply sub_eq_zero.1; apply vdot_self_eq_zero
          have hcross : vdot v (∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v •
              (R' j.succ.succ).mulVec wm) = ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v ^ 2 := by
            rw [vdot_sum_right]
            exact Finset.sum_congr rfl fun j _ => by rw [vdot_smul_right, vdot_comm v, sq]
          have hsqsum : vdot (∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v •
              (R' j.succ.succ).mulVec wm)
              (∑ l : Fin 8, vdot ((R' l.succ.succ).mulVec wm) v • (R' l.succ.succ).mulVec wm) =
              vdot wm wm * ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v ^ 2 := by
            rw [vdot_sum_left]
            simp_rw [vdot_smul_left, vdot_sum_right, vdot_smul_right, horth_j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp; ring
            · intro l _ hlj; rw [if_neg (Ne.symm hlj), mul_zero, mul_zero]
            · simp
          simp only [vdot_sub_left, vdot_sub_right, vdot_smul_left, vdot_smul_right,
            vdot_comm (∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v •
              (R' j.succ.succ).mulVec wm) v, hcross, hsqsum, hsum8]
          ring
        refine ⟨fun j => (vdot wm wm)⁻¹ * vdot ((R' j.succ.succ).mulVec wm) v, ?_⟩
        show ∑ j : Fin 8, ((vdot wm wm)⁻¹ * vdot ((R' j.succ.succ).mulVec wm) v) •
          (R' j.succ.succ).mulVec wm = v
        have h1 : ∑ j : Fin 8, ((vdot wm wm)⁻¹ * vdot ((R' j.succ.succ).mulVec wm) v) •
            (R' j.succ.succ).mulVec wm =
            (vdot wm wm)⁻¹ • ∑ j : Fin 8, vdot ((R' j.succ.succ).mulVec wm) v •
              (R' j.succ.succ).mulVec wm := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
        rw [h1, ← hbessel, smul_smul, inv_mul_cancel₀ hnwm, one_smul]
      have hLp_eq : Lp = LinearMap.range psi := by
        apply Submodule.eq_of_le_of_finrank_eq hLp_le
        have hle1 : Module.finrank ℝ Lp ≤ Module.finrank ℝ (LinearMap.range psi) :=
          Submodule.finrank_mono hLp_le
        have hle2 : Module.finrank ℝ (LinearMap.range psi) ≤ 8 :=
          le_trans (LinearMap.finrank_range_le psi) (by rw [Module.finrank_fin_fun])
        omega
      have hwp_orth_Lp : ∀ v ∈ Lp, vdot wp v = 0 := by
        intro v hv
        have h1 : vdot w.1 v = 0 := w.2.2 v hv
        have h2 : vdot wm v = 0 := by
          have ha : vdot wm v = vdot wm ((R' 0).mulVec v) := by rw [((hLp_def v).1 hv).2]
          have hb : vdot wm ((R' 0).mulVec v) = -vdot wm v := by
            rw [vdot_comm wm, vdot_mulVec_symm (r1 0), hR0wm, vdot_neg_right, vdot_comm v]
          linarith
        rw [hw_split, vdot_add_left, h2, add_zero] at h1
        exact h1
      have hR_tail_zero : ∀ j : Fin 8, vdot w.1 ((R' j.succ.succ).mulVec w.1) = 0 := by
        intro j
        have hj_in_Lp : (R' j.succ.succ).mulVec wm ∈ Lp := by
          rw [hLp_eq]
          refine ⟨Pi.single j (1 : ℝ), ?_⟩
          show ∑ l : Fin 8, (Pi.single j (1 : ℝ) : Fin 8 → ℝ) l • (R' l.succ.succ).mulVec wm = _
          rw [Finset.sum_eq_single j (fun l _ hlj => by simp [Pi.single_eq_of_ne hlj]) (by simp)]
          simp
        have hwp_j : vdot wp ((R' j.succ.succ).mulVec wm) = 0 := hwp_orth_Lp _ hj_in_Lp
        have hanti : ∀ (s : Fin 10) (hs : s ≠ 0) (u : Fin 32 → ℝ),
            ((R' 0).mulVec u = u ∨ (R' 0).mulVec u = -u) → vdot u ((R' s).mulVec u) = 0 := by
          intro s hs u hu
          have h := vdot_mulVec_symm (r1 0) u ((R' s).mulVec u)
          rw [Matrix.mulVec_mulVec, r3 0 s hs.symm, Matrix.neg_mulVec, vdot_neg_right,
            ← Matrix.mulVec_mulVec] at h
          rcases hu with hpos | hneg
          · rw [hpos] at h; linarith
          · rw [hneg, Matrix.mulVec_neg, vdot_neg_left, vdot_neg_right] at h; linarith
        have hpp := hanti j.succ.succ (Fin.succ_ne_zero _) wp (Or.inl hR0wp)
        have hmm := hanti j.succ.succ (Fin.succ_ne_zero _) wm (Or.inr hR0wm)
        have hmw : vdot wm ((R' j.succ.succ).mulVec wp) = 0 := by
          rw [vdot_comm wm, vdot_mulVec_symm (r1 _), hwp_j]
        rw [hw_split, Matrix.mulVec_add, vdot_add_left, vdot_add_right, vdot_add_right,
          hpp, hmm, hwp_j, hmw]
        ring
      have hLw := hL w.1 w.2.1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10] at hLw
      have hsum0 : ∑ j : Fin 8, vdot w.1 ((R' j.succ.succ).mulVec w.1) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hR_tail_zero j, zero_pow (by decide)]
      rw [hsum0, add_zero] at hLw
      have hpm_orth : vdot wp wm = 0 := by
        have h1 := vdot_mulVec_symm (r1 0) wp wm
        rw [hR0wp, hR0wm, vdot_neg_right] at h1; linarith
      have hnw : vdot w.1 w.1 = vdot wp wp + vdot wm wm := by
        rw [hw_split, vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm wm wp, hpm_orth]; ring
      have hR0w : vdot w.1 ((R' 0).mulVec w.1) = vdot wp wp - vdot wm wm := by
        rw [hw_split, Matrix.mulVec_add, hR0wp, hR0wm, vdot_add_left, vdot_add_right, vdot_add_right,
          vdot_neg_right, vdot_neg_right, vdot_comm wm wp, hpm_orth]; ring
      have hR1w : vdot w.1 ((R' 1).mulVec w.1) = 2 * vdot wp (gm w) := by
        have hanti1 : ∀ u : Fin 32 → ℝ,
            ((R' 0).mulVec u = u ∨ (R' 0).mulVec u = -u) → vdot u ((R' 1).mulVec u) = 0 := by
          intro u hu
          have h := vdot_mulVec_symm (r1 0) u ((R' 1).mulVec u)
          rw [Matrix.mulVec_mulVec, r3 0 1 (by decide), Matrix.neg_mulVec, vdot_neg_right,
            ← Matrix.mulVec_mulVec] at h
          rcases hu with hpos | hneg
          · rw [hpos] at h; linarith
          · rw [hneg, Matrix.mulVec_neg, vdot_neg_left, vdot_neg_right] at h; linarith
        have hmw1 : vdot wm ((R' 1).mulVec wp) = vdot wp (gm w) := by
          rw [vdot_comm wm, vdot_mulVec_symm (r1 1)]; rfl
        rw [hw_split, Matrix.mulVec_add, vdot_add_left, vdot_add_right, vdot_add_right,
          hanti1 wp (Or.inl hR0wp), hanti1 wm (Or.inr hR0wm), hmw1]
        change 0 + vdot wp (gm w) + (vdot wp (gm w) + 0) = 2 * vdot wp (gm w); ring
      have hngm : vdot (gm w) (gm w) = vdot wm wm := by
        change vdot ((R' 1).mulVec wm) ((R' 1).mulVec wm) = vdot wm wm
        rw [vdot_mulVec_symm (r1 1), Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec]
      rw [hnw, hR0w, hR1w] at hLw
      have hcs_eq : vdot (gm w) wp ^ 2 = vdot (gm w) (gm w) * vdot wp wp := by
        rw [vdot_comm (gm w) wp, hngm]; nlinarith
      have hgm_ne0 : gm w ≠ 0 := fun h => hw0 (hgm_inj (h.trans (map_zero gm).symm))
      exact ⟨_, cauchy_schwarz_eq_smul hgm_ne0 hcs_eq⟩
  obtain ⟨lam, hlam⟩ := exists_smul_of_two_linear fp gm hgm_inj hprop
  exact ⟨lam, fun w hwL hwM => hlam ⟨w, hwL, hwM⟩⟩

-- === 9B. Modular d = 8 helpers ===

def rot01Mat (c s0 : ℝ) : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun a b =>
  if a = 0 then (if b = 0 then c else if b = 1 then -s0 else 0)
  else if a = 1 then (if b = 0 then s0 else if b = 1 then c else 0)
  else if a = b then 1 else 0

lemma rot01Mat_orth {c s0 : ℝ} (hcs : c ^ 2 + s0 ^ 2 = 1) :
    rot01Mat c s0 * (rot01Mat c s0).transpose = 1 ∧
      (rot01Mat c s0).transpose * rot01Mat c s0 = 1 := by
  have h1 : rot01Mat c s0 * (rot01Mat c s0).transpose = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10]
    by_cases ha0 : a = 0
    · subst ha0
      have hrest : ∀ u : Fin 10, ∑ x : Fin 8, rot01Mat c s0 0 x.succ.succ * rot01Mat c s0 u x.succ.succ = 0 :=
        fun u => Finset.sum_eq_zero fun x _ => by
          have hx0 : x.succ.succ ≠ (0 : Fin 10) := Fin.succ_ne_zero _
          have hx1 : x.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero x (Fin.succ_injective _ h)
          simp [rot01Mat, hx0, hx1]
      rw [hrest]
      by_cases hb0 : b = 0
      · subst hb0; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]; nlinarith [hcs]
      · by_cases hb1 : b = 1
        · subst hb1; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide,
            show (0 : Fin 10) ≠ 1 by decide]; ring
        · simp [rot01Mat, hb0, hb1, Ne.symm hb0]
    · by_cases ha1 : a = 1
      · subst ha1
        have hrest : ∀ u : Fin 10, ∑ x : Fin 8, rot01Mat c s0 1 x.succ.succ * rot01Mat c s0 u x.succ.succ = 0 :=
          fun u => Finset.sum_eq_zero fun x _ => by
            have hx0 : x.succ.succ ≠ (0 : Fin 10) := Fin.succ_ne_zero _
            have hx1 : x.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero x (Fin.succ_injective _ h)
            simp [rot01Mat, hx0, hx1]
        rw [hrest]
        by_cases hb0 : b = 0
        · subst hb0; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]; ring
        · by_cases hb1 : b = 1
          · subst hb1; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]; nlinarith [hcs]
          · simp [rot01Mat, hb0, hb1, Ne.symm hb1]
      · have h0a : rot01Mat c s0 a 0 = 0 := by simp [rot01Mat, ha0, ha1]
        have h1a : rot01Mat c s0 a 1 = 0 := by simp [rot01Mat, ha0, ha1]
        rw [h0a, h1a, zero_mul, zero_mul, zero_add, zero_add]
        have ha_val : 2 ≤ a.val := by
          have h0 : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
          have h1' : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
          omega
        let xa : Fin 8 := ⟨a.val - 2, by omega⟩
        have hxa : xa.succ.succ = a := by ext; simp [xa]; omega
        rw [Finset.sum_eq_single xa]
        · rw [hxa]
          simp only [rot01Mat, Matrix.of_apply, ha0, ha1, ↓reduceIte, one_mul]
          by_cases hb0 : b = 0
          · subst hb0; simp [ha0]
          · by_cases hb1 : b = 1
            · subst hb1; simp [ha1]
            · simp [hb0, hb1, eq_comm]
        · intro x _ hxa'
          have hne : a ≠ x.succ.succ := fun h =>
            hxa' (Fin.succ_injective _ (Fin.succ_injective _ (h.symm.trans hxa.symm)))
          simp [rot01Mat, ha0, ha1, hne]
        · simp
  exact ⟨h1, orth_comm h1⟩

lemma d8_split_Lsub (Lp M : Submodule ℝ (Fin 32 → ℝ))
    (hLp_le : Lp ≤ Lsub)
    (hM_eq : M = { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
                   add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
                     rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
                   zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
                   smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, fun v hv => by
                     rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }) :
    (∀ z ∈ Lsub, ∃ v ∈ Lp, ∃ w ∈ M, z = v + w) ∧
      Module.finrank ℝ Lp + Module.finrank ℝ M = 16 := by
  subst hM_eq
  have hadd := sub_ortho_finrank_add Lsub Lp hLp_le
  change Module.finrank ℝ Lp + Module.finrank ℝ _ = Module.finrank ℝ Lsub at hadd
  rw [finrank_Lsub] at hadd
  refine ⟨fun z hz => ?_, hadd⟩
  let M' : Submodule ℝ (Fin 32 → ℝ) :=
    { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
      add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
        rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, fun v hv => by
        rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }
  have hinf : Lp ⊓ M' = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxLp, hxM⟩
    exact vdot_self_eq_zero (hxM.2 x hxLp)
  have hsup_dim : Module.finrank ℝ (Lp ⊔ M' : Submodule ℝ (Fin 32 → ℝ)) = Module.finrank ℝ Lsub := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Lp M'
    have hadd' : Module.finrank ℝ Lp + Module.finrank ℝ M' = 16 := hadd
    rw [hinf, finrank_bot, add_zero] at h
    rw [finrank_Lsub]; omega
  have hsup_eq : Lp ⊔ M' = Lsub :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hLp_le (fun _ hw => hw.1)) hsup_dim
  rw [← hsup_eq] at hz
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
  exact ⟨v, hv, w, hw, rfl⟩

lemma trace_zero_of_pm_eigenspaces (A : Matrix (Fin 16) (Fin 16) ℝ) (c : ℝ)
    (Lp M : Submodule ℝ (Fin 32 → ℝ)) (hLp_le : Lp ≤ Lsub) (hM_le : M ≤ Lsub)
    (hLp8 : Module.finrank ℝ Lp = 8) (hM8 : Module.finrank ℝ M = 8)
    (horth : ∀ v ∈ Lp, ∀ w ∈ M, vdot v w = 0)
    (hAp : ∀ v ∈ Lp, A.mulVec (left16 v) = c • left16 v)
    (hAm : ∀ w ∈ M, A.mulVec (left16 w) = (-c) • left16 w) :
    A.trace = 0 := by
  let bLp : Module.Basis (Fin 8) ℝ Lp := Module.finBasisOfFinrankEq ℝ Lp hLp8
  let bM : Module.Basis (Fin 8) ℝ M := Module.finBasisOfFinrankEq ℝ M hM8
  let cols : Fin 16 → (Fin 16 → ℝ) := fun idx =>
    if h : idx.val < 8 then left16 (bLp ⟨idx.val, h⟩).1
    else left16 (bM ⟨idx.val - 8, by omega⟩).1
  let U : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j => cols j i
  have hU_inj : Function.Injective U.mulVec := by
    intro a b hab
    have h0 : U.mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have hsum : ∑ j : Fin 16, (a j - b j) • cols j = 0 := by
      funext i
      have hi := congrFun h0 i
      simp only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    let vsum : Lp := ∑ k : Fin 8, (a ⟨k.val, by omega⟩ - b ⟨k.val, by omega⟩) • bLp k
    let wsum : M := ∑ k : Fin 8, (a ⟨k.val + 8, by omega⟩ - b ⟨k.val + 8, by omega⟩) • bM k
    have hvw_zero : vsum.1 + wsum.1 = 0 := by
      have h1' : left16 (vsum.1 + wsum.1) = 0 := by
        have hleft : left16 (vsum.1 + wsum.1) = ∑ j : Fin 16, (a j - b j) • cols j := by
          funext i
          simp only [vsum, wsum, left16, Pi.add_apply, AddSubmonoidClass.coe_finsetSum,
            SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          conv_rhs => rw [Fin.sum_univ_add (a := 8) (b := 8)]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun k _ => ?_
            simp only [cols, Fin.val_castAdd, k.isLt, ↓reduceDIte]
            rfl
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hnk : ¬(k.val + 8 < 8) := by omega
            have hsub : (⟨k.val + 8 - 8, by omega⟩ : Fin 8) = k := by ext; simp
            have hidx : (Fin.natAdd 8 k : Fin 16) = ⟨k.val + 8, by omega⟩ := by
              ext; simp [Fin.natAdd]; omega
            rw [hidx]; simp only [cols, hnk, ↓reduceDIte, hsub]; rfl
        rw [hleft, hsum]
      rw [eq_join_of_mem_Lsub (Lsub.add_mem (hLp_le vsum.2) (hM_le wsum.2)), h1']
      funext idx; by_cases h : idx.val < 16 <;> simp [join, h]
    have hv0 : vsum.1 = 0 := by
      apply vdot_self_eq_zero
      have h1' : vdot vsum.1 wsum.1 = 0 := horth vsum.1 vsum.2 wsum.1 wsum.2
      have h2' : vdot vsum.1 (vsum.1 + wsum.1) = 0 := by rw [hvw_zero, vdot_zero_right]
      rw [vdot_add_right, h1', add_zero] at h2'; exact h2'
    have hw0 : wsum.1 = 0 := by have := hvw_zero; rw [hv0, zero_add] at this; exact this
    have hv_sub : vsum = 0 := Subtype.ext hv0
    have hw_sub : wsum = 0 := Subtype.ext hw0
    have ha_lp : ∀ k : Fin 8, a ⟨k.val, by omega⟩ = b ⟨k.val, by omega⟩ := by
      intro k
      have hk := congrArg (bLp.repr · k) hv_sub
      simp only [vsum, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (by simp)] at hk
      simp at hk; linarith
    have ha_m : ∀ k : Fin 8, a ⟨k.val + 8, by omega⟩ = b ⟨k.val + 8, by omega⟩ := by
      intro k
      have hk := congrArg (bM.repr · k) hw_sub
      simp only [wsum, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (by simp)] at hk
      simp at hk; linarith
    funext idx
    by_cases h : idx.val < 8
    · exact ha_lp ⟨idx.val, h⟩
    · have hk : idx = ⟨(idx.val - 8) + 8, by omega⟩ := by ext; simp; omega
      rw [hk]; exact ha_m ⟨idx.val - 8, by omega⟩
  have hU_unit : IsUnit U.det := by
    have hsurj : Function.Surjective U.mulVecLin :=
      (LinearMap.injective_iff_surjective (f := U.mulVecLin)).1 hU_inj
    let e := LinearEquiv.ofBijective U.mulVecLin ⟨hU_inj, hsurj⟩
    let V : Matrix (Fin 16) (Fin 16) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hUV : U * V = 1 := by
      apply matrix_eq_of_mulVec_eq; intro x
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      change U.mulVec (Matrix.toLin' V x) = x
      rw [show Matrix.toLin' V = e.symm.toLinearMap from Matrix.toLin'_toMatrix' _]
      exact e.apply_symm_apply x
    have hVU : V * U = 1 := by
      apply matrix_eq_of_mulVec_eq; intro x
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      change Matrix.toLin' V (U.mulVec x) = x
      rw [show Matrix.toLin' V = e.symm.toLinearMap from Matrix.toLin'_toMatrix' _]
      exact e.symm_apply_apply x
    exact (Matrix.isUnit_iff_isUnit_det U).1 ⟨⟨U, V, hUV, hVU⟩, rfl⟩
  let D : Matrix (Fin 16) (Fin 16) ℝ :=
    Matrix.diagonal fun idx : Fin 16 => if idx.val < 8 then c else -c
  have hAU : A * U = U * D := by
    ext i j
    have hcol : A.mulVec (cols j) = (if j.val < 8 then c else -c) • cols j := by
      by_cases hj : j.val < 8
      · simp only [cols, hj, ↓reduceDIte, ↓reduceIte]; exact hAp _ (bLp ⟨j.val, hj⟩).2
      · simp only [cols, hj, ↓reduceDIte, ↓reduceIte]; exact hAm _ (bM ⟨j.val - 8, by omega⟩).2
    have hLHS : (A * U) i j = A.mulVec (cols j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U]
    have hRHS : (U * D) i j = (if j.val < 8 then c else -c) * cols j i := by
      rw [Matrix.mul_diagonal]; simp [U, mul_comm]
    rw [hLHS, hRHS, hcol]; simp [Pi.smul_apply, smul_eq_mul]
  have hA_eq : A = U * D * U⁻¹ := by
    rw [← hAU, Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU_unit, Matrix.mul_one]
  rw [hA_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul U hU_unit, Matrix.one_mul]
  simp only [D, Matrix.trace_diagonal]
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  simp [Fin.castAdd, Fin.natAdd]

lemma d8_step1_blocks (R' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (r1 : ∀ s, (R' s).transpose = R' s) (r2 : ∀ s, R' s * R' s = 1)
    (r3 : ∀ s t, s ≠ t → R' s * R' t = -(R' t * R' s))
    (Lp : Submodule ℝ (Fin 32 → ℝ))
    (hLp_def : ∀ z, z ∈ Lp ↔ z ∈ Lsub ∧ (R' 0).mulVec z = z)
    (Wm : Submodule ℝ (Fin 32 → ℝ))
    (hWm_def : ∀ z, z ∈ Wm ↔ ∃ y ∈ Lsub, (1 / 2 : ℝ) • (y - (R' 0).mulVec y) = z)
    (hR'1_zero : ∀ v ∈ Lp, ∀ w_ ∈ Wm, vdot ((R' 1).mulVec v) w_ = 0)
    (lam : ℝ)
    (hlam : ∀ w ∈ Lsub, (∀ v ∈ Lp, vdot w v = 0) →
      (1 / 2 : ℝ) • (w + (R' 0).mulVec w) =
        lam • (R' 1).mulVec ((1 / 2 : ℝ) • (w - (R' 0).mulVec w))) :
    let c : ℝ := 1 / Real.sqrt (1 + lam ^ 2)
    let s0 : ℝ := lam / Real.sqrt (1 + lam ^ 2)
    let Pnew := rotClifford (rot01Mat c s0) R'
    let Q16 : Matrix (Fin 16) (Fin 16) ℝ := (1 / c) • blockB (Pnew 1)
    let M : Submodule ℝ (Fin 32 → ℝ) :=
      { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
        add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
          rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
        zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
        smul_mem' := fun c' {a} ha => ⟨Lsub.smul_mem c' ha.1, fun v hv => by
          rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }
    (0 < c ∧ c ^ 2 + s0 ^ 2 = 1) ∧
    (Pnew 0 = c • R' 0 - s0 • R' 1 ∧ Pnew 1 = s0 • R' 0 + c • R' 1 ∧
      ∀ j : Fin 8, Pnew j.succ.succ = R' j.succ.succ) ∧
    (blockA (Pnew 1) = s0 • 1 ∧ blockB (Pnew 1) = c • Q16 ∧ blockC (Pnew 1) = (-s0) • 1 ∧
      Q16 * Q16.transpose = 1 ∧ Q16.transpose * Q16 = 1) ∧
    ((∀ v ∈ Lp, (blockA (Pnew 0)).mulVec (left16 v) = c • left16 v) ∧
      (∀ w ∈ M, (blockA (Pnew 0)).mulVec (left16 w) = (-c) • left16 w)) := by
  have hd_pos : 0 < 1 + lam ^ 2 := by positivity
  let denom : ℝ := Real.sqrt (1 + lam ^ 2)
  have hden_pos : 0 < denom := Real.sqrt_pos.2 hd_pos
  have hden_ne : denom ≠ 0 := ne_of_gt hden_pos
  have hden_sq : denom ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (le_of_lt hd_pos)
  let c : ℝ := 1 / denom
  let s0 : ℝ := lam / denom
  have hc_pos : 0 < c := one_div_pos.2 hden_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcs_sq : c ^ 2 + s0 ^ 2 = 1 := by simp only [c, s0]; field_simp [hden_ne]; linarith [hden_sq]
  have hclam : c * lam = s0 := by simp only [c, s0]; ring
  have ⟨hOrot_1, _⟩ := rot01Mat_orth hcs_sq
  let Pnew := rotClifford (rot01Mat c s0) R'
  have pn1 : ∀ s, (Pnew s).transpose = Pnew s := rotClifford_symm (rot01Mat c s0) R' r1
  have pn2 : ∀ s, Pnew s * Pnew s = 1 := rotClifford_sq hOrot_1 R' r2 r3
  have pn3 : ∀ s t, s ≠ t → Pnew s * Pnew t = -(Pnew t * Pnew s) :=
    fun _ _ hst => rotClifford_anti hOrot_1 R' r2 r3 hst
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hPn0 : Pnew 0 = c • R' 0 - s0 • R' 1 := by
    ext a b
    simp only [Pnew, rotClifford, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10]
    have hrest : ∑ j : Fin 8, rot01Mat c s0 0 j.succ.succ * R' j.succ.succ a b = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h0 : j.succ.succ ≠ (0 : Fin 10) := Fin.succ_ne_zero _
        have h1' : j.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
        simp [rot01Mat, h0, h1']
    rw [hrest]; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]; ring
  have hPn1 : Pnew 1 = s0 • R' 0 + c • R' 1 := by
    ext a b
    simp only [Pnew, rotClifford, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10]
    have hrest : ∑ j : Fin 8, rot01Mat c s0 1 j.succ.succ * R' j.succ.succ a b = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have h0 : j.succ.succ ≠ (0 : Fin 10) := Fin.succ_ne_zero _
        have h1' : j.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
        simp [rot01Mat, h0, h1']
    rw [hrest]; simp only [rot01Mat, Matrix.of_apply, ↓reduceIte, show (1 : Fin 10) ≠ 0 by decide]; ring
  have hPn_tail : ∀ j : Fin 8, Pnew j.succ.succ = R' j.succ.succ := by
    intro j; ext a b
    simp only [Pnew, rotClifford, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rot01Mat,
      Matrix.of_apply]
    have h0 : j.succ.succ ≠ (0 : Fin 10) := Fin.succ_ne_zero _
    have h1' : j.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    rw [Finset.sum_eq_single j.succ.succ]
    · simp [h0, h1']
    · intro t _ htj; simp [h0, h1', Ne.symm htj]
    · simp
  let M : Submodule ℝ (Fin 32 → ℝ) :=
    { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
      add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
        rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c' {a} ha => ⟨Lsub.smul_mem c' ha.1, fun v hv => by
        rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }
  have hLp_le_Lsub : Lp ≤ Lsub := fun z hz => ((hLp_def z).1 hz).1
  have ⟨hLsub_decomp, _⟩ := d8_split_Lsub Lp M hLp_le_Lsub rfl
  have hR1_Lp_orth_Lsub : ∀ v ∈ Lp, ∀ z ∈ Lsub, vdot ((R' 1).mulVec v) z = 0 := by
    intro v hv z hz
    let zp := (1 / 2 : ℝ) • (z + (R' 0).mulVec z)
    let zm := (1 / 2 : ℝ) • (z - (R' 0).mulVec z)
    have hz_split : z = zp + zm := by
      funext i; simp only [zp, zm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hR0zp : (R' 0).mulVec zp = zp := by
      simp only [zp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, r2 0,
        Matrix.one_mulVec, add_comm]
    have hR0v : (R' 0).mulVec v = v := ((hLp_def v).1 hv).2
    have hR0R1v : (R' 0).mulVec ((R' 1).mulVec v) = -((R' 1).mulVec v) := by
      rw [Matrix.mulVec_mulVec, r3 0 1 (by decide), Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hR0v]
    have h1 : vdot ((R' 1).mulVec v) zp = 0 := by
      have ha := vdot_mulVec_symm (r1 0) ((R' 1).mulVec v) zp
      rw [hR0R1v, hR0zp, vdot_neg_left] at ha; linarith
    have h2 : vdot ((R' 1).mulVec v) zm = 0 := hR'1_zero v hv zm ((hWm_def zm).2 ⟨z, hz, rfl⟩)
    rw [hz_split, vdot_add_right, h1, h2, add_zero]
  have hPn1_Lsub : ∀ z1 ∈ Lsub, ∀ z2 ∈ Lsub,
      vdot ((Pnew 1).mulVec z1) z2 = s0 * vdot z1 z2 := by
    intro z1 hz1 z2 hz2
    obtain ⟨v1, hv1, w1, hw1, rfl⟩ := hLsub_decomp z1 hz1
    have hv1_R0 : (R' 0).mulVec v1 = v1 := ((hLp_def v1).1 hv1).2
    have hv1_term : vdot ((Pnew 1).mulVec v1) z2 = s0 * vdot v1 z2 := by
      rw [hPn1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hv1_R0,
        vdot_add_left, vdot_smul_left, vdot_smul_left, hR1_Lp_orth_Lsub v1 hv1 z2 hz2,
        mul_zero, add_zero]
    have hw1_term : vdot ((Pnew 1).mulVec w1) z2 = s0 * vdot w1 z2 := by
      let w1p := (1 / 2 : ℝ) • (w1 + (R' 0).mulVec w1)
      let w1m := (1 / 2 : ℝ) • (w1 - (R' 0).mulVec w1)
      have hw1_split : w1 = w1p + w1m := by
        funext i; simp only [w1p, w1m, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hw1p_eq : w1p = lam • (R' 1).mulVec w1m := hlam w1 hw1.1 hw1.2
      have hR0w1p : (R' 0).mulVec w1p = w1p := by
        simp only [w1p, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec, add_comm]
      have hR0w1m : (R' 0).mulVec w1m = -w1m := by
        simp only [w1m, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec]
        funext i; simp; ring
      have hR1w1p : (R' 1).mulVec w1p = lam • w1m := by
        rw [hw1p_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec]
      have hdiff : (Pnew 1).mulVec w1 - s0 • w1 = c • (R' 1).mulVec w1m - s0 • w1m := by
        rw [hPn1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        conv_lhs => rw [hw1_split]
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hR0w1p, hR0w1m, hR1w1p, hw1p_eq]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have hclam' : c * (lam * w1m i) = s0 * w1m i := by rw [← mul_assoc, hclam]
        linarith
      have horth_diff : vdot ((Pnew 1).mulVec w1 - s0 • w1) z2 = 0 := by
        rw [hdiff]
        obtain ⟨v2, hv2, w2, hw2, rfl⟩ := hLsub_decomp z2 hz2
        have hv2_R0 : (R' 0).mulVec v2 = v2 := ((hLp_def v2).1 hv2).2
        have hv2_orth : vdot (c • (R' 1).mulVec w1m - s0 • w1m) v2 = 0 := by
          rw [vdot_sub_left, vdot_smul_left, vdot_smul_left]
          have ha : vdot ((R' 1).mulVec w1m) v2 = 0 := by
            rw [vdot_mulVec_symm (r1 1), vdot_comm]
            exact hR'1_zero v2 hv2 w1m ((hWm_def w1m).2 ⟨w1, hw1.1, rfl⟩)
          have hb : vdot w1m v2 = 0 := by
            have h := vdot_mulVec_symm (r1 0) w1m v2
            rw [hR0w1m, hv2_R0, vdot_neg_left] at h; linarith
          rw [ha, hb]; ring
        have hw2_orth : vdot (c • (R' 1).mulVec w1m - s0 • w1m) w2 = 0 := by
          let w2p := (1 / 2 : ℝ) • (w2 + (R' 0).mulVec w2)
          let w2m := (1 / 2 : ℝ) • (w2 - (R' 0).mulVec w2)
          have hw2_split : w2 = w2p + w2m := by
            funext i; simp only [w2p, w2m, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hw2p_eq : w2p = lam • (R' 1).mulVec w2m := hlam w2 hw2.1 hw2.2
          have hR0w2m : (R' 0).mulVec w2m = -w2m := by
            simp only [w2m, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
              Matrix.one_mulVec]
            funext i; simp; ring
          have hR0R1w1m : (R' 0).mulVec ((R' 1).mulVec w1m) = (R' 1).mulVec w1m := by
            rw [Matrix.mulVec_mulVec, r3 0 1 (by decide), Matrix.neg_mulVec,
              ← Matrix.mulVec_mulVec, hR0w1m, Matrix.mulVec_neg, neg_neg]
          have hR0R1w2m : (R' 0).mulVec ((R' 1).mulVec w2m) = (R' 1).mulVec w2m := by
            rw [Matrix.mulVec_mulVec, r3 0 1 (by decide), Matrix.neg_mulVec,
              ← Matrix.mulVec_mulVec, hR0w2m, Matrix.mulVec_neg, neg_neg]
          have hc1 : vdot ((R' 1).mulVec w1m) w2m = 0 := by
            have h := vdot_mulVec_symm (r1 0) ((R' 1).mulVec w1m) w2m
            rw [hR0R1w1m, hR0w2m, vdot_neg_right] at h; linarith
          have hc2 : vdot w1m ((R' 1).mulVec w2m) = 0 := by
            have h := vdot_mulVec_symm (r1 0) w1m ((R' 1).mulVec w2m)
            rw [hR0w1m, hR0R1w2m, vdot_neg_left] at h; linarith
          have hc3 : vdot ((R' 1).mulVec w1m) ((R' 1).mulVec w2m) = vdot w1m w2m := by
            rw [vdot_mulVec_symm (r1 1), Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec]
          have h11 : vdot (c • (R' 1).mulVec w1m) (lam • (R' 1).mulVec w2m) = c * lam * vdot w1m w2m := by
            rw [vdot_smul_left, vdot_smul_right, hc3]; ring
          have h12 : vdot (c • (R' 1).mulVec w1m) w2m = 0 := by rw [vdot_smul_left, hc1, mul_zero]
          have h21 : vdot (s0 • w1m) (lam • (R' 1).mulVec w2m) = 0 := by
            rw [vdot_smul_left, vdot_smul_right, hc2, mul_zero, mul_zero]
          have h22 : vdot (s0 • w1m) w2m = s0 * vdot w1m w2m := vdot_smul_left s0 w1m w2m
          rw [hw2_split, hw2p_eq, vdot_sub_left, vdot_add_right, vdot_add_right,
            h11, h12, h21, h22, hclam]
          ring
        rw [vdot_add_right, hv2_orth, hw2_orth, add_zero]
      rw [vdot_sub_left, vdot_smul_left] at horth_diff; linarith
    rw [Matrix.mulVec_add, vdot_add_left, hv1_term, hw1_term, vdot_add_left]; ring
  have hA1 : blockA (Pnew 1) = s0 • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    ext i j
    have h := hPn1_Lsub (join (Pi.single j 1) 0) (mem_Lsub_join _)
      (join (Pi.single i 1) 0) (mem_Lsub_join _)
    rw [block_mulVec_join (pn1 1), Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_right,
      add_zero, vdot_join, vdot_zero_left, add_zero] at h
    have hL : vdot ((blockA (Pnew 1)).mulVec (Pi.single j 1)) (Pi.single i 1) =
        blockA (Pnew 1) i j := by
      rw [vdot_comm, ← quad_eq_vdot]
      rw [Finset.sum_eq_single i (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
      rw [Finset.sum_eq_single j (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp)]
      simp
    have hR : vdot (Pi.single j (1 : ℝ)) (Pi.single i 1) = if i = j then 1 else 0 := by
      simp only [vdot]
      rw [Finset.sum_eq_single j (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hL, hR] at h
    simpa [Matrix.smul_apply, Matrix.one_apply] using h
  let Q16 : Matrix (Fin 16) (Fin 16) ℝ := (1 / c) • blockB (Pnew 1)
  have hB1 : blockB (Pnew 1) = c • Q16 := by
    ext i j; simp only [Q16, Matrix.smul_apply, smul_eq_mul]; field_simp [hc_ne]
  have hQ16_1 : Q16 * Q16.transpose = 1 := by
    have hsqA := block_mul_A (pn1 1) (M := Pnew 1)
    rw [pn2 1, blockA_one, hA1, hB1] at hsqA
    ext i j
    have hij := congrFun (congrFun hsqA i) j
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.smul_apply, Matrix.one_apply, Matrix.mul_one, smul_eq_mul] at hij
    have hcs2 : 1 - s0 ^ 2 = c ^ 2 := by linarith [hcs_sq]
    have hmul : c ^ 2 * (Q16 * Q16.transpose) i j = c ^ 2 * (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte, mul_one] at hij ⊢
        have : s0 * s0 + c * (c * (Q16 * Q16.transpose) i i) = 1 := hij.symm
        nlinarith [hcs2]
      · simp only [h, ↓reduceIte, mul_zero, zero_add] at hij ⊢
        have : c * (c * (Q16 * Q16.transpose) i j) = 0 := hij.symm
        nlinarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) hmul
  have hQ16_2 : Q16.transpose * Q16 = 1 := orth_comm hQ16_1
  have hC1 : blockC (Pnew 1) = (-s0) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    have hsqB := block_mul_B (M := Pnew 1) (N := Pnew 1)
    rw [pn2 1, blockB_one, hA1, hB1] at hsqB
    have h0 : c • (Q16 * (s0 • 1 + blockC (Pnew 1))) = 0 := by
      ext i j
      have hij := congrFun (congrFun hsqB i) j
      simp only [Matrix.add_apply, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linarith
    have h1' : Q16 * (s0 • 1 + blockC (Pnew 1)) = 0 := (smul_eq_zero.1 h0).resolve_left hc_ne
    have h2' : s0 • 1 + blockC (Pnew 1) = 0 := by
      have := congrArg (fun X => Q16.transpose * X) h1'
      rw [← Matrix.mul_assoc, hQ16_2, Matrix.one_mul, Matrix.mul_zero] at this; exact this
    ext i j
    have hij := congrFun (congrFun h2' i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢; linarith
  have hA0_Lp : ∀ v ∈ Lp, (blockA (Pnew 0)).mulVec (left16 v) = c • left16 v := by
    intro v hv
    have hv_R0 : (R' 0).mulVec v = v := ((hLp_def v).1 hv).2
    apply sub_eq_zero.1; apply vdot_self_eq_zero
    have h0 : ∀ x : Fin 16 → ℝ, vdot ((blockA (Pnew 0)).mulVec (left16 v) - c • left16 v) x = 0 := by
      intro x
      have h1' : vdot ((Pnew 0).mulVec v) (join x 0) = vdot ((blockA (Pnew 0)).mulVec (left16 v)) x := by
        conv_lhs => rw [eq_join_of_mem_Lsub (hLp_le_Lsub hv), block_mulVec_join (pn1 0)]
        rw [Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_right, add_zero]
      have h2' : vdot v (join x 0) = vdot (left16 v) x := by
        conv_lhs => rw [eq_join_of_mem_Lsub (hLp_le_Lsub hv)]
        rw [vdot_join, vdot_zero_right, add_zero]
      rw [vdot_sub_left, vdot_smul_left, ← h1', hPn0, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, hv_R0, vdot_sub_left, vdot_smul_left, vdot_smul_left,
        hR1_Lp_orth_Lsub v hv (join x 0) (mem_Lsub_join x), mul_zero, sub_zero, h2', sub_self]
    exact h0 _
  have hA0_M : ∀ w ∈ M, (blockA (Pnew 0)).mulVec (left16 w) = (-c) • left16 w := by
    intro w hw
    apply sub_eq_zero.1; apply vdot_self_eq_zero
    have h0 : ∀ x : Fin 16 → ℝ, vdot ((blockA (Pnew 0)).mulVec (left16 w) - (-c) • left16 w) x = 0 := by
      intro x
      let wp := (1 / 2 : ℝ) • (w + (R' 0).mulVec w)
      let wm := (1 / 2 : ℝ) • (w - (R' 0).mulVec w)
      have hw_split : w = wp + wm := by
        funext i; simp only [wp, wm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hwp_eq : wp = lam • (R' 1).mulVec wm := hlam w hw.1 hw.2
      have hR0wp : (R' 0).mulVec wp = wp := by
        simp only [wp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec, add_comm]
      have hR0wm : (R' 0).mulVec wm = -wm := by
        simp only [wm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec]
        funext i; simp; ring
      have hR1wp : (R' 1).mulVec wp = lam • wm := by
        rw [hwp_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec]
      have hdiff : (Pnew 0).mulVec w + c • w = (s0 / c) • ((Pnew 1).mulVec w - s0 • w) := by
        rw [hPn0, hPn1, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
        conv_lhs => rw [hw_split]
        conv_rhs => rw [hw_split]
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hR0wp, hR0wm, hR1wp, hwp_eq]
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have hs0_eq : s0 = c * lam := hclam.symm
        field_simp [hc_ne]
        rw [hs0_eq]; nlinarith [hcs_sq, hs0_eq]
      have horth : vdot ((Pnew 0).mulVec w + c • w) (join x 0) = 0 := by
        rw [hdiff, vdot_smul_left, vdot_sub_left, vdot_smul_left,
          hPn1_Lsub w hw.1 (join x 0) (mem_Lsub_join x), sub_self, mul_zero]
      have ha : vdot ((Pnew 0).mulVec w) (join x 0) = vdot ((blockA (Pnew 0)).mulVec (left16 w)) x := by
        conv_lhs => rw [eq_join_of_mem_Lsub hw.1, block_mulVec_join (pn1 0)]
        rw [Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_right, add_zero]
      have hb : vdot w (join x 0) = vdot (left16 w) x := by
        conv_lhs => rw [eq_join_of_mem_Lsub hw.1]
        rw [vdot_join, vdot_zero_right, add_zero]
      rw [vdot_add_left, vdot_smul_left, ha, hb] at horth
      rw [vdot_sub_left, vdot_smul_left]; linarith
    exact h0 _
  exact ⟨⟨hc_pos, hcs_sq⟩, ⟨hPn0, hPn1, hPn_tail⟩, ⟨hA1, hB1, hC1, hQ16_1, hQ16_2⟩, ⟨hA0_Lp, hA0_M⟩⟩

lemma d8_step2_tail_trace (R' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (r1 : ∀ s, (R' s).transpose = R' s) (r2 : ∀ s, R' s * R' s = 1)
    (r3 : ∀ s t, s ≠ t → R' s * R' t = -(R' t * R' s))
    (Lp : Submodule ℝ (Fin 32 → ℝ))
    (hLp_def : ∀ z, z ∈ Lp ↔ z ∈ Lsub ∧ (R' 0).mulVec z = z)
    (Wm : Submodule ℝ (Fin 32 → ℝ))
    (hWm_def : ∀ z, z ∈ Wm ↔ ∃ y ∈ Lsub, (1 / 2 : ℝ) • (y - (R' 0).mulVec y) = z)
    (hLp8 : Module.finrank ℝ Lp = 8)
    (hbetaR' : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_)
    (hR'1_zero : ∀ v ∈ Lp, ∀ w_ ∈ Wm, vdot ((R' 1).mulVec v) w_ = 0)
    (lam : ℝ)
    (hlam : ∀ w ∈ Lsub, (∀ v ∈ Lp, vdot w v = 0) →
      (1 / 2 : ℝ) • (w + (R' 0).mulVec w) =
        lam • (R' 1).mulVec ((1 / 2 : ℝ) • (w - (R' 0).mulVec w)))
    (A0 : Matrix (Fin 16) (Fin 16) ℝ) (hA0_symm : A0.transpose = A0)
    (c : ℝ) (hc_pos : 0 < c) (hcs : c ^ 2 * (1 + lam ^ 2) = 1)
    (M : Submodule ℝ (Fin 32 → ℝ))
    (hM_def : M = { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
                    add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
                      rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
                    zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
                    smul_mem' := fun c' {a} ha => ⟨Lsub.smul_mem c' ha.1, fun v hv => by
                      rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ })
    (hA0_Lp : ∀ v ∈ Lp, A0.mulVec (left16 v) = c • left16 v)
    (hA0_M : ∀ w ∈ M, A0.mulVec (left16 w) = (-c) • left16 w) :
    ∑ j : Fin 8, (blockA (R' j.succ.succ) * blockA (R' j.succ.succ)).trace = 8 * 16 * c ^ 2 := by
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hLp_le : Lp ≤ Lsub := fun z hz => ((hLp_def z).1 hz).1
  have ⟨hLsub_decomp, hdim_sum⟩ := d8_split_Lsub Lp M hLp_le hM_def
  have hM8 : Module.finrank ℝ M = 8 := by omega
  have hM_le : M ≤ Lsub := by subst hM_def; exact fun _ hw => hw.1
  have hM_orth_Lp : ∀ v ∈ Lp, ∀ w ∈ M, vdot v w = 0 := by
    subst hM_def; exact fun v hv w hw => by rw [vdot_comm]; exact hw.2 v hv
  have hA0_tr : A0.trace = 0 :=
    trace_zero_of_pm_eigenspaces A0 c Lp M hLp_le hM_le hLp8 hM8 hM_orth_Lp hA0_Lp hA0_M
  -- Cross-block orthogonality: A_{j+1}(Lp) ⊥ Lp and A_{j+1}(M) ⊥ M
  have hvv'_zero : ∀ j : Fin 8, ∀ v ∈ Lp, ∀ v' ∈ Lp,
      vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 v') = 0 := by
    intro j v hv v' hv'
    have h1' : vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 v') =
        vdot ((R' j.succ.succ).mulVec v) v' := by
      conv_rhs =>
        rw [eq_join_of_mem_Lsub (hLp_le hv), eq_join_of_mem_Lsub (hLp_le hv'),
          block_mulVec_join (r1 _), Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_right, add_zero]
    rw [h1']
    have hv_R0 : (R' 0).mulVec v = v := ((hLp_def v).1 hv).2
    have hv'_R0 : (R' 0).mulVec v' = v' := ((hLp_def v').1 hv').2
    have h := vdot_mulVec_symm (r1 0) ((R' j.succ.succ).mulVec v) v'
    rw [Matrix.mulVec_mulVec, r3 0 _ (Fin.succ_ne_zero _).symm, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hv_R0, hv'_R0, vdot_neg_left] at h; linarith
  have hM_orth_all : ∀ j : Fin 8, ∀ w ∈ M, ∀ w' ∈ M,
      vdot ((blockA (R' j.succ.succ)).mulVec (left16 w)) (left16 w') = 0 := by
    intro j w hw w' hw'
    have hu_zero : ∀ u ∈ M, vdot ((blockA (R' j.succ.succ)).mulVec (left16 u)) (left16 u) = 0 := by
      intro u hu
      have huM : u ∈ Lsub ∧ ∀ v ∈ Lp, vdot u v = 0 := by rw [hM_def] at hu; exact hu
      let up := (1 / 2 : ℝ) • (u + (R' 0).mulVec u)
      let um := (1 / 2 : ℝ) • (u - (R' 0).mulVec u)
      have hu_split : u = up + um := by
        funext i; simp only [up, um, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hup_eq : up = lam • (R' 1).mulVec um := hlam u huM.1 huM.2
      have hR0up : (R' 0).mulVec up = up := by
        simp only [up, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec, add_comm]
      have hR0um : (R' 0).mulVec um = -um := by
        simp only [um, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
          Matrix.one_mulVec]
        funext i; simp; ring
      have h1' : vdot ((blockA (R' j.succ.succ)).mulVec (left16 u)) (left16 u) =
          vdot ((R' j.succ.succ).mulVec u) u := by
        conv_rhs =>
          rw [eq_join_of_mem_Lsub huM.1, block_mulVec_join (r1 _), Matrix.mulVec_zero, add_zero,
            vdot_join, vdot_zero_right, add_zero]
      rw [h1']
      have hanti : ∀ z : Fin 32 → ℝ,
          ((R' 0).mulVec z = z ∨ (R' 0).mulVec z = -z) → vdot ((R' j.succ.succ).mulVec z) z = 0 := by
        intro z hz
        have h := vdot_mulVec_symm (r1 0) ((R' j.succ.succ).mulVec z) z
        rw [Matrix.mulVec_mulVec, r3 0 _ (Fin.succ_ne_zero _).symm, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec] at h
        rcases hz with hpos | hneg
        · rw [hpos, vdot_neg_left] at h; linarith
        · rw [hneg, Matrix.mulVec_neg, vdot_neg_left, vdot_neg_right] at h
          rw [vdot_neg_left] at h; linarith
      have hcross : vdot ((R' j.succ.succ).mulVec um) up = 0 := by
        rw [hup_eq, vdot_smul_right, ← vdot_mulVec_symm (r1 _), Matrix.mulVec_mulVec]
        have hne : j.succ.succ ≠ (1 : Fin 10) := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
        have hsk : (R' 1 * R' j.succ.succ).transpose = -(R' 1 * R' j.succ.succ) := by
          rw [Matrix.transpose_mul, r1, r1, r3 _ 1 hne]
        have h := vdot_mulVec_skew hsk um um
        have hz : vdot ((R' 1 * R' j.succ.succ).mulVec um) um = 0 := by
          rw [vdot_comm um] at h; linarith
        rw [hz, mul_zero]
      have hcross2 : vdot ((R' j.succ.succ).mulVec up) um = 0 := by
        rw [vdot_comm, ← vdot_mulVec_symm (r1 _), hcross]
      rw [hu_split, Matrix.mulVec_add, vdot_add_left, vdot_add_right, vdot_add_right,
        hanti up (Or.inl hR0up), hanti um (Or.inr hR0um), hcross, hcross2]; ring
    have hsum := hu_zero (w + w') (M.add_mem hw hw')
    have hw0 := hu_zero w hw
    have hw'0 := hu_zero w' hw'
    have hleft_add : left16 (w + w') = left16 w + left16 w' := rfl
    have hsym : vdot ((blockA (R' j.succ.succ)).mulVec (left16 w')) (left16 w) =
        vdot ((blockA (R' j.succ.succ)).mulVec (left16 w)) (left16 w') := by
      rw [vdot_comm, ← vdot_mulVec_symm (blockA_symm (r1 j.succ.succ))]
    rw [hleft_add, Matrix.mulVec_add, vdot_add_left, vdot_add_right, vdot_add_right,
      hw0, hw'0, zero_add, add_zero, hsym] at hsum
    linarith
  -- Fundamental cross norm: ∑ j, vdot (A_{j+1} left16 v) (left16 w) ^ 2 = c^2 * ‖v‖^2 * ‖w‖^2
  have hvw_sq : ∀ v ∈ Lp, ∀ w ∈ M,
      ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 w) ^ 2 =
        c ^ 2 * vdot v v * vdot w w := by
    intro v hv w hw
    have hwM : w ∈ Lsub ∧ ∀ v' ∈ Lp, vdot w v' = 0 := by rw [hM_def] at hw; exact hw
    let wp := (1 / 2 : ℝ) • (w + (R' 0).mulVec w)
    let wm := (1 / 2 : ℝ) • (w - (R' 0).mulVec w)
    have hw_split : w = wp + wm := by
      funext i; simp only [wp, wm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hwp_eq : wp = lam • (R' 1).mulVec wm := hlam w hwM.1 hwM.2
    have hR0wp : (R' 0).mulVec wp = wp := by
      simp only [wp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, r2 0,
        Matrix.one_mulVec, add_comm]
    have hR0wm : (R' 0).mulVec wm = -wm := by
      simp only [wm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, r2 0,
        Matrix.one_mulVec]
      funext i; simp; ring
    have hpm_orth : vdot wp wm = 0 := by
      have h := vdot_mulVec_symm (r1 0) wp wm; rw [hR0wp, hR0wm, vdot_neg_right] at h; linarith
    have hnwp : vdot wp wp = lam ^ 2 * vdot wm wm := by
      rw [hwp_eq, vdot_smul_left, vdot_smul_right, vdot_mulVec_symm (r1 1),
        Matrix.mulVec_mulVec, r2 1, Matrix.one_mulVec]; ring
    have hnw : vdot wm wm = c ^ 2 * vdot w w := by
      have h1' : vdot w w = vdot wp wp + vdot wm wm := by
        rw [hw_split, vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm wm wp, hpm_orth]; ring
      calc vdot wm wm = 1 * vdot wm wm := (one_mul _).symm
        _ = c ^ 2 * (1 + lam ^ 2) * vdot wm wm := by rw [hcs]
        _ = c ^ 2 * (lam ^ 2 * vdot wm wm + vdot wm wm) := by ring
        _ = c ^ 2 * vdot w w := by rw [h1', hnwp]
    have hterm : ∀ j : Fin 8,
        vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 w) =
          vdot ((R' j.succ.succ).mulVec v) wm := by
      intro j
      have h1' : vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 w) =
          vdot ((R' j.succ.succ).mulVec v) w := by
        conv_rhs =>
          rw [eq_join_of_mem_Lsub (hLp_le hv), eq_join_of_mem_Lsub hwM.1,
            block_mulVec_join (r1 _), Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_right, add_zero]
      rw [h1', hw_split, vdot_add_right]
      have hv_R0 : (R' 0).mulVec v = v := ((hLp_def v).1 hv).2
      have hR0Rv : (R' 0).mulVec ((R' j.succ.succ).mulVec v) = -((R' j.succ.succ).mulVec v) := by
        rw [Matrix.mulVec_mulVec, r3 0 _ (Fin.succ_ne_zero _).symm, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, hv_R0]
      have h0 : vdot ((R' j.succ.succ).mulVec v) wp = 0 := by
        have h := vdot_mulVec_symm (r1 0) ((R' j.succ.succ).mulVec v) wp
        rw [hR0Rv, hR0wp, vdot_neg_left] at h; linarith
      rw [h0, zero_add]
    simp_rw [hterm]
    have hb := hbetaR' v hv wm ((hWm_def wm).2 ⟨w, hwM.1, rfl⟩)
    rw [Fin.sum_univ_succ, h10, hR'1_zero v hv wm ((hWm_def wm).2 ⟨w, hwM.1, rfl⟩),
      zero_pow (by decide), zero_add, hnw] at hb
    linarith
  -- Projectors PM and PLp both have trace 8
  let PM : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 - (1 / c) • A0)
  let PLp : Matrix (Fin 16) (Fin 16) ℝ := (1 / 2 : ℝ) • (1 + (1 / c) • A0)
  have htrPM : PM.trace = 8 := by
    simp only [PM, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hA0_tr,
      smul_eq_mul, mul_zero, sub_zero]; norm_num
  have htrPLp : PLp.trace = 8 := by
    simp only [PLp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, hA0_tr,
      smul_eq_mul, mul_zero, add_zero]; norm_num
  have hPM_quad : ∀ x : Fin 16 → ℝ, ∀ v' ∈ Lp, ∀ w' ∈ M, x = left16 v' + left16 w' →
      vdot x (PM.mulVec x) = vdot w' w' := by
    intro x v' hv' w' hw' hx_split
    have hPMx : PM.mulVec x = left16 w' := by
      simp only [PM, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [hx_split, Matrix.mulVec_add, hA0_Lp v' hv', hA0_M w' hw']
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc_ne]; ring
    have horth : vdot (left16 v') (left16 w') = 0 := by
      have h0 := hM_orth_Lp v' hv' w' hw'
      rw [eq_join_of_mem_Lsub (hLp_le hv'), eq_join_of_mem_Lsub (hM_le hw'),
        vdot_join, vdot_zero_left, add_zero] at h0; exact h0
    rw [hPMx, hx_split, vdot_add_left, horth, zero_add, vdot_left16_of_mem_Lsub (hM_le hw')]
  have hPLp_quad : ∀ x : Fin 16 → ℝ, ∀ v' ∈ Lp, ∀ w' ∈ M, x = left16 v' + left16 w' →
      vdot x (PLp.mulVec x) = vdot v' v' := by
    intro x v' hv' w' hw' hx_split
    have hPLpx : PLp.mulVec x = left16 v' := by
      simp only [PLp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
      rw [hx_split, Matrix.mulVec_add, hA0_Lp v' hv', hA0_M w' hw']
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc_ne]; ring
    have horth : vdot (left16 w') (left16 v') = 0 := by
      have h0 := hM_orth_Lp v' hv' w' hw'
      rw [eq_join_of_mem_Lsub (hLp_le hv'), eq_join_of_mem_Lsub (hM_le hw'),
        vdot_join, vdot_zero_left, add_zero, vdot_comm] at h0; exact h0
    rw [hPLpx, hx_split, vdot_add_left, horth, add_zero, vdot_left16_of_mem_Lsub (hLp_le hv')]
  have hnorm_Lp : ∀ v ∈ Lp,
      ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 v))
        ((blockA (R' j.succ.succ)).mulVec (left16 v)) = 8 * c ^ 2 * vdot v v := by
    intro v hv
    let G : Matrix (Fin 16) (Fin 16) ℝ :=
      Matrix.of fun a b => ∑ j : Fin 8,
        (blockA (R' j.succ.succ)).mulVec (left16 v) a * (blockA (R' j.succ.succ)).mulVec (left16 v) b
    have hG_eq : G = (c ^ 2 * vdot v v) • PM := by
      apply symm_eq_of_quad_eq
      · ext a b; simp only [Matrix.transpose_apply, G, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · simp [PM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hA0_symm]
      · intro x
        obtain ⟨v', hv', w', hw', hvw'⟩ := hLsub_decomp (join x 0) (mem_Lsub_join x)
        have hx_split : x = left16 v' + left16 w' := by
          have := congrArg left16 hvw'
          rw [show left16 (join x 0) = x from by funext i; exact join_castAdd x 0 i] at this
          exact this
        have h1' : vdot x (G.mulVec x) =
            ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) x ^ 2 := by
          simp only [vdot, Matrix.mulVec, dotProduct, G, Matrix.of_apply, sq]
          have hstep : ∀ a : Fin 16,
              x a * ∑ b : Fin 16, (∑ j : Fin 8,
                (blockA (R' j.succ.succ)).mulVec (left16 v) a *
                  (blockA (R' j.succ.succ)).mulVec (left16 v) b) * x b =
              ∑ j : Fin 8, ((blockA (R' j.succ.succ)).mulVec (left16 v) a * x a) *
                ∑ b : Fin 16, (blockA (R' j.succ.succ)).mulVec (left16 v) b * x b := by
            intro a
            rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact Finset.sum_congr rfl fun b _ => by ring
          exact (Finset.sum_congr rfl fun a _ => hstep a).trans
            (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm)
        rw [h1', Matrix.smul_mulVec, vdot_smul_right, hPM_quad x v' hv' w' hw' hx_split]
        have h2' : ∀ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) x =
            vdot ((blockA (R' j.succ.succ)).mulVec (left16 v)) (left16 w') := fun j => by
          rw [hx_split, vdot_add_right, hvv'_zero j v hv v' hv', zero_add]
        simp_rw [h2']; exact hvw_sq v hv w' hw'
    have htrG : G.trace = ∑ j : Fin 8,
        vdot ((blockA (R' j.succ.succ)).mulVec (left16 v))
          ((blockA (R' j.succ.succ)).mulVec (left16 v)) := by
      simp only [Matrix.trace, Matrix.diag, G, Matrix.of_apply, vdot]; rw [Finset.sum_comm]
    rw [← htrG, hG_eq, Matrix.trace_smul, htrPM, smul_eq_mul]; ring
  have hnorm_M : ∀ w ∈ M,
      ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 w))
        ((blockA (R' j.succ.succ)).mulVec (left16 w)) = 8 * c ^ 2 * vdot w w := by
    intro w hw
    let Gw : Matrix (Fin 16) (Fin 16) ℝ :=
      Matrix.of fun a b => ∑ j : Fin 8,
        (blockA (R' j.succ.succ)).mulVec (left16 w) a * (blockA (R' j.succ.succ)).mulVec (left16 w) b
    have hGw_eq : Gw = (c ^ 2 * vdot w w) • PLp := by
      apply symm_eq_of_quad_eq
      · ext a b; simp only [Matrix.transpose_apply, Gw, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · simp [PLp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, hA0_symm]
      · intro x
        obtain ⟨v', hv', w', hw', hvw'⟩ := hLsub_decomp (join x 0) (mem_Lsub_join x)
        have hx_split : x = left16 v' + left16 w' := by
          have := congrArg left16 hvw'
          rw [show left16 (join x 0) = x from by funext i; exact join_castAdd x 0 i] at this
          exact this
        have h1' : vdot x (Gw.mulVec x) =
            ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 w)) x ^ 2 := by
          simp only [vdot, Matrix.mulVec, dotProduct, Gw, Matrix.of_apply, sq]
          have hstep : ∀ a : Fin 16,
              x a * ∑ b : Fin 16, (∑ j : Fin 8,
                (blockA (R' j.succ.succ)).mulVec (left16 w) a *
                  (blockA (R' j.succ.succ)).mulVec (left16 w) b) * x b =
              ∑ j : Fin 8, ((blockA (R' j.succ.succ)).mulVec (left16 w) a * x a) *
                ∑ b : Fin 16, (blockA (R' j.succ.succ)).mulVec (left16 w) b * x b := by
            intro a
            rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact Finset.sum_congr rfl fun b _ => by ring
          exact (Finset.sum_congr rfl fun a _ => hstep a).trans
            (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm)
        rw [h1', Matrix.smul_mulVec, vdot_smul_right, hPLp_quad x v' hv' w' hw' hx_split]
        have h2' : ∀ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 w)) x =
            vdot ((blockA (R' j.succ.succ)).mulVec (left16 v')) (left16 w) := fun j => by
          rw [hx_split, vdot_add_right, hM_orth_all j w hw w' hw', add_zero,
            vdot_mulVec_symm (blockA_symm (r1 _)), vdot_comm]
        simp_rw [h2']; linarith [hvw_sq v' hv' w hw]
    have htrGw : Gw.trace = ∑ j : Fin 8,
        vdot ((blockA (R' j.succ.succ)).mulVec (left16 w))
          ((blockA (R' j.succ.succ)).mulVec (left16 w)) := by
      simp only [Matrix.trace, Matrix.diag, Gw, Matrix.of_apply, vdot]; rw [Finset.sum_comm]
    rw [← htrGw, hGw_eq, Matrix.trace_smul, htrPLp, smul_eq_mul]; ring
  let Hsum : Matrix (Fin 16) (Fin 16) ℝ := ∑ j : Fin 8, blockA (R' j.succ.succ) * blockA (R' j.succ.succ)
  have hHsum_eq : Hsum = (8 * c ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
    apply symm_eq_of_quad_eq
    · simp [Hsum, Matrix.transpose_sum, Matrix.transpose_mul, blockA_symm (r1 _)]
    · simp [Matrix.transpose_smul, Matrix.transpose_one]
    · intro x
      obtain ⟨v, hv, w, hw, hvw⟩ := hLsub_decomp (join x 0) (mem_Lsub_join x)
      have hx_split : x = left16 v + left16 w := by
        have := congrArg left16 hvw
        rw [show left16 (join x 0) = x from by funext i; exact join_castAdd x 0 i] at this
        exact this
      have hLHS : vdot x (Hsum.mulVec x) =
          ∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec x) ((blockA (R' j.succ.succ)).mulVec x) := by
        simp only [Hsum, Matrix.sum_mulVec, vdot_sum_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mulVec_mulVec, vdot_mulVec_symm (blockA_symm (r1 _))]
      have hcross : ∀ j : Fin 8,
          vdot ((blockA (R' j.succ.succ)).mulVec (left16 v))
            ((blockA (R' j.succ.succ)).mulVec (left16 w)) = 0 := by
        intro j
        set u := (blockA (R' j.succ.succ)).mulVec (left16 v)
        obtain ⟨v1, hv1, w1, hw1, hvw1⟩ := hLsub_decomp (join u 0) (mem_Lsub_join u)
        have hu_split : u = left16 v1 + left16 w1 := by
          have := congrArg left16 hvw1
          rw [show left16 (join u 0) = u from by funext i; exact join_castAdd u 0 i] at this
          exact this
        have hv1_zero : left16 v1 = 0 := by
          apply vdot_self_eq_zero
          have h1' : vdot u (left16 v1) = 0 := hvv'_zero j v hv v1 hv1
          have horth1 : vdot (left16 w1) (left16 v1) = 0 := by
            have h0 := hM_orth_Lp v1 hv1 w1 hw1
            rw [eq_join_of_mem_Lsub (hLp_le hv1), eq_join_of_mem_Lsub (hM_le hw1),
              vdot_join, vdot_zero_left, add_zero, vdot_comm] at h0; exact h0
          rw [hu_split, vdot_add_left, horth1, add_zero] at h1'; exact h1'
        rw [hu_split, hv1_zero, zero_add, vdot_comm]
        exact hM_orth_all j w hw w1 hw1
      rw [hLHS, hx_split]
      have hsum_split : ∑ j : Fin 8,
          vdot ((blockA (R' j.succ.succ)).mulVec (left16 v + left16 w))
            ((blockA (R' j.succ.succ)).mulVec (left16 v + left16 w)) =
          (∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 v))
            ((blockA (R' j.succ.succ)).mulVec (left16 v))) +
          (∑ j : Fin 8, vdot ((blockA (R' j.succ.succ)).mulVec (left16 w))
            ((blockA (R' j.succ.succ)).mulVec (left16 w))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_add, vdot_add_left, vdot_add_right, vdot_add_right,
          vdot_comm ((blockA (R' j.succ.succ)).mulVec (left16 w)), hcross j]; ring
      rw [hsum_split, hnorm_Lp v hv, hnorm_M w hw, Matrix.smul_mulVec, Matrix.one_mulVec,
        vdot_smul_right]
      have horth_vw : vdot (left16 v) (left16 w) = 0 := by
        have h0 := hM_orth_Lp v hv w hw
        rw [eq_join_of_mem_Lsub (hLp_le hv), eq_join_of_mem_Lsub (hM_le hw),
          vdot_join, vdot_zero_left, add_zero] at h0; exact h0
      have hnx : vdot (left16 v + left16 w) (left16 v + left16 w) = vdot v v + vdot w w := by
        rw [vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm (left16 w), horth_vw,
          vdot_left16_of_mem_Lsub (hLp_le hv), vdot_left16_of_mem_Lsub (hM_le hw)]; ring
      rw [hnx]; ring
  have htrH : Hsum.trace = ∑ j : Fin 8, (blockA (R' j.succ.succ) * blockA (R' j.succ.succ)).trace := by
    simp [Hsum, Matrix.trace_sum]
  rw [← htrH, hHsum_eq, Matrix.trace_smul]; simp [Matrix.trace, Matrix.diag, smul_eq_mul]; ring

lemma d8_step3_final {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (Pnew : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (pn1 : ∀ s, (Pnew s).transpose = Pnew s)
    (hquadPn : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Pnew s).mulVec (join x y)) ^ 2)
    (R9 : Fin 9 → Matrix (Fin 32) (Fin 32) ℝ)
    (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hS1 : ∀ s, (S s).transpose = S s) (hS2 : ∀ s, S s * S s = 1)
    (hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (Q16 : Matrix (Fin 16) (Fin 16) ℝ)
    (hQ16_1 : Q16 * Q16.transpose = 1) (hQ16_2 : Q16.transpose * Q16 = 1)
    (c s0 : ℝ) (hc_ne : c ≠ 0) (hcs_sq : c ^ 2 + s0 ^ 2 = 1)
    (hA1 : blockA (Pnew 1) = s0 • (1 : Matrix (Fin 16) (Fin 16) ℝ))
    (hB1 : blockB (Pnew 1) = c • Q16)
    (hC1 : blockC (Pnew 1) = (-s0) • (1 : Matrix (Fin 16) (Fin 16) ℝ))
    (hAs_eq : ∀ s, blockA (R9 s) = c • S s)
    (hBs_eq : ∀ s, blockB (R9 s) = (-s0) • (S s * Q16))
    (hCs_eq : ∀ s, blockC (R9 s) = (-c) • (Q16.transpose * S s * Q16))
    (hR9_0 : R9 0 = Pnew 0)
    (hR9_succ : ∀ j : Fin 8, R9 j.succ = Pnew j.succ.succ) :
    H2Conclusion R := by
  have ⟨hX_pn, _, h22_pn⟩ := extract_hX_hY_h22 pn1 hquadPn
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hS_quad : ∀ x : Fin 16 → ℝ, ∑ s, vdot x ((S s).mulVec x) ^ 2 = vdot x x ^ 2 := by
    intro x
    have hx := hX_pn x
    have hjoinA : ∀ s : Fin 10, vdot (join x 0) ((Pnew s).mulVec (join x 0)) =
        vdot x ((blockA (Pnew s)).mulVec x) := fun s => by
      rw [block_mulVec_join (pn1 s), Matrix.mulVec_zero, add_zero, vdot_join, vdot_zero_left, add_zero]
    simp_rw [hjoinA] at hx
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10] at hx
    have hsum_R9 : ∑ s : Fin 9, vdot x ((blockA (R9 s)).mulVec x) ^ 2 =
        vdot x ((blockA (Pnew 0)).mulVec x) ^ 2 +
        ∑ j : Fin 8, vdot x ((blockA (Pnew j.succ.succ)).mulVec x) ^ 2 := by
      rw [Fin.sum_univ_succ, hR9_0]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hR9_succ j]
    have hterm1 : vdot x ((blockA (Pnew 1)).mulVec x) ^ 2 = s0 ^ 2 * vdot x x ^ 2 := by
      rw [hA1, Matrix.smul_mulVec, Matrix.one_mulVec, vdot_smul_right]; ring
    have hsumS : ∑ s : Fin 9, vdot x ((blockA (R9 s)).mulVec x) ^ 2 =
        c ^ 2 * ∑ s : Fin 9, vdot x ((S s).mulVec x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [hAs_eq s, Matrix.smul_mulVec, vdot_smul_right]; ring
    have htot : c ^ 2 * ∑ s : Fin 9, vdot x ((S s).mulVec x) ^ 2 = c ^ 2 * vdot x x ^ 2 := by
      nlinarith [hx, hsum_R9, hterm1, hsumS, hcs_sq]
    exact mul_left_cancel₀ (pow_ne_zero 2 hc_ne) htot
  have hK : ∀ x y : Fin 16 → ℝ,
      Kform R x y = vdot x x * vdot y y - ∑ s, vdot ((S s).mulVec x) (Q16.mulVec y) ^ 2 := by
    intro x y
    have h22 := h22_pn x y
    have h22_comb : 2 * vdot x x * vdot y y - 4 * Kform R x y =
        2 * ∑ s : Fin 10, (vdot x ((blockA (Pnew s)).mulVec x) * vdot y ((blockC (Pnew s)).mulVec y) +
          2 * vdot x ((blockB (Pnew s)).mulVec y) ^ 2) := by
      rw [h22, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10] at h22_comb
    set z := Q16.mulVec y
    have hnz : vdot z z = vdot y y := vdot_mulVec_orth hQ16_2 y y
    have hP1_contrib : vdot x ((blockA (Pnew 1)).mulVec x) * vdot y ((blockC (Pnew 1)).mulVec y) +
        2 * vdot x ((blockB (Pnew 1)).mulVec y) ^ 2 =
        -(s0 ^ 2) * (vdot x x * vdot y y) + 2 * c ^ 2 * vdot x z ^ 2 := by
      rw [hA1, hC1, hB1, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.one_mulVec, vdot_smul_right, vdot_smul_right, vdot_smul_right]
      ring
    have hR9_contrib : ∀ s : Fin 9,
        vdot x ((blockA (R9 s)).mulVec x) * vdot y ((blockC (R9 s)).mulVec y) +
        2 * vdot x ((blockB (R9 s)).mulVec y) ^ 2 =
        -(c ^ 2) * (vdot x ((S s).mulVec x) * vdot z ((S s).mulVec z)) +
        2 * s0 ^ 2 * vdot ((S s).mulVec x) z ^ 2 := by
      intro s
      have hCz : vdot y ((Q16.transpose * S s * Q16).mulVec y) = vdot z ((S s).mulVec z) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← vdot_mulVec_left]
      have hBz : vdot x ((S s * Q16).mulVec y) = vdot ((S s).mulVec x) z := by
        rw [← Matrix.mulVec_mulVec, vdot_mulVec_symm (hS1 s)]
      rw [hAs_eq s, hCs_eq s, hBs_eq s]
      simp only [Matrix.smul_mulVec, vdot_smul_right]
      rw [hCz, hBz]; ring
    have hsum_R9 : (vdot x ((blockA (Pnew 0)).mulVec x) * vdot y ((blockC (Pnew 0)).mulVec y) +
          2 * vdot x ((blockB (Pnew 0)).mulVec y) ^ 2) +
        ∑ j : Fin 8, (vdot x ((blockA (Pnew j.succ.succ)).mulVec x) *
          vdot y ((blockC (Pnew j.succ.succ)).mulVec y) +
          2 * vdot x ((blockB (Pnew j.succ.succ)).mulVec y) ^ 2) =
        ∑ s : Fin 9, (vdot x ((blockA (R9 s)).mulVec x) * vdot y ((blockC (R9 s)).mulVec y) +
          2 * vdot x ((blockB (R9 s)).mulVec y) ^ 2) := by
      conv_rhs => rw [Fin.sum_univ_succ, hR9_0]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hR9_succ j]
    have hR9_tot : ∑ s : Fin 9,
        (vdot x ((blockA (R9 s)).mulVec x) * vdot y ((blockC (R9 s)).mulVec y) +
          2 * vdot x ((blockB (R9 s)).mulVec y) ^ 2) =
        -(c ^ 2) * (∑ s : Fin 9, vdot x ((S s).mulVec x) * vdot z ((S s).mulVec z)) +
        2 * s0 ^ 2 * (∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2) := by
      simp_rw [hR9_contrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS9_pol := S9_sum_sq_eq hS1 hS_quad x z
    rw [hnz] at hS9_pol
    have hcomm : ∑ s : Fin 9, vdot z ((S s).mulVec x) ^ 2 =
        ∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2 :=
      Finset.sum_congr rfl fun s _ => by rw [vdot_comm]
    rw [hcomm] at hS9_pol
    have hcomb1 : 2 * vdot x x * vdot y y - 4 * Kform R x y =
        2 * (-(s0 ^ 2) * (vdot x x * vdot y y) + 2 * c ^ 2 * vdot x z ^ 2 +
          (-(c ^ 2) * (∑ s : Fin 9, vdot x ((S s).mulVec x) * vdot z ((S s).mulVec z)) +
            2 * s0 ^ 2 * (∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2))) := by
      linarith [h22_comb, hP1_contrib, hsum_R9, hR9_tot]
    have hpol_sub : ∑ s : Fin 9, vdot x ((S s).mulVec x) * vdot z ((S s).mulVec z) =
        vdot x x * vdot y y + 2 * vdot x z ^ 2 - 2 * ∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2 := by
      linarith [hS9_pol]
    rw [hpol_sub] at hcomb1
    have halg : 2 * (-(s0 ^ 2) * (vdot x x * vdot y y) + 2 * c ^ 2 * vdot x z ^ 2 +
          (-(c ^ 2) * (vdot x x * vdot y y + 2 * vdot x z ^ 2 - 2 * ∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2) +
            2 * s0 ^ 2 * (∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2))) =
        (c ^ 2 + s0 ^ 2) * (4 * ∑ s : Fin 9, vdot ((S s).mulVec x) z ^ 2 - 2 * vdot x x * vdot y y) := by ring
    rw [halg, hcs_sq, one_mul] at hcomb1
    linarith
  exact finish_of_S9_Q h1 h2 h3 S hS1 hS2 hS3 Q16 hQ16_2 hQ16_1 hK

lemma d8_finish {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (q1 : ∀ s, (Q s).transpose = Q s) (q2 : ∀ s, Q s * Q s = 1)
    (q3 : ∀ s t, s ≠ t → Q s * Q t = -(Q t * Q s))
    (hquad : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Q s).mulVec (join x y)) ^ 2)
    (Lp : Submodule ℝ (Fin 32 → ℝ))
    (hLp_def : ∀ z, z ∈ Lp ↔ z ∈ Lsub ∧ (Q 0).mulVec z = z)
    (Wm : Submodule ℝ (Fin 32 → ℝ))
    (hWm_def : ∀ z, z ∈ Wm ↔ ∃ y ∈ Lsub, (1 / 2 : ℝ) • (y - (Q 0).mulVec y) = z)
    (hLp8 : Module.finrank ℝ Lp = 8) (hWm8 : Module.finrank ℝ Wm = 8)
    (hbeta : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((Q k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_) :
    H2Conclusion R := by
  obtain ⟨O9, hO9_1, hO9_2, hR'1_zero⟩ := d8_universal_normal Q Lp Wm hLp8 hWm8 hbeta
  let O10 := extendOrth9 O9
  have ⟨hO10_1, hO10_2⟩ := extendOrth9_orth hO9_1 hO9_2
  let R' := rotClifford O10 Q
  have r1 : ∀ s, (R' s).transpose = R' s := rotClifford_symm O10 Q q1
  have r2 : ∀ s, R' s * R' s = 1 := rotClifford_sq hO10_1 Q q2 q3
  have r3 : ∀ s t, s ≠ t → R' s * R' t = -(R' t * R' s) :=
    fun _ _ hst => rotClifford_anti hO10_1 Q q2 q3 hst
  have hR'0_eq : R' 0 = Q 0 := rotClifford_extendOrth9_zero O9 Q
  have hquadR' : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((R' s).mulVec (join x y)) ^ 2 := by
    intro x y; rw [rotClifford_sum_sq hO10_2 Q]; exact hquad x y
  have hLR' : ∀ z ∈ Lsub, ∑ s, vdot z ((R' s).mulVec z) ^ 2 = vdot z z ^ 2 := by
    intro z hz
    have hq := hquadR' (left16 z) 0
    rw [← eq_join_of_mem_Lsub hz, vdot_zero_left, add_zero, Kform_zero_right R, mul_zero,
      sub_zero, vdot_left16_of_mem_Lsub hz] at hq
    exact hq.symm
  have hbetaR' : ∀ v ∈ Lp, ∀ w_ ∈ Wm,
      ∑ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ ^ 2 = vdot v v * vdot w_ w_ := by
    intro v hv w_ hw_
    have hrow : ∀ k : Fin 9, vdot ((R' k.succ).mulVec v) w_ =
        ∑ l : Fin 9, O9 k l * vdot ((Q l.succ).mulVec v) w_ := by
      intro k
      rw [show R' k.succ = ∑ l : Fin 9, O9 k l • Q l.succ from rotClifford_extendOrth9_succ O9 Q k,
        Matrix.sum_mulVec, vdot_sum_left]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.smul_mulVec, vdot_smul_left]
    simp_rw [hrow]
    let vec : Fin 9 → ℝ := fun l => vdot ((Q l.succ).mulVec v) w_
    have hvec : vdot vec vec = vdot v v * vdot w_ w_ := by simpa [vdot, sq, vec] using hbeta v hv w_ hw_
    simpa [vdot, Matrix.mulVec, dotProduct, sq, vec] using (vdot_mulVec_orth hO9_2 vec vec).trans hvec
  have hLp_R' : ∀ z, z ∈ Lp ↔ z ∈ Lsub ∧ (R' 0).mulVec z = z := fun z => by rw [hR'0_eq]; exact hLp_def z
  have hWm_R' : ∀ z, z ∈ Wm ↔ ∃ y ∈ Lsub, (1 / 2 : ℝ) • (y - (R' 0).mulVec y) = z :=
    fun z => by rw [hR'0_eq]; exact hWm_def z
  obtain ⟨lam, hlam⟩ := d8_proportional_wp R' r1 r2 r3 hLR' Lp hLp_R' Wm hWm_R' hLp8 hbetaR' hR'1_zero
  have hstep1 := d8_step1_blocks R' r1 r2 r3 Lp hLp_R' Wm hWm_R' hR'1_zero lam hlam
  dsimp only at hstep1
  obtain ⟨⟨hc_pos, hcs_sq⟩, ⟨hPn0, hPn1, hPn_tail⟩, ⟨hA1, hB1, hC1, hQ16_1, hQ16_2⟩,
    ⟨hA0_Lp, hA0_M⟩⟩ := hstep1
  let c : ℝ := 1 / Real.sqrt (1 + lam ^ 2)
  let s0 : ℝ := lam / Real.sqrt (1 + lam ^ 2)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hcs_lam : c ^ 2 * (1 + lam ^ 2) = 1 := by
    have hd_pos : 0 < 1 + lam ^ 2 := by positivity
    simp only [c, one_div, inv_pow, Real.sq_sqrt (le_of_lt hd_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hd_pos)
  let Pnew := rotClifford (rot01Mat c s0) R'
  let Q16 : Matrix (Fin 16) (Fin 16) ℝ := (1 / c) • blockB (Pnew 1)
  have ⟨hOrot_1, hOrot_2⟩ := rot01Mat_orth hcs_sq
  have pn1 : ∀ s, (Pnew s).transpose = Pnew s := rotClifford_symm (rot01Mat c s0) R' r1
  have pn2 : ∀ s, Pnew s * Pnew s = 1 := rotClifford_sq hOrot_1 R' r2 r3
  have pn3 : ∀ s t, s ≠ t → Pnew s * Pnew t = -(Pnew t * Pnew s) :=
    fun _ _ hst => rotClifford_anti hOrot_1 R' r2 r3 hst
  have hquadPn : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Pnew s).mulVec (join x y)) ^ 2 := by
    intro x y; rw [rotClifford_sum_sq hOrot_2 R']; exact hquadR' x y
  let R9 : Fin 9 → Matrix (Fin 32) (Fin 32) ℝ := fun s =>
    Fin.cases (Pnew 0) (fun j => Pnew j.succ.succ) s
  have hR9_symm : ∀ s, (R9 s).transpose = R9 s := fun s => Fin.cases (pn1 0) (fun j => pn1 _) s
  have hR9_sq : ∀ s, R9 s * R9 s = 1 := fun s => Fin.cases (pn2 0) (fun j => pn2 _) s
  have hR9_anti : ∀ s t, s ≠ t → R9 s * R9 t = -(R9 t * R9 s) := by
    intro s t
    refine Fin.cases ?_ (fun i => ?_) s <;> refine Fin.cases ?_ (fun j => ?_) t <;> intro hst
    · exact (hst rfl).elim
    · exact pn3 0 j.succ.succ (Fin.succ_ne_zero _).symm
    · exact pn3 i.succ.succ 0 (Fin.succ_ne_zero _)
    · exact pn3 i.succ.succ j.succ.succ (fun h => hst (congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ h))))
  have hR9_anti_Qp : ∀ s, Pnew 1 * R9 s = -(R9 s * Pnew 1) := by
    intro s
    refine Fin.cases (pn3 1 0 (by decide)) (fun j => pn3 1 j.succ.succ ?_) s
    intro h; exact Fin.succ_ne_zero j (Fin.succ_injective _ h.symm)
  have hR9_C : ∀ s, blockC (R9 s) = -(Q16.transpose * blockA (R9 s) * Q16) := by
    intro s
    have h12 : blockB (Pnew 1 * R9 s) + blockB (R9 s * Pnew 1) = 0 := by
      rw [hR9_anti_Qp s]; ext i j; simp [blockB]
    rw [block_mul_B, block_mul_B, hA1, hB1, hC1] at h12
    have h0 : c • (Q16 * blockC (R9 s) + blockA (R9 s) * Q16) = 0 := by
      have h12a : (s0 • (1 : Matrix (Fin 16) (Fin 16) ℝ)) * blockB (R9 s) = s0 • blockB (R9 s) := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      have h12b : blockB (R9 s) * ((-s0) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) = (-s0) • blockB (R9 s) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      have h12c : (c • Q16) * blockC (R9 s) = c • (Q16 * blockC (R9 s)) := Matrix.smul_mul ..
      have h12d : blockA (R9 s) * (c • Q16) = c • (blockA (R9 s) * Q16) := Matrix.mul_smul ..
      rw [h12a, h12b, h12c, h12d] at h12
      ext i j
      have hij := congrFun (congrFun h12 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢; linarith
    have h1' := (smul_eq_zero.1 h0).resolve_left hc_ne
    have h2' := congrArg (fun X => Q16.transpose * X) h1'
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hQ16_2, Matrix.one_mul, Matrix.mul_zero] at h2'
    ext i j; have hij := congrFun (congrFun h2' i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.mul_assoc] at hij ⊢; linarith
  let Ms : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun s =>
    blockB (R9 s) + (s0 / c) • (blockA (R9 s) * Q16)
  have hMs_trace : ∀ s, (1 / c ^ 2) * (blockA (R9 s) * blockA (R9 s)).trace +
      (Ms s * (Ms s).transpose).trace = 16 := by
    intro s
    have h11 : blockA (Pnew 1 * R9 s) + blockA (R9 s * Pnew 1) = 0 := by
      rw [hR9_anti_Qp s]; ext i j; simp [blockA]
    rw [block_mul_A (hR9_symm s), block_mul_A (pn1 1), hA1, hB1] at h11
    have hskew : Ms s * Q16.transpose + (Ms s * Q16.transpose).transpose = 0 := by
      have hA_symm := blockA_symm (hR9_symm s)
      have hmul_eq : Ms s * Q16.transpose + (Ms s * Q16.transpose).transpose =
          blockB (R9 s) * Q16.transpose + Q16 * (blockB (R9 s)).transpose +
          (2 * (s0 / c)) • blockA (R9 s) := by
        have hAQ : (blockA (R9 s) * Q16) * Q16.transpose = blockA (R9 s) := by
          rw [Matrix.mul_assoc, hQ16_1, Matrix.mul_one]
        have hQA : Q16 * (Q16.transpose * blockA (R9 s)) = blockA (R9 s) := by
          rw [← Matrix.mul_assoc, hQ16_1, Matrix.one_mul]
        simp only [Ms, Matrix.add_mul, Matrix.smul_mul, hAQ,
          Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
          Matrix.transpose_transpose, hA_symm]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hmul_eq]
      have h11_simp : (2 * s0) • blockA (R9 s) +
          c • (Q16 * (blockB (R9 s)).transpose + blockB (R9 s) * Q16.transpose) = 0 := by
        have h11a : (s0 • (1 : Matrix (Fin 16) (Fin 16) ℝ)) * blockA (R9 s) = s0 • blockA (R9 s) := by
          rw [Matrix.smul_mul, Matrix.one_mul]
        have h11b : blockA (R9 s) * (s0 • (1 : Matrix (Fin 16) (Fin 16) ℝ)) = s0 • blockA (R9 s) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
        have h11c : (c • Q16) * (blockB (R9 s)).transpose = c • (Q16 * (blockB (R9 s)).transpose) :=
          Matrix.smul_mul ..
        have h11d : blockB (R9 s) * (c • Q16).transpose = c • (blockB (R9 s) * Q16.transpose) := by
          rw [Matrix.transpose_smul, Matrix.mul_smul]
        rw [h11a, h11b, h11c, h11d] at h11
        ext i j; have hij := congrFun (congrFun h11 i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
        linarith
      ext i j
      have hij := congrFun (congrFun h11_simp i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      have hstep : c * (2 * (s0 / c) * blockA (R9 s) i j) = 2 * s0 * blockA (R9 s) i j := by
        field_simp [hc_ne]
      have hmul : c * ((blockB (R9 s) * Q16.transpose) i j +
          (Q16 * (blockB (R9 s)).transpose) i j + 2 * (s0 / c) * blockA (R9 s) i j) = 0 := by
        linarith
      exact (mul_eq_zero.1 hmul).resolve_left hc_ne
    have hsqA := block_mul_A (hR9_symm s) (M := R9 s)
    rw [hR9_sq s, blockA_one] at hsqA
    have htr1 : (blockA (R9 s) * blockA (R9 s) + blockB (R9 s) * (blockB (R9 s)).transpose).trace = 16 := by
      rw [← hsqA]; simp [Matrix.trace, Matrix.diag]
    have hBs_eq : blockB (R9 s) = Ms s - (s0 / c) • (blockA (R9 s) * Q16) := by ext i j; simp [Ms]
    let K := Ms s * Q16.transpose
    have hKsk : K.transpose = -K := by
      ext i j; have hij := congrFun (congrFun hskew i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢; linarith
    have htrKA : (K * blockA (R9 s)).trace = 0 := by
      have h1' : (K * blockA (R9 s)).trace = ((K * blockA (R9 s)).transpose).trace :=
        (Matrix.trace_transpose _).symm
      rw [Matrix.transpose_mul, hKsk, blockA_symm (hR9_symm s), Matrix.mul_neg,
        Matrix.trace_neg] at h1'
      rw [Matrix.trace_mul_comm (blockA (R9 s)) K] at h1'
      linarith
    have htrBB : (blockB (R9 s) * (blockB (R9 s)).transpose).trace =
        (Ms s * (Ms s).transpose).trace + (s0 / c) ^ 2 * (blockA (R9 s) * blockA (R9 s)).trace := by
      rw [hBs_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        blockA_symm (hR9_symm s)]
      have hexp : (Ms s - (s0 / c) • (blockA (R9 s) * Q16)) *
          ((Ms s).transpose - (s0 / c) • (Q16.transpose * blockA (R9 s))) =
          Ms s * (Ms s).transpose - (s0 / c) • (K * blockA (R9 s)) -
          (s0 / c) • ((K * blockA (R9 s)).transpose) +
          ((s0 / c) ^ 2) • (blockA (R9 s) * blockA (R9 s)) := by
        have h1' : (blockA (R9 s) * Q16) * (Q16.transpose * blockA (R9 s)) =
            blockA (R9 s) * blockA (R9 s) := by
          calc (blockA (R9 s) * Q16) * (Q16.transpose * blockA (R9 s))
              = blockA (R9 s) * (Q16 * Q16.transpose) * blockA (R9 s) := by simp [Matrix.mul_assoc]
            _ = blockA (R9 s) * blockA (R9 s) := by rw [hQ16_1, Matrix.mul_one]
        have h2' : (blockA (R9 s) * Q16) * (Ms s).transpose = (K * blockA (R9 s)).transpose := by
          simp [K, Matrix.transpose_mul, blockA_symm (hR9_symm s), Matrix.mul_assoc]
        have h3' : Ms s * (Q16.transpose * blockA (R9 s)) = K * blockA (R9 s) := by
          simp [K, Matrix.mul_assoc]
        set X1 := Ms s
        set X2 := blockA (R9 s) * Q16
        set X3 := Q16.transpose * blockA (R9 s)
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, h1', h2', h3']; abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_transpose, htrKA]
      simp only [smul_eq_mul, mul_zero, sub_zero]
    rw [Matrix.trace_add, htrBB] at htr1
    have hcoeff : 1 + (s0 / c) ^ 2 = 1 / c ^ 2 := by field_simp [hc_ne]; linarith [hcs_sq]
    have hmul : (1 / c ^ 2) * (blockA (R9 s) * blockA (R9 s)).trace =
        (blockA (R9 s) * blockA (R9 s)).trace + (s0 / c) ^ 2 * (blockA (R9 s) * blockA (R9 s)).trace := by
      rw [← hcoeff]; ring
    linarith [htr1, hmul]
  let M : Submodule ℝ (Fin 32 → ℝ) :=
    { carrier := { w ∈ Lsub | ∀ v ∈ Lp, vdot w v = 0 }
      add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, fun v hv => by
        rw [vdot_add_left, ha.2 v hv, hb.2 v hv, add_zero]⟩
      zero_mem' := ⟨Lsub.zero_mem, fun _ _ => vdot_zero_left _⟩
      smul_mem' := fun c' {a} ha => ⟨Lsub.smul_mem c' ha.1, fun v hv => by
        rw [vdot_smul_left, ha.2 v hv, mul_zero]⟩ }
  have hLp_le : Lp ≤ Lsub := fun z hz => ((hLp_R' z).1 hz).1
  have ⟨hLsub_decomp, _⟩ := d8_split_Lsub Lp M hLp_le rfl
  have hPn0_sq : blockA (R9 0) * blockA (R9 0) = (c ^ 2) • 1 := by
    apply matrix_eq_of_mulVec_eq; intro x
    obtain ⟨v, hv, w, hw, hvw⟩ := hLsub_decomp (join x 0) (mem_Lsub_join x)
    have hx_split : x = left16 v + left16 w := by
      have := congrArg left16 hvw
      rw [show left16 (join x 0) = x from by funext i; exact join_castAdd x 0 i] at this; exact this
    change (blockA (Pnew 0) * blockA (Pnew 0)).mulVec x = ((c ^ 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ)).mulVec x
    rw [hx_split, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, hA0_Lp v hv, hA0_M w hw,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA0_Lp v hv, hA0_M w hw,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have htrA0 : (blockA (R9 0) * blockA (R9 0)).trace = 16 * c ^ 2 := by
    rw [hPn0_sq, Matrix.trace_smul]; simp [Matrix.trace, Matrix.diag, smul_eq_mul]; ring
  have htail_tr : ∑ j : Fin 8, (blockA (R9 j.succ) * blockA (R9 j.succ)).trace = 8 * 16 * c ^ 2 := by
    have htail_eq : ∀ j : Fin 8, R9 j.succ = R' j.succ.succ := fun j => hPn_tail j
    simp_rw [htail_eq]
    exact d8_step2_tail_trace R' r1 r2 r3 Lp hLp_R' Wm hWm_R' hLp8 hbetaR' hR'1_zero lam hlam
      (blockA (Pnew 0)) (blockA_symm (pn1 0)) c hc_pos hcs_lam M rfl hA0_Lp hA0_M
  have hMs_zero : ∀ s : Fin 9, Ms s = 0 := by
    have hsum_tr : ∑ s : Fin 9, (Ms s * (Ms s).transpose).trace = 0 := by
      have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun s _ => hMs_trace s
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fin.sum_univ_succ, htrA0, htail_tr] at htot
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
      have hcancel : (1 / c ^ 2) * (16 * c ^ 2 + 8 * 16 * c ^ 2) = 9 * 16 := by
        field_simp [hc_ne]; ring
      linarith
    have hnonneg : ∀ s : Fin 9, 0 ≤ (Ms s * (Ms s).transpose).trace := fun s => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    intro s
    exact matrix_eq_zero_of_mul_transpose_trace_zero (Ms s)
      ((Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnonneg t)).1 hsum_tr s (Finset.mem_univ s))
  let S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun s => (1 / c) • blockA (R9 s)
  have hAs_eq : ∀ s, blockA (R9 s) = c • S s := fun s => by
    ext i j; simp only [S, Matrix.smul_apply, smul_eq_mul]; field_simp [hc_ne]
  have hBs_eq : ∀ s, blockB (R9 s) = (-s0) • (S s * Q16) := by
    intro s; have h0 := hMs_zero s; ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Ms, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      hAs_eq s, Matrix.smul_mul] at hij ⊢
    have : s0 / c * (c * (S s * Q16) i j) = s0 * (S s * Q16) i j := by field_simp [hc_ne]
    linarith
  have hCs_eq : ∀ s, blockC (R9 s) = (-c) • (Q16.transpose * S s * Q16) := fun s => by
    rw [hR9_C s, hAs_eq s]; ext i j; simp
  have hS1 : ∀ s, (S s).transpose = S s := fun s => by
    simp [S, Matrix.transpose_smul, blockA_symm (hR9_symm s)]
  have hS2 : ∀ s, S s * S s = 1 := by
    intro s
    have hsqA := block_mul_A (hR9_symm s) (M := R9 s)
    rw [hR9_sq s, blockA_one, hAs_eq s, hBs_eq s] at hsqA
    have hBB : ((-s0) • (S s * Q16)) * ((-s0) • (S s * Q16)).transpose = (s0 ^ 2) • (S s * S s) := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hS1 s, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1' : (S s * Q16) * (Q16.transpose * S s) = S s * S s := by
        calc (S s * Q16) * (Q16.transpose * S s) = S s * (Q16 * Q16.transpose) * S s := by simp [Matrix.mul_assoc]
          _ = S s * S s := by rw [hQ16_1, Matrix.mul_one]
      rw [h1']; congr 1; ring
    rw [hBB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← add_smul, hcs_sq, one_smul] at hsqA
    exact hsqA.symm
  have hS3 : ∀ s t, s ≠ t → S s * S t = -(S t * S s) := by
    intro s t hst
    have h11 : blockA (R9 s * R9 t) + blockA (R9 t * R9 s) = 0 := by
      rw [hR9_anti s t hst]; ext i j; simp [blockA]
    rw [block_mul_A (hR9_symm t), block_mul_A (hR9_symm s), hAs_eq s, hAs_eq t,
      hBs_eq s, hBs_eq t] at h11
    have hBst : ∀ u v, ((-s0) • (S u * Q16)) * ((-s0) • (S v * Q16)).transpose =
        (s0 ^ 2) • (S u * S v) := by
      intro u v
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hS1 v, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1' : (S u * Q16) * (Q16.transpose * S v) = S u * S v := by
        calc (S u * Q16) * (Q16.transpose * S v) = S u * (Q16 * Q16.transpose) * S v := by simp [Matrix.mul_assoc]
          _ = S u * S v := by rw [hQ16_1, Matrix.mul_one]
      rw [h1']; congr 1; ring
    rw [hBst s t, hBst t s] at h11
    ext i j; have hij := congrFun (congrFun h11 i) j
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    nlinarith [hcs_sq]
  exact d8_step3_final h1 h2 h3 Pnew pn1 hquadPn R9 S hS1 hS2 hS3 Q16 hQ16_1 hQ16_2 c s0
    hc_ne hcs_sq hA1 hB1 hC1 hAs_eq hBs_eq hCs_eq rfl (fun _ => rfl)

-- === 10. Case d = 0 and final assembly ===

lemma d0_block_form (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (q1 : ∀ s, (Q s).transpose = Q s) (q2 : ∀ s, Q s * Q s = 1)
    (q3 : ∀ s t, s ≠ t → Q s * Q t = -(Q t * Q s))
    (hQ0 : ∀ z ∈ Lsub, (Q 0).mulVec z = z) :
    blockA (Q 0) = 1 ∧ blockB (Q 0) = 0 ∧ blockC (Q 0) = -1 ∧
      (∀ k : Fin 9, blockA (Q k.succ) = 0 ∧ blockC (Q k.succ) = 0) := by
  have hA0 : blockA (Q 0) = 1 := by
    apply matrix_eq_of_mulVec_eq; intro x
    have h := hQ0 (join x 0) (mem_Lsub_join x)
    rw [block_mulVec_join (q1 0)] at h
    funext i; have hi := congrFun h (Fin.castAdd 16 i); simpa [join_castAdd, Matrix.one_mulVec] using hi
  have hB0 : blockB (Q 0) = 0 := by
    have hsqA := block_mul_A (q1 0) (M := Q 0)
    rw [q2 0, blockA_one, hA0, Matrix.one_mul] at hsqA
    have hBB0 : blockB (Q 0) * (blockB (Q 0)).transpose = 0 := by
      ext i j; have hij := congrFun (congrFun hsqA i) j; simp at hij ⊢; linarith
    exact matrix_eq_zero_of_mul_transpose_trace_zero _ (by rw [hBB0, Matrix.trace_zero])
  have hAk : ∀ k : Fin 9, blockA (Q k.succ) = 0 := by
    intro k
    have h11 : blockA (Q 0 * Q k.succ) + blockA (Q k.succ * Q 0) = 0 := by
      rw [q3 0 k.succ (Fin.succ_ne_zero k).symm]; ext i j; simp [blockA]
    rw [block_mul_A (q1 _), block_mul_A (q1 0), hA0, hB0, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero] at h11
    ext i j; have hij := congrFun (congrFun h11 i) j; simp at hij ⊢; linarith
  have hBk_orth : ∀ k : Fin 9, blockB (Q k.succ) * (blockB (Q k.succ)).transpose = 1 := by
    intro k
    have hsqA := block_mul_A (q1 k.succ) (M := Q k.succ)
    rw [q2 k.succ, blockA_one, hAk k, Matrix.zero_mul, zero_add] at hsqA
    exact hsqA.symm
  have hC0 : blockC (Q 0) = -1 := by
    have hA1 : blockA (Q 1) = 0 := hAk 0
    have h12 : blockB (Q 0 * Q 1) + blockB (Q 1 * Q 0) = 0 := by
      rw [q3 0 1 (by decide)]; ext i j; simp [blockB]
    rw [block_mul_B, block_mul_B, hA0, hB0, hA1, Matrix.one_mul, Matrix.zero_mul,
      Matrix.zero_mul, add_zero, zero_add] at h12
    have hB1T : (blockB (Q 1)).transpose * blockB (Q 1) = 1 := orth_comm (hBk_orth 0)
    have h := congrArg (fun X => (blockB (Q 1)).transpose * X) h12
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hB1T, Matrix.one_mul, Matrix.mul_zero] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp at hij ⊢; linarith
  have hCk : ∀ k : Fin 9, blockC (Q k.succ) = 0 := by
    intro k
    have hsqB := block_mul_B (M := Q k.succ) (N := Q k.succ)
    rw [q2 k.succ, blockB_one, hAk k, Matrix.zero_mul, zero_add] at hsqB
    have hBkT : (blockB (Q k.succ)).transpose * blockB (Q k.succ) = 1 := orth_comm (hBk_orth k)
    have h := congrArg (fun X => (blockB (Q k.succ)).transpose * X) hsqB.symm
    rw [← Matrix.mul_assoc, hBkT, Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  exact ⟨hA0, hB0, hC0, fun k => ⟨hAk k, hCk k⟩⟩

lemma d0_both_finish {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (Q : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ)
    (q1 : ∀ s, (Q s).transpose = Q s) (q2 : ∀ s, Q s * Q s = 1)
    (q3 : ∀ s t, s ≠ t → Q s * Q t = -(Q t * Q s))
    (hquad : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Q s).mulVec (join x y)) ^ 2)
    (hQ0 : ∀ z ∈ Lsub, (Q 0).mulVec z = z)
    (O' : Matrix (Fin 10) (Fin 10) ℝ)
    (hO'1 : O' * O'.transpose = 1)
    (hQ'0 : ∀ z ∈ Lsub, (rotClifford O' (fun s => R45.transpose * Q s * R45) 0).mulVec z = z) :
    H2Conclusion R := by
  have ⟨hA0, hB0, hC0, hACk⟩ := d0_block_form Q q1 q2 q3 hQ0
  let P' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ := fun s => R45.transpose * Q s * R45
  have ⟨p'1, p'2, p'3, _⟩ := conj_R45_H2 h1 h2 Q q1 q2 q3 hquad
  let Q' := rotClifford O' P'
  have q'1 : ∀ s, (Q' s).transpose = Q' s := rotClifford_symm O' P' p'1
  have q'2 : ∀ s, Q' s * Q' s = 1 := rotClifford_sq hO'1 P' p'2 p'3
  have q'3 : ∀ s t, s ≠ t → Q' s * Q' t = -(Q' t * Q' s) :=
    fun _ _ hst => rotClifford_anti hO'1 P' p'2 p'3 hst
  have ⟨hA'0, hB'0, hC'0, _⟩ := d0_block_form Q' q'1 q'2 q'3 hQ'0
  have hQ'0_eq : Q' 0 = Q 0 := by
    apply matrix_eq_of_mulVec_eq; intro z
    rw [← join_left_right z, block_mulVec_join (q'1 0), block_mulVec_join (q1 0),
      hA'0, hB'0, hC'0, hA0, hB0, hC0]
  let Fmat : Matrix (Fin 32) (Fin 32) ℝ := R45 * Q 0 * R45.transpose
  have ⟨_, hR2⟩ := R45_orth
  have hFmat_eq : Fmat = ∑ s : Fin 10, O' 0 s • Q s := by
    have h := congrArg (fun M => R45 * M * R45.transpose) hQ'0_eq.symm
    change Fmat = R45 * (∑ s : Fin 10, O' 0 s • (R45.transpose * Q s * R45)) * R45.transpose at h
    rw [h, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc R45 * (R45.transpose * Q s * R45) * R45.transpose
        = (R45 * R45.transpose) * Q s * (R45 * R45.transpose) := by simp [Matrix.mul_assoc]
      _ = Q s := by rw [hR2, Matrix.one_mul, Matrix.mul_one]
  have hFmat_mv : ∀ x y : Fin 16 → ℝ, Fmat.mulVec (join x y) = join y x := by
    intro x y
    simp only [Fmat, ← Matrix.mulVec_mulVec]
    rw [R45_transpose_mulVec_join, block_mulVec_join (q1 0), hA0, hB0, hC0,
      Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.transpose_zero, Matrix.zero_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, add_zero, zero_add, R45_mulVec_join]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    congr 1
    · funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      have h2' : 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (x i + y i) - -(1 / Real.sqrt 2 * (y i - x i))) =
          ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (2 * y i) := by ring
      rw [h2', hsq]; ring
    · funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      have h2' : 1 / Real.sqrt 2 * (1 / Real.sqrt 2 * (x i + y i) + -(1 / Real.sqrt 2 * (y i - x i))) =
          ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (2 * x i) := by ring
      rw [h2', hsq]; ring
  have hO'00 : O' 0 0 = 0 := by
    have h := congrArg (fun M => left16 (M.mulVec (join (Pi.single 0 1) 0))) hFmat_eq
    rw [hFmat_mv, show left16 (join (0 : Fin 16 → ℝ) _) = 0 from by
      funext i; simp [left16, join_castAdd]] at h
    rw [Matrix.sum_mulVec, Fin.sum_univ_succ] at h
    have h0 := congrFun h 0
    simp only [left16, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul] at h0
    have htail : ∀ k : Fin 9, (Q k.succ).mulVec (join (Pi.single 0 1) 0) (Fin.castAdd 16 0) = 0 := by
      intro k
      rw [block_mulVec_join (q1 k.succ), (hACk k).1, Matrix.zero_mulVec, Matrix.mulVec_zero,
        add_zero, join_castAdd]; rfl
    have hhead : (Q 0).mulVec (join (Pi.single 0 1) 0) (Fin.castAdd 16 0) = 1 := by
      rw [block_mulVec_join (q1 0), hA0, hB0, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        join_castAdd]; simp
    simp_rw [htail, mul_zero, Finset.sum_const_zero, add_zero, hhead, mul_one] at h0
    exact h0.symm
  let u : Fin 9 → ℝ := fun k => O' 0 k.succ
  have hu1 : vdot u u = 1 := by
    have h00 := congrFun (congrFun hO'1 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true,
      Fin.sum_univ_succ, hO'00, mul_zero, zero_add] at h00
    exact h00
  obtain ⟨O9, hO9_1, hO9_2, hO9_row⟩ := exists_orth_first_row 0 hu1
  let O10 := extendOrth9 O9
  have ⟨hO10_1, hO10_2⟩ := extendOrth9_orth hO9_1 hO9_2
  let Q'' := rotClifford O10 Q
  have q''1 : ∀ s, (Q'' s).transpose = Q'' s := rotClifford_symm O10 Q q1
  have q''2 : ∀ s, Q'' s * Q'' s = 1 := rotClifford_sq hO10_1 Q q2 q3
  have q''3 : ∀ s t, s ≠ t → Q'' s * Q'' t = -(Q'' t * Q'' s) :=
    fun _ _ hst => rotClifford_anti hO10_1 Q q2 q3 hst
  have hQ''0 : Q'' 0 = Q 0 := rotClifford_extendOrth9_zero O9 Q
  have hQ''1 : Q'' 1 = Fmat := by
    change rotClifford O10 Q (0 : Fin 9).succ = Fmat
    rw [rotClifford_extendOrth9_succ, hFmat_eq]
    conv_rhs => rw [Fin.sum_univ_succ, hO'00, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun k _ => by rw [hO9_row k]
  have hQ''_block : ∀ k : Fin 9, blockA (Q'' k.succ) = 0 ∧ blockC (Q'' k.succ) = 0 := by
    have ⟨_, _, _, hAC''⟩ := d0_block_form Q'' q''1 q''2 q''3 (fun z hz => by rw [hQ''0]; exact hQ0 z hz)
    exact hAC''
  have hB1_eq : blockB (Q'' 1) = 1 := by
    apply matrix_eq_of_mulVec_eq; intro y
    have h := hFmat_mv 0 y
    rw [← hQ''1, block_mulVec_join (q''1 1), Matrix.mulVec_zero, zero_add] at h
    funext i; have hi := congrFun h (Fin.castAdd 16 i); simpa [join_castAdd, Matrix.one_mulVec] using hi
  let J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ := fun k => blockB (Q'' k.succ.succ)
  have hJsk : ∀ k, (J k).transpose = -J k := by
    intro k
    have h11 : blockA (Q'' 1 * Q'' k.succ.succ) + blockA (Q'' k.succ.succ * Q'' 1) = 0 := by
      rw [q''3 1 k.succ.succ (fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h.symm))]
      ext i j; simp [blockA]
    have hA1'' : blockA (Q'' 1) = 0 := (hQ''_block 0).1
    rw [block_mul_A (q''1 _), block_mul_A (q''1 1), hA1'', (hQ''_block k.succ).1,
      Matrix.zero_mul, zero_add, zero_add, hB1_eq,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h11
    ext i j; have hij := congrFun (congrFun h11 i) j; simp [J] at hij ⊢; linarith
  have hJsq : ∀ k, J k * J k = -1 := by
    intro k
    have hsqA := block_mul_A (q''1 k.succ.succ) (M := Q'' k.succ.succ)
    rw [q''2 k.succ.succ, blockA_one, (hQ''_block k.succ).1, Matrix.zero_mul, zero_add] at hsqA
    have h1' : J k * (-J k) = 1 := by rw [← hJsk k]; exact hsqA.symm
    rw [Matrix.mul_neg] at h1'
    exact eq_neg_of_add_eq_zero_left (by rw [← neg_neg (J k * J k)]; simp [h1'])
  have hJanti : ∀ k l, k ≠ l → J k * J l = -(J l * J k) := by
    intro k l hkl
    have h11 : blockA (Q'' k.succ.succ * Q'' l.succ.succ) +
        blockA (Q'' l.succ.succ * Q'' k.succ.succ) = 0 := by
      rw [q''3 _ _ (fun h => hkl (Fin.succ_injective _ (Fin.succ_injective _ h)))]
      ext i j; simp [blockA]
    rw [block_mul_A (q''1 _), block_mul_A (q''1 _), (hQ''_block k.succ).1, (hQ''_block l.succ).1,
      Matrix.zero_mul, zero_add, zero_add] at h11
    change J k * (J l).transpose + J l * (J k).transpose = 0 at h11
    rw [hJsk l, hJsk k, Matrix.mul_neg, Matrix.mul_neg] at h11
    ext i j; have hij := congrFun (congrFun h11 i) j; simp at hij ⊢; linarith
  have hquadQ'' : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Q'' s).mulVec (join x y)) ^ 2 := by
    intro x y; rw [rotClifford_sum_sq hO10_2 Q]; exact hquad x y
  have ⟨_, _, h22_Q''⟩ := extract_hX_hY_h22 q''1 hquadQ''
  left
  refine ⟨J, hJsk, hJsq, hJanti, R_eq_left_of_Kform h1 h2 h3 J hJsk ?_⟩
  intro x y
  have h22 := h22_Q'' x y
  have h22_comb : 2 * vdot x x * vdot y y - 4 * Kform R x y =
      2 * ∑ s : Fin 10, (vdot x ((blockA (Q'' s)).mulVec x) * vdot y ((blockC (Q'' s)).mulVec y) +
        2 * vdot x ((blockB (Q'' s)).mulVec y) ^ 2) := by
    rw [h22, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have h10 : (Fin.succ 0 : Fin 10) = 1 := rfl
  have hA1'' : blockA (Q'' 1) = 0 := (hQ''_block 0).1
  have hC1'' : blockC (Q'' 1) = 0 := (hQ''_block 0).2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h10, hQ''0, hA0, hB0, hC0, hA1'', hC1'', hB1_eq] at h22_comb
  have htail : ∀ k : Fin 8,
      vdot x ((blockA (Q'' k.succ.succ)).mulVec x) * vdot y ((blockC (Q'' k.succ.succ)).mulVec y) +
      2 * vdot x ((blockB (Q'' k.succ.succ)).mulVec y) ^ 2 =
      2 * vdot y ((J k).mulVec x) ^ 2 := by
    intro k
    rw [(hQ''_block k.succ).1, (hQ''_block k.succ).2, Matrix.zero_mulVec, vdot_zero_right, zero_mul,
      zero_add]
    congr 1
    change vdot x ((J k).mulVec y) ^ 2 = vdot y ((J k).mulVec x) ^ 2
    rw [vdot_comm y, vdot_mulVec_skew (hJsk k) x y, neg_sq]
  simp_rw [htail] at h22_comb
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, vdot_zero_right,
    vdot_neg_right, mul_zero, zero_add, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    ← Finset.mul_sum] at h22_comb
  linarith

-- === 11. Master Theorem and OMA.solution ===

theorem H2_proved : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro R P h1 h2 h3 p1 p2 p3 hquad_raw
  have hquad : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((P s).mulVec (join x y)) ^ 2 := by
    intro x y
    have hr := hquad_raw x y
    change (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
      ∑ s, (∑ a : Fin 32, ∑ b : Fin 32, P s a b * join x y a * join x y b) ^ 2 at hr
    rw [hr]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [← quad_eq_vdot]
  have hLP : ∀ z ∈ Lsub, ∑ s, vdot z ((P s).mulVec z) ^ 2 = vdot z z ^ 2 := by
    intro z hz
    have hq := hquad (left16 z) 0
    rw [← eq_join_of_mem_Lsub hz, vdot_zero_left, add_zero, Kform_zero_right R, mul_zero,
      sub_zero, vdot_left16_of_mem_Lsub hz] at hq
    exact hq.symm
  obtain ⟨O, hO1, hO2, hcases⟩ := d_dichotomy P p1 p2 p3 hLP
  let Q := rotClifford O P
  have q1 : ∀ s, (Q s).transpose = Q s := rotClifford_symm O P p1
  have q2 : ∀ s, Q s * Q s = 1 := rotClifford_sq hO1 P p2 p3
  have q3 : ∀ s t, s ≠ t → Q s * Q t = -(Q t * Q s) :=
    fun _ _ hst => rotClifford_anti hO1 P p2 p3 hst
  have hquadQ : ∀ x y : Fin 16 → ℝ,
      (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
        ∑ s, vdot (join x y) ((Q s).mulVec (join x y)) ^ 2 := by
    intro x y; rw [rotClifford_sum_sq hO2 P]; exact hquad x y
  rcases hcases with hQ0 | ⟨hLp8, hWm8, hbeta⟩
  · let P' : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ := fun s => R45.transpose * Q s * R45
    have ⟨p'1, p'2, p'3, hquadP'⟩ := conj_R45_H2 h1 h2 Q q1 q2 q3 hquadQ
    have hLP' : ∀ z ∈ Lsub, ∑ s, vdot z ((P' s).mulVec z) ^ 2 = vdot z z ^ 2 := by
      intro z hz
      have hq := hquadP' (left16 z) 0
      rw [← eq_join_of_mem_Lsub hz, vdot_zero_left, add_zero, Kform_zero_right R, mul_zero,
        sub_zero, vdot_left16_of_mem_Lsub hz] at hq
      exact hq.symm
    obtain ⟨O', hO'1, hO'2, hcases'⟩ := d_dichotomy P' p'1 p'2 p'3 hLP'
    let Q' := rotClifford O' P'
    have q'1 : ∀ s, (Q' s).transpose = Q' s := rotClifford_symm O' P' p'1
    have q'2 : ∀ s, Q' s * Q' s = 1 := rotClifford_sq hO'1 P' p'2 p'3
    have q'3 : ∀ s t, s ≠ t → Q' s * Q' t = -(Q' t * Q' s) :=
      fun _ _ hst => rotClifford_anti hO'1 P' p'2 p'3 hst
    have hquadQ' : ∀ x y : Fin 16 → ℝ,
        (vdot x x + vdot y y) ^ 2 - 4 * Kform R x y =
          ∑ s, vdot (join x y) ((Q' s).mulVec (join x y)) ^ 2 := by
      intro x y; rw [rotClifford_sum_sq hO'2 P']; exact hquadP' x y
    rcases hcases' with hQ'0 | ⟨hLp'8, hWm'8, hbeta'⟩
    · exact d0_both_finish h1 h2 h3 Q q1 q2 q3 hquadQ hQ0 O' hO'1 hQ'0
    · exact d8_finish h1 h2 h3 Q' q'1 q'2 q'3 hquadQ'
        { carrier := { z ∈ Lsub | (Q' 0).mulVec z = z }
          add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
          zero_mem' := ⟨Lsub.zero_mem, Matrix.mulVec_zero _⟩
          smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
        (fun _ => Iff.rfl)
        (LinearMap.range
          ({ toFun := fun z : Lsub => (1 / 2 : ℝ) • (z.1 - (Q' 0).mulVec z.1)
             map_add' := fun a b => by
               funext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
                 Pi.smul_apply, smul_eq_mul]; ring
             map_smul' := fun c a => by
               funext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply,
                 Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } : Lsub →ₗ[ℝ] (Fin 32 → ℝ)))
        (fun z => ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hyL, hy⟩ => ⟨⟨y, hyL⟩, hy⟩⟩)
        hLp'8 hWm'8 hbeta'
  · exact d8_finish h1 h2 h3 Q q1 q2 q3 hquadQ
      { carrier := { z ∈ Lsub | (Q 0).mulVec z = z }
        add_mem' := fun {a b} ha hb => ⟨Lsub.add_mem ha.1 hb.1, by rw [Matrix.mulVec_add, ha.2, hb.2]⟩
        zero_mem' := ⟨Lsub.zero_mem, Matrix.mulVec_zero _⟩
        smul_mem' := fun c {a} ha => ⟨Lsub.smul_mem c ha.1, by rw [Matrix.mulVec_smul, ha.2]⟩ }
      (fun _ => Iff.rfl)
      (LinearMap.range
        ({ toFun := fun z : Lsub => (1 / 2 : ℝ) • (z.1 - (Q 0).mulVec z.1)
           map_add' := fun a b => by
             funext i; simp only [Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
               Pi.smul_apply, smul_eq_mul]; ring
           map_smul' := fun c a => by
             funext i; simp only [SetLike.val_smul, Matrix.mulVec_smul, Pi.sub_apply,
               Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } : Lsub →ₗ[ℝ] (Fin 32 → ℝ)))
      (fun z => ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hyL, hy⟩ => ⟨⟨y, hyL⟩, hy⟩⟩)
      hLp8 hWm8 hbeta

end OssermanH2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OssermanH2.H2_proved
