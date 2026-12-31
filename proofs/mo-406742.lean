import OMAStatements.S_mo_406742
import Mathlib

namespace OMA.P_mo_406742
open OMA.S_mo_406742 Matrix Finset

lemma weights (m : ℕ) : (1/2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m+2) 3 : ℚ) := by
  have h (n : ℕ) (x : ℚ) : ∑ j : Fin n, (x - 2 * (j : ℚ))^2 =
      n * x^2 - 2*x*n*(n-1) + 2*n*(n-1)*(2*n-1)/3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring
  rw [sl2WeightSqSum, h, Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]
  ring

lemma skew_entries {m} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X) (i j : Fin m) :
    X j i = -X i j := congrFun₂ h i j

lemma skew_diag {m} {X : Matrix (Fin m) (Fin m) ℚ} (h : isSkew X) (i : Fin m) :
    X i i = 0 := by linarith [skew_entries h i i]

lemma skew_single {m} (a b : Fin m) :
    skewBasis a b = single a b (1:ℚ) - single b a 1 := by
  ext i j
  simp [skewBasis, single, eq_comm]

lemma so_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  simp only [soCoroot, skew_single, isSkew, transpose_sub, transpose_single]
  abel

lemma so_val (m : ℕ) (hm : 4 ≤ m) : soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  norm_num [soTraceForm, soCoroot, skew_single, sub_mul, mul_sub, single_mul_single_of_ne,
    Fin.ext_iff]

lemma adjoint (m) (X Y : Matrix (Fin m) (Fin m) ℚ) (hx : isSkew X) (hy : isSkew Y) :
    soAdTraceForm X Y = ((m:ℚ)-2)*soTraceForm X Y := by
  let d (i : Fin m) := (X*Y) i i
  let g (i j : Fin m) := d i+d j+2*(X i j*Y i j) - if i = j then 2*d i else 0
  have e (a b : Fin m) (h : a < b) :
      (lieBracket X (lieBracket Y (skewBasis a b))) a b = g a b := by
    have hd : ∑ k, Y b k * X k b = ∑ k, X b k * Y k b := congrFun₂ (show (Y*X)ᵀ = X*Y by
      rw [transpose_mul, hx, hy, neg_mul_neg]) b b
    simp [g, d, lieBracket, skewBasis, mul_apply, mul_sub, sub_mul, ite_and, h.ne, h.ne',
      skew_diag hy, sum_sub_distrib, hd]
    ring
  have h (i j : Fin m) : g i j = (if i < j then g i j else 0) + if j < i then g j i else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, h.not_gt]
    · simp [g, skew_diag hx]; ring
    · simp [g, h, h.not_gt, h.ne, h.ne', skew_entries hx j i, skew_entries hy j i]; ring
  have hp : 2 * (∑ i, ∑ j, if i < j then g i j else 0) = ∑ i, ∑ j, g i j := by
    rw [two_mul]
    nth_rw 2 [sum_comm]
    simp_rw [← sum_add_distrib, ← h]
  have ht : ∑ i, ∑ j, X i j * Y i j = -(X*Y).trace := by
    rw [← trace_neg, ← mul_neg, ← show Yᵀ = -Y from hy]
    rfl
  have hfull : ∑ i, ∑ j, g i j = (2*(m:ℚ)-4)*(X*Y).trace := by
    simp [g, d, sum_add_distrib, sum_sub_distrib, ← mul_sum, ht, Matrix.trace]
    ring
  simp +contextual only [soAdTraceForm, soTraceForm, e]
  linarith

end OMA.P_mo_406742

open OMA.P_mo_406742 OMA.S_mo_406742 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_406742.main := by
  refine ⟨weights, fun N hN c => ?_, fun m hm => ⟨fun X Y => ?_, fun X Y Z => ?_, fun X h hn => ?_,
    so_skew m hm, so_val m hm, fun a ha ⟨k, hk⟩ => ?_⟩, adjoint, fun m hm => ?_, fun n hn => ?_⟩
  · let f (i : Fin N) : ℕ := c i * (i.val+2).choose 3
    have hf : sl2TraceFormVal c = (∑ i, f i : ℕ) := by
      simp only [sl2TraceFormVal, f, mul_sum, Nat.cast_sum, Nat.cast_mul, ← weights, mul_left_comm]
    let one : Fin N := ⟨1, by omega⟩
    have hs (h : ∀ m : Fin N, 2 ≤ m.1 → c m = 0) : ∑ i, f i = c one := by
      rw [sum_eq_single one]
      · simp [f, one]
      · intro i _ hi
        have : i.val ≠ 1 := fun e => hi (Fin.ext e)
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · simp [f, h0]
        · simp [f, h i (by omega)]
      · simp
    rw [hf]
    norm_cast
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => (hs h2).trans h1⟩
    have h2 (i : Fin N) (hi : 2 ≤ i.val) : c i = 0 := by
      have hle : f i ≤ 2 := (single_le_sum (by simp) (mem_univ i)).trans h.le
      have : c i * 4 ≤ f i :=
        Nat.mul_le_mul_left (c i) (Nat.choose_le_choose 3 (show 4 ≤ i.val+2 by omega))
      omega
    exact ⟨hs h2 ▸ h, h2⟩
  · simp only [soTraceForm, trace_mul_comm X]
  · simp [soTraceForm, lieBracket, sub_mul, mul_sub, mul_assoc, trace_mul_comm Z]
  · have e : Xᴴ = -X := h
    have h1 := (posSemidef_conjTranspose_mul_self X).trace_nonneg.lt_of_ne'
      (mt trace_conjTranspose_mul_self_eq_zero_iff.1 hn)
    rw [e, neg_mul, trace_neg] at h1
    unfold soTraceForm
    linarith
  · rw [so_val] at hk
    obtain rfl : a = k := by linarith
    exact_mod_cast Int.cast_pos.1 ha
  · rw [adjoint _ _ _ (so_skew m hm) (so_skew m hm), so_val]
    have : (4:ℚ) ≤ m := by exact_mod_cast hm
    constructor <;> linarith
  · have h : slCoroot n hn = single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 -
        single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := by
      ext i j
      simp [slCoroot, single, eq_comm]
    have ht : (slCoroot n hn * slCoroot n hn).trace = 2 := by
      norm_num [h, sub_mul, mul_sub, single_mul_single_of_ne, Fin.ext_iff]
    refine ⟨by simp [h], by norm_num [slTraceForm, ht], ?_⟩
    simp [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type] at ht ⊢
    linarith
