import OMAStatements.S_mo_49878_c2

open OMA.S_mo_49878_c2
open Finset Polynomial
open scoped BigOperators

namespace OMA49878

noncomputable def L (p : ℚ[X]) : ℚ :=
  p.sum fun i a => a * _root_.bernoulli i

theorem L_add (p q : ℚ[X]) : L (p + q) = L p + L q := by
  unfold L
  apply Polynomial.sum_add_index <;> intros <;> ring

theorem L_smul (a : ℚ) (p : ℚ[X]) : L (a • p) = a * L p := by
  unfold L
  rw [Polynomial.sum_smul_index, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intros
    simp [smul_eq_mul, mul_assoc]
  · intro
    simp

theorem L_monomial (i : ℕ) (a : ℚ) :
    L (monomial i a) = a * _root_.bernoulli i := by
  simp [L, Polynomial.sum_monomial_index]

theorem L_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert a s ha ih => simp [ha, L_add, ih]

theorem L_shift_pow (m : ℕ) : L ((X + 1 : ℚ[X]) ^ m) = (-1 : ℚ)^m * _root_.bernoulli m := by
  rw [add_pow, L_sum]
  simp only [one_pow, mul_one, ← Nat.cast_smul_eq_nsmul]
  have h : ∀ i ∈ range (m + 1), L (X ^ i * (m.choose i : ℚ[X])) =
      (m.choose i : ℚ) * _root_.bernoulli i := by
    intro i hi
    rw [← C_eq_natCast, mul_comm, ← smul_eq_C_mul, L_smul, ← monomial_one_right_eq_X_pow, L_monomial]
    ring
  rw [Finset.sum_congr rfl h]
  rw [Finset.sum_range_succ, _root_.sum_bernoulli, Nat.choose_self]
  push_cast
  by_cases hm : m = 1
  · subst m
    norm_num [_root_.bernoulli_one]
  · rw [if_neg hm, zero_add, one_mul]
    rcases m.even_or_odd with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [bernoulli_eq_zero_of_odd ho (by obtain ⟨k, hk⟩ := ho; omega), mul_zero]

noncomputable def reflect (p : ℚ[X]) : ℚ[X] := p.comp (-1 - X)

theorem L_reflect (p : ℚ[X]) : L (reflect p) = L p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [reflect, add_comp, L_add, ← hp, ← hq]
  | monomial i a =>
    rw [reflect, monomial_comp, L_monomial, ← smul_eq_C_mul, L_smul]
    have h : (-1 - X : ℚ[X]) = (-1 : ℚ) • (X + 1) := by
      rw [smul_eq_C_mul]
      simp
      ring
    rw [h, _root_.smul_pow, L_smul, L_shift_pow, ← mul_assoc _ _ (_root_.bernoulli i), ← mul_pow]
    norm_num

noncomputable def t : ℚ[X] := X + X ^ 2

noncomputable def P (m : ℕ) : ℚ[X] :=
  ∑ n ∈ range (m + 1), (m - n).choose n • t ^ n

theorem P_succ (m : ℕ) : P (m+2) = P (m+1) + t * P m := by
  unfold P
  rw [Finset.sum_range_succ' (fun n => (m + 2 - n).choose n • t ^ n) (m+2),
    Finset.sum_range_succ' (fun n => (m + 1 - n).choose n • t ^ n) (m+1),
    Finset.mul_sum]
  simp only [Nat.sub_zero, Nat.choose_zero_right, one_nsmul, pow_zero]
  rw [add_right_comm _ 1, add_left_inj, ← Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j => (m + 2 - (j + 1)).choose (j + 1) • t ^ (j + 1))]
  have hz : (m + 2 - (m + 1 + 1)).choose (m + 1 + 1) = 0 := by
    apply Nat.choose_eq_zero_of_lt
    omega
  simp only [hz, zero_nsmul, add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have he : m + 2 - (n + 1) = (m - n) + 1 := by omega
  have he' : m + 1 - (n + 1) = m - n := by omega
  rw [he, he', Nat.choose_succ_succ', add_nsmul, pow_succ', mul_smul_comm, add_comm]

theorem P_closed (m : ℕ) :
    (1 + 2 * X) * P m = (X + 1) ^ (m + 1) - (-X) ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [P]; ring
  | one => norm_num [P, Finset.sum_range_succ]; ring
  | more m h₀ h₁ =>
    rw [P_succ, mul_add, show (1 + 2 * X) * (t * P m) = t * ((1 + 2 * X) * P m) by ring,
      h₀, h₁]
    simp only [pow_succ _ (m + 1), pow_succ _ (m + 2)]
    unfold t
    ring

theorem P_reflect (m : ℕ) : reflect (P m) = P m := by
  have ht : reflect t = t := by simp [reflect, t, add_comp, pow_comp]; ring
  induction m using Nat.twoStepInduction with
  | zero => simp [reflect, P]
  | one => norm_num [reflect, P, Finset.sum_range_succ]
  | more m h₀ h₁ =>
    rw [P_succ]
    change Polynomial.comp (P (m+1) + t * P m) (-1 - X) = _
    rw [add_comp, mul_comp]
    change reflect (P (m+1)) + reflect t * reflect (P m) = _
    rw [h₁, h₀, ht]

noncomputable def D (p : ℚ[X]) := p + X * p.derivative

theorem D_comp (p : ℚ[X]) : (reflect p).derivative = -reflect p.derivative := by
  simp [reflect, derivative_comp]

theorem D_P (m : ℕ) :
    2 * L (D (P m)) = (m + 1 : ℚ) * (L ((X+1)^m) + L ((-X)^m)) := by
  have hsym := L_reflect (D (P m))
  have hder := D_comp (P m)
  rw [P_reflect] at hder
  have hadd : D (P m) + reflect (D (P m)) = ((1 + 2 * X) * P m).derivative := by
    have hsub : reflect (D (P m)) = P m + (-1 - X) * reflect (P m).derivative := by
      change Polynomial.comp (P m + X * (P m).derivative) (-1 - X) = _
      rw [add_comp, mul_comp, X_comp]
      exact congrArg (fun q => q + (-1 - X) * reflect (P m).derivative) (P_reflect m)
    rw [hsub]
    have hneg : reflect (P m).derivative = -(P m).derivative := by
      simpa using (congrArg Neg.neg hder).symm
    rw [hneg]
    simp [D, derivative_mul, derivative_add]
    ring
  have h := congrArg L hadd
  rw [L_add, hsym, P_closed] at h
  have hdiff : (((X + 1) ^ (m + 1) - (-X) ^ (m + 1)) : ℚ[X]).derivative =
      (m + 1 : ℚ) • (((X+1)^m) + ((-X)^m)) := by
    simp [derivative_sub, derivative_pow, smul_eq_C_mul]
  rw [hdiff, L_smul, L_add] at h
  linarith

theorem D_t (n : ℕ) : L (D (t ^ n)) =
    ∑ k ∈ range (n+1), (n.choose k : ℚ) * ((n+k+1 : ℕ) : ℚ) * _root_.bernoulli (n+k) := by
  have ht : t ^ n = ∑ k ∈ range (n+1), (n.choose k : ℚ) • X ^ (n+k) := by
    rw [show t = X * (X + 1) by unfold t; ring, mul_pow, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [one_pow, mul_one, ← C_eq_natCast, smul_eq_C_mul, pow_add]
    ring
  have hDM (i : ℕ) (a : ℚ) :
      D (a • X ^ i) = (a * (i + 1)) • X ^ i := by
    cases i with
    | zero => simp [D]
    | succ i =>
      rw [D, derivative_smul, derivative_X_pow_succ, pow_succ]
      simp [smul_eq_C_mul]
      ring
  rw [ht]
  have hDs : D (∑ k ∈ range (n+1), (n.choose k : ℚ) • X ^ (n+k)) =
      ∑ k ∈ range (n+1), D ((n.choose k : ℚ) • X ^ (n+k)) := by
    simp only [D, derivative_sum, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hDs, L_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hDM, L_smul, ← monomial_one_right_eq_X_pow, L_monomial]
  push_cast
  ring

theorem pow_sign (n : ℕ) : (-1 : ℚ)^n * (-1 : ℚ)^n = 1 := by
  rw [← mul_pow]
  norm_num

theorem coefficient (m : ℕ) :
    (∑ n ∈ range (m / 2 + 1), (-1 : ℚ) ^ n * cSeq n * ((m-n).choose n : ℚ)) =
      (if m = 1 then 1 else 0) + (if Even m then ((m+1 : ℕ) : ℚ) * _root_.bernoulli m else 0) := by
  have hD : L (D (P m)) =
      ∑ n ∈ range (m+1), (-1 : ℚ)^n * cSeq n * ((m-n).choose n : ℚ) := by
    unfold P
    have h : D (∑ n ∈ range (m+1), (m-n).choose n • t^n) =
        ∑ n ∈ range (m+1), ((m-n).choose n : ℚ) • D (t^n) := by
      simp only [D, derivative_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [derivative_smul, ← Nat.cast_smul_eq_nsmul ℚ]
      simp [smul_add, smul_eq_C_mul] <;> ring
    rw [h, L_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [L_smul, D_t, cSeq, ← mul_assoc, pow_sign, one_mul, mul_comm]
  have hshort : (∑ n ∈ range (m / 2 + 1), (-1 : ℚ) ^ n * cSeq n * ((m-n).choose n : ℚ)) =
      ∑ n ∈ range (m+1), (-1 : ℚ)^n * cSeq n * ((m-n).choose n : ℚ) := by
    apply Finset.sum_subset (range_mono (by omega))
    intro n hn hnot
    rw [Nat.choose_eq_zero_of_lt (by simp at hn hnot; omega), Nat.cast_zero, mul_zero]
  rw [hshort, ← hD]
  have hneg : L ((-X : ℚ[X])^m) = (-1 : ℚ)^m * _root_.bernoulli m := by
    rw [show (-X : ℚ[X]) = (-1 : ℚ) • X by simp, _root_.smul_pow, L_smul,
      ← monomial_one_right_eq_X_pow, L_monomial, one_mul]
  have h := D_P m
  rw [L_shift_pow, hneg] at h
  rcases m.even_or_odd with he | ho
  · have hm : m ≠ 1 := by rintro rfl; exact (by decide : ¬ Even (1 : ℕ)) he
    rw [if_neg hm, if_pos he, zero_add]
    rw [he.neg_one_pow] at h
    push_cast
    linarith
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
    by_cases hm : m = 1
    · subst m
      norm_num [_root_.bernoulli_one] at h ⊢
      linarith
    · have hm' : 1 < m := by obtain ⟨k, hk⟩ := ho; omega
      rw [if_neg hm, add_zero]
      rw [bernoulli_eq_zero_of_odd ho hm'] at h
      simp at h
      linarith

theorem inverse (N : ℕ) :
    (Bm (N+1)).mulVec (fun i : Fin (N+1) => cSeq i.val) = Pi.single 0 1 := by
  funext i
  rw [Matrix.mulVec, dotProduct]
  simp only [Bm, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (if k ≤ i.val then (-1 : ℚ)^k * ((2*i.val+1-k).choose k : ℚ) else 0) * cSeq k)]
  have hsum : (∑ k ∈ range (i.val+1), (-1 : ℚ)^k * cSeq k * ((2*i.val+1-k).choose k : ℚ)) =
      ∑ k ∈ range (N+1), (if k ≤ i.val then (-1 : ℚ)^k * ((2*i.val+1-k).choose k : ℚ) else 0) * cSeq k := by
    trans ∑ k ∈ range (i.val+1), (if k ≤ i.val then (-1 : ℚ)^k * ((2*i.val+1-k).choose k : ℚ) else 0) * cSeq k
    · apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (by simp at hk; omega)]
      ring
    · apply Finset.sum_subset (range_mono i.isLt)
      intro k hk hnot
      rw [if_neg (by simp at hnot; omega), zero_mul]
  rw [← hsum]
  have h := coefficient (2*i.val+1)
  have ho : Odd (2*i.val+1) := ⟨i.val, by omega⟩
  rw [if_neg (Nat.not_even_iff_odd.mpr ho), add_zero] at h
  rw [show (2*i.val+1)/2 = i.val by omega] at h
  rw [h, Pi.single_apply]
  by_cases hi : i = 0
  · subst i
    simp
  · have hne : 2*i.val+1 ≠ 1 := by
      intro he
      apply hi
      apply Fin.ext
      change i.val = 0
      omega
    simp [hne, hi, Ne.symm hi]

theorem injective (N : ℕ) : Function.Injective (Bm (N+1)).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have h : 2*i.val+1-i.val = i.val+1 := by omega
    simp [Bm, h, Nat.choose_succ_self_right]
    exact ne_of_gt (by positivity)
  · intro i j hij
    have h : ¬ j.val ≤ i.val := by exact Nat.not_le.mpr hij
    simp [Bm, h, show ¬ j ≤ i from h ∘ Fin.val_fin_le.mpr]

theorem sum_pairs (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2*n), f k = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,
      Finset.sum_range_succ f (2*n+1), Finset.sum_range_succ f (2*n), ih,
      Finset.sum_range_succ]
    ring

theorem even_formula (n : ℕ) : cSeq (2*n) =
    ∑ j ∈ range (n+1), ((2*n).choose (2*j) : ℚ) * ((2*n+2*j+1 : ℕ) : ℚ) * _root_.bernoulli (2*n+2*j) := by
  rw [cSeq, (show Even (2*n) from ⟨n, by omega⟩).neg_one_pow, one_mul,
    Finset.sum_range_succ, sum_pairs, Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : Odd (2*n+(2*j+1)) := ⟨n+j, by omega⟩
  rw [bernoulli_eq_zero_of_odd h (by simp at hj; omega), mul_zero, add_zero]

theorem odd_formula (n : ℕ) : cSeq (2*n+1) = (if n = 0 then 1 else 0) -
    ∑ j ∈ range (n+1), ((2*n+1).choose (2*j+1) : ℚ) * ((2*n+2*j+3 : ℕ) : ℚ) *
      _root_.bernoulli (2*n+2*j+2) := by
  rw [cSeq, (show Odd (2*n+1) from ⟨n, by omega⟩).neg_one_pow,
    show 2*n+1+1 = 2*(n+1) by omega, sum_pairs, Finset.sum_add_distrib]
  have hzero :
      (∑ j ∈ range (n+1), ((2*n+1).choose (2*j) : ℚ) * ((2*n+1+2*j+1 : ℕ) : ℚ) *
        _root_.bernoulli (2*n+1+2*j)) = -(if n = 0 then 1 else 0) := by
    rw [Finset.sum_eq_single 0]
    · by_cases hn : n = 0
      · subst n
        norm_num [_root_.bernoulli_one]
      · rw [if_neg hn, bernoulli_eq_zero_of_odd ⟨n, by omega⟩ (by omega), mul_zero, neg_zero]
    · intro j hj hj0
      rw [bernoulli_eq_zero_of_odd ⟨n+j, by omega⟩ (by omega), mul_zero]
    · simp
  rw [hzero]
  simp only [show ∀ j : ℕ, 2*n+1+(2*j+1)+1 = 2*n+2*j+3 by intro; omega,
    show ∀ j : ℕ, 2*n+1+(2*j+1) = 2*n+2*j+2 by intro; omega]
  ring

def initial : Fin 8 → ℚ := ![1, 1/2, 1/3, 1/3, 8/15, 4/3, 512/105, 368/15]

theorem initial_eq : ∀ i : Fin 8, cSeq i.val = initial i := by
  have h : (Bm 8).mulVec initial = Pi.single 0 1 := by
    funext i
    fin_cases i <;> norm_num [Am, Bm, initial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose, Pi.single_apply, Fin.le_iff_val_le_val, -Fin.val_fin_le]
  exact congrFun (injective 7 ((inverse 7).trans h.symm))

end OMA49878

open OMA49878

theorem OMA.solution : type_of% @OMA.S_mo_49878_c2.main := by
  refine ⟨inverse, ?_, coefficient, even_formula, odd_formula, ?_, initial_eq, ?_⟩
  · intro N x hx i
    exact congrFun (injective N (hx.trans (inverse N).symm)) i
  · funext i
    fin_cases i <;> norm_num [Am, Bm, initial, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Nat.choose, Pi.single_apply, Fin.le_iff_val_le_val, -Fin.val_fin_le]
  · intro i
    rw [initial_eq]
    fin_cases i <;> norm_num [initial, Nat.factorial_succ]
