import OMAStatements.S_mo_483854
import Mathlib
open OMA.S_mo_483854

open Matrix renaming mul_one → mOne, mul_assoc → mAssoc, mul_zero → mZero, mul_neg → mNeg, zero_mul → zMul, one_mul → oMul, neg_mul → nMul

namespace OMAH
open Matrix Finset

lemma count (n : ℕ) :
    2 * (univ.filter (λ p : Fin n × Fin n => p.1.val < p.2.val)).card = n * (n - 1) := by
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i.val < j.val then 1 else 0) = j.val := by
    intro j
    rw [← card_filter]
    have : (univ.filter (λ i : Fin n => i.val < j.val)) = Iio j := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_Iio]; rfl
    rw [this, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (λ j ↦ j) n, mul_comm, sum_range_id_mul_two]

lemma altq {n : ℕ} {K : Type} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (h1 : ∀ i j, A i j = -A j i) (h2 : ∀ i, A i i = 0) (x : Fin n → K) :
    ∑ k, ∑ l, x k * A k l * x l = 0 := by
  rw [← sum_product']
  refine sum_involution (λ p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; rw [h1 p.2 p.1]; ring
  · intro p _ hp heq
    apply hp
    have : p.1 = p.2 := by
      have := congrArg Prod.fst heq; simpa using this.symm
    rw [this, h2]; ring
  · intro p _; simp
  · intro p _; simp

lemma mob {K : Type} [Field K] (a b c d x y : K) (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  rw [div_sub_div _ _ hx hy]; congr 1; ring

lemma cr {K : Type} [Field K] (s : K) (h2 : (2:K) ≠ 0) (hs : s + 1 ≠ 0) :
    crossRatio 1 (-1) 0 ((s - 1) / (s + 1)) = s := by
  unfold crossRatio
  rw [show (1:K) - (s-1)/(s+1) = 2/(s+1) by field_simp; ring,
    show (-1:K) - (s-1)/(s+1) = -(2*s)/(s+1) by field_simp; ring]
  field_simp
  ring

lemma p6conv (r : ℕ) (K : Type 0) [CommRing K]
      (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K)
      (h1 : ∀ i j : Fin r, i ≠ j → A i j = 0 ∧ B i j = 0 ∧ C i j = 0 ∧ D i j = 0)
      (h2 : ∀ i : Fin r, D i i = -A i i) :
      (-B + Bᵀ = 0 ∧ A + Dᵀ = 0 ∧ -D + -Aᵀ = 0 ∧ C + -Cᵀ = 0) ∧
      (-(B * diagonal lam) + diagonal lam * Bᵀ = 0 ∧ A * diagonal lam + diagonal lam * Dᵀ = 0 ∧
       -(D * diagonal lam) + -(diagonal lam * Aᵀ) = 0 ∧ C * diagonal lam + -(diagonal lam * Cᵀ) = 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ext i j <;>
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul] <;>
      by_cases hij : i = j
    all_goals first
      | (subst hij; (try simp only [h2]); ring)
      | (obtain ⟨a1, b1, c1, d1⟩ := h1 i j hij
         obtain ⟨a2, b2, c2, d2⟩ := h1 j i (Ne.symm hij)
         simp [a1, b1, c1, d1, a2, b2, c2, d2])

end OMAH

open OMAH Matrix Finset in
set_option maxHeartbeats 2300000 in
theorem OMA.solution : type_of% @OMA.S_mo_483854.main := by
  have hN : ∀ n : ℕ, n ≥ 1 → (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n hn
    have h := congrArg (Nat.cast (R:=ℤ)) (Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd)
    simpa [Nat.cast_sub hn, mul_comm] using h
  refine ⟨?_, ?_, ?_, OMAH.count, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ g h A
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      unfold congAct
      have e : ∀ i j, (g * A * gᵀ) i j = ∑ k, ∑ l, g i k * A k l * g j l := by
        intro i j
        simp only [Matrix.mul_apply, transpose_apply, sum_mul]
        rw [sum_comm]
      refine ⟨λ i j ↦ ?_, λ i ↦ ?_⟩
      · rw [e, e, ← sum_neg_distrib, sum_comm]
        refine sum_congr rfl (λ k _ ↦ ?_)
        rw [← sum_neg_distrib]
        refine sum_congr rfl (λ l _ ↦ ?_)
        rw [h1 l k]; ring
      · rw [e]; exact altq A h1 h2 (g i)
    · simp [congAct]
    · simp [congAct, transpose_mul, mAssoc]
  · intro n K _ c A
    constructor
    · simp [congAct, transpose_smul, smul_smul]
    · simp [lieCong, transpose_smul, two_mul, add_smul]
  · intro n K _ g A B
    have pairing_trace : ∀ (A B : Matrix (Fin n) (Fin n) K),
      altPairing A B = Matrix.trace (Aᵀ * B) := by
      intro A B
      simp only [altPairing, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        transpose_apply]
      rw [sum_comm]
    rw [pairing_trace, pairing_trace]
    simp only [congAct, transpose_mul, transpose_transpose,
      mAssoc]
    rw [Matrix.trace_mul_comm g]
    simp only [mAssoc]
  · intro n k hk
    unfold naiveModuliBound
    rw [Nat.cast_sub hk]
    ring
  · intro n k hn hk hkN
    unfold naiveModuliBound
    have h2 := hN n (by omega)
    set N : ℕ := n * (n - 1) / 2
    zify at hkN hk hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by linarith : (0:ℤ) ≤ N - k - 3),
      mul_nonneg (sub_nonneg.mpr hn) (by linarith : (0:ℤ) ≤ n + 3)]
  · decide
  · intro n hn
    unfold naiveModuliBound
    have h2 := hN n (by omega)
    zify at hn
    simp only [Nat.cast_one]
    nlinarith
  · intro n hn
    unfold naiveModuliBound
    have h2 := hN n (by omega)
    zify at hn
    simp only [Nat.cast_ofNat]
    nlinarith

  · intro r K _ c A B C D
    simp only [lieCong, sympJ, fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_add, fromBlocks_smul, fromBlocks_inj]
    simp only [mZero, mOne, mNeg, zMul, oMul,
      nMul, add_zero, zero_add, smul_zero, smul_neg]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, h2⟩
      · have := congrArg (· + B) h1; simpa using this
      · have := congrArg (· + Cᵀ) h4; simpa using this.symm
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3, ?_, ?_⟩
      · rw [h1]; abel
      · have := congrArg Matrix.transpose h3
        simp only [transpose_add, transpose_transpose, transpose_smul,
          transpose_one] at this
        rw [← this]; abel
      · rw [h2]; abel
  · intro n K _ A Ainv B g ginv h1 h2 h3 h4
    have t1 : gᵀ * ginvᵀ = 1 := by rw [← transpose_mul, h4, transpose_one]
    have t2 : ginvᵀ * gᵀ = 1 := by rw [← transpose_mul, h3, transpose_one]
    simp only [congAct]
    refine ⟨?_, ?_, ?_⟩
    · calc g * A * gᵀ * (ginvᵀ * Ainv * ginv) = g * (A * (gᵀ * ginvᵀ) * Ainv) * ginv := by
            simp only [mAssoc]
        _ = 1 := by rw [t1, mOne, h1, mOne, h3]
    · calc ginvᵀ * Ainv * ginv * (g * A * gᵀ) = ginvᵀ * (Ainv * (ginv * g) * A) * gᵀ := by
            simp only [mAssoc]
        _ = 1 := by rw [h4, mOne, h2, mOne, t2]
    · calc ginvᵀ * Ainv * ginv * (g * B * gᵀ) = ginvᵀ * (Ainv * (ginv * g) * B) * gᵀ := by
            simp only [mAssoc]
        _ = _ := by rw [h4, mOne]
  · intro r K _ lam
    simp [sympJ, pencilB, fromBlocks_neg,
      fromBlocks_multiply, fromBlocks_one]
  · intro K _ a b c d x₁ x₂ x₃ x₄ hD h1 h2 h3 h4 h14 h23
    unfold crossRatio
    rw [mob a b c d _ _ h1 h3, mob a b c d _ _ h2 h4, mob a b c d _ _ h1 h4, mob a b c d _ _ h2 h3]
    have e14 : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr h14
    have e23 : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr h23
    field_simp
  · intro K _ r t h2 ht
    refine ⟨λ i ↦ if h : 3 ≤ i.val then (t ⟨i.val - 3, by omega⟩ - 1) / (t ⟨i.val - 3, by omega⟩ + 1)
      else if i.val = 0 then 1 else if i.val = 1 then -1 else 0, ?_⟩
    intro j h0 h1 h2' hj
    have e : (⟨j.val + 3 - 3, by omega⟩ : Fin (r - 3)) = j := by ext; simp
    simp only [show ¬ (3 ≤ 0) by omega, show ¬ (3 ≤ 1) by omega, show ¬ (3 ≤ 2) by omega,
      show 3 ≤ j.val + 3 by omega, dite_true, dite_false, if_true, if_false,
      show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, e]
    exact cr _ h2 (ht j)
  · intro r K _ _ lam A B C D _ hlam
    simp only [lieCong, sympJ, pencilB,
      fromBlocks_transpose,
      fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
      fromBlocks_inj]
    simp only [mZero, mOne, mNeg, zMul, oMul,
      nMul, add_zero, zero_add]
    constructor
    · rintro ⟨⟨e1, e2, _, e4⟩, ⟨f1, f2, _, f4⟩⟩
      rw [← Matrix.ext_iff] at e1 e2 e4 f1 f2 f4
      simp only [Matrix.add_apply, Matrix.neg_apply, transpose_apply, Matrix.zero_apply,
        mul_diagonal, diagonal_mul] at e1 e2 e4 f1 f2 f4
      have hD : ∀ i j, D i j = - A j i := λ i j ↦ by linear_combination e2 j i
      have hA (i j : Fin r) (hij : i ≠ j) : A i j = 0 := by
        have := f2 i j
        rw [hD j i] at this
        have h' : A i j * (lam j - lam i) = 0 := by linear_combination this
        exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (hlam j i hij.symm))
      refine ⟨λ i j hij ↦ ?_, λ i ↦ hD i i⟩
      have hl : lam j - lam i ≠ 0 := sub_ne_zero.mpr (hlam j i hij.symm)
      have hB : B i j = 0 := by
        have := f1 i j
        have h' : B i j * (lam j - lam i) = 0 := by linear_combination -this + lam i * e1 i j
        exact (mul_eq_zero.mp h').resolve_right hl
      have hC : C i j = 0 := by
        have := f4 i j
        have h' : C i j * (lam j - lam i) = 0 := by linear_combination this - lam i * e4 i j
        exact (mul_eq_zero.mp h').resolve_right hl
      exact ⟨hA i j hij, hB, hC, by rw [hD, hA j i hij.symm, neg_zero]⟩
    · rintro ⟨h1, h2⟩
      exact p6conv r K lam A B C D h1 h2
