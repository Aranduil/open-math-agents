import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1

-- Step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1
-- Credit: @sashaMSU

/-!
## A nearly odd state and a missing even direction

In centered sum and difference coordinates the two copies of a state form
a matrix with even columns (in the difference variable). For an odd state
this matrix is skew-symmetric. We find an even kernel vector for the odd
part and bound the mass along it for the original matrix. A squared
distance estimate on the Gram matrix then gives the required energy.
-/

namespace QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

theorem double_double (i : F2) : (i+i)+(i+i) = -i := by
  have h : ∀ a : ZMod 5, (a+a)+(a+a) = -a := by decide
  funext k
  exact h (i k)

theorem double_half (i : F2) : (3 • i) + (3 • i) = i := by
  calc
    _ = ((i+i)+(i+i)) + i + i := by abel
    _ = i := by rw [double_double, neg_add_cancel, zero_add]

theorem selfneg (i : F2) (h : i = -i) : i = 0 := by
  have e := double_double i
  have d : i + i = 0 := eq_neg_iff_add_eq_zero.mp h
  rw [d, zero_add] at e
  exact h.trans e.symm

/-- Two copies in sum and difference coordinates. -/
noncomputable def tensor (q : F2 → ℂ) (x i : F2) : ℂ := q (x + i) * q (x - i)

theorem tensor_even (q : F2 → ℂ) (x i : F2) : tensor q x (-i) = tensor q x i := by
  rw [tensor, tensor, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

lemma pair_sum {α : Type} [AddCommMonoid α] (f : F2 → F2 → α) :
    (∑ x, ∑ i, f (x + i) (x - i)) = ∑ a, ∑ b, f a b := by
  let e : (F2 × F2) ≃ (F2 × F2) :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => (3 • p.1 + 3 • p.2, 3 • p.1 - 3 • p.2)
      left_inv := by
        rintro ⟨x, i⟩
        apply Prod.ext
        · change 3 • (x + i) + 3 • (x - i) = x
          calc
            _ = 3 • x + 3 • x := by abel
            _ = x := double_half x
        · change 3 • (x + i) - 3 • (x - i) = i
          calc
            _ = 3 • i + 3 • i := by abel
            _ = i := double_half i
      right_inv := by
        rintro ⟨x, i⟩
        apply Prod.ext
        · change (3 • x + 3 • i) + (3 • x - 3 • i) = x
          calc
            _ = 3 • x + 3 • x := by abel
            _ = x := double_half x
        · change (3 • x + 3 • i) - (3 • x - 3 • i) = i
          calc
            _ = 3 • i + 3 • i := by abel
            _ = i := double_half i }
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    e.sum_comp (fun p => f p.1 p.2)

noncomputable def corr (ψ : F2 → ℂ) (u w : F2) :=
  ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))

theorem gram_corr (q : F2 → ℂ) (i j : F2) :
    (∑ x, star (tensor q x i) * tensor q x j) = corr q (i - j) (i + j) := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun x => ?_
  change star (tensor q x i) * tensor q x j =
    star (q (x - i + (i + j) + (i - j))) * q (x - i + (i + j)) *
      (q (x - i + (i - j)) * star (q (x - i)))
  rw [show x - i + (i + j) + (i - j) = x + i by abel,
      show x - i + (i + j) = x + j by abel, show x - i + (i - j) = x - j by abel]
  simp only [tensor, star_mul]
  ring

end QNeg

namespace QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

/-- Removing the even part of the state gives a skew-symmetric tensor. -/
noncomputable def oddPart (q : F2 → ℂ) (i : F2) := (q i - q (-i)) / 2

lemma odd_neg (q : F2 → ℂ) (i : F2) : oddPart q (-i) = -oddPart q i := by
  simp only [oddPart, neg_neg]
  ring

lemma odd_skew (q : F2 → ℂ) (i j : F2) :
    tensor (oddPart q) i j = -tensor (oddPart q) j i := by
  rw [tensor, tensor, add_comm i j, ← neg_sub j i, odd_neg, mul_neg]

lemma odd_even (q : F2 → ℂ) (i j : F2) :
    tensor (oddPart q) (-i) j = tensor (oddPart q) i j := by
  rw [odd_skew q (-i), tensor_even, ← odd_skew]

lemma odd_mass (q : F2 → ℂ) (hn : IsNormalized q)
    (hw : (∑ x, star (q (-x)) * q x).re ≤ 1 - 2 * Real.sqrt (24 / 25)) :
    24 / 25 ≤ (∑ x, ‖oddPart q x‖ ^ 2) ^ 2 := by
  have hp (x : F2) : 4 * ‖oddPart q x‖ ^ 2 =
      ‖q x‖ ^ 2 + ‖q (-x)‖ ^ 2 - 2 * (star (q (-x)) * q x).re := by
    rw [oddPart, Complex.sq_norm, Complex.normSq_div, ← Complex.sq_norm (2 : ℂ),
        Complex.norm_two, Complex.normSq_sub, Complex.sq_norm, Complex.sq_norm,
        Complex.star_def, mul_comm _ (q x)]
    ring
  have hn' : (∑ x, ‖q (-x)‖ ^ 2) = 1 :=
    (Fintype.sum_equiv (Equiv.neg F2) _ (fun x => ‖q x‖ ^ 2) fun _ => rfl).trans hn
  have h := sum_congr (s₁ := univ) rfl (fun x _ => hp x)
  unfold IsNormalized at hn
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hn, hn', ← mul_sum, ← Complex.re_sum] at h
  have hm : Real.sqrt (24 / 25) ≤ ∑ x, ‖oddPart q x‖ ^ 2 := by linarith only [h, hw]
  exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24 / 25)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2)

private lemma odd_orthogonal (q : F2 → ℂ) :
    (∑ x, q x * star (oddPart q x)) = ∑ x, oddPart q x * star (oddPart q x) := by
  let f (x : F2) := (q x - oddPart q x) * star (oddPart q x)
  have he (x : F2) : q (-x) - oddPart q (-x) = q x - oddPart q x := by
    simp only [oddPart, neg_neg]
    ring
  have hf (x : F2) : f (-x) = -f x := by
    dsimp only [f]
    rw [he, odd_neg, star_neg, mul_neg]
  have hs : (∑ x, f (-x)) = ∑ x, f x := Equiv.sum_comp (Equiv.neg F2) f
  simp only [hf, sum_neg_distrib] at hs
  have hz : (∑ x, f x) = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * (∑ x, f x) = 0 by
      rw [two_mul, ← neg_eq_iff_add_eq_zero, hs])).resolve_left
    norm_num
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simpa only [f, sub_mul] using hz

private lemma tensor_inner (p q : F2 → ℂ) :
    (∑ x, ∑ i, tensor p x i * star (tensor q x i)) = (∑ x, p x * star (q x)) ^ 2 := by
  calc
    _ = ∑ x, ∑ i, (p (x+i) * star (q (x+i))) * (p (x-i) * star (q (x-i))) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      simp only [tensor, star_mul]
      ring
    _ = _ := by
      rw [pair_sum (fun a b => (p a * star (q a)) * (p b * star (q b))), sq, sum_mul]
      simp only [mul_sum]

theorem tensor_mass (q : F2 → ℂ) :
    (∑ x, ∑ i, ‖tensor q x i‖ ^ 2) = (∑ x, ‖q x‖ ^ 2) ^ 2 := by
  simp only [tensor, norm_mul, mul_pow]
  rw [pair_sum (fun a b => ‖q a‖ ^ 2 * ‖q b‖ ^ 2), sq (∑ x, ‖q x‖ ^ 2), sum_mul]
  simp only [mul_sum]

theorem tensor_residual (q : F2 → ℂ) (hn : IsNormalized q)
    (hw : (∑ x, star (q (-x)) * q x).re ≤ 1 - 2 * Real.sqrt (24 / 25)) :
    (∑ x, ∑ i, ‖tensor q x i - tensor (oddPart q) x i‖ ^ 2) ≤ 1 / 25 := by
  let t := oddPart q
  have ho : (∑ x, ∑ i, (tensor q x i * star (tensor t x i)).re) =
      ∑ x, ∑ i, ‖tensor t x i‖ ^ 2 := by
    have e : (∑ x, ∑ i, tensor q x i * star (tensor t x i)) =
        ∑ x, ∑ i, tensor t x i * star (tensor t x i) := by
      rw [tensor_inner, tensor_inner, odd_orthogonal]
    have hr := congrArg Complex.re e
    simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.sq_norm] using hr
  have hd (z w : ℂ) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.star_def]
  have hm := odd_mass q hn hw
  unfold IsNormalized at hn
  simp only [hd, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [ho, tensor_mass, tensor_mass, hn]
  linarith only [hm]

end QNeg

namespace QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

-- The permutation i ↦ 2i has inverse i ↦ -2i. Subtracting its transpose
-- gives a skew matrix that detects precisely the odd part of a vector.
private noncomputable def skewOdd (i j : F2) : ℂ :=
  (if j = i + i then 1 else 0) - (if i = j + j then 1 else 0)

private lemma skewOdd_apply (v : F2 → ℂ) (i : F2) :
    (∑ j, skewOdd i j * v j) = v (i + i) - v (-(i + i)) := by
  have inv (j : F2) : i = j + j ↔ j = -(i + i) := by
    constructor
    · intro h
      rw [h, double_double, neg_neg]
    · intro h
      rw [h, ← neg_add, double_double, neg_neg]
  simp only [skewOdd, sub_mul, ite_mul, one_mul, zero_mul, inv,
    sum_sub_distrib, sum_ite_eq', mem_univ, if_true]

private lemma odd_dim_kernel (B : Matrix F2 F2 ℂ) (hs : B.transpose = -B) :
    ∃ v : F2 → ℂ, v ≠ 0 ∧ ∀ i, (∑ j, B i j * v j) = 0 := by
  have hc : Fintype.card F2 = 25 := by
    change Fintype.card (Fin 2 → ZMod 5) = 25
    rw [Fintype.card_pi_const, ZMod.card]
    decide
  have hdet : B.det = 0 := by
    apply CharZero.eq_neg_self_iff.mp
    calc
      B.det = B.transpose.det := (Matrix.det_transpose B).symm
      _ = -B.det := by rw [hs, Matrix.det_neg, hc]; norm_num
  obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hne, fun i => ?_⟩
  have hi := congrFun hv i
  rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hi
  exact hi

theorem skew_kernel (A : F2 → F2 → ℂ) (hs : ∀ i j, A i j = -A j i)
    (he : ∀ i j, A (-i) j = A i j) :
    ∃ v : F2 → ℂ, (∀ i, v (-i) = v i) ∧ (∑ i, ‖v i‖ ^ 2) = 1 ∧
      ∀ i, (∑ j, A i j * v j) = 0 := by
  let B : Matrix F2 F2 ℂ := Matrix.of fun i j => A i j + skewOdd i j
  have hB : B.transpose = -B := by
    apply Matrix.ext
    intro i j
    change A j i + skewOdd j i = -(A i j + skewOdd i j)
    rw [hs j i, neg_add]
    unfold skewOdd
    rw [neg_sub]
  obtain ⟨v, hne, hv⟩ := odd_dim_kernel B hB
  have row (i : F2) :
      (∑ j, A i j * v j) + (v (i+i) - v (-(i+i))) = 0 := by
    have h := hv i
    change (∑ j, (A i j + skewOdd i j) * v j) = 0 at h
    simpa only [add_mul, sum_add_distrib, skewOdd_apply] using h
  -- Adding and subtracting the rows at i and -i separates the two parts.
  have parts (i : F2) :
      (∑ j, A i j * v j) = 0 ∧ v (-(i+i)) = v (i+i) := by
    have h := row i
    have h' := row (-i)
    simp only [he i, ← neg_add, neg_neg] at h'
    have hz : v (i+i) - v (-(i+i)) = 0 := by
      apply CharZero.eq_neg_self_iff.mp
      rw [neg_sub]
      exact add_left_cancel (h.trans h'.symm)
    rw [hz, add_zero] at h
    exact ⟨h, (sub_eq_zero.mp hz).symm⟩
  have even_v (i : F2) : v (-i) = v i := by
    have hi := (parts (3 • i)).2
    rw [double_half i] at hi
    exact hi
  let L : ℝ := ∑ i, ‖v i‖ ^ 2
  have hL : 0 < L := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    change v i ≠ 0 at hi
    exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let c : ℂ := ((Real.sqrt L)⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = L⁻¹ := by
    unfold c
    rw [Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hL.le]
  refine ⟨fun i => v i * c, fun i => congrArg (· * c) (even_v i), ?_, ?_⟩
  · simp only [Complex.norm_mul, mul_pow, hc, ← sum_mul]
    exact mul_inv_cancel₀ hL.ne'
  · intro i
    simp only [← mul_assoc, ← sum_mul, (parts i).1, zero_mul]

end QNeg


namespace QNeg
open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

/-- Twice the projection onto functions invariant under negation. -/
private noncomputable def reflEntry (i j : F2) : ℝ :=
  (if j = i then 1 else 0) + (if j = -i then 1 else 0)

private lemma refl_sum (F : F2 → F2 → ℝ) (hf : ∀ i, F i (-i) = F i i) :
    (∑ i, ∑ j, reflEntry i j * F i j) = 2 * ∑ i, F i i := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [reflEntry, add_mul, ite_mul, sum_add_distrib, hf, two_mul]

private lemma refl_norm : (∑ i, ∑ j, reflEntry i j ^ 2) = 52 := by
  have he (i : F2) : reflEntry i (-i) = reflEntry i i := by
    simp [reflEntry, eq_comm, add_comm]
  have dd (i : F2) : reflEntry i i = 1 + (if i = 0 then 1 else 0) := by
    have h : i = -i ↔ i = 0 := ⟨selfneg i, by rintro rfl; simp⟩
    simp [reflEntry, h]
  simp only [sq, refl_sum reflEntry he, dd, sum_add_distrib]
  norm_num [F2, ZMod.card, Fintype.card_fun]

private lemma re_star_sq (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The squared distance between 25x and d − y, expanded in real coordinates. -/
private lemma gram_square (x y : ℂ) (d : ℝ) :
    0 ≤ 625 * Complex.normSq x + d ^ 2 + Complex.normSq y + 50 * (x * star y).re -
      50 * (d * x.re) - 2 * (d * y.re) := by
  simp only [Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith only [sq_nonneg (25 * x.re - d + y.re), sq_nonneg (25 * x.im + y.im)]

private lemma gram_cross (M : F2 → F2 → ℂ) (v : F2 → ℂ) :
    (∑ i, ∑ j, ((∑ x, star (M x i) * M x j) * star (v i * star (v j))).re) =
      ∑ x, Complex.normSq (∑ i, M x i * v i) := by
  have swap (F : F2 → F2 → F2 → ℝ) :
      (∑ i, ∑ j, ∑ x, F i j x) = ∑ x, ∑ i, ∑ j, F i j x := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp only [sum_mul, Complex.re_sum]
  rw [swap]
  refine sum_congr rfl fun x _ => ?_
  rw [← re_star_sq, star_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul, star_star, star_mul]
  congr 1
  ring

private lemma gram_normSq (M : F2 → F2 → ℂ) (v : F2 → ℂ) (hm : ∀ x y, M x (-y) = M x y)
    (hn : (∑ x, ∑ y, Complex.normSq (M x y)) = 1) (hv : ∀ i, v (-i) = v i)
    (hvn : (∑ i, Complex.normSq (v i)) = 1)
    (hsmall : (∑ x, Complex.normSq (∑ i, M x i * v i)) ≤ 1 / 25) :
    (49 / 625 : ℝ) ≤ ∑ i, ∑ j, Complex.normSq (∑ x, star (M x i) * M x j) := by
  let G (i j : F2) := ∑ x, star (M x i) * M x j
  let Y (i j : F2) := v i * star (v j)
  have hg : (∑ i, ∑ j, reflEntry i j * (G i j).re) = 2 := by
    rw [refl_sum (fun i j => (G i j).re) (by intro i; simp only [G, hm])]
    simp only [G, Complex.re_sum, re_star_sq]
    rw [sum_comm, hn, mul_one]
  have hy : (∑ i, ∑ j, reflEntry i j * (Y i j).re) = 2 := by
    rw [refl_sum (fun i j => (Y i j).re) (by intro i; simp only [Y, hv])]
    have diag (i : F2) : (Y i i).re = Complex.normSq (v i) := by
      unfold Y
      rw [mul_comm, re_star_sq]
    simp only [diag, hvn, mul_one]
  have hyy : (∑ i, ∑ j, Complex.normSq (Y i j)) = 1 := by
    simp only [Y, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
      ← mul_sum, hvn, mul_one]
  have hxy : (∑ i, ∑ j, (G i j * star (Y i j)).re) ≤ 1 / 25 :=
    (gram_cross M v).trans_le hsmall
  have h : 0 ≤ ∑ i, ∑ j, (625 * Complex.normSq (G i j) + reflEntry i j ^ 2 +
      Complex.normSq (Y i j) +
      50 * (G i j * star (Y i j)).re - 50 * (reflEntry i j * (G i j).re) -
      2 * (reflEntry i j * (Y i j).re)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => gram_square _ _ _
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, refl_norm, hg, hy, hyy] at h
  change (49 / 625 : ℝ) ≤ ∑ i, ∑ j, Complex.normSq (G i j)
  linarith only [h, hxy]

theorem gram_lower (M : F2 → F2 → ℂ) (v : F2 → ℂ) (hm : ∀ x y, M x (-y) = M x y)
    (hn : (∑ x, ∑ y, ‖M x y‖ ^ 2) = 1) (hv : ∀ i, v (-i) = v i)
    (hvn : (∑ i, ‖v i‖ ^ 2) = 1) (hsmall : (∑ x, ‖∑ i, M x i * v i‖ ^ 2) ≤ 1 / 25) :
    (49 / 625 : ℝ) ≤ ∑ i, ∑ j, ‖∑ x, star (M x i) * M x j‖ ^ 2 := by
  simp only [Complex.sq_norm] at hn hvn hsmall ⊢
  exact gram_normSq M v hm hn hv hvn hsmall

end QNeg

namespace QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

-- The fifth root makes the phase independent of reducing a sum modulo five.
private theorem twist_root : IsPrimitiveRoot ω 5 := by
  simpa only [ω, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 5 (by decide)

private noncomputable def twistPhase (s x : F2) : ℂ := ω ^ (dot s x).val

private theorem twist_add (s x y : F2) :
    twistPhase s (x + y) = twistPhase s x * twistPhase s y := by
  have hd : dot s (x + y) = dot s x + dot s y := by
    simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
  unfold twistPhase
  rw [hd, ZMod.val_add, ← pow_eq_pow_mod _ twist_root.pow_eq_one, pow_add]

private theorem twist_norm (s x : F2) : ‖twistPhase s x‖ = 1 := by
  rw [twistPhase, norm_pow, twist_root.norm'_eq_one (by decide), one_pow]

private theorem twist_unit (s x : F2) :
    star (twistPhase s x) * twistPhase s x = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    twist_norm, one_pow, Complex.ofReal_one]

private theorem twist_neg (s x : F2) :
    star (twistPhase s (-x)) = twistPhase s x := by
  have h0 : twistPhase s 0 = 1 := by
    simp only [twistPhase, dot, Pi.zero_apply, mul_zero, sum_const_zero, ZMod.val_zero, pow_zero]
  calc
    _ = star (twistPhase s (-x)) * (twistPhase s (-x) * twistPhase s x) := by
      rw [← twist_add, neg_add_cancel, h0, mul_one]
    _ = _ := by rw [← mul_assoc, twist_unit, one_mul]

-- The opposite corners have equal sums, so the four phases cancel.
private theorem twist_corners (s x u w : F2) :
    star (twistPhase s (x + w + u)) * twistPhase s (x + w) *
      (twistPhase s (x + u) * star (twistPhase s x)) = 1 := by
  calc
    _ = star (twistPhase s (x + w + u + x)) * twistPhase s (x + w + (x + u)) := by
      rw [twist_add s (x + w + u) x, twist_add s (x + w) (x + u), star_mul]
      ring
    _ = _ := by rw [add_assoc (x + w) u x, add_comm u x, twist_unit]

private theorem twist_factor (a b c d A B C D : ℂ)
    (h : star a * b * (c * star d) = 1) :
    star (a*A) * (b*B) * (c*C * star (d*D)) = star A * B * (C * star D) := by
  calc
    _ = (star a * b * (c * star d)) * (star A * B * (C * star D)) := by
      rw [star_mul, star_mul]
      ring
    _ = _ := by rw [h, one_mul]

private theorem twist_corr (ψ : F2 → ℂ) (s h u w : F2) :
    corr (fun x => twistPhase s x * ψ (x + h)) u w = corr ψ u w := by
  unfold corr
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro x
  change star (twistPhase s (x + w + u) * ψ (x + w + u + h)) *
      (twistPhase s (x + w) * ψ (x + w + h)) *
      (twistPhase s (x + u) * ψ (x + u + h) * star (twistPhase s x * ψ (x + h))) =
    star (ψ (x + h + w + u)) * ψ (x + h + w) * (ψ (x + h + u) * star (ψ (x + h)))
  rw [add_right_comm (x + w) u h, add_right_comm x w h, add_right_comm x u h]
  exact twist_factor _ _ _ _ _ _ _ _ (twist_corners s x u w)

-- Translate by half the reflection parameter. Under y = x + h, the
-- reflection r - y becomes -x + h and its phase argument becomes x + x.
private theorem twist_reflection (ψ : F2 → ℂ) (r s h : F2) (hh : h + h = r) :
    (∑ x : F2, star (twistPhase s (-x) * ψ (-x + h)) * (twistPhase s x * ψ (x + h))) =
      ∑ y : F2, star (ψ (r - y)) * ω ^ (dot s (2 • y - r)).val * ψ y := by
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
  intro x
  have hsub : r - (x + h) = -x + h := by
    rw [← hh, add_sub_add_right_eq_sub, sub_eq_add_neg, add_comm]
  have harg : 2 • (x + h) - r = x + x := by
    rw [two_nsmul, add_add_add_comm, hh, add_sub_cancel_right]
  change star (twistPhase s (-x) * ψ (-x + h)) * (twistPhase s x * ψ (x + h)) =
    star (ψ (r - (x + h))) * twistPhase s (2 • (x + h) - r) * ψ (x + h)
  rw [hsub, harg, star_mul, twist_neg, twist_add]
  ring

theorem twist (ψ : F2 → ℂ) (hn : IsNormalized ψ) (r s : F2)
    (hw : (∑ x : F2, star (ψ (r - x)) * ω ^ (dot s (2 • x - r)).val * ψ x).re ≤
      1 - 2 * Real.sqrt (24 / 25)) :
    ∃ q : F2 → ℂ, IsNormalized q ∧
      (∑ x, star (q (-x)) * q x).re ≤ 1 - 2 * Real.sqrt (24 / 25) ∧
      ∀ u w : F2, corr q u w = corr ψ u w := by
  let h := 3 • r
  refine ⟨fun x => twistPhase s x * ψ (x + h), ?_, ?_, twist_corr ψ s h⟩
  · unfold IsNormalized at hn ⊢
    refine Eq.trans ?_ hn
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ ?_
    intro x
    change ‖twistPhase s x * ψ (x + h)‖ ^ 2 = ‖ψ (x + h)‖ ^ 2
    rw [norm_mul, twist_norm, one_mul]
  · exact (congrArg Complex.re (twist_reflection ψ r s h (double_half r))).le.trans hw

end QNeg

namespace QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

lemma row_bound (p v : F2 → ℂ) (hv : (∑ i, ‖v i‖ ^ 2) = 1) :
    ‖∑ i, p i * v i‖ ^ 2 ≤ ∑ i, ‖p i‖ ^ 2 := by
  have h := norm_sum_le univ (fun i => p i * v i)
  simp only [norm_mul] at h
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => ‖p i‖) (fun i => ‖v i‖)
  rw [hv, mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc

/-- Most of the two-copy mass lies in a skew matrix. Cauchy–Schwarz
controls the mass of the full tensor in a missing even direction. -/
theorem negative_energy (q : F2 → ℂ) (hn : IsNormalized q)
    (hw : (∑ x, star (q (-x)) * q x).re ≤ 1 - 2 * Real.sqrt (24 / 25)) :
    (49 / 625 : ℝ) ≤ ∑ u, ∑ w, ‖corr q u w‖ ^ 2 := by
  obtain ⟨v, hv, hvn, hz⟩ :=
    skew_kernel (tensor (oddPart q)) (odd_skew q) (odd_even q)
  have hsmall : (∑ x, ‖∑ i, tensor q x i * v i‖ ^ 2) ≤ 1 / 25 := by
    refine le_trans (sum_le_sum fun x _ => ?_) (tensor_residual q hn hw)
    have h := row_bound (fun i => tensor q x i - tensor (oddPart q) x i) v hvn
    simp only [sub_mul, sum_sub_distrib, hz, sub_zero] at h
    exact h
  have hnorm : (∑ x, ∑ i, ‖tensor q x i‖ ^ 2) = 1 := by
    unfold IsNormalized at hn
    rw [tensor_mass, hn, one_pow]
  have hg := gram_lower (tensor q) v (tensor_even q) hnorm hv hvn hsmall
  simp only [gram_corr] at hg
  rw [pair_sum (fun w u => ‖corr q u w‖ ^ 2), sum_comm] at hg
  exact hg

lemma corr_symm (ψ : F2 → ℂ) (u w : F2) : corr ψ u w = corr ψ w u := by
  refine sum_congr rfl fun x _ => ?_
  rw [add_right_comm x w u]
  ring

lemma corr_axis (ψ : F2 → ℂ) (u : F2) :
    ‖corr ψ u 0‖ ^ 2 = (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := by
  have h : corr ψ u 0 = ↑(∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) := by
    rw [corr, Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.ofReal_mul, Complex.sq_norm, Complex.sq_norm,
      ← Complex.mul_conj, ← Complex.mul_conj, Complex.star_def]
    ring
  rw [h, Complex.sq_norm, Complex.normSq_ofReal, sq]

end QNeg

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy QNeg

-- Centering identity from @TheBeems
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388015
private theorem neg_center (S : Finset F2) (hS : S.card = 24) (C : F2 → ℝ)
    (c : ℝ) (mass : ∑ u ∈ S, C u = 1 - c) :
    c^2 + 2 * (∑ u ∈ S, C u ^ 2) =
      49 / 625 - 13 / 12 * (c - 1 / 25) * (37 / 325 - c) +
        2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2) := by
  let a := (1 - c) / 24
  have expand : (∑ u ∈ S, (C u - a) ^ 2) =
      (∑ u ∈ S, C u ^ 2) - (2 * a) * (1 - c) + 24 * a ^ 2 := by
    calc
      _ = ∑ u ∈ S, (C u ^ 2 - (2 * a) * C u + a ^ 2) := by
        apply sum_congr rfl
        intro u _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, mass, sum_const, hS]
        norm_num
  unfold a at expand
  rw [expand]
  ring

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H1 := by
  intro ψ hn S C c V D E hw
  obtain ⟨r, s, h⟩ := hw
  obtain ⟨q, hq, hr, hc⟩ := twist ψ hn r s h
  have he := negative_energy q hq hr
  simp only [hc] at he
  have hS : S.card = 24 := by simp [S, F2, ZMod.card]
  -- Normalization as in Liuning Peng (@Magicalliuning), diag_lower_c3
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/403612
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  have hp_sum : ∑ x : F2, p x = 1 := hn
  have hC_sum_all : ∑ u : F2, C u = 1 := by
    change (∑ u : F2, ∑ x : F2, p (x + u) * p x) = 1
    rw [sum_comm]
    have hinner (x : F2) : (∑ u : F2, p (x + u) * p x) = p x := by
      rw [← sum_mul]
      have hsh : ∑ u : F2, p (x + u) = 1 :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ p fun _ => rfl).trans hp_sum
      rw [hsh, one_mul]
    simp_rw [hinner]
    exact hp_sum
  have hC_sum_S : ∑ u ∈ S, C u = 1 - c := by
    have hsp := add_sum_erase (univ : Finset F2) C (mem_univ (0 : F2))
    linarith only [hsp, hC_sum_all]
  have row (u : F2) :
      (∑ w, ‖corr ψ u w‖ ^ 2) = C u ^ 2 + ∑ w ∈ S, ‖corr ψ u w‖ ^ 2 := by
    rw [← add_sum_erase univ (fun w => ‖corr ψ u w‖ ^ 2) (mem_univ 0), corr_axis]
  have zero (w : F2) : ‖corr ψ 0 w‖ ^ 2 = C w ^ 2 := by
    rw [corr_symm, corr_axis]
  rw [← add_sum_erase univ (fun u => ∑ w, ‖corr ψ u w‖ ^ 2) (mem_univ 0)] at he
  simp only [row] at he
  simp only [zero, sum_add_distrib] at he
  have he' : (49 / 625 : ℝ) ≤ c^2 + (∑ w ∈ S, C w ^ 2) +
      ((∑ u ∈ S, C u ^ 2) + E) := he
  have hcenter : c^2 + 2 * (∑ u ∈ S, C u ^ 2) = 49 / 625 - D + V :=
    neg_center S hS C c hC_sum_S
  linarith only [he', hcenter]
