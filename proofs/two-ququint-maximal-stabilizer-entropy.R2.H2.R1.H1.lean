import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1

-- Step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H1: hypothesis H1 of reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1
-- Credit: @chelindos-eng
-- Source: character and Parseval helpers adapted from proofs/two-ququint-maximal-stabilizer-entropy.R2.H1.lean (@longvvy)

/-!
# Parseval identities for centered Weyl energy on two ququints

For any normalized pure state `ψ : (ℤ/5ℤ)² → ℂ`, discrete Parseval and the
fourth-moment autocorrelation expansion on `(ℤ/5ℤ)²` express both the axis
sum `∑_{v ≠ 0} W(0, v)` and the total nonidentity Weyl energy
`∑_{u,v} W(u, v) - W(0, 0)` in terms of `c = C(0)`, `V`, `D`, and `E`.
The character `a ↦ ω ^ a` is Mathlib's `AddChar.zmodChar`; all sums over the
punctured plane are rewritten as full sums minus the term at zero.
-/

section
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset ComplexConjugate

private lemma prim : IsPrimitiveRoot ω 5 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

private noncomputable def χ : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5 prim.pow_eq_one

private lemma chi (v x y : F2) : conj (χ (dot v x)) * χ (dot v y) = χ (dot v (y - x)) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  simp [dot, mul_sub]

private lemma sum_chi (z : F2) : ∑ v, χ (dot v z) = if z = 0 then 25 else 0 := by
  have h : χ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 5 prim
  rw [show ∑ v, χ (dot v z) = ∏ i, ∑ t, χ (t * z i) by
    rw [Fintype.prod_sum]
    simp [dot, AddChar.map_add_eq_mul]]
  norm_num [AddChar.sum_mulShift _ h, funext_iff, Fin.forall_fin_two]
  split_ifs <;> simp_all

private lemma parseval (g : F2 → ℂ) :
    ∑ v, ‖∑ w, g w * χ (dot v w)‖ ^ 2 = 25 * ∑ w, ‖g w‖ ^ 2 := by
  have inv : ∀ y, ∑ v, conj (χ (dot v y)) * ∑ w, g w * χ (dot v w) = 25 * g y := fun y => by
    simp_rw [mul_sum, mul_left_comm (conj _), chi]
    rw [sum_comm]
    simp [← mul_sum, sum_chi, sub_eq_zero, mul_comm]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul', map_sum, sum_mul, map_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, inv, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma fourth (f : F2 → ℂ) :
    ∑ v, ‖∑ x, f x * χ (dot v x)‖ ^ 4 = 25 * ∑ w, ‖∑ x, f (x + w) * conj (f x)‖ ^ 2 := by
  rw [← parseval]
  refine sum_congr rfl fun v _ => ?_
  have h : ∑ w, (∑ x, f (x + w) * conj (f x)) * χ (dot v w) =
      (‖∑ x, f x * χ (dot v x)‖ : ℂ) ^ 2 := by
    simp_rw [← Complex.conj_mul', map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_
    rw [Equiv.coe_addLeft, map_mul, mul_mul_mul_comm, chi, add_sub_cancel_left, mul_comm (conj _)]
  rw [h]
  simp [← pow_mul]

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.H1 :=
  by
  intro ψ hψ
  unfold IsNormalized at hψ
  have hC : ∑ u, ∑ x, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 = 1 := by
    have s : ∀ x : F2, ∑ u, ‖ψ (x + u)‖ ^ 2 = 1 := fun x =>
      (Equiv.sum_comp (Equiv.addLeft x) (‖ψ ·‖ ^ 2)).trans hψ
    rw [sum_comm]
    simp_rw [← sum_mul, s, one_mul, hψ]
  have h00 : ‖∑ x, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x‖ ^ 2 = 1 := by
    simp [dot, ← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hψ]
  have hM : ∀ u, ∑ v, ‖∑ x, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 =
      25 * ∑ x, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := fun u => by
    simp_rw [mul_right_comm _ (ω ^ _)]
    exact (parseval _).trans (by simp [mul_pow])
  have hM2 : ∀ u, ∑ v, (‖∑ x, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 =
      25 * ∑ w, ‖∑ x, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := fun u => by
    simp_rw [mul_right_comm _ (ω ^ _), ← pow_mul]
    exact (fourth _).trans (by simp [← starRingEnd_apply])
  have key : ∀ u (a : F2 → ℂ), (∀ x, a x = ψ (x + u) * conj (ψ (x + u)) * (ψ x * conj (ψ x))) →
      ‖∑ x, a x‖ ^ 2 = (∑ x, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := fun u a h => by
    simp_rw [h, Complex.mul_conj']
    norm_cast
    exact sq_abs _
  have hu : ∀ u, ‖∑ x, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))‖ ^ 2 =
      (∑ x, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := fun u => key u _ fun x => by
    simp only [add_zero, starRingEnd_apply]; ring
  have hw : ∀ w, ‖∑ x, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 =
      (∑ x, ‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := fun w => key w _ fun x => by
    simp only [add_zero, starRingEnd_apply]; ring
  constructor <;> simp only [sum_erase_eq_sub (mem_univ (0 : F2)), h00, sub_sq, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul, hM, hM2, hu, hw, hC, sum_const, card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] <;> push_cast <;> ring

end
