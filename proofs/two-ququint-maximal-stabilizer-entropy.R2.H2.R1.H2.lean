import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1

-- Step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H2: hypothesis H2 of reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1
-- Credit: @chelindos-eng
-- Source: character and Parseval helpers adapted from proofs/two-ququint-maximal-stabilizer-entropy.R2.H1.lean (@longvvy)

/-!
# Fourier transform after a quadratic phase on two ququints

Given a symmetric map `Q : (ℤ/5ℤ)² → (ℤ/5ℤ)²` with `Q 0 = 0`, nondegeneracy of
the dot product implies `Q` is additive, and the quadratic phase
`q(x) = 3 * (Q x · x)` satisfies `q(x + v) - q(x) = Q v · x + q(v)` in `ℤ/5ℤ`.
Applying the phase `χ(-q(x))` followed by the discrete Fourier transform
produces a normalized state `φ` satisfying `W φ u v = W ψ v (Q v - u)`.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2

open OMA.S_two_ququint_maximal_stabilizer_entropy
open OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
open Finset

private lemma omega_prim : IsPrimitiveRoot ω 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

private noncomputable def χ : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5 omega_prim.pow_eq_one

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := (χ.map_neg_eq_conj a).symm

private lemma sum_chi_dot (z : F2) : (∑ v : F2, χ (v ⬝ᵥ z)) = if z = 0 then 25 else 0 := by
  have h : ∀ b : ZMod 5, ∑ a, χ (a * b) = if b = 0 then 5 else 0 := fun b =>
    (AddChar.sum_mulShift b (AddChar.zmodChar_primitive_of_primitive_root 5 omega_prim)).trans (by simp)
  have e := Fintype.prod_sum fun (i : Fin 2) (a : ZMod 5) => χ (a * z i)
  simp only [h, Fin.prod_univ_two] at e
  simp only [dotProduct, Fin.sum_univ_two, AddChar.map_add_eq_mul, ← e]
  rw [ite_zero_mul_ite_zero]
  norm_num [funext_iff, Fin.forall_fin_two]

private theorem proof_H2 : H2 := by
  intro ψ hψ Q hQ0 (hsym : ∀ x y, Q x ⬝ᵥ y = Q y ⬝ᵥ x)
  have hQ : ∀ x y, Q (x + y) = Q x + Q y := fun x y => dotProduct_eq _ _ fun z => by
    rw [add_dotProduct, hsym, hsym x, hsym y, dotProduct_add]
  let q : F2 → ZMod 5 := fun x => 3 * Q x ⬝ᵥ x
  let h : F2 → ℂ := fun x => ψ x * χ (-q x) / 5
  let φ : F2 → ℂ := fun y => ∑ x, h x * χ (y ⬝ᵥ x)
  have coeff : ∀ u v, ∑ y, star (φ (y + u)) * χ (v ⬝ᵥ y) * φ y =
      χ (q v - u ⬝ᵥ v) * ∑ x, star (ψ (x + v)) * χ ((Q v - u) ⬝ᵥ x) * ψ x := fun u v => by
    have e : ∀ y a b : F2, star (h a * χ ((y + u) ⬝ᵥ a)) * χ (v ⬝ᵥ y) * (h b * χ (y ⬝ᵥ b)) =
        star (h a) * h b * χ (-(u ⬝ᵥ a)) * χ (y ⬝ᵥ (b + v - a)) := fun y a b => by
      simp only [star_mul', star_chi, add_dotProduct, dotProduct_add, sub_eq_add_neg, dotProduct_neg,
        AddChar.map_add_eq_mul, dotProduct_comm v]
      ring
    simp_rw [φ, star_sum, sum_mul, mul_sum, e]
    rw [sum_comm_cycle]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    simp_rw [← mul_sum, sum_chi_dot, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    have key : χ (q (b + v)) * χ (-(u ⬝ᵥ (b + v))) * χ (-q b) = χ (q v - u ⬝ᵥ v) * χ ((Q v - u) ⬝ᵥ b) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      simp only [q, hQ, add_dotProduct, dotProduct_add, sub_dotProduct]
      linear_combination (Q v ⬝ᵥ b) * ZMod.natCast_self 5 + 3 * hsym b v
    simp only [h, star_mul', star_div₀, star_chi, star_ofNat, neg_neg]
    linear_combination (star (ψ (b + v)) * ψ b) * key
  refine ⟨φ, ?_, fun u v => ?_⟩
  · have := coeff 0 0
    simp [q, hQ0, Complex.conj_mul'] at this
    exact Eq.trans (by exact_mod_cast this) hψ
  · have := congrArg norm (coeff u v)
    rw [norm_mul, AddChar.norm_apply, one_mul] at this
    exact congrArg (fun t : ℝ => (t ^ 2 - 1 / 26) ^ 2) this

end OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.H2 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H2.proof_H2
