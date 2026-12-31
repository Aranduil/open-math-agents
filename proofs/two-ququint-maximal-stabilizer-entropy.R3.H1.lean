import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3

-- Step two-ququint-maximal-stabilizer-entropy.R3.H1: hypothesis H1 of reduction two-ququint-maximal-stabilizer-entropy.R3
-- Credit: @Falcury
-- H1 := let r := fun (z : F2 → ℂ) (u v : F2) =>     ‖∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x‖^2   ∀ ψ, IsNormalized ψ → ∃ φ, IsNormalized φ ∧ purity φ = purity ψ ∧     (∑ u, ∑ v, r φ u v) = 25 ∧     (∑ v ∈ (univ : Finset F2).erase 0, (r φ 0 v - 1/26)^2) ≤       25/26 * (purity ψ - 1/13)

namespace AxisBound
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

-- Fourier covariance and Parseval arguments adapted from R1.H2.R1. The character
-- facts come from Mathlib: e is the additive character of ZMod 5 with e 1 = ω.
-- Credit: @justinehler
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L26-L26 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L30-L31 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L44-L45 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L50-L54 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L56-L60 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L62-L67 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L69-L81 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L83-L85 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L87-L88 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L90-L101 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L103-L121 (via LTS Wiki)
private lemma root : IsPrimitiveRoot ω 5 := Complex.isPrimitiveRoot_exp 5 (by decide)

private noncomputable def e : AddChar (ZMod 5) ℂ := AddChar.zmodChar 5 root.pow_eq_one

private lemma star_e (a) : star (e a) = e (-a) := (AddChar.map_neg_eq_conj e a).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L123-L149 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L151-L153 (via LTS Wiki)
private lemma sum_e (z : F2) : ∑ v : F2, e (v ⬝ᵥ z) = if z = 0 then 25 else 0 := by
  have hp : e.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root 5 root
  have h (v : F2) : e (v ⬝ᵥ z) = ∏ i, e (v i * z i) := by simp [dotProduct, AddChar.map_add_eq_mul]
  simp_rw [h, ← Fintype.prod_sum fun i a => e (a * z i), AddChar.sum_mulShift _ hp]
  norm_num [Fintype.prod_ite_zero, funext_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L196-L234 (via LTS Wiki)
private lemma plancherel (f g : F2 → ℂ) :
    ∑ v : F2, star (∑ x, f x * e (v ⬝ᵥ x)) * ∑ y, g y * e (v ⬝ᵥ y) = 25 * ∑ x, star (f x) * g x := by
  have h (x y v : F2) : star (f x * e (v ⬝ᵥ x)) * (g y * e (v ⬝ᵥ y)) =
      star (f x) * g y * e (v ⬝ᵥ (y - x)) := by
    rw [star_mul', star_e, dotProduct_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
    ring
  simp_rw [star_sum, sum_mul_sum, h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_e, sub_eq_zero]
  simp [mul_comm]

private lemma parseval (g : F2 → ℂ) :
    ∑ v : F2, ‖∑ x, g x * e (v ⬝ᵥ x)‖ ^ 2 = 25 * ∑ x, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast [← Complex.conj_mul']
  exact plancherel g g

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L236-L237 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L242-L243 (via LTS Wiki)
private noncomputable def qft (ψ : F2 → ℂ) (k : F2) : ℂ := 1/5 * ∑ x, ψ x * e (k ⬝ᵥ x)

private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ := ∑ x, star (ψ (x + u)) * e (v ⬝ᵥ x) * ψ x

private lemma purity_W (ψ : F2 → ℂ) : purity ψ = 1/25 * ∑ u, ∑ v, ‖W ψ u v‖ ^ 4 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L245-L256 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L258-L270 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L272-L288 (via LTS Wiki)
private lemma sum_W_sq_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : ∑ u, ∑ v, ‖W ψ u v‖ ^ 2 = 25 := by
  unfold IsNormalized at hψ
  have h (u v : F2) : W ψ u v = ∑ x, star (ψ (x + u)) * ψ x * e (v ⬝ᵥ x) :=
    sum_congr rfl fun x _ => by ring
  have hs (x : F2) : ∑ u, ‖ψ (x + u)‖ ^ 2 = 1 := (Equiv.sum_comp (Equiv.addLeft x) (‖ψ ·‖ ^ 2)).trans hψ
  simp_rw [h, parseval, norm_mul, norm_star, mul_pow, ← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, hs, one_mul, hψ, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L401-L413 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.lean#L416-L516 (via LTS Wiki)
private lemma W_qft (ψ : F2 → ℂ) (u v : F2) : W (qft ψ) u v = e (-(u ⬝ᵥ v)) * W ψ v (-u) := by
  have h1 (k : F2) : qft ψ (k + u) = 1/5 * ∑ x, ψ x * e (u ⬝ᵥ x) * e (k ⬝ᵥ x) := by
    simp only [qft, add_comm k, add_dotProduct, AddChar.map_add_eq_mul, mul_assoc]
  have h2 (k : F2) : e (v ⬝ᵥ k) * qft ψ k = 1/5 * ∑ y, ψ (y - v) * e (k ⬝ᵥ y) := by
    rw [qft, ← Equiv.sum_comp (Equiv.addRight v) fun y => ψ (y - v) * e (k ⬝ᵥ y)]
    simp [dotProduct_comm v, AddChar.map_add_eq_mul, mul_sum, mul_comm, mul_left_comm]
  calc
    _ = ∑ k, star (qft ψ (k + u)) * (e (v ⬝ᵥ k) * qft ψ k) := by simp only [W, mul_assoc]
    _ = 1/25 * ∑ k, star (∑ x, ψ x * e (u ⬝ᵥ x) * e (k ⬝ᵥ x)) * ∑ y, ψ (y - v) * e (k ⬝ᵥ y) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [h1, h2]
      norm_num
      ring
    _ = ∑ x, star (ψ x * e (u ⬝ᵥ x)) * ψ (x - v) := by
      rw [plancherel]
      ring
    _ = _ := by
      rw [W, mul_sum, ← Equiv.sum_comp (Equiv.addRight v)]
      refine sum_congr rfl fun x _ => ?_
      simp [dotProduct_add, AddChar.map_add_eq_mul, star_e]
      ring

-- Quadratic phases and averaging over the 26 planes, following the spread
-- idea cited in R3 by @Magicalliuning (desk notes 3308705 and 3317411).
-- The slope is the matrix [[a₀,a₁],[a₁,2a₀]] applied to u, written as
-- [[u₀,u₁],[2u₁,u₀]] applied to a; 2 is not a square mod five, so u ≠ 0 makes it invertible.
private def slope (a u : F2) : F2 := !![u 0, u 1; 2 * u 1, u 0].mulVec a

private lemma slope_bijective (u : F2) (hu : u ≠ 0) : Function.Bijective (slope · u) := by
  have h : ∀ x y : ZMod 5, x * x - y * (2 * y) = 0 → x = 0 ∧ y = 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine Finite.injective_iff_bijective.mp (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun H => hu ?_)))
  rw [Matrix.det_fin_two_of] at H
  obtain ⟨h0, h1⟩ := h _ _ H
  funext i
  fin_cases i <;> assumption

private def quad (a x : F2) : ZMod 5 := 3 * slope a x ⬝ᵥ x

private noncomputable def chirp (a : F2) (ψ : F2 → ℂ) (x : F2) : ℂ := e (-quad a x) * ψ x

private lemma norm_chirp (a : F2) (ψ : F2 → ℂ) (u v : F2) :
    ‖W (chirp a ψ) u v‖ = ‖W ψ u (v + slope a u)‖ := by
  have h : W (chirp a ψ) u v = e (quad a u) * W ψ u (v + slope a u) := by
    simp only [W, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have he : quad a (x + u) + v ⬝ᵥ x + -quad a x = quad a u + (v + slope a u) ⬝ᵥ x := by
      simp [quad, slope, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring_nf
      reduce_mod_char
    replace he := congrArg e he
    simp only [AddChar.map_add_eq_mul] at he
    simp only [chirp, star_mul', star_e, neg_neg]
    linear_combination star (ψ (x + u)) * ψ x * he
  simp [h]

private noncomputable def dev (ψ : F2 → ℂ) (u v : F2) : ℝ := (‖W ψ u v‖ ^ 2 - 1/26) ^ 2

-- The vertical axis and the 25 graphs decompose all nonidentity labels.
private lemma total (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ v ∈ univ.erase 0, dev ψ 0 v + ∑ a, ∑ u ∈ univ.erase 0, dev ψ u (slope a u) =
      25 * (purity ψ - 1/13) := by
  have h0 : W ψ 0 0 = 1 := by
    simp [W, Complex.conj_mul']
    exact_mod_cast hn
  have h1 : ∑ a, ∑ u ∈ univ.erase 0, dev ψ u (slope a u) = ∑ u ∈ univ.erase 0, ∑ v, dev ψ u v := by
    rw [sum_comm]
    exact sum_congr rfl fun u hu => (slope_bijective u (mem_erase.mp hu).1).sum_comp (dev ψ u)
  rw [h1, sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _)]
  simp only [dev, sub_sq, ← pow_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_W_sq_total ψ hn, h0, purity_W]
  norm_num [F2]
  ring

private lemma select_axis (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∃ φ, IsNormalized φ ∧ purity φ = purity ψ ∧
      ∑ v ∈ univ.erase 0, dev φ 0 v ≤ 25/26 * (purity ψ - 1/13) := by
  by_contra! h
  have hg (a : F2) : 25/26 * (purity ψ - 1/13) < ∑ v ∈ univ.erase 0, dev ψ v (slope a v) := by
    have hW (u v : F2) : ‖W (qft (chirp a ψ)) u v‖ = ‖W ψ v (slope a v - u)‖ := by
      simp [W_qft, norm_chirp, neg_add_eq_sub]
    refine (h (qft (chirp a ψ)) ?_ ?_).trans_eq (sum_congr rfl fun v _ => by simp [dev, hW])
    · simp only [IsNormalized, qft, norm_mul, mul_pow, ← mul_sum, parseval]
      norm_num [chirp, show ∑ x, ‖ψ x‖ ^ 2 = 1 from hn]
    · simp_rw [purity_W, hW]
      rw [sum_comm]
      exact congrArg _ (sum_congr rfl fun v _ => Equiv.sum_comp (Equiv.subLeft (slope a v)) (‖W ψ v ·‖ ^ 4))
  have hl := add_lt_add (h ψ hn rfl) (sum_lt_sum_of_nonempty univ_nonempty fun a _ => hg a)
  rw [total ψ hn] at hl
  simp [F2] at hl
  linarith

end AxisBound

open AxisBound in
theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3.H1 := by
  intro ψ hn
  obtain ⟨φ, hφ, hp, hd⟩ := select_axis ψ hn
  exact ⟨φ, hφ, hp, sum_W_sq_total φ hφ, hd⟩
