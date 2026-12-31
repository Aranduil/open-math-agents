import OMAStatements.S_mo_486492
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_486492

theorem x8_pair_zero {R : Type} [CommRing R] {k : ℕ} (g : Fin k → Fin k → R)
    (h : ∀ α β, g α β + g β α = 0) (h0 : ∀ α, g α α = 0) : ∑ α, ∑ β, g α β = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap (fun _ => h _ _) (fun p hp e => hp ?_)
    (fun _ => Finset.mem_univ _) Prod.swap_swap
  rw [show p.1 = p.2 from congrArg Prod.snd e]
  exact h0 _

theorem x8_part2 {R : Type} [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R)
    (hf : ∀ α β, f α β = f β α) :
    adhmEnergyCore k f U =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
        (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  rw [← sub_eq_zero]
  simp only [adhmEnergyCore, adhmCurvComp, qNormSq, qSum, qScale, matTrace, matMul, gramMatrix, sq,
    Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ => x8_pair_zero _ (fun α β => ?_) fun α => ?_
  on_goal 1 => simp only [← Finset.sum_add_distrib]
  all_goals
    refine Finset.sum_eq_zero fun δ _ => ?_
    simp only [hf, qMul, qConj, qI, qJ, qK]
    ring

end OMA.S_mo_486492

theorem OMA.solution : type_of% @OMA.S_mo_486492.main :=
  by
  open OMA.S_mo_486492 Matrix in
  refine ⟨?_, @x8_part2, ?_, ?_, by decide⟩
  · intro R _ k f U e hf he
    refine x8_pair_zero (fun α β => f α β * (qMul (qMul (qConj (U α)) e) (U β)).re)
      (fun α β => ?_) fun α => ?_
    all_goals
      simp only [hf, qMul, qConj, he]
      ring
  · intro R _ k f O U hf hO
    have hO' : (of O)ᵀ * of O = 1 := Matrix.ext hO
    have h : ∀ X Y : Matrix (Fin k) (Fin k) R,
        of O * X * (of O)ᵀ * (of O * Y * (of O)ᵀ) = of O * (X * Y) * (of O)ᵀ := fun X Y => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (of O)ᵀ, hO', Matrix.one_mul]
    have ht : ∀ X : Matrix (Fin k) (Fin k) R, (of O * X * (of O)ᵀ).trace = X.trace := fun X => by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hO', Matrix.one_mul]
    let V : (Fin k → Quat R) → Matrix (Fin k) (Fin 4) R :=
      fun W => of fun α => ![(W α).re, (W α).imI, (W α).imJ, (W α).imK]
    have hG : ∀ W, of (gramMatrix k W) = V W * (V W)ᵀ := fun W => by
      ext
      simp [V, gramMatrix, qMul, qConj, mul_apply, Fin.sum_univ_four]
    have hV : V (quatVecAct k O U) = of O * V U := by
      ext α i
      fin_cases i <;> rfl
    have hF : (of f).IsSymm := IsSymm.ext fun i j => hf j i
    have hf' : (of O * of f * (of O)ᵀ).IsSymm := by
      simp only [IsSymm, transpose_mul, transpose_transpose, hF.eq, Matrix.mul_assoc]
    rw [x8_part2 k (matMul k (matMul k O f) (matTransp k O)) _ fun α β => hf'.apply β α,
      x8_part2 k f U hf]
    have hG' : of (gramMatrix k (quatVecAct k O U)) = of O * of (gramMatrix k U) * (of O)ᵀ := by
      rw [hG, hG, hV, transpose_mul]
      simp only [Matrix.mul_assoc]
    change 4 * (of O * of f * (of O)ᵀ * of (gramMatrix k (quatVecAct k O U)) *
          (of O * of f * (of O)ᵀ * of (gramMatrix k (quatVecAct k O U)))).trace -
        (of O * of f * (of O)ᵀ * of (gramMatrix k (quatVecAct k O U))).trace ^ 2 =
      4 * (of f * of (gramMatrix k U) * (of f * of (gramMatrix k U))).trace -
        (of f * of (gramMatrix k U)).trace ^ 2
    rw [hG', h, h, ht, ht]
  · intro K _ b q lam rSq hr hl u U f sigSq
    have hN : qNormSq u = lam ^ 2 / rSq := by
      have : qNormSq u = (lam * rSq⁻¹) ^ 2 * rSq := by
        simp only [u, rSq, qNormSq, qAdd, qScale]
        ring
      rw [this]
      field_simp
    have hG : (qMul (qConj u) u).re = qNormSq u := by simp [qMul, qConj, qNormSq]
    have hS : 1 + lam ^ 2 / rSq = (lam * lam + rSq) / rSq := by
      field_simp
      ring
    rw [x8_part2 1 f U fun _ _ => rfl]
    simp only [matTrace, matMul, gramMatrix, Fin.sum_univ_one, f, U, hG, sigSq, hN, hS]
    field_simp
    ring
