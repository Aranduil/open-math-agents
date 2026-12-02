import OMAStatements.S_mo_261287

-- Credit: @Aranduil
open MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  classical
  intro m d hd c roots weights _ hw hroot hrec hinit
  have moments (k : ℕ) : m k = ∑ i, weights i * roots i ^ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < d
      · exact hinit ⟨k, hk⟩
      let a := k - d
      have hka : k = a + d := by dsimp [a]; omega
      calc
        m k = ∑ j : Fin d, c j * m (a + j) := by rw [hka, hrec]
        _ = ∑ j : Fin d, ∑ i : Fin d, c j * (weights i * roots i ^ (a + j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [ih (a + j) (by have := j.isLt; omega), Finset.mul_sum]
        _ = ∑ i, weights i * roots i ^ k := by
          rw [Finset.sum_comm, hka]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_add, hroot i, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [pow_add]
          ring
  let atom (i : Fin d) : Measure ℝ := (weights i).toNNReal • Measure.dirac (roots i)
  have (i : Fin d) : IsFiniteMeasure (atom i) := by dsimp [atom]; infer_instance
  have hfin : IsFiniteMeasure (∑ i, atom i) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ => measure_lt_top _ _)
  refine ⟨∑ i, atom i, hfin, ?_⟩
  intro k
  have hi (i : Fin d) : Integrable (fun x : ℝ => x ^ k) (atom i) :=
    (integrable_dirac (a := roots i) (f := fun x : ℝ => x ^ k) (by simp)).smul_measure_nnreal
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hi i), moments k]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atom, integral_smul_nnreal_measure, integral_dirac]
  change ((weights i).toNNReal : ℝ) * roots i ^ k = weights i * roots i ^ k
  rw [Real.coe_toNNReal _ (hw i)]
