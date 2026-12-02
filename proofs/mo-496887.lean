import OMAStatements.S_mo_496887

-- Credit: @Aranduil
open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

private noncomputable def weight (p : Qubits 1) : ℂ := if p.1.val = p.2.val then 1/2 else 0
private noncomputable def rho : Matrix (Qubits 1) (Qubits 1) ℂ := diagonal weight

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro hall
  have hpsd : rho.PosSemidef := by
    apply PosSemidef.diagonal
    intro p
    dsimp [weight]
    split
    · exact le_of_lt (by norm_num : (0 : ℂ) < 1 / 2)
    · exact le_rfl
  have hmass : rho.trace = 1 := by
    norm_num [rho, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_succ, weight]
    change (∑ x : Fin 2, ((if x = 0 then (1/2 : ℂ) else 0) +
      (if x.val = 1 then 1/2 else 0))) = 1
    norm_num [Fin.sum_univ_two]
  have hMarg : marginal rho = diagonal (fun _ => (1/2 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [marginal, rho, diagonal, weight, Fin.sum_univ_succ]
  have hpd : (marginal rho).PosDef := by
    rw [hMarg, posDef_diagonal_iff]
    intro i
    norm_num
  have hex (i : Fin 3) : expectation rho i = 0 := by
    fin_cases i <;>
      norm_num [expectation, rho, diagonal_mul, trace, Fintype.sum_prod_type, Fin.sum_univ_succ,
        weight, pauli, Matrix.cons_val_two]
    change (∑ x : Fin 2, ((if x = 0 then (1/2 : ℂ) else 0) +
      (if x.val = 1 then -(1/2) else 0))) = 0
    norm_num [Fin.sum_univ_two]
  have hnorm : 0 < ‖marginal rho‖ := by
    apply norm_pos_iff.mpr
    intro hh
    have := congrArg (fun M : Matrix (Fin (2^1)) (Fin (2^1)) ℂ => M 0 0) hh
    norm_num [hMarg] at this
  have hfull := hall 1 rho hpsd hmass hpd (by simpa [hex] using hnorm)
  have hwrong := posDef_diagonal_iff.mp hfull (0, 1)
  norm_num [weight] at hwrong
