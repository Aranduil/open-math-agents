import OMAReductions.R_mo_417544_R1_H2_R1

-- Step mo-417544.R1.H2.R1.H1: hypothesis H1 of reduction mo-417544.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], Finite k → ¬ ∃ (f g : MvPolynomial (Fin 4) k) (d e : ℕ),       f ≠ 0 ∧ g ≠ 0 ∧ 4 ≤ d ∧ 4 ≤ e ∧         f.IsHomogeneous d ∧ g.IsHomogeneous e ∧           ∀ x : Fin 4 → k, x ≠ 0 →             ((MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) ↔               OMA.S_mo_417544.OnMacaulayQuartic x)

theorem OMA.solution : OMA.R_mo_417544_R1_H2_R1.H1 :=
  λ k _ _ _ _ ↦ (not_finite k).elim
