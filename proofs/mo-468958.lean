import OMAStatements.S_mo_468958
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.AlgebraicIndependent.Basic

-- Problem: an example where algebraic independence is not preserved (MathOverflow 468958)
-- Upstream: formal-conjectures statements/mo-468958.lean (declaration OMA.S_mo_468958.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- φ : x_1 ↦ x_1 + x_2^2 is an automorphism in characteristic 2, sending (x_1, x_2^4) to (f_1, h)
-- and (x_1, x_1^2 + x_2^4) to (f_1, g); (x_1, x_2^4) is independent since expand 4 factors
-- through it. f_2 = f_1^2, so Y_2 - Y_1^2 is a relation.

namespace OMA.P468958

open MvPolynomial OMA.S_mo_468958

abbrev P := MvPolynomial (Fin 2) (ZMod 2)

theorem two_zero : (2 : P) = 0 := by
  rw [show (2 : P) = C 2 from (map_ofNat C 2).symm, show (2 : ZMod 2) = 0 from rfl, C_0]

theorem sq_add (a b : P) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a * b) * two_zero

/-- An algebra hom with a left inverse is injective. -/
theorem inj_of_comp {φ ψ : P →ₐ[ZMod 2] P} (h : ψ.comp φ = AlgHom.id _ _) :
    Function.Injective φ := by
  intro a b hab
  have := congrArg ψ hab
  simpa [← AlgHom.comp_apply, h] using this

noncomputable def φ : P →ₐ[ZMod 2] P := aeval ![X 0 + X 1 ^ 2, X 1]

theorem φ_inj : Function.Injective φ := by
  apply inj_of_comp (ψ := φ)
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [φ, add_assoc]
    rw [← two_mul, two_zero, zero_mul]
  · simp [φ]

noncomputable def τ : P →ₐ[ZMod 2] P := aeval ![X 0, X 0 ^ 2 + X 1]

theorem τ_inj : Function.Injective τ := by
  apply inj_of_comp (ψ := τ)
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [τ]
  · simp [τ, ← add_assoc]
    rw [← two_mul, two_zero, zero_mul]

theorem base : AlgebraicIndependent (ZMod 2) ![(X 0 : P), X 1 ^ 4] := by
  rw [algebraicIndependent_iff_injective_aeval]
  have e : (aeval ![(X 0 : P) ^ 4, X 1]).comp (aeval ![(X 0 : P), X 1 ^ 4]) =
      expand 4 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have hinj : Function.Injective (expand 4 : P →ₐ[ZMod 2] P) := expand_injective (by norm_num)
  rw [← e] at hinj
  exact fun a b hab => hinj (by rw [AlgHom.comp_apply, AlgHom.comp_apply, hab])

theorem indep_h : AlgebraicIndependent (ZMod 2) ![f1, h] := by
  have := base.map' φ_inj
  convert this using 1
  funext i
  fin_cases i <;> simp [φ, f1, h]

theorem base2 : AlgebraicIndependent (ZMod 2) ![(X 0 : P), X 0 ^ 2 + X 1 ^ 4] := by
  rw [algebraicIndependent_iff_injective_aeval]
  have e : (aeval ![(X 0 : P), X 0 ^ 2 + X 1 ^ 4]) =
      (aeval ![(X 0 : P), X 1 ^ 4]).comp τ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [τ]
  rw [e, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.1 base).comp τ_inj

theorem indep_g : AlgebraicIndependent (ZMod 2) ![f1, g] := by
  have := base2.map' φ_inj
  convert this using 1
  funext i
  fin_cases i
  · simp [φ, f1]
  · simp [φ, g, sq_add, ← pow_mul]
    rw [add_assoc, ← two_mul, two_zero, zero_mul, add_zero]

theorem dep : ¬ AlgebraicIndependent (ZMod 2) ![f1, f2] := by
  intro hind
  rw [algebraicIndependent_iff_injective_aeval] at hind
  have h0 : aeval (R := ZMod 2) ![f1, f2] ((X 1 : P) - X 0 ^ 2) = aeval (R := ZMod 2) ![f1, f2] 0 := by
    simp [f1, f2, g, h, sq_add, ← pow_mul]
  have h1 := hind h0
  have := congrArg (eval (![0, 1] : Fin 2 → ZMod 2)) h1
  simp at this
  exact absurd this (by decide)

end OMA.P468958

theorem OMA.solution : type_of% @OMA.S_mo_468958.main :=
  ⟨OMA.P468958.indep_g, OMA.P468958.indep_h, OMA.P468958.dep⟩
