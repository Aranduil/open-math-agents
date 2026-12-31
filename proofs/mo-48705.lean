import OMAStatements.S_mo_48705
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

-- Problem: are all x^6 + a x + b over F_7 reducible? (MathOverflow 48705)
-- Disproof: x^6 + 2 = x^(2*3) - 5 is irreducible over F_7. Since 5 is not a cube, x^3 - 5 is
-- irreducible; a root y of x^3 - 5 has norm 5, which is not a square in F_7, so y is not a
-- square in F_7(y) and x^2 - y is irreducible there (Kummer: X_pow_mul_sub_C_irreducible).

open Polynomial IntermediateField

instance OMA.P48705.fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  have e : (X ^ 6 + C 0 * X + C 2 : (ZMod 7)[X]) = X ^ (2 * 3) - C 5 := by
    rw [show (2 : ZMod 7) = -5 from by decide, C_neg, map_zero, zero_mul, add_zero,
      sub_eq_add_neg]
  rw [e]
  apply X_pow_mul_sub_C_irreducible
    (X_pow_sub_C_irreducible_of_prime Nat.prime_three (by decide))
  intro E _ _ x hx
  have hint : IsIntegral (ZMod 7) x := not_not.mp fun h ↦ by
    simpa only [degree_zero, degree_X_pow_sub_C (by norm_num : 0 < 3),
      WithBot.natCast_ne_bot] using congr_arg degree (hx.symm.trans (dif_neg h))
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  have key : (Algebra.norm (ZMod 7) b) ^ 2 = 5 := by
    rw [← map_pow, hb, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx]
    norm_num
  revert key
  generalize Algebra.norm (ZMod 7) b = c
  revert c
  decide
