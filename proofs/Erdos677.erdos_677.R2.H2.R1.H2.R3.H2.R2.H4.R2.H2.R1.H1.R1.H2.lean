import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H1_R1

-- Credit: @KoukiHama
/-! The numerator of a rational seventh power in lowest terms must itself be an integral seventh power. The two possibilities in the range between 2 and 3600 are explicitly excluded. -/
open Polynomial
namespace FoldBinomial

theorem not_seventh {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (h : b ≤ 3600) (h₂₀ : b ≠ 128) (h₃₀ : b ≠ 2187)
    (cop : Nat.Coprime b a) (z : ℚ) : z^7 ≠ (b:ℚ)/a := by
  intro eq
  have f := Rat.num_div_eq_of_coprime (a:=(b:ℤ)) (b:=(a:ℤ))
    (by exact_mod_cast ha) (by simpa using cop)
  push_cast at f
  rw [←eq,Rat.num_pow] at f
  have k := congrArg Int.natAbs f
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at k
  by_cases lo : z.num.natAbs ≤ 1
  · have u := Nat.pow_le_pow_left lo 7
    omega
  · have high : z.num.natAbs ≤ 3 := by
      by_contra! hz
      have v := Nat.pow_le_pow_left (show 4 ≤ z.num.natAbs by omega) 7
      omega
    rcases (show z.num.natAbs = 2 ∨ z.num.natAbs = 3 by omega) with h₂|h₃
    · rw [h₂] at k
      omega
    · rw [h₃] at k
      omega

theorem integral_irred {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (h : b ≤ 3600) (h₂₀ : b ≠ 128) (h₃₀ : b ≠ 2187)
    (cop : Nat.Coprime b a) :
    Irreducible ((C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).map (Int.castRingHom ℚ)) := by
  have h₀ : (a:ℚ) ≠ 0 := by positivity
  have unit : IsUnit (C (a:ℚ) : ℚ[X]) := (isUnit_iff_ne_zero.mpr h₀).map C
  have e : (C (a:ℤ) * (X : ℤ[X])^7 - C (b:ℤ)).map (Int.castRingHom ℚ) =
      C (a:ℚ) * (X^7-C ((b:ℚ)/a)) := by
    rw [mul_sub,← map_mul,mul_div_cancel₀ _ h₀]
    simp
  rw [e,irreducible_isUnit_mul unit]
  exact X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 7) (not_seventh ha hb h h₂₀ h₃₀ cop)

end FoldBinomial

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H1_R1.H2 := by
  intro a b ha hb h h2 h3 cop
  exact FoldBinomial.integral_irred ha hb h h2 h3 cop
