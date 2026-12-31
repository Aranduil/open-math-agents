import OMAReductions.R_mo_450483_R1
import Mathlib

-- Reduction mo-450483.R1.H2.R2 of step mo-450483.R1.H2
-- Credit: @Jinxboy

namespace OMA.R_mo_450483_R1_H2_R2

/-!
Normalize the projective form by removing fourth powers, then write its
remaining factor as the norm of A+iB. For this fixed representation H1
asks for a square value of a binary quartic on the conic u²+v²=w².
One can enumerate the conic by u=r²-s², v=2rs. The quartic is the
product of the coordinates of (A+iB)(u+iv)².

H2 separates a primitivity test from the search. A common prime divisor
of the new coordinates must divide u²+v² by the inverse matrix and
coprimality of A and B. Modulo such an odd prime, the two coordinates
reduce to 2u(Au-Bv) and 2v(Au-Bv). The gcd in H1 rules this out.
This permits a single square test even when both coordinates are negative.
-/

def H1 : Prop :=
  ∃ (a b : ℚ) (A B u v w k : ℤ),
    b ≠ 0 ∧ 0 < a * b * (a ^ 2 - b ^ 2) ∧
    a * b * (a ^ 2 - b ^ 2) = (A : ℚ) ^ 2 + (B : ℚ) ^ 2 ∧
    w ≠ 0 ∧ u ^ 2 + v ^ 2 = w ^ 2 ∧
    IsCoprime A B ∧ IsCoprime (2 * (A * u - B * v)) (u ^ 2 + v ^ 2) ∧
    A * B * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4) +
      2 * (A ^ 2 - B ^ 2) * u * v * (u ^ 2 - v ^ 2) = k ^ 2

def H2 : Prop :=
  ∀ A B u v : ℤ, IsCoprime A B →
    IsCoprime (2 * (A * u - B * v)) (u ^ 2 + v ^ 2) →
    IsCoprime (A * (u ^ 2 - v ^ 2) - 2 * B * u * v)
      (B * (u ^ 2 - v ^ 2) + 2 * A * u * v)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/reductions/oeis-a078615.R1.H1.R1.H2.R1.lean#L2695-L2697 (via LTS Wiki)
theorem sq_of_coprime_mul {a b c : ℕ} (hab : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ d, a = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab) h

theorem main : H1 → H2 → OMA.R_mo_450483_R1.H2 := by
  intro search primitive
  obtain ⟨a, b, A, B, u, v, w, k, hb, hpos, hab, hw, huv, hAB, hg, hk⟩ := search
  let P := A * (u ^ 2 - v ^ 2) - 2 * B * u * v
  let Q := B * (u ^ 2 - v ^ 2) + 2 * A * u * v
  have hcop : IsCoprime P Q := primitive A B u v hAB hg
  rw [Int.isCoprime_iff_nat_coprime] at hcop
  have hpq : P * Q = k ^ 2 := by
    rw [← hk]
    dsimp only [P, Q]
    ring
  have hprod : P.natAbs * Q.natAbs = k.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, hpq, Int.natAbs_pow]
  obtain ⟨x, hx⟩ := sq_of_coprime_mul hcop hprod
  obtain ⟨y, hy⟩ := sq_of_coprime_mul hcop.symm ((mul_comm _ _).trans hprod)
  have liftSq : ∀ (p : ℤ) (r : ℕ), p.natAbs = r ^ 2 → p ^ 2 = (r : ℤ) ^ 4 := by
    intro p r hr
    have h := Int.natAbs_eq p
    rw [hr, Nat.cast_pow] at h
    rcases h with h | h <;> rw [h] <;> ring
  have hn : (A ^ 2 + B ^ 2) * w ^ 4 = (x : ℤ) ^ 4 + (y : ℤ) ^ 4 := by
    calc
      _ = (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := by rw [huv]; ring
      _ = P ^ 2 + Q ^ 2 := by dsimp only [P, Q]; ring
      _ = _ := by rw [liftSq P x hx, liftSq Q y hy]
  have hnq : ((A : ℚ) ^ 2 + (B : ℚ) ^ 2) * (w : ℚ) ^ 4 =
      (x : ℚ) ^ 4 + (y : ℚ) ^ 4 := by exact_mod_cast hn
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hz : (a / b) ^ 3 - a / b = a * b * (a ^ 2 - b ^ 2) / b ^ 4 := by
    field_simp <;> ring
  have heq : (a / b) ^ 3 - a / b =
      ((x : ℚ) / (w * b)) ^ 4 + ((y : ℚ) / (w * b)) ^ 4 := by
    rw [hz, hab, div_pow, div_pow, ← add_div, ← hnq]
    field_simp <;> ring
  refine ⟨(x : ℚ) / (w * b), (y : ℚ) / (w * b), a / b, heq, ?_⟩
  rw [← heq, hz]
  exact ne_of_gt (div_pos hpos (by positivity))

end OMA.R_mo_450483_R1_H2_R2
