import OMAStatements.S_mo_311632

/-!
The two-sided bound splits into its two halves.

The UPPER half, that `d P - log D` is at most a constant times `log (l1 P)`,
is a consequence of Mahler's inequality `|Disc P| ≤ D ^ D * M P ^ (2 * D - 2)`
together with `M P ≤ l1 P`, which gives the explicit constant `2`.

The LOWER half is the open content: it asks that the discriminant cannot be
much smaller than `D ^ D` unless the `ℓ¹` norm is large, equivalently that the
roots cannot cluster without the coefficients growing. Note that the integrality
of the discriminant alone is far too weak here, since it only yields `0 ≤ d P`,
while `X ^ D - 1` has `l1 = 2` for every `D`.

Splitting the absolute value needs only that `log (l1 P)` is nonnegative, which
holds because a nonzero integer polynomial has some coefficient of absolute
value at least one.
-/

namespace OMA.R_mo_311632_R1

open Polynomial

/-- The lower half: `log D - d P` is controlled by `log (l1 P)`. This is the open part. -/
def H1 : Prop := ∃ C : ℝ, ∀ P : ℤ[X], P ≠ 0 → 1 ≤ P.natDegree →
    (P.map (Int.castRingHom ℂ)).roots.Nodup →
    Real.log (P.natDegree : ℝ) - OMA.S_mo_311632.d P ≤ C * Real.log (OMA.S_mo_311632.l1 P)

/-- The upper half: `d P - log D` is controlled by `log (l1 P)`; Mahler's inequality gives
this with `C = 2`. -/
def H2 : Prop := ∃ C : ℝ, ∀ P : ℤ[X], P ≠ 0 → 1 ≤ P.natDegree →
    (P.map (Int.castRingHom ℂ)).roots.Nodup →
    OMA.S_mo_311632.d P - Real.log (P.natDegree : ℝ) ≤ C * Real.log (OMA.S_mo_311632.l1 P)

/-- A nonzero integer polynomial has `ℓ¹` norm at least one. -/
private theorem one_le_l1 {P : ℤ[X]} (hP : P ≠ 0) : (1 : ℝ) ≤ OMA.S_mo_311632.l1 P := by
  have hint : (1 : ℤ) ≤ P.support.sum (fun i => |P.coeff i|) := by
    obtain ⟨i, hi⟩ := Polynomial.nonempty_support_iff.mpr hP
    have hne : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have h1 : (1 : ℤ) ≤ |P.coeff i| := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact le_trans h1 (Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j)) hi)
  unfold OMA.S_mo_311632.l1
  exact_mod_cast hint

theorem main : H1 → H2 → type_of% @OMA.S_mo_311632.main := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂, fun P hP hD hnd => ?_⟩
  have hlog : 0 ≤ Real.log (OMA.S_mo_311632.l1 P) := Real.log_nonneg (one_le_l1 hP)
  have hup : OMA.S_mo_311632.d P - Real.log (P.natDegree : ℝ)
      ≤ max C₁ C₂ * Real.log (OMA.S_mo_311632.l1 P) :=
    le_trans (h₂ P hP hD hnd) (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hlog)
  have hlo : Real.log (P.natDegree : ℝ) - OMA.S_mo_311632.d P
      ≤ max C₁ C₂ * Real.log (OMA.S_mo_311632.l1 P) :=
    le_trans (h₁ P hP hD hnd) (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hlog)
  rw [abs_le]
  constructor
  · linarith
  · linarith

end OMA.R_mo_311632_R1
