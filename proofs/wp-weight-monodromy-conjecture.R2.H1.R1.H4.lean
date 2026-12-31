import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

theorem unit_sum_unipotent {ℓ d : ℕ} [Fact ℓ.Prime]
    (A : Module.End ℚ_[ℓ] (Coordinates ℓ d)) (nil : IsNilpotent A)
    (e : ℕ) (he : 0 < e) : IsUnit (∑ j ∈ Finset.range e, (1 + A)^j) := by
  let R := Module.End ℚ_[ℓ] (Coordinates ℓ d)
  let P := ∑ j ∈ Finset.range e, ∑ k ∈ Finset.range j, (1 + A)^k
  have comm : Commute A P :=
    Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun k _ =>
      ((Commute.one_right A).add_right (Commute.refl A)).pow_right k
  have id (j : ℕ) : (1+A)^j = 1 + A * (∑ k ∈ Finset.range j, (1+A)^k) := by
    have h := mul_geom_sum (1 + A) j
    rw [add_sub_cancel_left] at h
    rw [h]
    abel
  have eq : (∑ j ∈ Finset.range e, (1+A)^j) = (e : R) + A * P := by
    calc
      _ = ∑ j ∈ Finset.range e, (1 + A * ∑ k ∈ Finset.range j, (1+A)^k) :=
        Finset.sum_congr rfl (fun j _ => id j)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [P,R]
  have unit : IsUnit (e : R) := by
    have u : IsUnit (e : ℚ_[ℓ]) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr he.ne')
    simpa only [map_natCast] using u.map (algebraMap ℚ_[ℓ] R)
  rw [eq]
  exact (comm.isNilpotent_mul_right nil).isUnit_add_left_of_commute unit (Nat.cast_commute e _).symm

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1.H4 := by
  intro ℓ d _ N A nil h e he mul
  obtain ⟨U, hu, eq⟩ := mul
  let P := ∑ j ∈ Finset.range e, (1+A)^j
  have unit : IsUnit P := unit_sum_unipotent A nil e he
  have comm : Commute N P := Commute.sum_right _ _ _ fun j _ =>
    ((Commute.one_right N).add_right h).pow_right j
  have prod : A * P = N * U := by
    have ep := mul_geom_sum (1+A) e
    rw [add_sub_cancel_left, eq] at ep
    exact ep
  refine ⟨U * ↑unit.unit⁻¹, hu.mul_right (Commute.units_inv_right (u := unit.unit) comm), ?_⟩
  rw [← mul_assoc, ← prod, mul_assoc, unit.mul_val_inv, mul_one]

end
