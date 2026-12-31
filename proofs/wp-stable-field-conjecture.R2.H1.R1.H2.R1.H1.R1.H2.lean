import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Write a = w^p and A(x) = x^p - x. Then
a A(x) = A(w x) + (w-a)x. Choose x with (w-a)x in the
image of A, retaining infinitely many choices for x. -/

open Filter Polynomial

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro K _ p hp _ hchar hI _ _
  dsimp only
  intro _ _ h
  obtain ⟨a, ha, hne, _, hzero⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hchar ▸ ringChar.charP K
  obtain ⟨w, hw⟩ := ha 1
  rw [pow_one] at hw
  let A (x : K) := x^p-x
  have hA : Tendsto A cofinite cofinite := by
    let P : K[X] := X^p-X
    have hP : P.natDegree ≠ 0 := by
      unfold P
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp.one_lt), natDegree_X_pow]
      exact hp.ne_zero
    let := P.tendstoCofinite_of_natDegree_ne_zero hP
    simpa [P, A] using TendstoCofinite.tendsto_cofinite P.eval
  have h0 : ∀ᶠ y : K in cofinite, y ≠ 0 := by simp [Filter.Eventually]
  have hchoose : ∃ x t : K, A x ≠ 0 ∧ (w-a)*x = A t := by
    by_cases he : w-a = 0
    · obtain ⟨x, hx⟩ := (hA.eventually h0).exists
      exact ⟨x, 0, hx, by simp [A, he, zero_pow hp.ne_zero]⟩
    · have hi : Function.Injective (fun z : K => (w-a)⁻¹ * z) :=
        fun _ _ h => mul_left_cancel₀ (inv_ne_zero he) h
      obtain ⟨t, ht⟩ :=
        ((hA.comp (hi.tendsto_cofinite.comp hA)).eventually h0).exists
      exact ⟨(w-a)⁻¹ * A t, t, ht, mul_inv_cancel_left₀ he _⟩
  obtain ⟨x,t,hx,ht⟩ := hchoose
  apply mul_ne_zero hne hx
  refine hzero (a * A x) ⟨w*x+t, ?_⟩ ⟨x, rfl⟩
  unfold A at ht ⊢
  rw [add_pow_char, mul_pow, hw]
  linear_combination -ht
