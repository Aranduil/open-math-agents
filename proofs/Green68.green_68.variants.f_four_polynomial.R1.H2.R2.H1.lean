import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

section

open Finset

variable {p : ℕ} [Fact p.Prime]

private def evG68 (x : Fin 4 → ZMod p) (h : (Fin 4 → ZMod p) × ZMod p) : ZMod p :=
  (∑ i, h.1 i * x i) + h.2

private def wtG68 (c : ZMod p) : ℤ :=
  1 - if c = 0 then (p : ℤ) else 0

/- If `u` is off the line through `v` and `w`, some affine form vanishes at `v`, `w` and not at `u`.
Translating by multiples of it averages the factor at `u` to zero. -/
private lemma offG68 (u v w : Fin 4 → ZMod p) (huvw : u - w ∉ Submodule.span (ZMod p) {v - w}) :
    ∑ h, wtG68 (evG68 u h) * wtG68 (evG68 v h) * wtG68 (evG68 w h) = 0 := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_le_ker_of_notMem huvw
  let d : (Fin 4 → ZMod p) × ZMod p := (fun i => f fun j => if i = j then 1 else 0, -f w)
  have hd : ∀ q, evG68 q d = f (q - w) := fun q => by
    simp [evG68, d, f.pi_apply_eq_sum_univ q, mul_comm, sub_eq_add_neg]
  have hadd : ∀ q h (t : ZMod p), evG68 q (h + t • d) = evG68 q h + t * evG68 q d := fun q h t => by
    simp [evG68, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
  have hv : f (v - w) = 0 := hf0 (Submodule.mem_span_singleton_self _)
  have key : ∀ t : ZMod p,
      ∑ h, wtG68 (evG68 u h + t * f (u - w)) * wtG68 (evG68 v h) * wtG68 (evG68 w h) =
        ∑ h, wtG68 (evG68 u h) * wtG68 (evG68 v h) * wtG68 (evG68 w h) := fun t => by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (t • d))]
    simp [hadd, hd, hv]
  have h0 : ∀ c : ZMod p, ∑ t, wtG68 (c + t * f (u - w)) = 0 := fun c =>
    (((Equiv.mulRight₀ _ hf).trans (Equiv.addLeft c)).sum_comp wtG68).trans (by simp [wtG68])
  have h2 : ∑ t : ZMod p,
      ∑ h, wtG68 (evG68 u h + t * f (u - w)) * wtG68 (evG68 v h) * wtG68 (evG68 w h) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, h0, zero_mul, sum_const_zero]
  rw [sum_congr rfl fun t _ => key t] at h2
  simpa [NeZero.ne p] using h2

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2.H1 :=
  by
  intro p _ A hcap D
  have key : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      ∑ h, wtG68 (evG68 x h) * wtG68 (evG68 y h) * wtG68 (evG68 z h) =
        if y = x ∧ z = x then -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 else 0 := by
    intro x hx y hy z hz
    split_ifs with hc
    · rw [hc.1, hc.2]
      have h3 : ∀ c : ZMod p, wtG68 c * wtG68 c * wtG68 c =
          1 + if c = 0 then (1 - (p : ℤ)) ^ 3 - 1 else 0 := fun c => by
        unfold wtG68; split_ifs <;> ring
      rw [Fintype.sum_prod_type]
      refine (sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addLeft (∑ i, a i * x i))
        fun c => wtG68 c * wtG68 c * wtG68 c).trans ?_
      simp [h3, sum_add_distrib]
      ring
    have pair : ∀ u v : Fin 4 → ZMod p, u ≠ v →
        ∑ h, wtG68 (evG68 u h) * wtG68 (evG68 v h) * wtG68 (evG68 v h) = 0 :=
      fun u v huv => offG68 u v v (by simpa [sub_eq_zero])
    by_cases h1 : z = y
    · rw [h1]; exact pair x y fun h => hc ⟨h.symm, h1.trans h.symm⟩
    by_cases h2 : z = x
    · rw [h2]
      exact (sum_congr rfl fun _ _ => by ring).trans (pair y x fun h => h1 (h2.trans h.symm))
    by_cases h3 : y = x
    · rw [h3]; exact (sum_congr rfl fun _ _ => by ring).trans (pair z x h2)
    refine offG68 x y z fun h => ?_
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.mp h
    refine hcap {x, y, z} (by simp [insert_subset_iff, *])
      (card_eq_three.mpr ⟨x, y, z, Ne.symm h3, Ne.symm h2, Ne.symm h1, rfl⟩)
      ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨z, y - z, fun q hq => ?_⟩)
    simp at hq
    rcases hq with rfl | rfl | rfl
    exacts [⟨c, by simp [e]⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
  have hexp : ∀ h, D h ^ 3 = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
      wtG68 (evG68 x h) * wtG68 (evG68 y h) * wtG68 (evG68 z h) := fun h => by
    change (∑ x ∈ A, wtG68 (evG68 x h)) ^ 3 = _
    rw [pow_three', sum_mul_sum, sum_mul]
    simp only [sum_mul_sum]
  simp_rw [hexp, sum_comm (s := univ)]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl (key x hx y hy)]
  simp [ite_and, sum_ite_irrel, mul_comm]

end
