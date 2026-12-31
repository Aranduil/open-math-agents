import OMAStatements.S_mo_348289
import Mathlib
open Fin
open Set
open Real
namespace H
open OMA.S_mo_348289
lemma d2 (s t : ℝ) : dist (γ s) (γ t) = sqrt (54 - 50 * cos (s - t) - 4 * cos (s-t)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [γ, sum_univ_four, dist_eq, sq_abs]
  rw [cos_sub, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
  have := sin_sq_add_cos_sq s
  have := sin_sq_add_cos_sq t
  ring_nf
  nlinarith [this]
lemma key (s t s' t' : ℝ) : dist (γ s) (γ t) = dist (γ s') (γ t') ↔ cos (s-t) = cos (s'-t') := by
  rw [d2, d2]
  set a := cos (s-t)
  set b := cos (s'-t')
  have ha1 := neg_one_le_cos (s-t)
  have ha2 := cos_le_one (s-t)
  have hb1 := neg_one_le_cos (s'-t')
  have hb2 := cos_le_one (s'-t')
  constructor
  · intro h
    rw [sqrt_inj (by nlinarith) (by nlinarith)] at h
    have : (a - b) * (50 + 4 * (a + b)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  · intro h; rw [h]
end H
namespace H2
open OMA.S_mo_348289 in
theorem X : (∀ s t s' t' : ℝ, dist (γ s) (γ t) = dist (γ s') (γ t') ↔ dγ s t = dγ s' t') := by
  intro s t s' t'
  rw [H.key, dγ, dγ, mul_right_inj' (by positivity)]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg cos h
    rwa [cos_arccos (neg_one_le_cos _) (cos_le_one _), cos_arccos (neg_one_le_cos _) (cos_le_one _)] at this
open OMA.S_mo_348289 in
theorem Y : ¬ ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
          Module.finrank ℝ P.direction ≤ 2 ∧ ∀ t, γ t ∈ P := by
  rintro ⟨P, hP, hm⟩
  let v : Fin 3 → EuclideanSpace ℝ (Fin 4) := ![γ Real.pi -ᵥ γ 0, γ (Real.pi/2) -ᵥ γ 0, γ (-(Real.pi/2)) -ᵥ γ 0]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (fun x => x 0) hg
    have h2 := congrArg (fun x => x 1) hg
    have h4 := congrArg (fun x => x 3) hg
    simp [v, γ, sum_univ_three, cos_pi_div_two, show 2 * (Real.pi/2) = Real.pi by ring] at h1 h2 h4
    intro i; fin_cases i <;> simp <;> linarith
  have hsub : Submodule.span ℝ (range v) ≤ P.direction := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact AffineSubspace.vsub_mem_direction (hm _) (hm _)
  have := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli] at this
  simp at this
  omega
end H2
theorem OMA.solution : type_of% @OMA.S_mo_348289.main := ⟨H2.X, H2.Y⟩
