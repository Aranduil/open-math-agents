import OMAStatements.S_mo_510146
import Mathlib
open OMA.S_mo_510146 Real
theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  have K (c : ℂ) (a b : ℝ) : c * phase a = c * phase b ↔ (∃ k : ℤ, a = b + k*(2*π)) ∨ c = 0 := by
    rw [mul_eq_mul_left_iff, phase, phase, Complex.exp_eq_exp_iff_exists_int]
    simp [Complex.ext_iff]
  refine ⟨fun θ φ ψ t => ⟨?_, ?_⟩, fun u ψ t h => ?_, fun u ψ a b => ?_, ?_⟩
  · simp [euler, K]
    constructor
    · rintro ⟨⟨k, h⟩ | h, g⟩
      · exact ⟨k, by linarith⟩
      rcases g with ⟨l,g⟩|g
      · exact ⟨l, by linarith⟩
      · grind [Complex.sin_sq_add_cos_sq (θ/2)]
    · rintro ⟨k, rfl⟩
      constructor <;> exact .inl ⟨k, by ring⟩
  · simp [euler, phase, add_div, sub_div, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub]
    ring
  · simpa [h.ne'] using K (u/2) (ψ+t) ψ
  · grind [sin_sq_add_cos_sq ψ]
  · rintro ⟨_, _⟩ ⟨_, _⟩
    simp [invMap]; grind
