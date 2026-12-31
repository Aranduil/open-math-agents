import OMAStatements.S_mo_335696
import Mathlib

namespace OMA335696

lemma param (a b x₁ y₁ x₂ y₂ : ℝ) (hs : a^2 + b^2 ≠ 0)
    (h : a*(x₂-x₁)+b*(y₂-y₁) = 0) :
    ∃ t : ℝ, x₂ - x₁ = -b * t ∧ y₂ - y₁ = a * t := by
  refine ⟨(-b*(x₂-x₁)+a*(y₂-y₁))/(a^2+b^2), ?_, ?_⟩
  · field_simp
    linear_combination a * h
  · field_simp
    linear_combination b * h

end OMA335696

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab h1 h2 h3 c1 c2 c3
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n12, n13, n23⟩ := hne
  have hs : 0 < a^2 + b^2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg b]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg a]
  have hs' : a^2 + b^2 ≠ 0 := hs.ne'
  obtain ⟨t2, hx2, hy2⟩ := OMA335696.param a b x₁ y₁ x₂ y₂ hs' (by linarith)
  obtain ⟨t3, hx3, hy3⟩ := OMA335696.param a b x₁ y₁ x₃ y₃ hs' (by linarith)
  have t2ne : t2 ≠ 0 := by
    rintro rfl
    exact n12 ⟨by linarith, by linarith⟩
  have t3ne : t3 ≠ 0 := by
    rintro rfl
    exact n13 ⟨by linarith, by linarith⟩
  have e2 : -b*(x₁+x₂) + a*(y₁+y₂) = 0 := by
    have : t2 * (-b*(x₁+x₂) + a*(y₁+y₂)) = 0 := by
      linear_combination c2 - c1 - (x₁+x₂)*hx2 - (y₁+y₂)*hy2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h t2ne
    · exact h
  have e3 : -b*(x₁+x₃) + a*(y₁+y₃) = 0 := by
    have : t3 * (-b*(x₁+x₃) + a*(y₁+y₃)) = 0 := by
      linear_combination c3 - c1 - (x₁+x₃)*hx3 - (y₁+y₃)*hy3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h t3ne
    · exact h
  have hx2' : x₂ = x₁ - b*t2 := by linarith
  have hy2' : y₂ = y₁ + a*t2 := by linarith
  have hx3' : x₃ = x₁ - b*t3 := by linarith
  have hy3' : y₃ = y₁ + a*t3 := by linarith
  have : (a^2+b^2) * (t2 - t3) = 0 := by
    linear_combination e2 - e3 + b*hx2 - b*hx3 - a*hy2 + a*hy3
  have ht : t2 = t3 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs'
    · linarith
  exact n23 ⟨by rw [hx2', hx3', ht], by rw [hy2', hy3', ht]⟩
