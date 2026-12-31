import OMAReductions.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
在整数环中对所有元素同时构造小插值多项式，再利用这些多项式得到消失链。
-/
open NumberField Module Real MvPolynomial
open scoped Classical Pointwise
namespace OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1
theorem interpolation (F : Type) [Field F] [NumberField F] :
    ∃ P : Prop, P ↔
    let D := 8 * (1 + Real.log (finrank ℚ F)) + Real.log (rootDiscr F)
    ∀ n L : ℕ, ∀ y : ℝ, 0 < n → Real.log (finrank ℚ F) ≤ L → 1000 * n ≤ L →
      2 * L ^ 9 * D ≤ y →
      ∃ m : 𝓞 F, m ≠ 0 ∧ house (m : F) ≤ exp ((n ^ 2 + 1) * D) ∧
      ∃ s : Finset (𝓞 F), s.card ≤ L ^ 3 ∧ (∀ x ∈ s, house (x : F) ≤ exp y) ∧
      ∀ x : 𝓞 F, ∃ c : MvPolynomial (𝓞 F) F,
      c ∈ Submodule.span ℤ ((fun e => monomial e (1 : F)) ''
        ((↑((L ^ 4) • insert 0 (s.image (Finsupp.single · 1)) : Finset (𝓞 F →₀ ℕ))) : Set (𝓞 F →₀ ℕ))) ∧
      c - C ((m : F) * x) ∈ RingHom.ker (eval (fun z : 𝓞 F => (z : F))) ^ n ∧
      (∑ e ∈ c.support, house (c.coeff e) * e.prod fun z (i : ℕ) => house (z : F) ^ i) ≤
        3 ^ L ^ 3 * house ((m : F) * x) + exp y :=
  ⟨_, Iff.rfl⟩

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K], (interpolation K).choose

def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (3 ^ 5 : ℝ)⁻¹ < (optimalVolumeGain K).exists.choose →
  (interpolation K).choose → (polynomialVanishing K).choose


theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h s K f k g
  exact s g (h K)
end OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
