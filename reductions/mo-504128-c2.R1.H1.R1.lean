import OMAReductions.R_mo_504128_c2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

/-!
# Twisted prime powers on a restricted set

The only zero theorem needed in the argument is the open right half of
Dirichlet GRH. The analytic transfer, the finite orthogonality argument
and the final cutoff estimates are separate steps.
-/
namespace OMA.R_mo_504128_c2_R1_H1_R1

open Finset Filter DirichletCharacter OMA.S_mo_504128_c2
open scoped ArithmeticFunction Topology

/-- Right half of the critical strip, including imprimitive characters. -/
def H1 : Prop :=
  ∀ {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}, χ ≠ 1 →
    ∀ s : ℂ, 1/2 < s.re → LFunction χ s ≠ 0

/-- Mellin inversion, a contour shift to 9/16 and a forward difference. -/
def H2 : Prop :=
  (∀ {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}, χ ≠ 1 →
    ∀ s : ℂ, 1/2 < s.re → LFunction χ s ≠ 0) →
  ∃ A : ℝ, 0 ≤ A ∧ ∀ {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}, χ ≠ 1 →
    ∀ {t : ℕ}, 1 ≤ (t:ℝ) →
      ‖∑ n ∈ Icc 1 t, χ n * (Λ n : ℂ)‖ ≤ A * (Real.log (40*D) + 2) *
        (t:ℝ)^((35:ℝ)/48) + (t:ℝ)^((5:ℝ)/6) * Real.log (2*t)

/-- The two moduli need not be coprime. Proper prime powers cost at most ψ−θ. -/
def H3 : Prop :=
  ∀ {m q t : ℕ} [NeZero m] [NeZero q], m < q → Odd q → Squarefree q →
    ∀ {R : Finset ℕ}, (∀ r ∈ R, r < m ∧ r.Coprime m) →
    ∀ {B : ℝ}, (∀ χ : DirichletCharacter ℂ (m*q), χ ≠ 1 →
      ‖∑ n ∈ Icc 1 t, χ n * (Λ n : ℂ)‖ ≤ B) →
    |∑ n ∈ greenIntegers m R t, (jacobiSym (n : ℤ) q : ℝ) * Λ n| ≤
      R.card * B + (Chebyshev.psi t - Chebyshev.theta t)

/-- The numerical slack in the exponents is exactly 1/48. -/
def H4 : Prop :=
  ∀ (A C : ℝ), 0 ≤ A → 0 ≤ C → ∀ m k : ℕ, 0 < m →
  ∀ᶠ q : ℕ in atTop, ∀ x : ℕ, q ≤ x^3 → ∀ t : ℕ,
    (1 + Real.log x)^8 ≤ (t:ℝ)+1 →
    1 ≤ (t:ℝ) ∧
      (k * (A * (Real.log (40 * (↑(m*q:ℕ):ℝ)) + 2) * (t:ℝ)^((35:ℝ)/48) +
        (t:ℝ)^((5:ℝ)/6) * Real.log (2*t)) + C * Real.sqrt t) *
        (1 + Real.log x) ≤ (t:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_504128_c2_R1.H1 := by
  intro h1 h2 h3 h4 m hm R _ hr
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨A,ha,hu⟩ := h2 h1
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  rw [eventually_inf_principal]
  filter_upwards [eventually_gt_atTop m,h4 A |C| ha (abs_nonneg _) m R.card hm] with q hq h
  intro hs x hx t _ ht
  let : NeZero q := ⟨(hm.trans hq).ne'⟩
  obtain ⟨ht1,hb⟩ := h x hx t ht
  have he := h3 hq hs.1 hs.2 hr (fun χ hn => hu hn ht1)
  have hd := (hC t).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_right (he.trans (add_le_add le_rfl hd))
    (add_nonneg (by norm_num) (Real.log_natCast_nonneg x))).trans hb

end OMA.R_mo_504128_c2_R1_H1_R1
