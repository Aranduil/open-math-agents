import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# MathOverflow 69826 — Find a second integral for Arnold's example

Source: https://mathoverflow.net/questions/69826

Arnold's 1964 example of Arnold diffusion is given by the time-dependent Hamiltonian
$$H(I_1, I_2, \theta_1, \theta_2, t)
  = \frac{I_1^2}{2} + \frac{I_2^2}{2}
    + \varepsilon (1 - \cos\theta_2)\bigl(1 + \mu(\sin\theta_1 + \sin t)\bigr),$$
with action-angle variables $(I_j, \theta_j)$, $\theta_j \in \mathbb{R}/2\pi\mathbb{Z}$,
and perturbation parameters $\varepsilon, \mu$.

Making the system autonomous by introducing the angle $\theta_3 = t$ and its conjugate
action $I_3$ yields the 3-degree-of-freedom Hamiltonian
$$\tilde{H}_{\varepsilon,\mu}(I_1, I_2, I_3, \theta_1, \theta_2, \theta_3)
  = \frac{I_1^2}{2} + \frac{I_2^2}{2} + I_3
    + \varepsilon (1 - \cos\theta_2)\bigl(1 + \mu(\sin\theta_1 + \sin\theta_3)\bigr)$$
on $\mathbb{R}^3 \times (\mathbb{R}/2\pi\mathbb{Z})^3$.

Following Poincaré's classical formulation of additional first integrals for perturbed
Hamiltonian systems, `main` asks whether there exists a real-analytic family
$F(\varepsilon, \mu, I, \theta)$ defined on $(-\varepsilon_0, \varepsilon_0) \times
(-\mu_0, \mu_0) \times \mathbb{R}^6$ ($\varepsilon_0, \mu_0 > 0$), $2\pi$-periodic in the
three angle coordinates $(\theta_1, \theta_2, \theta_3)$, that Poisson-commutes with
$\tilde{H}_{\varepsilon,\mu}$ and is functionally independent of $\tilde{H}_{\varepsilon,\mu}$
(i.e. $d_{(I,\theta)} F \wedge d_{(I,\theta)} \tilde{H}_{\varepsilon,\mu} \neq 0$ at some point).
-/

namespace OMA.S_mo_69826

/-- Phase-space coordinates `x : Fin 6 → ℝ` represent `(I₁, I₂, I₃, θ₁, θ₂, θ₃)`. -/
abbrev Phase := Fin 6 → ℝ

/-- The autonomous 3-degree-of-freedom Arnold Hamiltonian
$\tilde{H}_{\varepsilon,\mu}(I_1, I_2, I_3, \theta_1, \theta_2, \theta_3)
  = \frac{I_1^2}{2} + \frac{I_2^2}{2} + I_3
    + \varepsilon (1 - \cos\theta_2)(1 + \mu(\sin\theta_1 + \sin\theta_3))$. -/
noncomputable def arnoldH (ε μ : ℝ) (x : Phase) : ℝ :=
  (x 0) ^ 2 / 2 + (x 1) ^ 2 / 2 + x 2 +
    ε * (1 - Real.cos (x 4)) * (1 + μ * (Real.sin (x 3) + Real.sin (x 5)))

/-- Partial derivative of `f : Phase → ℝ` with respect to coordinate `i : Fin 6`. -/
noncomputable def pderiv (f : Phase → ℝ) (i : Fin 6) (x : Phase) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- Canonical 3-degree-of-freedom Poisson bracket
$\{f, g\} = \sum_{k=1}^3 \left(\frac{\partial f}{\partial I_k}\frac{\partial g}{\partial \theta_k}
  - \frac{\partial f}{\partial \theta_k}\frac{\partial g}{\partial I_k}\right)$. -/
noncomputable def poissonBracket (f g : Phase → ℝ) (x : Phase) : ℝ :=
  (pderiv f 0 x * pderiv g 3 x - pderiv f 3 x * pderiv g 0 x) +
  (pderiv f 1 x * pderiv g 4 x - pderiv f 4 x * pderiv g 1 x) +
  (pderiv f 2 x * pderiv g 5 x - pderiv f 5 x * pderiv g 2 x)

/-- Parameter-phase domain `(-ε₀, ε₀) × (-μ₀, μ₀) × ℝ⁶`. -/
def paramDomain (ε₀ μ₀ : ℝ) : Set (ℝ × ℝ × Phase) :=
  {p | |p.1| < ε₀ ∧ |p.2.1| < μ₀}

/-- Does Arnold's autonomous 3-DOF Hamiltonian admit a second real-analytic first integral
family $F(\varepsilon, \mu, I, \theta)$ (defined for $|\varepsilon| < \varepsilon_0$,
$|\mu| < \mu_0$, $2\pi$-periodic in the angles $\theta_1, \theta_2, \theta_3$) that
Poisson-commutes with $\tilde{H}_{\varepsilon,\mu}$ and is functionally independent of it? -/
theorem main :
    ∃ (ε₀ μ₀ : ℝ), 0 < ε₀ ∧ 0 < μ₀ ∧
      ∃ F : ℝ × ℝ × Phase → ℝ,
        AnalyticOnNhd ℝ F (paramDomain ε₀ μ₀) ∧
        (∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
          F (ε, μ, Function.update x 3 (x 3 + 2 * Real.pi)) = F (ε, μ, x) ∧
          F (ε, μ, Function.update x 4 (x 4 + 2 * Real.pi)) = F (ε, μ, x) ∧
          F (ε, μ, Function.update x 5 (x 5 + 2 * Real.pi)) = F (ε, μ, x)) ∧
        (∀ ε μ x, |ε| < ε₀ → |μ| < μ₀ →
          poissonBracket (arnoldH ε μ) (fun y => F (ε, μ, y)) x = 0) ∧
        (∃ ε μ x, |ε| < ε₀ ∧ |μ| < μ₀ ∧ ∃ i j : Fin 6,
          pderiv (fun y => F (ε, μ, y)) i x * pderiv (arnoldH ε μ) j x ≠
          pderiv (fun y => F (ε, μ, y)) j x * pderiv (arnoldH ε μ) i x) := by
  sorry

end OMA.S_mo_69826
