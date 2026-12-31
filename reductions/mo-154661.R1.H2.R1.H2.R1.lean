import OMAReductions.R_mo_154661_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# The derivative following a double zeta zero

Separate the location of exact double zeros from two consequences of
classical analysis. For a reflected pair the real gamma terms are positive.
The functional equation precludes simultaneous vanishing of the third
derivatives at such a pair. On the line, conjugation finishes the proof.

The last two ingredients are independent of the Riemann hypothesis.
-/

namespace OMA.R_mo_154661_R1_H2_R1_H2_R1

open scoped ComplexConjugate

/-- Only the location of zeros of exact multiplicity two is needed. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    riemannZeta s = 0 → deriv riemannZeta s = 0 → deriv (deriv riemannZeta) s ≠ 0 →
    s.re = 1/2

/-- The log derivative of the real gamma factor has positive real part at
any zero of order at least two with reflected zero data. -/
def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    0 < (1-s).re → (1-s).re < 1 →
    riemannZeta s = 0 → deriv riemannZeta s = 0 →
    riemannZeta (1-s) = 0 → deriv riemannZeta (1-s) = 0 →
    0 < (logDeriv Complex.Gammaℝ s).re

/-- The first two possibly nonzero Taylor coefficients of the completed
function have opposite parity under reflection. If both third derivatives
of zeta vanish, the gamma log derivatives must cancel. -/
def H3 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    riemannZeta s = 0 → deriv riemannZeta s = 0 →
    riemannZeta (1-s) = 0 → deriv riemannZeta (1-s) = 0 →
    deriv (deriv riemannZeta) s ≠ 0 →
    deriv (deriv (deriv riemannZeta)) s = 0 →
    deriv (deriv (deriv riemannZeta)) (1-s) = 0 →
    logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1-s) = 0

lemma deriv_real {f : ℂ → ℂ} (h : ∀ z : ℂ, f (conj z) = conj (f z)) :
    ∀ z : ℂ, deriv f (conj z) = conj (deriv f z) := by
  have he : conj ∘ f ∘ conj = f := by
    funext z
    simp [h z]
  have hd := deriv_conj_conj (f := f)
  rw [he] at hd
  intro z
  simpa using congrFun hd (conj z)

theorem main : H1 → H2 → H3 → OMA.R_mo_154661_R1_H2_R1.H2 := by
  intro h1 h2 h3 s ha hb hc hd hz hz' hr hr' hdd hthird
  have hp := h2 s ha hb hc hd hz hz' hr hr'
  have hq : 0 < (logDeriv Complex.Gammaℝ (1-s)).re :=
    h2 (1-s) hc hd (by simpa using ha) (by simpa using hb) hr hr'
      (by simpa using hz) (by simpa using hz')
  have hpair : deriv (deriv (deriv riemannZeta)) (1-s) ≠ 0 := by
    intro he
    have h := congrArg Complex.re (h3 s ha hb hz hz' hr hr' hdd hthird he)
    rw [Complex.add_re,Complex.zero_re] at h
    exact (add_pos hp hq).ne' h
  have hline := h1 s ha hb hz hz' hdd
  have heq : 1 - s = conj s := by
    apply Complex.ext <;> simp [hline]
    ring
  apply hpair
  rw [heq,deriv_real (deriv_real (deriv_real riemannZeta_conj)),hthird,map_zero]

end OMA.R_mo_154661_R1_H2_R1_H2_R1
