import OMAStatements.S_mo_496227
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- https://mathoverflow.net/questions/496227/non-vanishing-of-modular-l-functions-on-real-line
-- https://github.com/mjkang-estrella/open-math-agents/blob/c5563ab5d8f153b015513fcb0a3672451f17c682/research/gln-applications/Newforms.md
-- An Euler-product route to the full right half-plane for every eigenform.
-- H2 is the arithmetic normalization of the finite part of the gln newform
-- theorem. In this Mathlib-only statement that input remains explicit.

namespace OMA.R_mo_496227_R2
open OMA.S_mo_496227 Filter
open scoped MatrixGroups Topology

/-- Classical simultaneous Hecke diagonalization in positive dimension. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 0 < Module.finrank ℂ (LevelOneCuspForm k) →
    ∃ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f

/-- Automorphic input phrased only in terms of the prime coefficients.
The Euler product is required just in a half-plane of absolute convergence.
At level one the completion in IsLocalGlobal.riemann has shifts (k-1)/2
and (k+1)/2. Dividing by the two real gamma factors and undoing the shift
gives this formulation. -/
def H2 : Prop :=
  ∀ (k : ℕ) (_ : 0 < (k : ℤ)) (f : LevelOneCuspForm k), IsNormalizedHeckeEigenform f →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ z : ℂ, (k : ℝ) / 2 < z.re → G z ≠ 0) ∧
      ∀ z : ℂ, (k : ℝ) + 1 < z.re →
        HasProd (fun p : Nat.Primes =>
          let t := ((p.val : ℂ) ^ z)⁻¹
          (1 - fourierCoefficient f p.val * t + (p.val : ℂ) ^ (k-1) * t^2)⁻¹) (G z)

/-- An abstract Euler-product identity. Only the coefficient relations
and convergence at the specified point enter here. -/
def H3 : Prop :=
  ∀ (w : ℕ) (a : ℕ → ℂ), a 1 = 1 →
    (∀ m n : ℕ, 0 < m → 0 < n →
      a m * a n = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ w * a (m * n / d ^ 2)) →
    ∀ (z S : ℂ), z ≠ 0 → HasSum (fun n : ℕ => a n / (n : ℂ) ^ z) S →
      HasProd (fun p : Nat.Primes =>
        let t := ((p.val : ℂ) ^ z)⁻¹
        (1 - a p.val * t + (p.val : ℂ) ^ w * t^2)⁻¹) S

theorem nonvanishing (ha : H2) (he : H3) {k : ℕ} (hk : 0 < (k : ℤ))
    (f : LevelOneCuspForm k) (hf : IsNormalizedHeckeEigenform f)
    (s : ℂ) (hs : (k:ℝ) / 2 < s.re) : ModularForm.L (Γ := 𝒮ℒ) hk f s ≠ 0 := by
  obtain ⟨G,hG,hfree,hprod⟩ := ha k hk f hf
  have hdir (z : ℂ) (hz : (k:ℝ) + 1 < z.re) :
      ModularForm.L (Γ := 𝒮ℒ) hk f z = G z := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have hsum : HasSum (fun n : ℕ => fourierCoefficient f n / (n:ℂ) ^ z)
        (ModularForm.L (Γ := 𝒮ℒ) hk f z) := by
      simpa [fourierCoefficient, Subgroup.strictWidthInfty_SL2Z] using ModularForm.hasSum_L (Γ := 𝒮ℒ) hk f (s := z)
        (by simpa using hz)
    exact (he _ _ hf.1 hf.2 z _ hz0 hsum).unique (hprod z hz)
  have hL := CuspForm.differentiable_L (Γ := 𝒮ℒ) hk f
  have hid : ModularForm.L (Γ := 𝒮ℒ) hk f = G := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.analyticAt z)
      (fun z _ => hG.analyticAt z) (z₀ := (k : ℂ) + 2) ?_
    have hr : (k:ℝ) + 1 < ((k:ℂ)+2).re := by simp
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hr)]
      with z hz using hdir z hz
  rw [hid]
  exact hfree s hs

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_496227.main := by
  intro hd ha he k hk hdim
  obtain ⟨f,hf⟩ := hd k hk (by omega)
  refine ⟨f,hf,fun s hs _ => nonvanishing ha he hk f hf _ ?_⟩
  rw [Complex.ofReal_re]
  linarith

end OMA.R_mo_496227_R2
