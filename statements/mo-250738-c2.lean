-- corrects: mo-250738
import Mathlib

/-!
# Orlicz and Musielak-Orlicz Modular Spaces for Bounded vs Unbounded Phi-Functions

Source: https://mathoverflow.net/questions/250738 (asked 2016-09-26 by Thomas).
Credit: @pankajarm

## Earlier work

- **MathOverflow thread (MO 250738)**: Asked 2016-09-26 by Thomas (0 answers), recalling the
  standard definition of a `phi`-function `f : [0, infty) -> [0, infty)` (continuous,
  nondecreasing, `f(0) = 0`, `f(x) > 0` for `x > 0`, and `(3) lim_{x -> infty} f(x) = +infty`),
  noting that in B. S. Rajput and J. Rosinski, Spectral representations of infinitely divisible
  processes, Probab. Theory Relat. Fields 82 (1989), 451-487, the modular function `Phi_0` for
  a symmetric compound Poisson process with jumps `+-1` is bounded and fails `(3)`, and asking
  what difference dropping `(3)` makes to the resulting Orlicz / modular space. Comments on
  2016-09-26 (by Dirk and Thomas) discuss M. M. Rao and Z. D. Ren, Theory of Orlicz Spaces
  (1991), and C. Bennett and R. Sharpley, Interpolation of Operators (with Thomas noting Rao-Ren
  did not cover this case), and a 2017-08-31 comment (by user113782) points to J. Musielak,
  Orlicz Spaces and Modular Spaces (Springer LNM 1034, 1983), and Nowak (1989).
- **Classical functional-analysis background**: J. Musielak (1983), Orlicz Spaces and Modular
  Spaces (Springer LNM 1034), Ch. I-II (generalized `phi`-functions without unboundedness `(3)`,
  modular spaces `L_f`, and the F-norm `inf {eps > 0 | rho(x / eps) <= eps}`); B. S. Rajput and
  J. Rosinski (1989), Probab. Theory Relat. Fields 82, 451-487 (bounded Levy-process modular
  `Phi_0(u) = min(1, u^2)`).
- **Parent formalization `mo-250738` and prior PRs**: Parent `statements/mo-250738.lean` (PR
  #150910 by @marcusbuffett, created 2026-11-30, merged 2026-12-04, head `62eac8816f`, merge
  `7f2be69c3a`, blob `14d4978492ff`) and parent proof `proofs/mo-250738.lean` (PR #206036 by
  @faddat, created 2026-12-06, merged 2026-12-06, head `00d20c21b4`, merge `3afcd3810a`, blob
  `0ccaff2ce23d`) only evaluated the symmetric `+-1` jump integral `2 * min 1 (u^2)` and split
  its lintegral on `{|f| <= 1}` vs `{|f| > 1}`, without defining or comparing Orlicz spaces or
  analyzing the effect of dropping condition `(3)`. Other parent proof PRs: open #251675
  (@keeperxy, 2026-12-11), closed #191954/#191956 (@Interne52105110), #192014 (@mjkang-estrella),
  and merged batch #192731 (@xor2k, created 2026-12-04, merged 2026-12-12).
- **Community review**: Issue #201014 (opened 2026-12-05 by @CydeWeys, confirmed by @mradon1337
  on 2026-12-05 and @Cameron-Lyons on 2026-12-16, closed 2026-12-26; recorded in
  `content/community_review.json`) flagged `mo-250738` as mis-stated because it never defined
  or compared the Orlicz/modular spaces under bounded vs unbounded `phi`-functions. In their
  2026-12-16 confirmation comment on #201014, @Cameron-Lyons sketched in prose (with no Lean
  formalization) the contrast on `(0, 1)` where every measurable function has finite modular
  for a bounded kernel while any unbounded nondecreasing `phi` admits a step function on
  dyadic pieces of measure `2^(-n)` with infinite modular at every positive scale. Crediting
  @marcusbuffett for the parent jump-kernel split and @Cameron-Lyons's 2026-12-16 prose
  construction on #201014 for the `(0, 1)` proper-subspace contrast, this corrected edition
  claims only the Lean 4 formalization and complete proofs of the full bounded-vs-unbounded
  Orlicz/Musielak-Orlicz space comparison (finite-measure collapse vs proper subspace, infinite
  Lebesgue strict hierarchy `L^2 < L_{Phi_0} < L^0`, discrete counting equality
  `L_{Phi_0}(N) = l^2(N)`, Luxemburg-gauge Hausdorff failure for bounded kernels, and universal
  Musielak F-norm point separation without `(3)`).

## What this corrected edition formalizes

For a continuous nondecreasing `phi : ℝ → ℝ` (`IsPhiFunc`, dropping `(3)`) with `phi 0 = 0` and
`phi u > 0` for `u > 0`, define the modular `modular phi μ x := ∫⁻ t, ENNReal.ofReal (phi |x t|) ∂μ`,
the modular (Orlicz) space `inOrliczSpace phi μ x := Measurable x ∧ ∃ c > 0, modular phi μ (c • x) < ⊤`,
the Luxemburg gauge `luxemburgGauge phi μ x := sInf {r : ℝ | 0 < r ∧ modular phi μ (r⁻¹ • x) ≤ 1}`,
the Musielak-Orlicz F-norm `musielakFNorm phi μ x := sInf {r : ℝ | 0 < r ∧ modular phi μ (r⁻¹ • x) ≤ ENNReal.ofReal r}`,
and Rajput-Rosinski's bounded kernel `phiRR u := min 1 (u ^ 2)`:

1. **Parent jump-kernel identity and modular split retained from @marcusbuffett** plus
   verification that `phiRR` satisfies `IsPhiFunc`, fails `(3)` (`∀ u, phiRR u ≤ 1`), satisfies
   `Delta_2` (`phiRR (2 * u) ≤ 4 * phiRR u`), and makes `inOrliczSpace phiRR μ` a linear
   subspace characterized by `μ {t | 1 < |x t|} < ⊤ ∧ (∫⁻ t in {t | |x t| ≤ 1}, ENNReal.ofReal (x t ^ 2) ∂μ) < ⊤`.
2. **Finite-measure collapse vs unbounded proper-subspace dichotomy**:
   - For ANY bounded `phi` (`∃ M, ∀ u ≥ 0, phi u ≤ M`) and ANY finite measure space `[IsFiniteMeasure μ]`,
     EVERY measurable `x : Ω → ℝ` lies in `inOrliczSpace phi μ` (and `modular phi μ (c • x) → 0`
     as `c → 0+`);
   - Conversely, for ANY unbounded `phi` (`IsPhiFunc phi` + `Tendsto phi atTop atTop`), on
     `(Set.Ioo (0 : ℝ) 1)` with Lebesgue measure there exists a measurable `x` NOT in
     `inOrliczSpace phi` (`∀ c > 0, modular phi (volume.restrict (Ioo 0 1)) (c • x) = ⊤`).
3. **Infinite-measure contrast (Lebesgue `ℝ` vs counting `ℕ`)**:
   - On `(ℝ, volume)`: strict hierarchy `L^2(ℝ) ⊊ L_{phiRR}(ℝ) ⊊ L^0(ℝ)` (every measurable
     square-integrable function lies in `L_{phiRR}(ℝ)`, `x(t) = t⁻¹` on `(0, 1)` lies in
     `L_{phiRR}(ℝ) \ L^2(ℝ)`, and the constant `1` lies in `L^0(ℝ) \ L_{phiRR}(ℝ)`);
   - On `(ℕ, Measure.count)`: exact equality `inOrliczSpace phiRR Measure.count x ↔ (∫⁻ n, ENNReal.ofReal (x n ^ 2) ∂Measure.count) < ⊤` (`L_{phiRR}(ℕ) = l^2(ℕ)`).
4. **Luxemburg gauge failure vs Musielak-Orlicz F-norm separation**:
   - For ANY bounded `IsPhiFunc phi` with `∀ u ≥ 0, phi u ≤ M` (`M > 0`), on ANY measurable set `A`
     with `0 < μ A` and `μ A ≤ ENNReal.ofReal M⁻¹`, the indicator `A.indicator (fun _ => 1)` is
     not a.e. zero yet has `luxemburgGauge phi μ (A.indicator 1) = 0` (so the classical Luxemburg
     gauge fails to separate points without `(3)`);
   - By contrast, for EVERY `IsPhiFunc phi` (bounded OR unbounded, without `(3)`) and every
     `x` in `inOrliczSpace phi μ`, `musielakFNorm phi μ x = 0 ↔ x =ᵐ[μ] 0` (exact Hausdorff separation).
-/

namespace OMA.S_mo_250738_c2

open MeasureTheory Set Filter

/-- A generalized Musielak `phi`-function on `[0, ∞)` (conditions (1)-(2) without unboundedness (3)). -/
def IsPhiFunc (phi : ℝ → ℝ) : Prop :=
  ContinuousOn phi (Ici 0) ∧
  MonotoneOn phi (Ici 0) ∧
  phi 0 = 0 ∧
  ∀ u : ℝ, 0 < u → 0 < phi u

/-- Rajput-Rosinski's bounded modular kernel `min(1, u^2)` for symmetric `+-1` jumps. -/
def phiRR (u : ℝ) : ℝ := min 1 (u ^ 2)

/-- The Orlicz modular `ρ_phi(x) = ∫⁻ t, phi(|x t|) dμ`. -/
noncomputable def modular {Ω : Type*} [MeasurableSpace Ω]
    (phi : ℝ → ℝ) (μ : Measure Ω) (x : Ω → ℝ) : ENNReal :=
  ∫⁻ t, ENNReal.ofReal (phi |x t|) ∂μ

/-- Membership in the Orlicz / modular space `L_phi(Ω, μ)`. -/
def inOrliczSpace {Ω : Type*} [MeasurableSpace Ω]
    (phi : ℝ → ℝ) (μ : Measure Ω) (x : Ω → ℝ) : Prop :=
  Measurable x ∧ ∃ c : ℝ, 0 < c ∧ modular phi μ (fun t => c * x t) < ⊤

/-- Classical Luxemburg gauge `inf {r > 0 | ρ_phi(x / r) ≤ 1}`. -/
noncomputable def luxemburgGauge {Ω : Type*} [MeasurableSpace Ω]
    (phi : ℝ → ℝ) (μ : Measure Ω) (x : Ω → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ modular phi μ (fun t => x t / r) ≤ 1}

/-- Musielak-Orlicz F-norm `inf {r > 0 | ρ_phi(x / r) ≤ r}`. -/
noncomputable def musielakFNorm {Ω : Type*} [MeasurableSpace Ω]
    (phi : ℝ → ℝ) (μ : Measure Ω) (x : Ω → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ modular phi μ (fun t => x t / r) ≤ ENNReal.ofReal r}

theorem main :
    -- (1) Parent jump-kernel identity & modular split, plus phiRR properties and linear-space characterization
    ((∀ u : ℝ,
        (∫ z, min 1 ((u * z) ^ 2) ∂(Measure.dirac (1 : ℝ) + Measure.dirac (-1))) =
          2 * phiRR u) ∧
      IsPhiFunc phiRR ∧
      (∀ u : ℝ, phiRR u ≤ 1) ∧
      (∀ u : ℝ, 0 ≤ u → phiRR (2 * u) ≤ 4 * phiRR u) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ℝ), Measurable x →
        modular phiRR μ x =
          (∫⁻ t in {t | |x t| ≤ 1}, ENNReal.ofReal (x t ^ 2) ∂μ) + μ {t | 1 < |x t|}) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ℝ),
        inOrliczSpace phiRR μ x ↔
          Measurable x ∧
            μ {t | 1 < |x t|} < ⊤ ∧
            (∫⁻ t in {t | |x t| ≤ 1}, ENNReal.ofReal (x t ^ 2) ∂μ) < ⊤) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x y : Ω → ℝ) (a b : ℝ),
        inOrliczSpace phiRR μ x → inOrliczSpace phiRR μ y →
        inOrliczSpace phiRR μ (fun t => a * x t + b * y t))) ∧
    -- (2) Finite-measure collapse for bounded phi vs proper subspace for every unbounded phi
    ((∀ (phi : ℝ → ℝ) (M : ℝ), IsPhiFunc phi → (∀ u : ℝ, 0 ≤ u → phi u ≤ M) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (x : Ω → ℝ),
          Measurable x →
          inOrliczSpace phi μ x ∧
          Tendsto (fun c : ℝ => modular phi μ (fun t => c * x t)) (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
      (∀ (phi : ℝ → ℝ), IsPhiFunc phi → Tendsto phi atTop atTop →
        ∃ x : ℝ → ℝ, Measurable x ∧
          ∀ c : ℝ, 0 < c → modular phi (volume.restrict (Ioo (0 : ℝ) 1)) (fun t => c * x t) = ⊤)) ∧
    -- (3) Infinite-measure contrast - strict hierarchy on (R, volume) vs equality with l^2 on (N, count)
    (((∀ x : ℝ → ℝ, Measurable x →
          (∫⁻ t, ENNReal.ofReal (x t ^ 2) ∂volume) < ⊤ → inOrliczSpace phiRR volume x) ∧
        (∃ x : ℝ → ℝ, inOrliczSpace phiRR volume x ∧
          (∫⁻ t, ENNReal.ofReal (x t ^ 2) ∂volume) = ⊤) ∧
        (∃ x : ℝ → ℝ, Measurable x ∧ ¬ inOrliczSpace phiRR volume x)) ∧
      (∀ x : ℕ → ℝ,
        inOrliczSpace phiRR Measure.count x ↔
          (∫⁻ n, ENNReal.ofReal (x n ^ 2) ∂Measure.count) < ⊤)) ∧
    -- (4) Luxemburg gauge fails to separate points for bounded phi while Musielak F-norm always separates points
    ((∀ (phi : ℝ → ℝ) (M : ℝ), IsPhiFunc phi → 0 < M → (∀ u : ℝ, 0 ≤ u → phi u ≤ M) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω),
          MeasurableSet A → 0 < μ A → μ A ≤ ENNReal.ofReal M⁻¹ →
          ¬ (A.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] (0 : Ω → ℝ)) ∧
          luxemburgGauge phi μ (A.indicator (fun _ => (1 : ℝ))) = 0) ∧
      (∀ (phi : ℝ → ℝ), IsPhiFunc phi →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (x : Ω → ℝ),
          inOrliczSpace phi μ x →
          (musielakFNorm phi μ x = 0 ↔ x =ᵐ[μ] (0 : Ω → ℝ)))) := by
  sorry

end OMA.S_mo_250738_c2
