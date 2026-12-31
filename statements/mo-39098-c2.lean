-- corrects: mo-39098
import Mathlib

/-!
# Kolmogorov tightness criterion: uniformity of n_0 and alternative alpha = 1 criteria on C([0, 1], R)

Source: https://mathoverflow.net/questions/39098 (asked by syh2010).

The parent statement `mo-39098` (`statements/mo-39098.lean` blob `76a3776d2f29`, submitted by
`@FarzanAhmedHossain` via `https://lefttosolve.com/r/21263` on 2026-12-04, landed 2026-12-06 in
`6fd250e97f59`; original credited disproof `proofs/mo-39098.lean` blob `36714e71d257` submitted by
`@FarzanAhmedHossain` via `https://lefttosolve.com/r/21252#proofs/mo-39098.lean` on 2026-12-04,
landed 2026-12-06 in `6fd250e97f59`, holding 48 pts on the live API since 2026-12-08; shorter-proof
replacement `proofs/mo-39098.lean` blob `db00e22265ad` submitted by `@bigdegenenergy` via
`https://lefttosolve.com/r/46823` on 2026-12-06, landed 2026-12-11 in `061b5b8d8dbb`; closed
unmerged PRs #146556, #149741 `@FarzanAhmedHossain` and #215813 `@bigdegenenergy`; flagged in
`content/community_review.json` and review issue #234959) stated only the disjunction
`QA \/ QB` of two bare relaxations (`n_0` allowed to depend on `(t_1, t_2)`, or bare `alpha = 1`
without extra structure), so disproving `QA \/ QB` left unproved both the positive uniform
Kolmogorov-Chentsov tightness theorem and the positive modified `alpha = 1` tightness criteria
asked for in Question 2.

This corrected edition reuses the parent's exact `C(I, R)` model (`borel C(I, R)`, `MomentBound`,
`TightAtZero`, `Tight`, `QA`) and answers both questions of MathOverflow 39098, except for two
clauses that are already proved in Lean elsewhere and are left out (see Earlier work): the uniform
Kolmogorov-Chentsov tightness theorem for `alpha > 1`, and the failure of the bare `alpha = 1`
criterion. What is stated:

1. **Sharp Refutation of Pointwise `n_0(t1, t2)` (Answering Question 1)**:
   For EVERY `gam > 0`, `alp > 1`, `K > 0`, there exists a sequence of probability measures `mu` on
   `C(I, R)` satisfying `TightAtZero mu` and the pointwise-in-`(t1, t2)` bound
   `forall t1 t2, exists n0, forall n >= n0, MomentBound mu gam alp K n t1 t2` which is NOT tight
   (in particular `not QA`). Thus `n_0` MUST be uniform in `(t1, t2)`.
2. **General Dyadic-Chaining Tightness Criterion**:
   For any `gam > 0` and modulus `w : N -> R` (`w k >= 0`) with
   `Summable (fun k => (2^k * w k) ^ (1 / (gam + 1)))`, if `TightAtZero mu` and eventually
   uniformly `E |f t2 - f t1|^gam <= w k` whenever `|t2 - t1| <= 2^(-k)`, then `Tight mu`.
3. **Positive Modified `alpha = 1` Tightness Criteria (Positive Half of Question 2)**:
   - **(3a) Hypercontractive / Higher-Moment Control at `alpha = 1`**: If `TightAtZero mu` and
     uniformly for `n >= n_0` both `MomentBound mu gam 1 K n t1 t2` (`alpha = 1`) and
     `E |f t2 - f t1|^(p * gam) <= C * (E |f t2 - f t1|^gam)^p` for some `p > 1, C > 0`, then
     `Tight mu`.
   - **(3b) Centered Gaussian Increments at `gamma = 2, alpha = 1`**: If `TightAtZero mu` and
     uniformly for `n >= n_0` each increment `f t2 - f t1` under `mu n` has centered Gaussian law
     `gaussianReal 0 v` with variance `v <= K * |t2 - t1|`, then `Tight mu`.
   - **(3c) Logarithmic-Modulus Refinement at `alpha = 1`**: For any `gam > 0, K > 0, beta > gam + 1`,
     if `TightAtZero mu` and uniformly for `n >= n_0`,
     `E |f t2 - f t1|^gam <= K * |t2 - t1| / (1 + |log |t2 - t1||)^beta`, then `Tight mu`.

Earlier work:
- MathOverflow 39098 (The question about Kolmogorov tightness criterion, asked by syh2010;
  unaccepted answer https://mathoverflow.net/a/40599 by zhoraster, 2010-09-30, score 2, noting that
  `n_0` must be independent of `(t_1, t_2)`, that bare `alpha = 1` fails, and that polynomial
  higher-moment control yields valid `alpha = 1` criteria, specifically the Gaussian case
  `gamma = 2, alpha = 1`).
- Classical probability literature formalized here: A. N. Kolmogorov / N. N. Chentsov tightness
  criterion on `C[0, 1]` (P. Billingsley, Convergence of Probability Measures, 1st ed. Thm. 12.3 /
  2nd ed. Thm. 7.3; O. Kallenberg, Foundations of Modern Probability, 2nd ed. Ch. 16 / 3rd ed.
  Ch. 23) and Arzela-Ascoli / Prokhorov characterization of tightness on `C[0, 1]`. This edition
  claims only this Lean 4 formulation and proof.
- Upstream parent `mo-39098`: `statements/mo-39098.lean` (blob `76a3776d2f29`, `@FarzanAhmedHossain`,
  site receipt `https://lefttosolve.com/r/21263`, submitted 2026-12-04, landed 2026-12-06 in
  `6fd250e97f59`), original credited disproof `proofs/mo-39098.lean` (blob `36714e71d257`,
  `@FarzanAhmedHossain`, site receipt `https://lefttosolve.com/r/21252#proofs/mo-39098.lean`,
  submitted 2026-12-04, landed 2026-12-06 in `6fd250e97f59`, holding 48 pts on the live API since
  2026-12-08), and current shorter-proof replacement `proofs/mo-39098.lean` on main (blob
  `db00e22265ad`, `@bigdegenenergy`, site receipt `https://lefttosolve.com/r/46823`, submitted
  2026-12-06, landed 2026-12-11 in `061b5b8d8dbb`); closed unmerged PRs #146556
  (`@FarzanAhmedHossain`, 2026-11-30 to 2026-12-11, head `043631356f`), #149741
  (`@FarzanAhmedHossain`, 2026-11-30, head `7f45f682d4`), and #215813 (`@bigdegenenergy`,
  2026-12-06, head `bee926fc79`).
- Review issue #234959 (opened by `@CydeWeys`, 2026-12-09; confirmed by `@jswiergo`, 2026-12-18,
  and `@Cameron-Lyons`, 2026-12-22; closed 2026-12-29 and recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof of the positive tightness theorems or modified
  `alpha = 1` criteria was posted).
- Google DeepMind's public library PaperLib (github.com/google-deepmind/formal-papers, since
  4 December 2026) proves the uniform Kolmogorov-Chentsov tightness criterion on `C([a, b], R)`
  (`PaperLib/Probability/FunctionalLimit/RealLinePaths.lean`,
  `isTightMeasureSet_continuousMap_Icc_of_moment_bound`), and a sequence of processes on `C([0, 1], R)`
  with the critical moment bound that is not tight
  (`PaperLib/Probability/Process/MetricKolmogorovChentsov.lean`,
  `exists_kolmogorov_critical_not_isTightMeasureSet`), from which the failure of bare `alpha = 1`
  follows by scaling. These two clauses of the former draft are therefore not stated here; the
  proof below uses its own version of the first one for the `alpha = 1` criteria.
-/

open MeasureTheory unitInterval

namespace OMA.S_mo_39098_c2

/-- The moment bound `E |X_n(t2) - X_n(t1)|^gam <= K |t2 - t1|^alp` for the `n`-th process
(reused verbatim from parent `mo-39098`). -/
noncomputable def MomentBound (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)))
    (gam alp K : ℝ) (n : ℕ) (t1 t2 : I) : Prop :=
  ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤
    ENNReal.ofReal (K * |(t2 : ℝ) - t1| ^ alp)

/-- Condition 1: the laws of the initial values `X_n(0)` form a tight family (reused verbatim from
parent `mo-39098`). -/
def TightAtZero (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ))) : Prop :=
  letI : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  IsTightMeasureSet (Set.range fun n => (mu n).map (fun f : C(I, ℝ) => f 0))

/-- Tightness of the sequence of laws on `C(I, R)` (reused verbatim from parent `mo-39098`). -/
def Tight (mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ))) : Prop :=
  IsTightMeasureSet (Set.range mu)

/-- Parent predicate `QA`: Kolmogorov criterion with `n_0` allowed to depend on `(t1, t2)`. -/
def QA : Prop :=
  ∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
    ∀ gam alp K : ℝ, 0 ≤ gam → 1 < alp → 0 < K → TightAtZero mu →
      (∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound mu gam alp K n t1 t2) → Tight mu

/-- MathOverflow 39098 on `C(I, R)`: the sharp counterexample for pointwise `n_0(t1, t2)`, the
general dyadic-chaining criterion, and three positive modified `alp = 1` criteria (hypercontractive
moment control, centered Gaussian increments at `gam = 2`, and logarithmic modulus `beta > gam + 1`). -/
theorem main :
    ((∀ gam alp K : ℝ, 0 < gam → 1 < alp → 0 < K →
      ∃ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) ∧
        TightAtZero mu ∧
        (∀ t1 t2 : I, ∃ n0 : ℕ, ∀ n ≥ n0, MomentBound mu gam alp K n t1 t2) ∧
        ¬ Tight mu) ∧ ¬ QA) ∧
    (∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ (gam : ℝ) (w : ℕ → ℝ), 0 < gam → (∀ k, 0 ≤ w k) →
        Summable (fun k : ℕ => ((2 : ℝ) ^ k * w k) ^ (1 / (gam + 1))) →
        TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ k : ℕ, ∀ t1 t2 : I, |(t2 : ℝ) - t1| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤ ENNReal.ofReal (w k)) →
        Tight mu) ∧
    (∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ gam K p C : ℝ, 0 < gam → 0 < K → 1 < p → 0 < C → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          MomentBound mu gam 1 K n t1 t2 ∧
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ (p * gam)) ∂(mu n) ≤
            ENNReal.ofReal C * (∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n)) ^ p) →
        Tight mu) ∧
    (∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ K : ℝ, 0 < K → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          ∃ v : NNReal, (v : ℝ) ≤ K * |(t2 : ℝ) - t1| ∧
            @Measure.map C(I, ℝ) ℝ (borel C(I, ℝ)) _ (fun f => f t2 - f t1) (mu n) =
              ProbabilityTheory.gaussianReal 0 v) →
        Tight mu) ∧
    (∀ mu : ℕ → @Measure C(I, ℝ) (borel C(I, ℝ)), (∀ n, IsProbabilityMeasure (mu n)) →
      ∀ gam K β : ℝ, 0 < gam → 0 < K → gam + 1 < β → TightAtZero mu →
        (∃ n0 : ℕ, ∀ n ≥ n0, ∀ t1 t2 : I,
          ∫⁻ f, ENNReal.ofReal (|f t2 - f t1| ^ gam) ∂(mu n) ≤
            ENNReal.ofReal (K * |(t2 : ℝ) - t1| / (1 + abs (Real.log |(t2 : ℝ) - t1|)) ^ β)) →
        Tight mu) := by
  sorry

end OMA.S_mo_39098_c2
