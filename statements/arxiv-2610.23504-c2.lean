-- corrects: arxiv-2610.23504
import Mathlib

/-!
# Weighted spatial averages with missing observations: when the delta-method variances converge, and with what error (Seshadri, Pal Majumder)

Source: https://arxiv.org/abs/2610.23504 (Ashwin K. Seshadri and Abhishek Pal Majumder, Weighted
spatial averages with missing observations: Convergence and accuracy of delta-method variance
approximations), Section 2: Proposition 2.1, Remark 2.2, Theorem 2.4, Corollary 2.5,
Proposition 2.6.

The problem asks three questions about the truncated variances (does the series converge, how large
is the error of a truncation, how does it behave as the network grows) and ends: "What counts as an
answer: proved convergence conditions in terms of α and the two orders, and proved error bounds in
terms of the β_i, α and the network size, that go beyond the results above. For which weights,
fields and values of α do the truncations converge, and with what error?"

Earlier work. The model, the three questions, Theorem 2.4 and the rates for uniform weights are
those of the paper. The parent statement arxiv-2610.23504 (merged proof by @yhay81, pull request
178740) is only the last sentence of Proposition 2.1; the review of the parent (issue 198918,
@CydeWeys) notes this. This edition states answers to the three questions. Beyond the paper are the
exact criterion for convergence, the rates for weights that are not uniform with the leading term
of the error, and the failure of the rate ρ⁴ for such weights.

The model. There are N sites with weights β i > 0 of sum 1. The field r is any family of random
variables on a probability space (Ω, μ). The set T of the sites that report is random and
independent of the field, each site reports with probability α, independently of the others. So an
expectation is the sum over T of α^|T| (1 - α)^(N - |T|) times the integral over the field; this is
`E`. The names S, R, m_S, m_R, m_r, ρ, P and V are those of the paper (V n₁ n₂ is its
μ₂^(n₁,n₂), and P its uncentered partial sum of the series (2.3)).

What is stated.
* The basic quantities: the probabilities of the patterns add up to 1, m_S = α, m_R = α m_r, and
  ρ² = ((1 - α)/α) ∑ β_i².
* `Question1` (a given network, square-integrable field, orders n + i and n + j with n → ∞).
  The partial sums are (j - i) m_r on the all-missing pattern (Remark 2.2), so the truncated
  variances are compared with the variance of r̂ with this value there. They converge to it exactly
  if, for every pattern T whose reported weight is at least 2α, a stated linear identity holds
  almost surely. There is no such T for α > 1/2, so they converge for all weights and fields. For
  α = 1/2 they converge exactly if ∑ β_i r_i is almost surely 0, or i + j is odd and ∑ β_i r_i is
  almost surely equal to m_r. For α < 1/2 and weights at most 1 - 2α they converge exactly if the field
  is almost surely 0, or j = i + 1 and the field is almost surely one constant. (For
  α ≤ 1/2 the paper names ∑ β_i r_i = 0 as the exception; for j = i + 1 constant fields are
  another one.) For α < 1/2 the truncated variances tend to
  infinity unless ∑ β_i r_i is almost surely constant and j = i + 1 or m_r = 0. For α > 1/2 and
  m_r ≠ 0 they tend to infinity if the difference of the two orders does.
* `Question2` (any network size): Theorem 2.4, that is (2.7), (2.8) and the Chebyshev bound for the
  rare patterns.
* `Question3` (constants that depend only on α, the bound Λ of the field, the orders and the
  constant K of the dependence condition; not on N, the weights, the field or the value c on the
  all-missing pattern). For any weights and any spatial dependence the error is O(ρ) for all
  orders, so it vanishes as ρ → 0. If ∑_{i≠j} β_i β_j |σ_ij| ≤ K ∑ β_i² (for uniform weights this
  is the paper's condition (2.9)), then it is O(ρ²) for all orders, and for the first-order
  approximation (0,1) it is `lead` + O(ρ⁴) and O(ρ² max β_i). For uniform weights this gives the
  O(ρ⁴) of Proposition 2.6. The rate ρ² of (0,0) is attained, and for general weights the bound
  O(ρ² max β_i) of (0,1) can not be replaced by O(ρ⁴) when α ≠ 1/2.

Not stated: the Bernstein bound for the rare patterns in Theorem 2.4 and the separate rates of its
three contributions in Corollary 2.5 (the rates for the whole error are stated), and Section 3.
-/

namespace OMA.S_arxiv_2610_23504_c2

open MeasureTheory Filter Topology

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- `S = ∑ i, β i * s i`, the total weight of the reporting sites, when `T` is the set of sites that
report. -/
def S (β : Fin N → ℝ) (T : Finset (Fin N)) : ℝ := ∑ i ∈ T, β i

/-- `R = ∑ i, β i * s i * r i`, the weighted sum of the reported values. -/
def R (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (T : Finset (Fin N)) (ω : Ω) : ℝ :=
  ∑ i ∈ T, β i * r i ω

/-- The probability under MCAR that exactly the sites in `T` report. -/
def prob (α : ℝ) (T : Finset (Fin N)) : ℝ := α ^ T.card * (1 - α) ^ (N - T.card)

/-- Expectation over the reporting pattern and the field, which are independent. -/
noncomputable def E (α : ℝ) (μ : Measure Ω) (g : Finset (Fin N) → Ω → ℝ) : ℝ :=
  ∑ T, prob α T * ∫ ω, g T ω ∂μ

/-- Variance. -/
noncomputable def Var (α : ℝ) (μ : Measure Ω) (g : Finset (Fin N) → Ω → ℝ) : ℝ :=
  E α μ fun T ω => (g T ω - E α μ g) ^ 2

/-- `m_S = E S`. -/
noncomputable def mS (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) : ℝ := E α μ fun T _ => S β T

/-- `m_R = E R`. -/
noncomputable def mR (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) : ℝ := E α μ (R β r)

/-- `m_r = ∑ i, β i * E (r i)`, the weighted mean of the site means. -/
noncomputable def mr (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) : ℝ := ∑ i, β i * ∫ ω, r i ω ∂μ

/-- `σ i j`, the covariance of the field at the sites `i` and `j`. -/
noncomputable def cov (μ : Measure Ω) (r : Fin N → Ω → ℝ) (i j : Fin N) : ℝ :=
  ∫ ω, (r i ω - ∫ x, r i x ∂μ) * (r j ω - ∫ x, r j x ∂μ) ∂μ

/-- `ρ`, the coefficient of variation of `S`, equation (2.1). -/
noncomputable def rho (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) : ℝ :=
  √(Var α μ fun T _ => S β T) / mS α β μ

/-- The spatial average `r̂ = R / S`; when no site reports it takes the value `c ω`. -/
noncomputable def est (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ) (T : Finset (Fin N)) (ω : Ω) : ℝ :=
  if T = ∅ then c ω else R β r T ω / S β T

/-- `P_{n₁,n₂}`, the partial sum of the Taylor series (2.3) that keeps the terms `0, …, n₁` of the
mixed series and the terms `0, …, n₂` of the denominator series. -/
noncomputable def P (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (n₁ n₂ : ℕ)
    (T : Finset (Fin N)) (ω : Ω) : ℝ :=
  (∑ n ∈ Finset.range (n₁ + 1),
      (-1) ^ n * ((R β r T ω - mR α β μ r) * (S β T - mS α β μ) ^ n) / mS α β μ ^ (n + 1)) +
    ∑ n ∈ Finset.range (n₂ + 1),
      (-1) ^ n * (mR α β μ r * (S β T - mS α β μ) ^ n) / mS α β μ ^ (n + 1)

/-- The truncated variance `μ₂^(n₁,n₂)`. -/
noncomputable def V (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Var α μ (P α β μ r n₁ n₂)

/-- Positive weights that add up to one. -/
structure Weights (β : Fin N → ℝ) : Prop where
  pos : ∀ i, 0 < β i
  sum : ∑ i, β i = 1

/-- A field bounded by `Λ`, together with a value `c` for the all-missing pattern bounded by `Λ`. -/
structure Bounded (Λ : ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (r i)
  bound : ∀ i ω, |r i ω| ≤ Λ
  meas' : Measurable c
  bound' : ∀ ω, |c ω| ≤ Λ

/-- Question 1: for a given network, do the truncated variances converge to the exact variance?  The
orders are `n + i` and `n + j` with `n → ∞`, so their difference is `j - i`.  On the all-missing
pattern the partial sums are equal to `(j - i) m_r`, so this is the value that `r̂` has there. -/
def Converges (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) (i j : ℕ) : Prop :=
  Tendsto (fun n => V α β μ r (n + i) (n + j)) atTop
    (𝓝 (Var α μ (est β r fun _ => ((j : ℝ) - i) * mr β μ r)))

/-- The answer to question 1. -/
def Question1 : Prop :=
  ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℝ)
    (β : Fin N → ℝ) (r : Fin N → Ω → ℝ), 0 < α → α < 1 → Weights β → (∀ k, MemLp (r k) 2 μ) →
    /- the exact criterion -/
    (∀ i j, Converges α β μ r i j ↔ ∀ T, 2 * α ≤ S β T →
      ∀ᵐ ω ∂μ, (-((S β T - α) / α)) ^ i * (R β r T ω - α * mr β μ r) +
        (-((S β T - α) / α)) ^ j * (α * mr β μ r) = 0) ∧
    /- above one half there is convergence for all weights and fields -/
    (1 / 2 < α → ∀ i j, Converges α β μ r i j) ∧
    /- at one half -/
    (α = 1 / 2 → ∀ i j, Converges α β μ r i j ↔
      (∀ᵐ ω ∂μ, ∑ k, β k * r k ω = 0) ∨
        (Odd (i + j) ∧ ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = mr β μ r)) ∧
    /- below one half: only constant fields, unless some site has a weight above `1 - 2 α` -/
    (α < 1 / 2 → (∀ k, β k ≤ 1 - 2 * α) → ∀ i j, Converges α β μ r i j ↔
      (∀ k, ∀ᵐ ω ∂μ, r k ω = 0) ∨ (j = i + 1 ∧ ∀ k, ∀ᵐ ω ∂μ, r k ω = mr β μ r)) ∧
    /- below one half: divergence to infinity -/
    (α < 1 / 2 → ∀ i j, (¬ ∀ᵐ ω ∂μ, ∑ k, β k * r k ω = mr β μ r) ∨ (j ≠ i + 1 ∧ mr β μ r ≠ 0) →
      Tendsto (fun n => V α β μ r (n + i) (n + j)) atTop atTop) ∧
    /- above one half: what happens when the difference of the two orders is not held fixed -/
    (1 / 2 < α → ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      (mr β μ r = 0 → Tendsto (fun n => V α β μ r (a n) (b n)) atTop
        (𝓝 (Var α μ (est β r fun _ => 0)))) ∧
      (mr β μ r ≠ 0 → Tendsto (fun n => |(b n : ℝ) - a n|) atTop atTop →
        Tendsto (fun n => V α β μ r (a n) (b n)) atTop atTop))

/-- The answer to question 2, for every network size: the truncation error is controlled by the good
event `|S - m_S| ≤ τ m_S`, by the size `ρ` of the fluctuation of `S`, and by the probability of the
rare patterns outside the good event. -/
def Question2 : Prop :=
  ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (α Λ τ : ℝ)
    (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ) (n : ℕ), 0 < α → α < 1 → 0 < τ → τ < 1 →
    Weights β → Bounded Λ r c →
    let f := est β r c
    let p := P α β μ r 0 n
    let good : Finset (Fin N) → Ω → ℝ := fun T _ => if |S β T - mS α β μ| ≤ τ * mS α β μ then 1 else 0
    let rare : ℝ := E α μ fun T ω => 1 - good T ω
    let δ : ℝ := √(E α μ fun T ω => (f T ω - p T ω) ^ 2 * good T ω)
    |Var α μ f - V α β μ r 0 n| ≤ 2 * √(Var α μ f) * δ + δ ^ 2 +
        (4 * Λ * √(E α μ fun T ω => (f T ω - p T ω) ^ 2) +
          √(E α μ fun T ω => (f T ω - p T ω) ^ 4)) * √rare ∧
      δ ^ 2 ≤ 2 / (mS α β μ ^ 2 * (1 - τ) ^ 2) *
        ((E α μ fun T ω => (R β r T ω - mR α β μ r) ^ 2 * (S β T - mS α β μ) ^ 2) / mS α β μ ^ 2 +
          mR α β μ r ^ 2 * E α μ fun T _ => ((S β T - mS α β μ) / mS α β μ) ^ (2 * (n + 1))) ∧
      rare ≤ rho α β μ ^ 2 / τ ^ 2

/-- The leading term of the error of the first-order approximation, for arbitrary weights. -/
noncomputable def lead (α : ℝ) (β : Fin N → ℝ) (μ : Measure Ω) (r : Fin N → Ω → ℝ) : ℝ :=
  -(2 * (1 - α) / α ^ 2) * (2 * α * ∑ i, ∑ j, β i ^ 2 * β j * cov μ r i j +
    (1 - 2 * α) * ∑ i, β i ^ 3 * (cov μ r i i + ((∫ ω, r i ω ∂μ) - mr β μ r) ^ 2))

/-- The answer to question 3: rates that are uniform in the network. -/
def Question3 : Prop :=
  /- any weights, any spatial dependence, any two orders: the error is `O(ρ)` -/
  (∀ α Λ : ℝ, 0 < α → α < 1 → ∀ n₁ n₂ : ℕ, ∃ C : ℝ, ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ),
    Weights β → Bounded Λ r c → |Var α μ (est β r c) - V α β μ r n₁ n₂| ≤ C * rho α β μ) ∧
  /- any weights, local dependence, any two orders: the error is `O(ρ²)` -/
  (∀ α Λ K : ℝ, 0 < α → α < 1 → ∀ n₁ n₂ : ℕ, ∃ C : ℝ, ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ),
    Weights β → Bounded Λ r c →
    ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2 →
    |Var α μ (est β r c) - V α β μ r n₁ n₂| ≤ C * rho α β μ ^ 2) ∧
  /- any weights, local dependence, first-order approximation: leading term, and a bound -/
  (∀ α Λ K : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Fin N → ℝ) (r : Fin N → Ω → ℝ) (c : Ω → ℝ),
    Weights β → Bounded Λ r c →
    ∑ i, ∑ j ∈ Finset.univ.erase i, β i * β j * |cov μ r i j| ≤ K * ∑ i, β i ^ 2 →
    |Var α μ (est β r c) - V α β μ r 0 1 - lead α β μ r| ≤ C * rho α β μ ^ 4 ∧
    ∀ b, (∀ i, β i ≤ b) → |Var α μ (est β r c) - V α β μ r 0 1| ≤ C * b * rho α β μ ^ 2) ∧
  /- uniform weights -/
  (∀ α Λ K : ℝ, 0 < α → α < 1 → ∃ C : ℝ, ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Fin N → Ω → ℝ) (c : Ω → ℝ), 0 < N →
    Bounded Λ r c → ∑ i, ∑ j ∈ Finset.univ.erase i, |cov μ r i j| ≤ K * N →
    |Var α μ (est (fun _ => 1 / (N : ℝ)) r c) - V α (fun _ => 1 / (N : ℝ)) μ r 0 1| ≤
        C * rho α (fun _ : Fin N => 1 / (N : ℝ)) μ ^ 4 ∧
      rho α (fun _ : Fin N => 1 / (N : ℝ)) μ ^ 2 = (1 - α) / (α * N)) ∧
  /- the rate `ρ²` of the simplest approximation is attained by every constant field -/
  (∀ (α a : ℝ), 0 < α → α < 1 → ∀ (N : ℕ) (β : Fin N → ℝ), Weights β →
    Var α (Measure.dirac ()) (est β (fun _ _ => a) fun _ => a) -
      V α β (Measure.dirac ()) (fun _ _ => a) 0 0 = -(a ^ 2 * rho α β (Measure.dirac ()) ^ 2)) ∧
  /- for weights that are not uniform the rate `ρ⁴` fails, already for fields with no randomness -/
  (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 → ¬ ∃ C : ℝ, ∀ (N : ℕ) (β : Fin N → ℝ)
    (r : Fin N → Unit → ℝ) (c : Unit → ℝ), Weights β → Bounded 1 r c →
    |Var α (Measure.dirac ()) (est β r c) - V α β (Measure.dirac ()) r 0 1| ≤
      C * rho α β (Measure.dirac ()) ^ 4)

theorem main :
    /- the basic quantities under MCAR -/
    (∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (α : ℝ)
      (β : Fin N → ℝ) (r : Fin N → Ω → ℝ), 0 < α → α < 1 → Weights β → (∀ i, Integrable (r i) μ) →
      ∑ T : Finset (Fin N), prob α T = 1 ∧ mS α β μ = α ∧ mR α β μ r = α * mr β μ r ∧
        rho α β μ ^ 2 = (1 - α) / α * ∑ i, β i ^ 2) ∧
    Question1 ∧ Question2 ∧ Question3 := by
  sorry

end OMA.S_arxiv_2610_23504_c2
