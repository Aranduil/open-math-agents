import OMAStatements.S_dnf_deterministic_relative_counting

/-!
This splits the conjecture along the line the literature already draws.

Karp and Luby's 1983 work supplies a DETERMINISTIC reduction carrying a multiplicative
`(1 ± ε)` approximation for DNF counting back to an ADDITIVE `± ε 2 ^ n` approximation, which
after complementation is additive approximation for CNF counting. Everything since then has
attacked the additive problem: Luby and Velickovic reached `n ^ exp (O (sqrt (log log n)))`, and
Gopalan, Meka and Reingold reached `n ^ Otilde (log log n)` for additive error, both
quasi-polynomial rather than polynomial. So `H1`, the additive statement, is where the open
content sits, and `H2` is the reduction, which has been a theorem since 1983.

`H1` is stated in the same output units as the target, approximating the count rather than the
fraction, so that the target implies it directly: a multiplicative approximation `z` satisfies
`|z - C| ≤ C / q ≤ 2 ^ n / q` because `C ≤ 2 ^ n`. The target also implies `H2`, since `H2`'s
conclusion is the target, so the split is an equivalence and neither step can be false unless
the target is.

Note that the statement writes `n` and `q` in unary, which is what makes polynomial in the input
length agree with polynomial in `|φ|` and `1 / ε`; without that the target would be a weaker
claim than an FPTAS, so the two halves inherit the same convention.
-/

namespace OMA.R_dnf_deterministic_relative_counting_R1

open OMA.S_dnf_deterministic_relative_counting

/-- A deterministic polynomial-time additive approximation. This is the open content. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
      ∃ u v : ℕ, 0 < v ∧ g (encodeInstance n q φ) = encodeRat u v ∧
        |(u : ℚ) / v - (countSat n φ : ℚ)| ≤ (2 : ℚ) ^ n / (q : ℚ)

/-- The Karp-Luby reduction, stated for an arbitrary additive approximator: from one such
algorithm a multiplicative one can be built. A theorem since 1983. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool, PolyTimeFun g →
    (∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
        ∃ u v : ℕ, 0 < v ∧ g (encodeInstance n q φ) = encodeRat u v ∧
          |(u : ℚ) / v - (countSat n φ : ℚ)| ≤ (2 : ℚ) ^ n / (q : ℚ)) →
    ∃ g' : List Bool → List Bool, PolyTimeFun g' ∧
      ∀ (n q : ℕ) (φ : DNF), 2 ≤ q → (∀ t ∈ φ, ∀ l ∈ t, l.1 < n) →
        ∃ u v : ℕ, 0 < v ∧ g' (encodeInstance n q φ) = encodeRat u v ∧
          (1 - 1 / (q : ℚ)) * countSat n φ ≤ (u : ℚ) / v ∧
            (u : ℚ) / v ≤ (1 + 1 / (q : ℚ)) * countSat n φ

theorem main : H1 → H2 →
    type_of% @OMA.S_dnf_deterministic_relative_counting.main := by
  intro h1 h2
  obtain ⟨g, hpoly, hadd⟩ := h1
  exact h2 g hpoly hadd

end OMA.R_dnf_deterministic_relative_counting_R1
