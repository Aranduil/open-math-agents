import OMAStatements.S_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111

/-!
Split at `H = √p`, which is exactly the line between a classical bound and the Burgess range.

Two preliminary simplifications make the shape of the problem visible. First the character is
completely multiplicative, so `χ ((x + s₁) * (x + s₂)) = χ (x + s₁) * χ (x + s₂)` and the sum is a
correlation of the Legendre symbol with a shift of itself. Second, for odd `p` one may complete the
square: putting `y = x + (s₁ + s₂) / 2` and `d = (s₁ - s₂) / 2` turns the summand into `χ (y ^ 2 - d ^ 2)`
over an interval translated by `(s₁ + s₂) / 2`. So the two-parameter family collapses to one
parameter, the half-difference `d ≠ 0`, at the cost of letting the interval sit anywhere; the content
of the conjecture is cancellation uniform in that single gap.

`H1` is the range `√p ≤ H < p`, and there the bound is classical rather than open. Completing the sum
expresses it through complete sums of `χ` against the quadratic, Weil's bound gives each of those at
most `√p` up to the degree, and the usual `1 + log p` factor from completion leaves
`O(√p log p)`, which is `C H p ^ (-η)` as soon as `H ≥ p ^ (1 / 2 + η) log p`. Nothing in that range
needs Burgess.

`H2` is the range `p ^ α ≤ H < √p` and is the real problem. Burgess's method, extended to polynomial
arguments by Enflo, gives a nontrivial bound for `H > p ^ (1 / 4 + ε)` with a quadratic argument, so
an `α` below `1 / 2` should exist; what the method does not immediately deliver is uniformity in the
gap. The implied constant is usually allowed to depend on the polynomial, while the statement asks
for one `C` and one `η` serving every pair `s₁ ≠ s₂` at once. In the completed-square form the
Burgess argument needs Weil's bound for products `∏ (y + t i) ^ 2 - d ^ 2` over shift tuples, and that
input degenerates exactly when the shifts interact with `d`, which is where uniformity has to be
earned. Splitting here says precisely that: granted the classical long range, the conjecture is the
Burgess range together with uniformity in the gap.
-/

namespace OMA.R_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111_R1

/-- The long range `√p ≤ H < p`: classical, by completing the sum and Weil's bound. -/
def H1 : Prop := ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∀ H : ℕ, (p : ℝ) ^ ((1 : ℝ) / 2) ≤ H → H < p →
      ∀ s₁ s₂ : ZMod p, s₁ ≠ s₂ →
        |((∑ x ∈ Finset.Icc 1 H,
            quadraticChar (ZMod p) (((x : ZMod p) + s₁) * ((x : ZMod p) + s₂)) : ℤ) : ℝ)| ≤
          C * H * (p : ℝ) ^ (-η)

/-- The Burgess range `p ^ α ≤ H < √p`, uniformly in the gap. This is the conjecture. -/
def H2 : Prop := ∃ α η C : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < η ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], ∀ H : ℕ, (p : ℝ) ^ α ≤ H → (H : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 2) →
      ∀ s₁ s₂ : ZMod p, s₁ ≠ s₂ →
        |((∑ x ∈ Finset.Icc 1 H,
            quadraticChar (ZMod p) (((x : ZMod p) + s₁) * ((x : ZMod p) + s₂)) : ℤ) : ℝ)| ≤
          C * H * (p : ℝ) ^ (-η)

private theorem rhs_le (C C' h η η' pR : ℝ) (hCC : C ≤ C') (hh : 0 ≤ h) (hC' : 0 ≤ C')
    (hp : 1 ≤ pR) (hη : η' ≤ η) : C * h * pR ^ (-η) ≤ C' * h * pR ^ (-η') := by
  have hpR : (0 : ℝ) ≤ pR := le_trans zero_le_one hp
  have hle : -η ≤ -η' := neg_le_neg hη
  have hpow : pR ^ (-η) ≤ pR ^ (-η') := Real.rpow_le_rpow_of_exponent_le hp hle
  have h0 : (0 : ℝ) ≤ pR ^ (-η) := Real.rpow_nonneg hpR (-η)
  calc C * h * pR ^ (-η) ≤ C' * h * pR ^ (-η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hh) h0
    _ ≤ C' * h * pR ^ (-η') := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC' hh)

theorem main : H1 → H2 →
    type_of% @OMA.S_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111.main := by
  rintro ⟨η₁, C₁, hη₁, hC₁, hlong⟩ ⟨α, η₂, C₂, hα, hα2, hη₂, hC₂, hshort⟩
  refine ⟨α, min η₁ η₂, C₁ + C₂, hα, hα2, lt_min hη₁ hη₂, by linarith, ?_⟩
  intro p hp H hH hHp s₁ s₂ hs
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  rcases lt_or_ge (H : ℝ) ((p : ℝ) ^ ((1 : ℝ) / 2)) with hlt | hge
  · exact (hshort p H hH hlt s₁ s₂ hs).trans
      (rhs_le C₂ (C₁ + C₂) H η₂ (min η₁ η₂) p (by linarith) hH0 (by linarith) hp1
        (min_le_right _ _))
  · exact (hlong p H hge hHp s₁ s₂ hs).trans
      (rhs_le C₁ (C₁ + C₂) H η₁ (min η₁ η₂) p (by linarith) hH0 (by linarith) hp1
        (min_le_left _ _))

end OMA.R_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111_R1
