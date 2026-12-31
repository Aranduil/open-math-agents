-- corrects: mo-357098
import Mathlib

/-!
# Upper bound for a mixed quadratic-phase and additive-character sum over a finite field

Source: https://mathoverflow.net/questions/357098
Credit: @pankajarm

Let `F` be a finite field of order `q = Fintype.card F`, let `α : Fˣ` be a primitive element
of `Fˣ` (`orderOf α = q - 1`), let `χ : AddChar F ℂ` be a nontrivial additive character of
`F`, and set `ω = exp(2πi / (q - 1))`. The question asks for an upper bound on the mixed
exponential sum

`S(α, χ) = ∑_{k = 0}^{q - 2} ω^{k^2} χ(α^k)`,

equivalently written `∑_{c ∈ Fˣ} ψ_c(c) χ(c)` with `ψ_{α^l}(α^k) = ω^{lk}`. The thread's
answer (Pedro Juan Soto) also applies discrete Fourier analysis on `F` to bound the `L²` sum
over all additive characters `χ_a(b) = χ₀(a b)` by `q(q - 1)`.

Using Weyl differencing (`j ≡ k + h (mod q - 1)`) and the Gauss-sum modulus `|g(ψ, χ)| = √q`,
this edition states the nontrivial `O(q^{3/4})` upper bounds on `|S(α, χ)|` together with the
exact `L²` (Parseval) identity over all additive characters:

1. **General `O(q^{3/4})` bound (all prime powers `q`)**:
   `‖S(α, χ)‖² ≤ (q - 1) + (q - 2) √q` (attained with equality at `q = 2` and `q = 4`).
2. **Sharper bound for `q ≡ 3 (mod 4)`**:
   `‖S(α, χ)‖² ≤ q + (q - 3) √q` (attained with equality at `q = 3`).
3. **Sharper bound for `q ≡ 1 (mod 4)`**:
   `‖S(α, χ)‖² ≤ (q - 2) + (q - 3) √q`.
4. **Exact `L²` average identity over all additive characters**:
   for any nontrivial `χ₀ : AddChar F ℂ`,
   `∑_{a ∈ F} ‖S(α, AddChar.mulShift χ₀ a)‖² = q(q - 1)`,
   making the Parseval bound of the MathOverflow answer an exact equality.

Earlier work: `statements/mo-357098.lean` stated only the classical Gauss-sum product formula
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = |F|` and neither defined nor bounded the asked mixed exponential sum.
-/

namespace OMA.S_mo_357098_c2

/-- The mixed exponential sum `∑_{k = 0}^{q - 2} exp(2πi / (q - 1))^{k^2} χ(α^k)` for a
finite field `F` of cardinality `q = Fintype.card F`, a unit `α : Fˣ`, and an additive
character `χ : AddChar F ℂ`. -/
noncomputable def mixedSum {F : Type*} [Field F] [Fintype F] (α : Fˣ) (χ : AddChar F ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Fintype.card F - 1),
    (Complex.exp (2 * Real.pi * Complex.I / ((Fintype.card F - 1 : ℕ) : ℂ))) ^ (k ^ 2) *
      χ ((α ^ k : Fˣ) : F)

theorem main :
    (∀ (F : Type) [Field F] [Fintype F] (α : Fˣ) (χ : AddChar F ℂ),
      orderOf α = Fintype.card F - 1 → χ ≠ 1 →
      ‖mixedSum α χ‖ ^ 2 ≤
        ((Fintype.card F : ℝ) - 1) + ((Fintype.card F : ℝ) - 2) * Real.sqrt (Fintype.card F)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (α : Fˣ) (χ : AddChar F ℂ),
      orderOf α = Fintype.card F - 1 → χ ≠ 1 → Fintype.card F % 4 = 3 →
      ‖mixedSum α χ‖ ^ 2 ≤
        (Fintype.card F : ℝ) + ((Fintype.card F : ℝ) - 3) * Real.sqrt (Fintype.card F)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (α : Fˣ) (χ : AddChar F ℂ),
      orderOf α = Fintype.card F - 1 → χ ≠ 1 → Fintype.card F % 4 = 1 →
      ‖mixedSum α χ‖ ^ 2 ≤
        ((Fintype.card F : ℝ) - 2) + ((Fintype.card F : ℝ) - 3) * Real.sqrt (Fintype.card F)) ∧
    (∀ (F : Type) [Field F] [Fintype F] (α : Fˣ) (χ₀ : AddChar F ℂ),
      orderOf α = Fintype.card F - 1 → χ₀ ≠ 1 →
      ∑ a : F, ‖mixedSum α (AddChar.mulShift χ₀ a)‖ ^ 2 =
        (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) := by
  sorry

end OMA.S_mo_357098_c2
