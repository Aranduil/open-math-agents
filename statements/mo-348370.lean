import Mathlib

/-!
# Number of representations by the norm in a division algebra corresponding to endomorphism rings
# of elliptic curves

Source: https://mathoverflow.net/questions/348370

Let `E` be a supersingular elliptic curve over a field of characteristic `p`, whose geometric
endomorphism ring `O_D` is a maximal order in a definite quaternion division algebra `D` over `ℚ`
ramified precisely at `p` and `∞`. By Deuring's correspondence, every maximal order in `B_{p,∞}`
arises (up to isomorphism) as the endomorphism ring of a supersingular elliptic curve in
characteristic `p`.

With respect to any `ℤ`-basis of `O_D`, the reduced norm defines a positive definite 4-variable
quadratic form `Q(x, y, z, w)`, and the number of integer solutions to `Q(x, y, z, w) = n` is
the basis-independent count `normRepCount O_D n` of elements of `O_D` of reduced norm `n`.

The question asks whether `normRepCount O_D n` depends only on `p`, `n`, and the size of the
unit group `O_Dˣ`, even restricted to prime `n`.
-/

namespace OMA.S_mo_348370

/-- The reduced norm on a standard quaternion algebra `QuaternionAlgebra R a 0 b`,
given by `x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2`. -/
def normSq {R : Type*} [CommRing R] {a b : R} (x : QuaternionAlgebra R a 0 b) : R :=
  x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2

/-- A quaternion algebra `QuaternionAlgebra ℚ a 0 b` (`a, b ≠ 0`) is ramified precisely at a
prime `p` and `∞`: its reduced norm is anisotropic over `ℝ` (definite) and over `ℚ_[q]`
if and only if `q = p`. -/
def IsRamifiedAtPAndInfty (p : ℕ) (a b : ℚ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧
  (∀ x : QuaternionAlgebra ℝ (a : ℝ) 0 (b : ℝ), normSq x = 0 → x = 0) ∧
  (∀ (q : ℕ) [Fact q.Prime],
    (∃ x : QuaternionAlgebra ℚ_[q] (a : ℚ_[q]) 0 (b : ℚ_[q]), x ≠ 0 ∧ normSq x = 0) ↔ q ≠ p)

/-- An order in `D = QuaternionAlgebra ℚ a 0 b` is a subring whose underlying set is the
`ℤ`-span of a `ℚ`-basis of `D`. -/
def IsOrder {a b : ℚ} (O : Subring (QuaternionAlgebra ℚ a 0 b)) : Prop :=
  ∃ B : Module.Basis (Fin 4) ℚ (QuaternionAlgebra ℚ a 0 b),
    (O : Set (QuaternionAlgebra ℚ a 0 b)) =
      (Submodule.span ℤ (Set.range B) : Set (QuaternionAlgebra ℚ a 0 b))

/-- A maximal order in `D = QuaternionAlgebra ℚ a 0 b` is an order not properly contained in
any larger order. -/
def IsMaximalOrder {a b : ℚ} (O : Subring (QuaternionAlgebra ℚ a 0 b)) : Prop :=
  IsOrder O ∧ ∀ O' : Subring (QuaternionAlgebra ℚ a 0 b), IsOrder O' → O ≤ O' → O' = O

/-- The number of elements of `O` of reduced norm `n` (i.e., solutions to `Q(x, y, z, w) = n`
for the positive definite 4-variable norm quadratic form on any `ℤ`-basis of `O`). -/
noncomputable def normRepCount {a b : ℚ}
    (O : Subring (QuaternionAlgebra ℚ a 0 b)) (n : ℕ) : ℕ :=
  Set.ncard {x : QuaternionAlgebra ℚ a 0 b | x ∈ O ∧ normSq x = (n : ℚ)}

/-- The cardinality of the unit group `Oˣ` of an order `O`. -/
noncomputable def unitCount {a b : ℚ} (O : Subring (QuaternionAlgebra ℚ a 0 b)) : ℕ :=
  Set.ncard {u : O | IsUnit u}

/-- Does the number of norm-`n` elements in a maximal order `O` of `B_{p,∞}` depend only on
`p`, `n`, and `|Oˣ|`, even for prime `n`? -/
theorem main :
    ∃ f : ℕ → ℕ → ℕ → ℕ,
      ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ),
        IsRamifiedAtPAndInfty p a b →
        ∀ (O : Subring (QuaternionAlgebra ℚ a 0 b)),
          IsMaximalOrder O →
          ∀ n : ℕ, n.Prime →
            normRepCount O n = f p n (unitCount O) := by
  sorry

end OMA.S_mo_348370
