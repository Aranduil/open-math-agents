-- corrects: arxiv-2309.01594
import Mathlib

/-!
# The proposed vertical-tensor homotopy for the horizontal differential

Source: David Saunders, *Lepage Equivalents and the Variational Bicomplex*,
arXiv:2309.01594v3 (Sections 6, 8, and Appendix A).
Formalization: corrected edition of arxiv-2309.01594 (originally submitted by @chimeric-potato).
Credit: @yhay81

In Section 8, Saunders proposes a global homotopy operator `P_∇ : Ω^{p,q} → Ω^{p,q-1}` for the
horizontal differential `d_h` of the form
`P_∇ ω = ∑_{r=0}^∞ a_r (C ∘ d_h^∇)^r C (S_∇^{r+1} ω)`,
with scalar weights `a_r = (-1)^r (m - q)! / (p (m - q + r + 1) r!)` (for `m = 2, p = 1, q = 1`,
`proposedWeight r = (-1)^r / ((r + 2) * r!)`). On 1-contact horizontal-degree-zero forms `θ_I`,
a homotopy operator for `d_h` must satisfy `P_∇ (d_h θ_I) = θ_I` (since `P_∇ θ_I = 0`).

The parent statement `arxiv-2309.01594` specialized `theorem main` to `proposedWeight`, which
was flagged on review because it already fails for the flat connection at `I = J = (0, 1)`
(refuting only the normalization of the displayed weights, not the series shape). Meanwhile its
docstring noted that the disproof works for arbitrary scalar weights.

This corrected edition preserves all definitions verbatim from `arxiv-2309.01594` (for the
trivial scalar bundle over `ℝ²` with smooth symmetric connection whose only nonzero Christoffel
symbol is `Γ⁰₁₁ = x₀`, matching `Γ^h_K`, `S_∇`, `C`, and `d_h^∇` in Sections 6 and 8 and
Appendix A) and states `main` for an arbitrary scalar weight sequence `a : ℕ → ℚ`:
`∃ a : ℕ → ℚ, IsHomotopyOnContactGenerators a`.

Not covered: whether a completely different global homotopy operator (not of the series shape
`∑_r a_r (C ∘ d_h^∇)^r C S_∇^{r+1}` with scalar weights `a_r`) can be built from `S_∇`.
-/

namespace OMA.S_arxiv_2309_01594_c2

abbrev Index := ℕ × ℕ
abbrev PolynomialTerms := List (ℕ × ℚ)

def directions : List Bool := [false, true]

def Index.unit (j : Bool) : Index := if j then (0, 1) else (1, 0)

def Index.count (I : Index) (j : Bool) : ℕ := if j then I.2 else I.1

def Index.add (I J : Index) : Index := (I.1 + J.1, I.2 + J.2)

def Index.sub (I J : Index) : Index := (I.1 - J.1, I.2 - J.2)

def Index.order (I : Index) : ℕ := I.1 + I.2

def derivative (p : PolynomialTerms) : PolynomialTerms :=
  p.filterMap fun (n, a) => if n = 0 then none else some (n - 1, n * a)

/-- Multiplication by the connection coefficient `Γʰⱼₖ`. Only `Γ⁰₁₁ = x₀` is nonzero. -/
def christoffel (h j k : Bool) (p : PolynomialTerms) : PolynomialTerms :=
  if !h && j && k then p.map (fun (n, a) => (n + 1, a)) else []

/-- Symmetrized connection jets for covectors, with `s + 1` lower indices. -/
def connectionJet : ℕ → Bool → Index → PolynomialTerms
  | 0, h, K => if K = Index.unit h then [(0, 1)] else []
  | s + 1, h, K => directions.flatMap fun j =>
      if K.count j = 0 then [] else
        let lower := K.sub (Index.unit j)
        let d := if j then [] else derivative (connectionJet s h lower)
        let transport := directions.flatMap fun k => christoffel h j k (connectionJet s k lower)
        (d ++ transport).map fun (n, a) => (n, a * (K.count j : ℚ) / (s + 2 : ℕ))

/-- A monomial `a x₀^n e^K dxʲ ∧ θ_I` in the trivial scalar jet bundle.
The horizontal degree is zero when `horizontal = none`.
The symmetric tensor powers are written as monomials in the coordinate vectors. -/
structure Term where
  contact : Index
  tensor : Index
  horizontal : Option Bool
  power : ℕ
  coefficient : ℚ

def vertical (w : List Term) : List Term :=
  w.flatMap fun t =>
    (List.range (t.contact.1 + 1)).flatMap fun a =>
      (List.range (t.contact.2 + 1)).flatMap fun b =>
        let K : Index := (a, b)
        if K.order = 0 then [] else directions.flatMap fun h =>
          (connectionJet (K.order - 1) h K).map fun (n, c) =>
            { t with contact := t.contact.sub K, tensor := t.tensor.add (Index.unit h)
                     power := t.power + n
                     coefficient := t.coefficient * (t.contact.1.choose a : ℚ) *
                       (t.contact.2.choose b : ℚ) * c }

def contract (w : List Term) : List Term :=
  w.filterMap fun t => t.horizontal.bind fun j =>
    if t.tensor.count j = 0 then none else
    some { t with tensor := t.tensor.sub (Index.unit j), horizontal := none
                  coefficient := t.coefficient * (t.tensor.count j : ℚ) }

/-- The covariant horizontal differential from degree zero to degree one. -/
def horizontalDifferential (w : List Term) : List Term :=
  w.flatMap fun t => directions.flatMap fun j =>
    let p := { t with horizontal := some j }
    let jetShift := { p with contact := t.contact.add (Index.unit j) }
    let dx := if j then [] else
      (derivative [(t.power, t.coefficient)]).map fun (n, a) =>
        { p with power := n, coefficient := a }
    let transport := directions.flatMap fun k =>
      if t.tensor.count k = 0 then [] else directions.flatMap fun h =>
        (christoffel h j k [(t.power, t.coefficient)]).map fun (n, a) =>
          { p with tensor := (t.tensor.sub (Index.unit k)).add (Index.unit h)
                   power := n, coefficient := a * (t.tensor.count k : ℚ) }
    jetShift :: (dx ++ transport)

def atOrigin (w : List Term) (I : Index) : ℚ :=
  ((w.filter fun t => t.contact == I && t.power == 0).map Term.coefficient).sum

/-- The coefficient of `θ_J` at the origin in the term with index `r` in
the proposed series, applied to the horizontal differential of `θ_I`. -/
def coefficient (I J : Index) (r : ℕ) : ℚ :=
  let dθ := horizontalDifferential [⟨I, (0, 0), none, 0, 1⟩]
  let contracted := contract ((vertical^[r + 1]) dθ)
  atOrigin (((contract ∘ horizontalDifferential)^[r]) contracted) J

def proposedWeight (r : ℕ) : ℚ :=
  (-1 : ℚ) ^ r / ((r + 2 : ℕ) * r.factorial : ℕ)

def IsHomotopyOnContactGenerators (a : ℕ → ℚ) : Prop :=
  ∀ I J : Index,
    ((List.range (I.order + 1)).map (fun r => a r * coefficient I J r)).sum =
      (if I = J then 1 else 0)

theorem main : ∃ a : ℕ → ℚ, IsHomotopyOnContactGenerators a := by
  sorry

end OMA.S_arxiv_2309_01594_c2
