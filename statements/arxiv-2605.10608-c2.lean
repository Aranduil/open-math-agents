-- corrects: arxiv-2605.10608
import Mathlib

/-!
Source: https://arxiv.org/abs/2605.10608
Ryan Mickler, Hidden Structure of Jack Littlewood-Richardson Coefficients,
§6.1 (common pivot), Conjecture 6.4 (118).
Formalization: AI-generated

The Jack table and integral product expansion follow the original statement.
This asks for the ordinary Jack coefficient congruence, independently of
the hook correspondences in Conjecture 6.3.
-/

namespace OMA.S_arxiv_2605_10608_c2

abbrev Coefficient := RatFunc ℚ
abbrev SymmetricPolynomial (n : ℕ) := MvPolynomial (Fin n) Coefficient
abbrev ShapeCoefficients := YoungDiagram →₀ Coefficient

noncomputable def monomialSymmetric (n : ℕ) (shape : YoungDiagram) :
    SymmetricPolynomial n := by
  classical
  let E := (Finset.univ : Finset (Fin n → Fin (shape.card + 1))).filter fun a =>
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (a i).val = shape.rowLen (σ i).val
  exact ∑ a ∈ E, ∏ i : Fin n, MvPolynomial.X i ^ (a i).val

noncomputable def powerSymmetric (n : ℕ) (shape : YoungDiagram) :
    SymmetricPolynomial n :=
  ∏ r ∈ Finset.range shape.rowLens.length,
    ∑ i : Fin n, MvPolynomial.X i ^ shape.rowLen r

def centralizerSize (shape : YoungDiagram) : ℕ :=
  ∏ r ∈ (Finset.range (shape.card + 1)).erase 0,
    r ^ (shape.rowLens.count r) * (shape.rowLens.count r).factorial

noncomputable def powerPairing (a b : ShapeCoefficients) : Coefficient :=
  a.sum fun shape t =>
    t * b shape * (centralizerSize shape : Coefficient) *
      (RatFunc.X : Coefficient) ^ shape.rowLens.length

def IsHomogeneousOf (a : ShapeCoefficients) (d : ℕ) : Prop :=
  ∀ shape ∈ a.support, shape.card = d

def DominatedBy (a b : YoungDiagram) : Prop :=
  ∀ j : ℕ, (∑ i ∈ Finset.range j, a.rowLen i) ≤ ∑ i ∈ Finset.range j, b.rowLen i

structure JackTable (n : ℕ) where
  monic : YoungDiagram → SymmetricPolynomial n
  powers : YoungDiagram → ShapeCoefficients

def IsJackTable {n : ℕ} (T : JackTable n) : Prop :=
  (∀ shape : YoungDiagram, shape.card ≤ n →
    IsHomogeneousOf (T.powers shape) shape.card ∧
    T.monic shape =
      (T.powers shape).sum (fun μ a => MvPolynomial.C a * powerSymmetric n μ) ∧
    ∃ lower : ShapeCoefficients,
      (∀ μ ∈ lower.support, μ.card = shape.card ∧ μ ≠ shape ∧ DominatedBy μ shape) ∧
      T.monic shape = monomialSymmetric n shape +
        lower.sum (fun μ a => MvPolynomial.C a * monomialSymmetric n μ)) ∧
  ∀ a b : YoungDiagram, a.card ≤ n → b.card ≤ n → a ≠ b →
    powerPairing (T.powers a) (T.powers b) = 0

def arm (shape : YoungDiagram) (b : ℕ × ℕ) : ℕ :=
  shape.rowLen b.1 - (b.2 + 1)

def leg (shape : YoungDiagram) (b : ℕ × ℕ) : ℕ :=
  shape.colLen b.2 - (b.1 + 1)

noncomputable def hook (shape : YoungDiagram) (b : ℕ × ℕ) (upper : Bool) :
    Coefficient :=
  if upper then (RatFunc.X : Coefficient) * ((arm shape b : Coefficient) + 1) +
      (leg shape b : Coefficient)
  else (RatFunc.X : Coefficient) * (arm shape b : Coefficient) +
    (leg shape b : Coefficient) + 1

abbrev HookChoice (shape : YoungDiagram) := ↥shape.cells → Bool

noncomputable def hookProduct (shape : YoungDiagram) (h : HookChoice shape) : Coefficient :=
  ∏ b : ↥shape.cells, hook shape b.val (h b)

noncomputable def integralJack {n : ℕ} (T : JackTable n) (shape : YoungDiagram) :
    SymmetricPolynomial n :=
  MvPolynomial.C (hookProduct shape (fun _ => false)) * T.monic shape

def IsProductExpansion {n : ℕ} (T : JackTable n) (a b : YoungDiagram)
    (g : ShapeCoefficients) : Prop :=
  IsHomogeneousOf g (a.card + b.card) ∧
    integralJack T a * integralJack T b =
      g.sum (fun shape c => MvPolynomial.C c * integralJack T shape)

/-- The squared Jack norm j of a partition. -/
noncomputable def jackNorm (shape : YoungDiagram) : Coefficient :=
  hookProduct shape (fun _ => true) * hookProduct shape (fun _ => false)

/-- The pivot is a shared cell, distinct from both the removed and the added cells.
The upper hook before the move equals the lower hook after it at this same cell. -/
def Pivot (s t : YoungDiagram) (h : Coefficient) : Prop :=
  (s.cells \ t.cells).card = 1 ∧ (t.cells \ s.cells).card = 1 ∧
  ∃ b ∈ s.cells, b ∈ t.cells ∧ hook s b true = h ∧ hook t b false = h

/-- Change a single partition in the triple and keep both others fixed. -/
def Adjacent (a b c a' b' c' : YoungDiagram) (h : Coefficient) : Prop :=
  (Pivot a a' h ∧ b = b' ∧ c = c') ∨
  (a = a' ∧ Pivot b b' h ∧ c = c') ∨
  (a = a' ∧ b = b' ∧ Pivot c c' h)

/-- Conjecture 6.4. The quotient by the shared hook must be a polynomial
over ℚ, even though the integral Jack product coefficients are rational functions. -/
theorem main :
    ∀ n : ℕ, ∃ (T : JackTable n) (g : YoungDiagram → YoungDiagram → ShapeCoefficients),
      IsJackTable T ∧
      (∀ a b : YoungDiagram, a.card + b.card ≤ n → IsProductExpansion T a b (g a b)) ∧
      ∀ a b c a' b' c' : YoungDiagram,
        c.card = a.card + b.card → c.card ≤ n →
        c'.card = a'.card + b'.card → c'.card ≤ n →
        ∀ h : Coefficient, Adjacent a b c a' b' c' h →
          ∃ q : Polynomial ℚ,
            jackNorm c * g a b c - jackNorm c' * g a' b' c' =
              h * algebraMap (Polynomial ℚ) Coefficient q := by
  sorry

end OMA.S_arxiv_2605_10608_c2
