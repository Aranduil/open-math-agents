-- corrects: mo-143399
import Mathlib

/-!
# Hermitian forms over a quaternion algebra: the splitting with involution and the change of form

Source: https://mathoverflow.net/questions/143399. Q = (a, b) is a quaternion algebra over a field of characteristic not 2
(i² = a, j² = b, k = ij = -ji), tau its canonical involution, sigma = Int(i) ∘ tau, and K = k(t)(α) with α² = at² + b. The
question: "1. (Q, sigma) also splits on (M_2(K)) what will be an isomorphism preserving involutions? 2. Given a skew-hermitian
form say <i,j,k> with respect to tau how we can explicitly calculate corresponding hermitian form wrt sigma."

`QuaternionAlgebra K a 0 b` is Q ⊗ K over a field K of characteristic not 2 with a, b nonzero; its `star` is tau, and
`sigma` below is x ↦ i tau(x) i⁻¹. The first conjunct of `main` is stated where K contains t and α with α² = at² + b (so
(a, b) splits over K); the second conjunct is stated over every such field K, with no t and α.

Part 1 (first conjunct). The algebra isomorphism φ with φ(i) = [[0, a], [1, 0]] and φ(j) = [[α, -at], [t, -α]]
carries tau to the canonical involution X ↦ adj X of M_2(K) and sigma to the orthogonal involution X ↦ g Xᵀ g⁻¹ with
g = diag(-a, 1), the adjoint involution of the symmetric bilinear form with matrix g⁻¹ = diag(-1/a, 1).
Second conjunct, first part: no algebra isomorphism carries sigma to the canonical involution of M_2(K) (sigma fixes j,
the canonical involution fixes only scalars), which is why composing the canonical involution with the image of i, as
tried in the question, cannot give such a map.

Part 2 (second conjunct, the rest). For any right Q-module V (a module over the opposite ring), h ↦ i·h is a bijection
from the tau-skew-hermitian forms on V onto the sigma-hermitian forms. On Q³ the skew-hermitian form <i, j, k> goes to
the sigma-hermitian form <a, k, a·j>.

Earlier work. Both parts are standard: involutions on M_2(K) are adjoint involutions of bilinear forms, and scaling a
form by a skew element exchanges hermitian and skew-hermitian forms, see M.-A. Knus, A. Merkurjev, M. Rost and
J.-P. Tignol, The Book of Involutions (1998), Chapter I. The site lists the textbook of P. Gille and T. Szamuely, Central
Simple Algebras and Galois Cohomology (2006), as an answer reported elsewhere. On MathOverflow the question has no answer;
its comments (Sasha Anan'in, the asker) correct the splitting written in the question.

The parent statement mo-143399 (statement by @yhay81, proofs merged from pull requests 185626, 185714, 198161 and 209839)
states only that Q ⊗ K is isomorphic to M_2(K); the community review in upstream issue 196255 (CydeWeys) notes that the
involutions and forms of the question are left out.
-/

namespace OMA.S_mo_143399_c2

/-- `i` of `Q = (a, b)`. -/
def qi {K : Type} [Field K] (a b : K) : QuaternionAlgebra K a 0 b := ⟨0, 1, 0, 0⟩

/-- `sigma x = i tau(x) i⁻¹`, with `i⁻¹ = a⁻¹ i`. -/
noncomputable def sigma {K : Type} [Field K] (a b : K) (x : QuaternionAlgebra K a 0 b) : QuaternionAlgebra K a 0 b :=
  a⁻¹ • (qi a b * star x * qi a b)

/-- `h` is additive in both places, `h (x c) y = θ(c) h x y` and `h x (y c) = h x y c`; `V` is a right module. -/
def IsSesquilinear {Q V : Type} [Ring Q] [AddCommGroup V] [Module Qᵐᵒᵖ V] (θ : Q → Q) (h : V → V → Q) : Prop :=
  (∀ x x' y, h (x + x') y = h x y + h x' y) ∧ (∀ x y y', h x (y + y') = h x y + h x y') ∧
    (∀ x y (c : Q), h (MulOpposite.op c • x) y = θ c * h x y) ∧ (∀ x y (c : Q), h x (MulOpposite.op c • y) = h x y * c)

def IsHermitian {Q V : Type} [Ring Q] [AddCommGroup V] [Module Qᵐᵒᵖ V] (θ : Q → Q) (h : V → V → Q) : Prop :=
  IsSesquilinear θ h ∧ ∀ x y, h y x = θ (h x y)

def IsSkewHermitian {Q V : Type} [Ring Q] [AddCommGroup V] [Module Qᵐᵒᵖ V] (θ : Q → Q) (h : V → V → Q) : Prop :=
  IsSesquilinear θ h ∧ ∀ x y, h y x = -θ (h x y)

/-- The diagonal form `<d 0, d 1, d 2>` on `Q³` for an involution `θ`. -/
def diagForm {Q : Type} [Ring Q] (θ : Q → Q) (d : Fin 3 → Q) (x y : Fin 3 → Q) : Q := ∑ m, θ (x m) * d m * y m

theorem main :
    -- question 1, the splitting with both involutions, where (a, b) splits over K
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b t α : K, a ≠ 0 → b ≠ 0 → α ^ 2 = a * t ^ 2 + b →
      ∃ φ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K,
        φ (qi a b) = !![0, a; 1, 0] ∧ φ ⟨0, 0, 1, 0⟩ = !![α, -(a * t); t, -α] ∧
        (∀ x, φ (star x) = (φ x).adjugate) ∧
        ∀ x, φ (sigma a b x) = !![-a, 0; 0, 1] * (φ x).transpose * (!![-a, 0; 0, 1])⁻¹) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b : K, a ≠ 0 → b ≠ 0 →
      -- sigma does not correspond to the canonical involution
      (¬ ∃ ψ : QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K, ∀ x, ψ (sigma a b x) = (ψ x).adjugate) ∧
      -- question 2, skew-hermitian forms for tau and hermitian forms for sigma, over every such field
      (∀ (V : Type) [AddCommGroup V] [Module (QuaternionAlgebra K a 0 b)ᵐᵒᵖ V] (h : V → V → QuaternionAlgebra K a 0 b),
        (IsSkewHermitian star h ↔ IsHermitian (sigma a b) (fun x y => qi a b * h x y)) ∧
        (IsHermitian (sigma a b) h → ∃ h', IsSkewHermitian star h' ∧ h = fun x y => qi a b * h' x y)) ∧
      -- the example of the question
      (IsSkewHermitian star (diagForm star ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]) ∧
        ∀ x y, qi a b * diagForm star ![qi a b, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] x y =
          diagForm (sigma a b) ![⟨a, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, a, 0⟩] x y)) := by
  sorry

end OMA.S_mo_143399_c2
