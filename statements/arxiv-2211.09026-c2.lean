-- corrects: arxiv-2211.09026
import Mathlib

/-!
# The classification of ω-Lie algebras over ℂ

Source: Zhiqi Chen, Junna Ni and Jianhua Yu, *The classification of ω-Lie algebras*,
https://arxiv.org/abs/2211.09026, Theorem 1.1 with Propositions 2.1 and 2.2.

The site's text for this problem says: "Classify the $\omega$-Lie algebras over $\mathbb{C}$."
It asks for "a complete classification (up to isomorphism) with proof" and notes that
arXiv:2211.09026 "states that it gives a complete classification". The parent statement
`arxiv-2211.09026` states only the trace identity used in one case of that paper's proof.

This edition gives a complete list of the finite-dimensional ω-Lie algebras over ℂ with `ω ≠ 0`:
every listed algebra is one, and every one is isomorphic to a listed algebra. In dimensions 2, 3
and 4 it also decides which listed algebras are isomorphic: each is isomorphic to one of an
irredundant list (`IsIrr`), and two members of that list are isomorphic exactly when `SameIrr`
says so. From dimension 5 on the list can have repeats: the types are stated in the source's
normal forms with their parameters, and when two parameter choices give isomorphic algebras is
not decided here (nor in the source).

So this is not a full answer to the question as displayed. Open here are: the isomorphisms
among the listed algebras from dimension 5 on; the infinite-dimensional ω-Lie algebras; and
the case `ω = 0`, which is the classification of all complex Lie algebras. The source's
Theorem 1.1 has the same scope.

An ω-Lie algebra is a vector space `V` with a bilinear anticommutative bracket and a bilinear
skew form `ω` such that `[[x, y], z] + [[y, z], x] + [[z, x], y] = ω(x, y) z + ω(y, z) x +
ω(z, x) y`; it is nontrivial if `ω ≠ 0`. An isomorphism is a linear bijection carrying bracket
and form to bracket and form.

Corrections to the source's lists (those of arXiv v1; the journal version, *Description of
ω-Lie algebras*, J. Geom. Phys. 192 (2023), was not opened), all found by checking the identity on
each listed algebra by computer and then by hand:
* dimension 2 is missing from Theorem 1.1, although every two-dimensional anticommutative algebra
  with any skew form is an ω-Lie algebra (both sides of the identity are alternating trilinear
  in a plane, hence zero); there are two classes, `D2a` and `D2b`;
* in Proposition 2.2, `L₁,₁` with `[e, y] = −y` is not an ω-Lie algebra (the triple `x, y, e`
  fails); `[e, y] = −e`, as in every other member of the `L₁` series, is (also corrected by
  Y. Chen, Z. Zhang, R. Zhang, R. Zhuang, arXiv 1704.08042v2 (29 December 2026), Remark 6.5 and
  Table 1);
* `F₁,α` with `ω(x, z) = 1, ω(e, x) = 1` is not an ω-Lie algebra; with `ω(x, y) = 1,
  ω(e, x) = 1`, as in `L₁,₃`, it is;
* `B̃` with `[e, x] = −2e, [e, y] = −e` is not an ω-Lie algebra; among brackets
  `[e, x] = a e, [e, y] = b e, [e, z] = c e` on top of `B` only `a = −2, b = c = 0` works;
* in the type `NP₂` of Theorem 1.1, the maps `f, g` and the vectors `h₁, h₂` are not free: the
  triples `x, a, h` and `x, y, a` give `f = b₂ g` (derived in the source's proof but left out of
  the theorem) and `(g + d₁)(h₁ − b₂ h₂) = 0` (not in the source).
Repeats in the source's lists: every `A_α` is isomorphic to `A₀` (`z ↦ z + (α/2) x`), and
`C_α ≅ C_β` exactly when `β ∈ {α, α⁻¹}` (Y. Chen, C. Liu, R. Zhang, revised version arXiv
1305.5089, Remark 3.5). In dimension 4 the irredundant list is Table 2 of Y. Chen and R. Zhang,
*Simple ω-Lie algebras and 4-dimensional ω-Lie algebras over ℂ*, revised version
https://arxiv.org/abs/2612.41606 (25 December 2026): `E₁,α` (all `α`), `L₁,₂`, `L₁,₇`, `L₁,₈`,
`L₂,₁`, `L₂,₂`, `L₂,₃`, `Ã₀`, `B̃`, `C̃_α`, with `E₁,α ≅ E₁,−α` and `C̃_α ≅ C̃_α⁻¹` the only
isomorphisms (their Theorem 1.2); their Table 3 maps the other algebras of the published list onto
it (`L₁,₁ = E₁,₀`, `L₁,₅ = E₁,₁`, `L₁,₃ = F₁,₀`, `F₁,α ≅ L₂,₃`, `G₁,α` and `H₁,α ≅` `Ã₀`, `B̃` or
`C̃_β`, ...), and their `B̃` agrees with the repair above. In dimension 2 the bracket is always a Lie
bracket; such algebras are listed because the source calls an ω-Lie algebra nontrivial when
`ω ≠ 0`, and in dimension 2 that does not follow from the bracket (from dimension 3 on it does).
The other types of Theorem 1.1 were checked to satisfy the identity under exactly the conditions
the source gives; `NP₁` is stated with the source's normalization (`A' = A − 1` strictly upper
triangular, `B` upper triangular, `[A', B] = A'`).

Credit: the classification is the source's. Propositions 2.1 and 2.2 are cited there from
Y. Chen, C. Liu and R. Zhang, Port. Math. 71 (2014) (dimension 3) and Y. Chen and R. Zhang,
Bull. Malays. Math. Sci. Soc. 40 (2017) (dimension 4), and the structure theory
behind the case `dim ≥ 5` is Zusmanovich's (*ω-Lie algebras*, J. Geom. Phys. 60 (2010)).
The merged parent proofs are by @mjkang-estrella (pull request 186007) and @rongou (pull request
198161); review by @CydeWeys (issue 197498) and flag by @DanielZagaynov. Only the Lean proof
is new.

Formalization notes:
* A model algebra in dimension `n ≤ 4` lives on `Fin n → ℂ` and is given by its list of nonzero
  brackets `[eᵢ, eⱼ] = v` and nonzero values `ω(eᵢ, eⱼ) = c` (`tbr`, `tom`), extended by
  bilinearity and skew symmetry. The basis `x, y, z, e` of the source is `e₀, e₁, e₂, e₃`.
* The types for `dim ≥ 5` live on `(Fin m → ℂ) × ℂ × ℂ` (`h + αx + βv`, types `NP₁`, `P₁`, where
  in `P₁` the vector `h₀` is `e₀` and `H₁` is spanned by the other basis vectors) and on
  `(Fin m → ℂ) × ℂ × ℂ × ℂ` (`h + αx + βy + γa`, types `NP₂`, `NP₃`, `P₂`, `NP₄`). The maps
  `f, g` are matrices `F, G` acting by `mulVec`, and `λ` is `h ↦ l ⬝ᵥ h`.
-/

namespace OMA.S_arxiv_2211_09026_c2

open Matrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `(V, B, ω)` is an ω-Lie algebra. -/
def IsOmegaLie (B : V → V → V) (ω : V → V → ℂ) : Prop :=
  (∀ x, IsLinearMap ℂ (B x)) ∧ (∀ y, IsLinearMap ℂ (fun x => B x y)) ∧
  (∀ x, IsLinearMap ℂ (ω x)) ∧ (∀ y, IsLinearMap ℂ (fun x => ω x y)) ∧
  (∀ x, B x x = 0) ∧ (∀ x, ω x x = 0) ∧
  ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = ω x y • z + ω y z • x + ω z x • y

/-- `(V, B, ω)` is isomorphic to `(W, B', ω')`. -/
def IsIso {W : Type*} [AddCommGroup W] [Module ℂ W] (B : V → V → V) (ω : V → V → ℂ)
    (B' : W → W → W) (ω' : W → W → ℂ) : Prop :=
  ∃ e : V ≃ₗ[ℂ] W, ∀ x y, e (B x y) = B' (e x) (e y) ∧ ω' (e x) (e y) = ω x y

/-- The bracket with nonzero values `[eᵢ, eⱼ] = v` for `(i, j, v)` in the list. -/
def tbr {n : ℕ} (l : List (Fin n × Fin n × (Fin n → ℂ))) (u w : Fin n → ℂ) : Fin n → ℂ :=
  (l.map fun t => (u t.1 * w t.2.1 - u t.2.1 * w t.1) • t.2.2).sum

/-- The form with nonzero values `ω(eᵢ, eⱼ) = c` for `(i, j, c)` in the list. -/
def tom {n : ℕ} (l : List (Fin n × Fin n × ℂ)) (u w : Fin n → ℂ) : ℂ :=
  (l.map fun t => (u t.1 * w t.2.1 - u t.2.1 * w t.1) * t.2.2).sum

/-- The models of dimension 2: `[x, y] = 0` and `[x, y] = y`, with `ω(x, y) = 1`. -/
def dim2 : List (List (Fin 2 × Fin 2 × (Fin 2 → ℂ)) × List (Fin 2 × Fin 2 × ℂ)) :=
  [([], [(0, 1, 1)]), ([(0, 1, ![0, 1])], [(0, 1, 1)])]

/-- Proposition 2.1 (`L₁`, `L₂`, `B`), basis `x, y, z`. -/
def dim3 : List (List (Fin 3 × Fin 3 × (Fin 3 → ℂ)) × List (Fin 3 × Fin 3 × ℂ)) :=
  [([(1, 2, ![0, 0, 1]), (0, 1, ![0, 1, 0])], [(0, 1, 1)]),
   ([(0, 2, ![0, 1, 0]), (1, 2, ![0, 0, 1])], [(0, 2, 1)]),
   ([(0, 1, ![0, 1, 0]), (0, 2, ![0, 1, 1]), (1, 2, ![1, 0, 0])], [(1, 2, 2)])]

/-- Proposition 2.1, `A_α`. -/
def A3 (α : ℂ) : List (Fin 3 × Fin 3 × (Fin 3 → ℂ)) × List (Fin 3 × Fin 3 × ℂ) :=
  ([(0, 1, ![1, 0, 0]), (0, 2, ![1, 1, 0]), (1, 2, ![α, 0, 1])], [(1, 2, -1)])

/-- Proposition 2.1, `C_α` (`α ≠ 0, −1`). -/
def C3 (α : ℂ) : List (Fin 3 × Fin 3 × (Fin 3 → ℂ)) × List (Fin 3 × Fin 3 × ℂ) :=
  ([(0, 1, ![0, 1, 0]), (0, 2, ![0, 0, α]), (1, 2, ![1, 0, 0])], [(1, 2, 1 + α)])

/-- The brackets `[x, y] = y`, `[y, z] = z` shared by the `L₁` series. -/
def l1 : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) := [(0, 1, ![0, 1, 0, 0]), (1, 2, ![0, 0, 1, 0])]

/-- The brackets `[x, z] = y`, `[y, z] = z`, `[e, y] = −e` shared by the `L₂` series. -/
def l2 : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) :=
  [(0, 2, ![0, 1, 0, 0]), (1, 2, ![0, 0, 1, 0]), (3, 1, ![0, 0, 0, -1])]

/-- Proposition 2.2 without parameters (`L₁,₁` to `L₁,₈`, `L₂,₁` to `L₂,₄`, `B̃`),
basis `x, y, z, e`; `L₁,₁` and `B̃` corrected. -/
def dim4 : List (List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ)) :=
  [(l1 ++ [(3, 1, ![0, 0, 0, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 0, 1, 0]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 1, 0, 0]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1), (3, 0, 1)]),
   (l1 ++ [(3, 0, ![0, 1, 1, 0]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1), (3, 0, 1)]),
   (l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1), (3, 0, 1)]),
   (l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1), (3, 0, 1)]),
   (l2, [(0, 2, 1)]),
   (l2 ++ [(3, 0, ![0, 0, 1, 0])], [(0, 2, 1)]),
   (l2 ++ [(3, 0, ![0, 0, 0, 1])], [(0, 2, 1)]),
   (l2 ++ [(3, 0, ![0, 0, 1, 1])], [(0, 2, 1)]),
   ([(0, 1, ![0, 1, 0, 0]), (0, 2, ![0, 1, 1, 0]), (1, 2, ![1, 0, 0, 0]),
     (3, 0, ![0, 0, 0, -2])], [(1, 2, 2)])]

/-- Proposition 2.2, `E₁,α` (`α ≠ 0, 1`). -/
def E4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  (l1 ++ [(3, 0, ![0, 0, 0, α]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1)])

/-- Proposition 2.2, `F₁,α` (`α ≠ 0, 1`), form corrected. -/
def F4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  (l1 ++ [(3, 1, ![0, 0, 0, -1]), (3, 0, ![0, 1, 0, α])], [(0, 1, 1), (3, 0, 1)])

/-- Proposition 2.2, `G₁,α`. -/
def G4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  (l1 ++ [(3, 0, ![0, α, 0, 1]), (3, 1, ![1, 0, 0, -1])], [(3, 0, α), (0, 1, 1)])

/-- Proposition 2.2, `H₁,α`. -/
def H4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  (l1 ++ [(3, 0, ![0, α, 0, 1]), (3, 1, ![1, 0, 1, -1])], [(3, 0, α), (0, 1, 1)])

/-- Proposition 2.2, `Ã_α`. -/
def A4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  ([(0, 1, ![1, 0, 0, 0]), (0, 2, ![1, 1, 0, 0]), (1, 2, ![α, 0, 1, 0]),
    (3, 2, ![0, 0, 0, 1])], [(1, 2, -1)])

/-- Proposition 2.2, `C̃_α` (`α ≠ 0, −1`). -/
def C4 (α : ℂ) : List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ) :=
  ([(0, 1, ![0, 1, 0, 0]), (0, 2, ![0, 0, α, 0]), (1, 2, ![1, 0, 0, 0]),
    (3, 0, ![0, 0, 0, -(1 + α)])], [(1, 2, 1 + α)])

/-- The table models of dimension `n`, as lists of brackets and forms. -/
def IsTableModel : (n : ℕ) → (List (Fin n × Fin n × (Fin n → ℂ)) × List (Fin n × Fin n × ℂ)) →
    Prop
  | 2, t => t ∈ dim2
  | 3, t => t ∈ dim3 ∨ (∃ α, t = A3 α) ∨ ∃ α, α ≠ 0 ∧ α ≠ -1 ∧ t = C3 α
  | 4, t => t ∈ dim4 ∨ (∃ α, α ≠ 0 ∧ α ≠ 1 ∧ (t = E4 α ∨ t = F4 α)) ∨
      (∃ α, t = G4 α ∨ t = H4 α ∨ t = A4 α) ∨ ∃ α, α ≠ 0 ∧ α ≠ -1 ∧ t = C4 α
  | _, _ => False

/-- The irredundant list in dimension 4 without parameters (Chen and Zhang 2026, Table 2):
`L₁,₂`, `L₁,₇`, `L₁,₈`, `L₂,₁`, `L₂,₂`, `L₂,₃`, `B̃`. -/
def irr4 : List (List (Fin 4 × Fin 4 × (Fin 4 → ℂ)) × List (Fin 4 × Fin 4 × ℂ)) :=
  [(l1 ++ [(3, 0, ![0, 0, 1, 0]), (3, 1, ![0, 0, 0, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 0, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1)]),
   (l1 ++ [(3, 0, ![0, 1, 0, 1]), (3, 1, ![0, 0, 1, -1])], [(0, 1, 1), (3, 0, 1)]),
   (l2, [(0, 2, 1)]),
   (l2 ++ [(3, 0, ![0, 0, 1, 0])], [(0, 2, 1)]),
   (l2 ++ [(3, 0, ![0, 0, 0, 1])], [(0, 2, 1)]),
   ([(0, 1, ![0, 1, 0, 0]), (0, 2, ![0, 1, 1, 0]), (1, 2, ![1, 0, 0, 0]),
     (3, 0, ![0, 0, 0, -2])], [(1, 2, 2)])]

/-- The irredundant lists in dimensions 2, 3, 4. -/
def IsIrr : (n : ℕ) → (List (Fin n × Fin n × (Fin n → ℂ)) × List (Fin n × Fin n × ℂ)) → Prop
  | 2, t => t ∈ dim2
  | 3, t => t ∈ dim3 ∨ t = A3 0 ∨ ∃ α, α ≠ 0 ∧ α ≠ -1 ∧ t = C3 α
  | 4, t => (∃ α, t = E4 α) ∨ t ∈ irr4 ∨ t = A4 0 ∨ ∃ α, α ≠ 0 ∧ α ≠ -1 ∧ t = C4 α
  | _, _ => False

/-- When two members of the irredundant lists are isomorphic. -/
def SameIrr : (n : ℕ) → (t t' : List (Fin n × Fin n × (Fin n → ℂ)) × List (Fin n × Fin n × ℂ)) →
    Prop
  | 3, t, t' => t = t' ∨ ∃ α, t = C3 α ∧ t' = C3 α⁻¹
  | 4, t, t' => t = t' ∨ (∃ α, t = E4 α ∧ t' = E4 (-α)) ∨ ∃ α, t = C4 α ∧ t' = C4 α⁻¹
  | _, t, t' => t = t'

/-- Elements `h + αx + βv` of the types `NP₁` and `P₁`. -/
abbrev E2 (m : ℕ) := (Fin m → ℂ) × ℂ × ℂ

/-- Elements `h + αx + βy + γa` of the types `NP₂`, `NP₃`, `P₂`, `NP₄`. -/
abbrev E3 (m : ℕ) := (Fin m → ℂ) × ℂ × ℂ × ℂ

/-- The form `ω(x, v) = 1` (or `ω(x, y) = 1`) of every type. -/
def om2 {m : ℕ} (u w : E2 m) : ℂ := u.2.1 * w.2.2 - u.2.2 * w.2.1

def om3 {m : ℕ} (u w : E3 m) : ℂ := u.2.1 * w.2.2.1 - u.2.2.1 * w.2.1

/-- `NP₁`: `[x, v] = h₁ + x`, `[x, h] = F h`, `[v, h] = G h`. -/
def NP1 {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℂ) (h₁ : Fin m → ℂ) (u w : E2 m) : E2 m :=
  (om2 u w • h₁ + u.2.1 • F *ᵥ w.1 - w.2.1 • F *ᵥ u.1 + u.2.2 • G *ᵥ w.1 - w.2.2 • G *ᵥ u.1,
    om2 u w, 0)

/-- `P₁`: `[x, h₀] = −a h₀`, `[v, h] = h / a` on `H₁`, `[v, h₀] = h₂ + h₀ / a + x`,
`[x, v] = h₁ + a v`. -/
noncomputable def P1 {m : ℕ} (a : ℂ) (h₁ h₂ : Fin m → ℂ) (i0 : Fin m) (u w : E2 m) : E2 m :=
  (om2 u w • h₁ - (a * (u.2.1 * w.1 i0 - w.2.1 * u.1 i0)) • Pi.single i0 1 +
      a⁻¹ • (u.2.2 • w.1 - w.2.2 • u.1) + (u.2.2 * w.1 i0 - w.2.2 * u.1 i0) • h₂,
    u.2.2 * w.1 i0 - w.2.2 * u.1 i0, a * om2 u w)

/-- `[u, w]` restricted to the coefficients `p = (x, y)`, `q = (x, a)`, `r = (y, a)`. -/
def pq {m : ℕ} (u w : E3 m) : ℂ × ℂ × ℂ :=
  (u.2.1 * w.2.2.1 - u.2.2.1 * w.2.1, u.2.1 * w.2.2.2 - u.2.2.2 * w.2.1,
    u.2.2.1 * w.2.2.2 - u.2.2.2 * w.2.2.1)

/-- `NP₂`: `[a, h] = h`, `[x, h] = F h`, `[y, h] = G h`, `[y, a] = h₂`,
`[x, y] = h₃ + d₁ x − b₂ d₁ y + a`, `[x, a] = h₁ − x + b₂ y`. -/
def NP2 {m : ℕ} (F G : Matrix (Fin m) (Fin m) ℂ) (h₁ h₂ h₃ : Fin m → ℂ) (b₂ d₁ : ℂ)
    (u w : E3 m) : E3 m :=
  ((pq u w).1 • h₃ + (pq u w).2.1 • h₁ + (pq u w).2.2 • h₂ + u.2.2.2 • w.1 - w.2.2.2 • u.1 +
      u.2.1 • F *ᵥ w.1 - w.2.1 • F *ᵥ u.1 + u.2.2.1 • G *ᵥ w.1 - w.2.2.1 • G *ᵥ u.1,
    (pq u w).1 * d₁ - (pq u w).2.1, -((pq u w).1 * b₂ * d₁) + (pq u w).2.1 * b₂, (pq u w).1)

/-- `NP₃`: `[a, h] = h`, `[x, h] = F h`, `[y, a] = h₂ − y`, `[x, a] = h₁ + b₂ y`,
`[x, y] = h₃ + d₂ y + a`. -/
def NP3 {m : ℕ} (F : Matrix (Fin m) (Fin m) ℂ) (h₁ h₂ h₃ : Fin m → ℂ) (b₂ d₂ : ℂ)
    (u w : E3 m) : E3 m :=
  ((pq u w).1 • h₃ + (pq u w).2.1 • h₁ + (pq u w).2.2 • h₂ + u.2.2.2 • w.1 - w.2.2.2 • u.1 +
      u.2.1 • F *ᵥ w.1 - w.2.1 • F *ᵥ u.1,
    0, (pq u w).1 * d₂ + (pq u w).2.1 * b₂ - (pq u w).2.2, (pq u w).1)

/-- `P₂`: `[a, h] = h`, `[x, y] = h₃ + a`, `[x, a] = h₁ + b₁ x + b₂ y`, `[y, a] = h₂ + c₁ y`. -/
def P2 {m : ℕ} (h₁ h₂ h₃ : Fin m → ℂ) (b₁ b₂ c₁ : ℂ) (u w : E3 m) : E3 m :=
  ((pq u w).1 • h₃ + (pq u w).2.1 • h₁ + (pq u w).2.2 • h₂ + u.2.2.2 • w.1 - w.2.2.2 • u.1,
    (pq u w).2.1 * b₁, (pq u w).2.1 * b₂ + (pq u w).2.2 * c₁, (pq u w).1)

/-- `NP₄`: `[a, h] = h`, `[x, h] = λ(h) y + F h`, `[y, a] = −y`, `[x, a] = c₂ y + h₄`,
`[x, y] = d₁ y + a + h₃`. -/
def NP4 {m : ℕ} (F : Matrix (Fin m) (Fin m) ℂ) (l h₃ h₄ : Fin m → ℂ) (c₂ d₁ : ℂ)
    (u w : E3 m) : E3 m :=
  ((pq u w).1 • h₃ + (pq u w).2.1 • h₄ + u.2.2.2 • w.1 - w.2.2.2 • u.1 +
      u.2.1 • F *ᵥ w.1 - w.2.1 • F *ᵥ u.1,
    0, (pq u w).1 * d₁ + (pq u w).2.1 * c₂ - (pq u w).2.2 + u.2.1 * (l ⬝ᵥ w.1) -
      w.2.1 * (l ⬝ᵥ u.1), (pq u w).1)

/-- The models of type `NP₁` or `P₁` with `dim H = m`, with the conditions of Theorem 1.1. -/
def IsModel2 (m : ℕ) (B : E2 m → E2 m → E2 m) : Prop :=
  (∃ F G : Matrix (Fin m) (Fin m) ℂ, ∃ h₁, B = NP1 F G h₁ ∧
    (∀ i j, j ≤ i → (F - 1) i j = 0) ∧ (∀ i j, j < i → G i j = 0) ∧
    (F - 1) * G - G * (F - 1) = F - 1) ∨
  ∃ a h₁ h₂ i0, a ≠ 0 ∧ h₂ i0 = 0 ∧ B = P1 a h₁ h₂ i0

/-- The models of types `NP₂`, `NP₃`, `P₂`, `NP₄` with `dim H = m`, with the conditions of
Theorem 1.1 (for `NP₂` the corrected ones). -/
def IsModel3 (m : ℕ) (B : E3 m → E3 m → E3 m) : Prop :=
  (∃ F G : Matrix (Fin m) (Fin m) ℂ, ∃ h₁ h₂ h₃ b₂ d₁, B = NP2 F G h₁ h₂ h₃ b₂ d₁ ∧
    F = b₂ • G ∧ (G + d₁ • 1) *ᵥ (h₁ - b₂ • h₂) = 0) ∨
  (∃ F h₁ h₂ h₃ b₂ d₂, B = NP3 F h₁ h₂ h₃ b₂ d₂ ∧ F *ᵥ h₂ = d₂ • h₂) ∨
  (∃ h₁ h₂ h₃ b₁ b₂ c₁, B = P2 h₁ h₂ h₃ b₁ b₂ c₁ ∧ b₁ ≠ 0 ∧ c₁ ≠ 0 ∧ b₁ + c₁ + 1 = 0) ∨
  ∃ F l h₃ h₄ c₂ d₁, B = NP4 F l h₃ h₄ c₂ d₁ ∧ l ≠ 0

/-- Corrected Theorem 1.1 with Propositions 2.1 and 2.2: the listed algebras are nontrivial
ω-Lie algebras, every finite-dimensional nontrivial ω-Lie algebra over ℂ is isomorphic to
one of them, and in dimensions 2 to 4 the isomorphisms between listed algebras are exactly those
of the irredundant lists. -/
theorem main :
    (∀ n t, IsTableModel n t → IsOmegaLie (tbr t.1) (tom t.2) ∧ tom t.2 ≠ 0) ∧
    (∀ m B, IsModel2 m B → IsOmegaLie B om2 ∧ (om2 : E2 m → E2 m → ℂ) ≠ 0) ∧
    (∀ m B, IsModel3 m B → IsOmegaLie B om3 ∧ (om3 : E3 m → E3 m → ℂ) ≠ 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V → V → V)
      (ω : V → V → ℂ), IsOmegaLie B ω → ω ≠ 0 →
      (∃ t, IsTableModel (Module.finrank ℂ V) t ∧ IsIso B ω (tbr t.1) (tom t.2)) ∨
      (5 ≤ Module.finrank ℂ V ∧
        ((∃ m B', Module.finrank ℂ V = m + 2 ∧ IsModel2 m B' ∧ IsIso B ω B' om2) ∨
         ∃ m B', Module.finrank ℂ V = m + 3 ∧ IsModel3 m B' ∧ IsIso B ω B' om3))) ∧
    (∀ n t, IsTableModel n t → ∃ t', IsIrr n t' ∧ IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2)) ∧
    ∀ n t t', IsIrr n t → IsIrr n t' →
      (IsIso (tbr t.1) (tom t.2) (tbr t'.1) (tom t'.2) ↔ SameIrr n t t') := by
  sorry

end OMA.S_arxiv_2211_09026_c2
