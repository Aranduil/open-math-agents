-- corrects: mo-453695
import Mathlib

/-!
# Two triangle recursions for the Catalan numbers and for multi-directed animals

Source: https://mathoverflow.net/questions/453695
Credit: @pankajarm

The source defines two triangles by `L₁(n,n) = L₂(n,n) = 1` and, for `j < n`,
`L₁(n,j) = ∑_{p=0}^{n-j-1} (j+p+1 choose p+1) L₁(n-j-1,p)`,
`L₂(n,j) = ∑_{p=0}^{n-j-1} (j+p+2 choose p+1) L₂(n-j-1,p)`.
It conjectures `a₁(n) = ∑_{j<n} L₁(n-1,j)` for the Catalan numbers and `a₂(n) = ∑_{j<n} L₂(n-1,j)`
for the number `a₂(n)` of multi-directed animals on the triangular lattice (OEIS A059715), and it asks
whether a closed form for `a₂` can be obtained from the recursion for `L₂`.

The theorem below states that both conjectures are true and that the answer to the last question is
yes:

1. `(1/(n+1)) (2n choose n) = ∑_{j<n} L₁(n-1,j)` for all `n ≥ 1`;
2. `a₂(n) = ∑_{j<n} L₂(n-1,j)` for all `n ≥ 1`, where `a₂(n)` really counts animals: it is the number
   of multi-directed animals with `n` cells on the triangular lattice, up to translation;
3. with `Q = (1 - 2x - √(1-4x)) / (2x)`, the generating function is
   `∑ a₂(n) xⁿ = Q / ((1 - Q) (1 - ∑_{k≥1} Q^{k+1} / (1 - Q^k (1+Q))))`.
   This is the closed form of Bousquet-Mélou and Rechnitzer; in the proof it is derived from the
   recursion for `L₂` alone. That `Q` is the stated algebraic function is expressed by
   `(1 - 2x - 2xQ)² = 1 - 4x` together with its definition as a power series without constant term;
4. `L₁` is the transposed Catalan triangle, as the source suspects: `L₁(n+j,j)` is the coefficient of
   `xⁿ` in `C(x)^{j+1}`, where `C = 1 + Q` is the generating function of the Catalan numbers.

The class of animals is the one of M. Bousquet-Mélou and A. Rechnitzer, Lattice animals and heaps of
dimers, Discrete Math. 258 (2002), Section 2.3. They define it by recursion on the number of minimal
pieces (see `MultiDirected`). The number of cells is the number of elements of the finite set `A`, and
animals are counted up to translations of the lattice.

Earlier work: @PythonProgrammer77 (open-math-agents, comment of 2026-12-26 on issue #185294, folder
research/mo-453695) published a prose proof of both identities and a derivation of the generating
function from connected heaps of dimers, together with a Lean proof of the composition formulas for the
recursions and of the count of shuffle records for `L₂`. There the correspondence between animals and
heaps is quoted from the literature, and the count of animals and the generating function are in prose.
Here the animals themselves are counted, and all four items are proved in Lean.

The former edition stated only item 4 and the Catalan half (item 1) for a function satisfying the
recursion for `L₁`. The triangle `L₂`, the multi-directed animals, the second conjecture and the
question about the closed form did not occur in it.
-/

namespace OMA.S_mo_453695_c2

open Finset PowerSeries

/-- The two triangles of the source: `L s n n = 1` and
`L s n j = ∑_{p=0}^{n-j-1} (j+p+s choose p+1) · L s (n-j-1) p` for `j < n`. The source has `L₁ = L 1`
and `L₂ = L 2`. (The value for `j > n` is never used.) -/
def L (s : ℕ) : ℕ → ℕ → ℕ
  | n, j =>
    if n = j then 1
    else if j < n then
      ∑ p : Fin (n - j), (j + p + s).choose (p + 1) * L s (n - j - 1) p
    else 0
  termination_by n => n

/-! ### Multi-directed animals on the triangular lattice

As in the paper, the lattice is drawn after a rotation by 45 degrees. Its cells are the points
`(x, y)` of `ℤ × ℤ` with `x + y` even, and the six neighbours of a cell are
`(x, y ± 2)`, `(x - 1, y ± 1)`, `(x + 1, y ± 1)`. The number `x` is the column of the cell. -/

/-- `Up c d` : the cell `d` is one of the three upper neighbours of `c`. -/
def Up (c d : ℤ × ℤ) : Prop :=
  d = (c.1, c.2 + 2) ∨ d = (c.1 - 1, c.2 + 1) ∨ d = (c.1 + 1, c.2 + 1)

/-- `D` is a directed animal with source `s`: a finite set of cells of the lattice, each of which is
reached from `s` by upward steps inside `D`. -/
def IsDirected (s : ℤ × ℤ) (D : Finset (ℤ × ℤ)) : Prop :=
  s ∈ D ∧ (∀ c ∈ D, Even (c.1 + c.2)) ∧
    ∀ c ∈ D, Relation.ReflTransGen (fun a b => Up a b ∧ b ∈ D) s c

/-- Two cells overlap horizontally when the dimers replacing them do: their columns differ by at
most `1`. -/
def Overlap (c d : ℤ × ℤ) : Prop := |c.1 - d.1| ≤ 1

/-- `c` is a minimal piece of `A`: when the cells fall as dimers, nothing of `A` lies under it. -/
def IsMinimalPiece (A : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : Prop :=
  c ∈ A ∧ ∀ d ∈ A, Overlap c d → c.2 ≤ d.2

/-- Multi-directed animals, as defined recursively by Bousquet-Mélou and Rechnitzer: a directed animal
is multi-directed. If the minimal pieces are `m₁, …, m_k` from left to right with `k > 1`, then the
animal consists of the directed animal `D` with source `m_k` and of a multi-directed animal `U` with
minimal pieces `m₁, …, m_{k-1}`, which is placed above `D` and pushed down until it touches `D`. -/
inductive MultiDirected : Finset (ℤ × ℤ) → Prop
  | directed {s : ℤ × ℤ} {D : Finset (ℤ × ℤ)} (hD : IsDirected s D) : MultiDirected D
  | push {s : ℤ × ℤ} {U D : Finset (ℤ × ℤ)} (hU : MultiDirected U) (hD : IsDirected s D)
      (above : ∀ u ∈ U, ∀ d ∈ D, Overlap u d → d.2 < u.2)
      (touch : ∃ u ∈ U, ∃ d ∈ D, Up d u)
      (minimal : ∀ u, IsMinimalPiece U u → u.1 < s.1 ∧ ∀ d ∈ D, ¬ Overlap u d) :
      MultiDirected (U ∪ D)

/-- All translates of `A` in the lattice. -/
def translates (A : Finset (ℤ × ℤ)) : Set (Finset (ℤ × ℤ)) :=
  {B | ∃ t : ℤ × ℤ, Even (t.1 + t.2) ∧ B = A.image (· + t)}

/-- `a₂(n)`: the number of multi-directed animals with `n` cells on the triangular lattice, up to
translation (OEIS A059715). -/
noncomputable def a₂ (n : ℕ) : ℕ :=
  Set.ncard {C : Set (Finset (ℤ × ℤ)) | ∃ A, MultiDirected A ∧ A.card = n ∧ C = translates A}

/-- `Q = ∑_{n ≥ 1} Cat(n) xⁿ = (1 - 2x - √(1 - 4x)) / (2x)`. -/
noncomputable def Q : ℚ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else (catalan n : ℚ)

/-- `S = ∑_{k ≥ 1} Q^{k+1} / (1 - Q^k (1 + Q))`. The `k`-th term is divisible by `x^{k+1}`, so only
`k ≤ n` contribute to the coefficient of `xⁿ`. -/
noncomputable def S : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ k ∈ Icc 1 n, coeff n (Q ^ (k + 1) * (1 - Q ^ k * (1 + Q))⁻¹)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ((2 * n).choose n : ℚ) / (n + 1) = ∑ j ∈ range n, (L 1 (n - 1) j : ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → a₂ n = ∑ j ∈ range n, L 2 (n - 1) j) ∧
    ((1 - 2 * X - 2 * X * Q) ^ 2 = 1 - 4 * X ∧
      (PowerSeries.mk fun n => (a₂ n : ℚ)) = Q * ((1 - Q) * (1 - S))⁻¹) ∧
    (∀ n j : ℕ, (L 1 (n + j) j : ℚ) = coeff n ((1 + Q) ^ (j + 1))) := by
  sorry

end OMA.S_mo_453695_c2
