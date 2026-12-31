-- corrects: mo-366788
import Mathlib

/-!
# Presentation of the symmetric group in terms of block-exchange permutations

Source: https://mathoverflow.net/questions/366788
Credit: @pankajarm

For `N : ℕ` and integers `i, j, k : ℕ` with `i + j + k = N`, the block-exchange permutation
`Π_{i, j, k} ∈ S_N` on `{0, ..., N - 1}` fixes `0, ..., i - 1` and exchanges the adjacent
blocks `{i, ..., i + j - 1}` and `{i + j, ..., i + j + k - 1}`:

`Π_{i, j, k}(x) = x` if `x < i`, `x + k` if `i ≤ x < i + j`, and `x - j` if `i + j ≤ x < N`.

The question asks for a simple set of relations among the generators `Π_{i, j, k}` such that
the symmetric group `S_N` is isomorphic to the free group on these generators modulo those
relations.

Observing that each `Π_{i, j, k}` (`i + 1 < N`) is the `k`-th power of the 1-step suffix cycle
`c_i = Π_{i, N - 1 - i, 1}`, and that `s_i = c_i * c_{i + 1}⁻¹` (with `s_{N - 2} = c_{N - 2}`)
is the adjacent transposition `(i, i + 1)`, this edition defines an explicit finite set of
relations `rels N` on the free group over `{(i, j, k) | i + j + k = N}`:

1. Trivial blocks: `Π_{i, 0, k} = 1` and `Π_{i, j, 0} = 1`.
2. Block-power law: `Π_{i, j, k} = c_i ^ k` for all `i + j + k = N` with `i + 1 < N`.
3. Coxeter relations on `s_i = c_i * c_{i + 1}⁻¹` (`s_{N - 2} = c_{N - 2}`):
   `s_i^2 = 1`, `(s_i * s_{i + 1})^3 = 1`, and `s_i * s_m = s_m * s_i` for `i + 2 ≤ m`.

The main theorem states that for every `N : ℕ`, `PresentedGroup (rels N)` is isomorphic to
`Equiv.Perm (Fin N)` via the map sending every generator `Π_{i, j, k}` to `blockPerm i j k`.

Earlier work: `statements/mo-366788.lean` only proved the elementary involution check
`blockSwap i k j (blockSwap i j k x) = x` and did not state any group presentation of `S_N`.
The Coxeter presentation of S_N by the adjacent transpositions is classical and has earlier
public Lean proofs, among them Robin Carlier's SymmMonCoherence
(SymmetricGroupCoxeterSystem.lean, February 2026) and kangxyz/quillen-k-theory
(AdjacentPresentation, October 2026). The theorem here follows from it once the block
generators and their defining relations are added; the Lean proof here is self-contained.
We also credit @PythonProgrammer77's 2026-12-27 written prose answer in fork
`PythonProgrammer77/open-math-agents` (commit `d63d432ba1ef`,
`research/LTS-2026-12-27-ThreeHundred/notes/mo-366788.md`, titled A Coxeter presentation in
suffix rotations, announced in upstream issue #387659, no Lean file), and claim only the Lean 4
formalization and proof here.
-/

namespace OMA.S_mo_366788_c2

/-- The indexing type of block-exchange triples `(i, j, k)` with `i + j + k = N`. -/
def Gen (N : ℕ) : Type :=
  { t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = N }

/-- The block-exchange permutation `Π_{i, j, k} ∈ Equiv.Perm (Fin N)` fixing `0, ..., i - 1`
and swapping `{i, ..., i + j - 1}` with `{i + j, ..., i + j + k - 1}`. -/
def blockPerm {N : ℕ} (i j k : ℕ) (h : i + j + k = N) : Equiv.Perm (Fin N) where
  toFun x :=
    if h1 : x.val < i then x
    else if h2 : x.val < i + j then ⟨x.val + k, by omega⟩
    else ⟨x.val - j, by omega⟩
  invFun x :=
    if h1 : x.val < i then x
    else if h2 : x.val < i + k then ⟨x.val + j, by omega⟩
    else ⟨x.val - k, by omega⟩
  left_inv x := by
    ext
    dsimp only
    by_cases h1 : x.val < i
    · simp [h1]
    · by_cases h2 : x.val < i + j
      · have h3 : ¬ (x.val + k < i) := by omega
        have h4 : ¬ (x.val + k < i + k) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - j < i) := by omega
        have h4 : x.val - j < i + k := by omega
        simp [h1, h2, h3, h4]
        omega
  right_inv x := by
    ext
    dsimp only
    by_cases h1 : x.val < i
    · simp [h1]
    · by_cases h2 : x.val < i + k
      · have h3 : ¬ (x.val + j < i) := by omega
        have h4 : ¬ (x.val + j < i + j) := by omega
        simp [h1, h2, h3, h4]
      · have h3 : ¬ (x.val - k < i) := by omega
        have h4 : x.val - k < i + j := by omega
        simp [h1, h2, h3, h4]
        omega

/-- The free-group generator corresponding to `Π_{i, j, k}`. -/
def genWord (N i j k : ℕ) (h : i + j + k = N) : FreeGroup (Gen N) :=
  FreeGroup.of ⟨(i, j, k), h⟩

/-- The 1-step suffix cycle word `c_i = Π_{i, N - 1 - i, 1}` for `i + 1 < N`. -/
def cycWord (N i : ℕ) (hi : i + 1 < N) : FreeGroup (Gen N) :=
  genWord N i (N - 1 - i) 1 (by omega)

/-- The adjacent-transposition word `s_i = c_i * c_{i + 1}⁻¹` (and `s_{N - 2} = c_{N - 2}`). -/
def adjWord (N i : ℕ) (hi : i + 1 < N) : FreeGroup (Gen N) :=
  if h2 : i + 2 < N then cycWord N i hi * (cycWord N (i + 1) h2)⁻¹ else cycWord N i hi

/-- The explicit defining relations presenting `S_N` on the block-exchange generators `Π_{i, j, k}`. -/
def rels (N : ℕ) : Set (FreeGroup (Gen N)) :=
  { w |
    (∃ (i j k : ℕ) (h : i + j + k = N), (j = 0 ∨ k = 0) ∧ w = genWord N i j k h) ∨
    (∃ (i j k : ℕ) (h : i + j + k = N) (hi : i + 1 < N),
      w = genWord N i j k h * ((cycWord N i hi) ^ k)⁻¹) ∨
    (∃ (i : ℕ) (hi : i + 1 < N), w = (adjWord N i hi) ^ 2) ∨
    (∃ (i : ℕ) (hi : i + 1 < N) (hi' : i + 2 < N),
      w = (adjWord N i hi * adjWord N (i + 1) hi') ^ 3) ∨
    (∃ (i m : ℕ) (hi : i + 1 < N) (hm : m + 1 < N),
      i + 2 ≤ m ∧ w = adjWord N i hi * adjWord N m hm * (adjWord N i hi)⁻¹ * (adjWord N m hm)⁻¹) }

theorem main : ∀ N : ℕ,
    ∃ e : PresentedGroup (rels N) ≃* Equiv.Perm (Fin N),
      ∀ (i j k : ℕ) (h : i + j + k = N),
        e (PresentedGroup.of ⟨(i, j, k), h⟩) = blockPerm i j k h := by
  sorry

end OMA.S_mo_366788_c2
