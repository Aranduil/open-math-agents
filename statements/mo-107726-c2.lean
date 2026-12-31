-- corrects: mo-107726
import Mathlib

/-!
# Join- and meet-irreducibles in sub join-semilattices of finite lattices

Source: https://mathoverflow.net/questions/107726
Credit: @zarnab222-dev

For a finite lattice `L` and a sub join-semilattice `S ⊆ L`, the question notes that
`|M(S)| ≤ |M(L)|` (where `M` denotes meet-irreducibles), observes that `|J(S)| > |J(L)|` is
possible via `L = 2^3` with the atom `{0}` removed (`|J(S)| = 4 > 3 = |J(L)|`), and asks for
non-trivial bounds on `max_{S ⊆ L} (|J(S)| - |J(L)|)`, mainly for `L = 2^n`.

In comments on MO 107726, Richard Stanley notes that removing all elements of ranks
`1 ≤ k < n / 2` from `2^n` gives `C(n, ⌊n/2⌋)` join-irreducibles, and cites Kleitman's
construction (EC1 Exercise 4.29) achieving at least `C(n, ⌊n/2⌋) * (1 + 1 / n)`.

This corrected edition states:
1. For every finite lattice `L` and every sub join-semilattice `S ⊆ L` (closed under `⊔`),
   `|M(S)| ≤ |M(L)|`.
2. For `L = 2^n` (subsets of `Fin n`), `|J(2^n)| = n`, and for every `n ≥ 3` there exists a
   sub join-semilattice `S ⊆ 2^n` (containing `∅` and closed under `∪`) with
   `n * |J(S)| ≥ n * C(n, n / 2) + C(n, (n + 1) / 2 - 1)` (in particular, for odd `n ≥ 3`,
   `n * |J(S)| ≥ (n + 1) * C(n, n / 2)`, giving `|J(S)| ≥ C(n, ⌊n/2⌋) * (1 + 1 / n)`).
3. The parent `n = 3` example verbatim (`|J(L)| = 3 < 4 = |J(S)|`).

Conventions: an element `x ∈ T` is join-irreducible in a `⊔`-closed finset `T` with `⊥` when
`x ≠ ⊥` and `y ⊔ z = x` with `y, z ∈ T` forces `y = x ∨ z = x`. An element `x ∈ T` is
meet-irreducible in `T` when `T` contains some `y > x` and any `y, z ∈ T` strictly above `x`
admit a common lower bound `w ∈ T` strictly above `x` (equivalently `x ≠ ⊤_T` and
`y ⊓_T z = x → y = x ∨ z = x` when `T` is a finite lattice).

Not covered: the exact maximum of `|J(S)| - |J(L)|` over all sub join-semilattices `S ⊆ L`,
and non-trivial upper bounds on `|J(S)|` for `S ⊆ 2^n` (open in MO 107726).
-/

namespace OMA.S_mo_107726_c2

/-- The join-irreducible elements of a finset `T` inside a join-semilattice with bottom. -/
def joinIrred {α : Type*} [DecidableEq α] [SemilatticeSup α] [OrderBot α]
    (T : Finset α) : Finset α :=
  T.filter fun x => x ≠ ⊥ ∧ ∀ y ∈ T, ∀ z ∈ T, y ⊔ z = x → y = x ∨ z = x

/-- The meet-irreducible elements of a finset `T` inside a partial order: elements that are not
maximal in `T` and cannot be written as the meet (in `T`) of two strictly larger elements of `T`. -/
noncomputable def meetIrred {α : Type*} [DecidableEq α] [PartialOrder α]
    (T : Finset α) : Finset α := by
  classical
  exact T.filter fun x => (∃ y ∈ T, x < y) ∧
    ∀ y ∈ T, ∀ z ∈ T, x < y → x < z → ∃ w ∈ T, x < w ∧ w ≤ y ∧ w ≤ z

/-- The Boolean lattice `2^3`, as all subsets of `Fin 3`. -/
def L : Finset (Finset (Fin 3)) := Finset.univ

/-- `S`: the Boolean lattice `2^3` with the atom `{0}` removed. -/
def S : Finset (Finset (Fin 3)) := L.erase {0}

/-- The join-irreducible elements of a union-closed family `T` of subsets of `Fin 3`. -/
def J (T : Finset (Finset (Fin 3))) : Finset (Finset (Fin 3)) :=
  T.filter fun x => x ≠ ∅ ∧ ∀ y ∈ T, ∀ z ∈ T, y ∪ z = x → y = x ∨ z = x

theorem main :
    (∀ (α : Type) [Lattice α] [Fintype α] [DecidableEq α] (T : Finset α),
      (∀ y ∈ T, ∀ z ∈ T, y ⊔ z ∈ T) →
      (meetIrred T).card ≤ (meetIrred (Finset.univ : Finset α)).card) ∧
    (∀ n : ℕ, (joinIrred (Finset.univ : Finset (Finset (Fin n)))).card = n) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ T : Finset (Finset (Fin n)),
        ∅ ∈ T ∧ (∀ y ∈ T, ∀ z ∈ T, y ∪ z ∈ T) ∧
        n * (joinIrred T).card ≥ n * n.choose (n / 2) + n.choose ((n + 1) / 2 - 1)) ∧
    (∅ ∈ S ∧ (∀ y ∈ S, ∀ z ∈ S, y ∪ z ∈ S) ∧ (J L).card = 3 ∧ (J S).card = 4 ∧
      (J L).card < (J S).card) := by
  sorry

end OMA.S_mo_107726_c2
