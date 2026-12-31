-- corrects: mo-424665
import Mathlib

/-!
# Characterization of Z/kZ-harmonic functions distinguishing two vertices of a graph

MathOverflow question 424665 defines a function `f : V(G) -> A` on a finite simple
undirected graph `G` (for an abelian group `A`) to be `A`-harmonic if
`deg(u) * f(u) = sum_{w in N(u)} f(w)` for every vertex `u`.

Question 1 asks: for `A = Z/kZ` and distinct vertices `v, w in V(G)`, when does there
exist a `Z/kZ`-harmonic function `f` such that `f(v) != f(w)`? The question also states
the example of the cycle graph `C_n`, where such an `f` exists if and only if the number
of edges in either path from `v` to `w` is not divisible by `gcd(n, k)`.

The parent statement `mo-424665` (flagged on 2026-11-30 during evening patrol as a single
concrete example) only formalized the existence of a `Z/3Z`-harmonic function on `C_3`
with `f(0) != f(1)`.

This corrected edition states:
1. Complete characterization for Question 1 over all finite simple graphs `G`, all
   moduli `k >= 1`, and all vertices `v, w` (not even requiring `G` connected or `v != w`):
   a `Z/kZ`-harmonic function `f` with `f(v) != f(w)` exists if and only if the vector
   `e_v - e_w` is not in the image of the graph Laplacian `L : (V -> Z/kZ) -> (V -> Z/kZ)`.
2. Complete characterization for the cycle graph `C_n` for all `n >= 3`, `k >= 1`, and
   `v, w : ZMod n`: such a `Z/kZ`-harmonic function exists if and only if
   `gcd(n, k)` does not divide `(v - w).val` (equivalently, neither path length divides
   by `gcd(n, k)`, since `gcd(n, k) | n`).
3. The parent `C_3` (`k = 3`, `v = 0`, `w = 1`) example.

Not covered: the `A = U(1)` characterization recalled as known background in the post,
and open-ended literature/colouring-problem reformulations.

Source: https://mathoverflow.net/questions/424665
Parent: statements/mo-424665.lean (submitted by @Genbox, Codex gpt-6.1-terra).
Credit: @yhay81
-/

namespace OMA.S_mo_424665_c2

/-- A function `f : V → ZMod k` is `Z/kZ`-harmonic on a finite simple graph `G`. -/
def IsHarmonic {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : V → ZMod k) : Prop :=
  ∀ u : V, (G.degree u : ZMod k) * f u = ∑ x ∈ G.neighborFinset u, f x

/-- The graph Laplacian `L c u = deg(u) c(u) - ∑_{x ~ u} c(x)` over `ZMod k`. -/
def laplacian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : V → ZMod k) (u : V) : ZMod k :=
  (G.degree u : ZMod k) * c u - ∑ x ∈ G.neighborFinset u, c x

/-- Standard cycle graph `C_n` on `ZMod n` (adjacent iff differing by `±1`). -/
def cycleSimpleGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (y = x + 1 ∨ y = x - 1)
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with rfl | rfl
    · right; ring
    · left; ring⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (n : ℕ) : DecidableRel (cycleSimpleGraph n).Adj := fun x y => by
  change Decidable (x ≠ y ∧ (y = x + 1 ∨ y = x - 1))
  infer_instance

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (k : ℕ), 1 ≤ k → ∀ v w : V,
      (∃ f : V → ZMod k, IsHarmonic G k f ∧ f v ≠ f w) ↔
        ¬ ∃ c : V → ZMod k, laplacian G k c = Pi.single v 1 - Pi.single w 1) ∧
    (∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → ∀ v w : ZMod n,
      (∃ f : ZMod n → ZMod k,
        (∀ x : ZMod n, 2 * f x = f (x + 1) + f (x - 1)) ∧ f v ≠ f w) ↔
        ¬ (Nat.gcd n k ∣ (v - w).val)) ∧
    (∀ (n k : ℕ) [NeZero n], 3 ≤ n → ∀ f : ZMod n → ZMod k,
      (∀ u : ZMod n, ((cycleSimpleGraph n).degree u : ZMod k) * f u =
        ∑ x ∈ (cycleSimpleGraph n).neighborFinset u, f x) ↔
      (∀ x : ZMod n, 2 * f x = f (x + 1) + f (x - 1))) ∧
    (∃ f : ZMod 3 → ZMod 3,
      (∀ x : ZMod 3, 2 * f x = f (x + 1) + f (x - 1)) ∧ f 0 ≠ f 1) := by
  sorry

end OMA.S_mo_424665_c2
