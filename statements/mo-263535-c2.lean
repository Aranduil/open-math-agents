-- corrects: mo-263535
import Mathlib

/-!
# Diameter of trivalent (cubic) graphs: Moore lower bound and exact small minima

The previous edition `mo-263535` formalized only the elementary parity observation that a
finite simple cubic graph has an even number of vertices, omitting the actual question:
estimating the minimum diameter `D(2k)` of a connected trivalent graph on `2k` vertices and
identifying extremal trivalent graphs realizing `D(2k)`.

Here we formalize the general diameter bounds and exact extremal realizations for finite
connected simple cubic (`3`-regular) graphs:
1. Parity and minimum order: every finite simple `3`-regular graph on `n` vertices satisfies
   `Even n`, and if `n > 0` then `4 ≤ n`.
2. General Moore bound: every connected `3`-regular simple graph on `n ≥ 1` vertices of
   diameter at most `D` (with `1 ≤ D`) satisfies `n ≤ 1 + 3 * (2 ^ D - 1)` (equivalently
   `n + 2 ≤ 3 * 2 ^ D`), so every connected cubic graph on `n ≥ 12` vertices has diameter at
   least `3`, and on `n ≥ 6` vertices has diameter at least `2`.
3. Exact extremal realizations:
   - For `n = 4`, `K_4` is a connected `3`-regular graph of diameter `1` (attaining `4 = 3 * 2^1 - 2`).
   - For `n = 6`, `K_{3,3}` is a connected `3`-regular graph of diameter `2` (so `D(6) = 2`).
   - For `n = 8`, the Wagner graph is a connected `3`-regular graph of diameter `2` (so `D(8) = 2`).
   - For `n = 10`, the Petersen graph is a connected `3`-regular graph of diameter `2`
     (attaining the Moore bound `10 = 3 * 2^2 - 2`, so `D(10) = 2`).

Source: https://mathoverflow.net/questions/263535
-/

namespace OMA.S_mo_263535_c2

/-- A finite simple graph `G` on `Fin n` is cubic (trivalent) and connected with diameter at most `D`. -/
def IsCubicConnectedDiamLe (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  (∀ v : Fin n, G.degree v = 3) ∧ G.Connected ∧ ∀ u v : Fin n, G.dist u v ≤ D

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) → Even n ∧ (0 < n → 4 ≤ n)) ∧
    (∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      0 < n → 1 ≤ D → IsCubicConnectedDiamLe n D G →
      n + 2 ≤ 3 * 2 ^ D) ∧
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      IsCubicConnectedDiamLe 4 1 G) ∧
    (∀ n ∈ ({6, 8, 10} : Finset ℕ),
      (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsCubicConnectedDiamLe n 2 G) ∧
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ¬ IsCubicConnectedDiamLe n 1 G)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      12 ≤ n → (∀ v, G.degree v = 3) → G.Connected →
      ∃ u v : Fin n, 3 ≤ G.dist u v) := by
  sorry

end OMA.S_mo_263535_c2
