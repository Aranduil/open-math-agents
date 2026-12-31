-- corrects: arxiv-1907.03194
import Mathlib

/-!
# Graph decompositions in projective geometries

Source: https://arxiv.org/abs/1907.03194
Authors: Marco Buratti, Anamari Nakić, and Alfred Wassermann
Credit: @yhay81 (correcting `arxiv-1907.03194`, originally submitted by @marcusbuffett).

## What changed relative to `arxiv-1907.03194`

The parent statement was flagged in `content/open_review.json` (2026-12-13) because it dropped
the connectedness hypothesis from Conjecture 9.2 (`\label{conj}`), of which Conjecture 10.2
(`\label{subconj}`) is presented as a specialization; the parent was refuted by the disconnected
graph `C_3 + C_4` on `[3]_2 = 7` vertices (`q = 2, v = 4, i = 2/2 = 1`).

This corrected edition preserves all definitions (`qInteger`, `setDifferenceCount`,
`edgeDifferenceCount`, `SamePoint`, `IsSingerSet`) verbatim from `arxiv-1907.03194` and adds
the connectedness hypothesis `Connected adj`.

Remark: even with connectedness imposed, the conjecture is false. For `K = ZMod 2`, `q = 2`,
`v = 4`, `i = 2`, the complement graph `K_7 - (C_3 + C_4)` is a connected 4-regular graph of
order `[3]_2 = 7` (diameter 2). Every `(15, 7, 3)` difference set in `ZMod 15` is a shift of
`D_0 = {0, 1, 2, 4, 5, 8, 10}` or `-D_0`, and an exhaustive check over the `35 * 3 = 105`
decompositions of `D_0` shows that `C_3 + C_4` has no graceful labeling in `D_0`, hence
`K_7 - (C_3 + C_4)` admits no graceful Singer labeling (refuting both Conjecture 9.2 and
Conjecture 10.2).
-/

namespace OMA.S_arxiv_1907_03194_c2

/-- The projective number `[v]_q = 1 + q + ⋯ + q^(v-1)`. -/
def qInteger (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => 1 + q * qInteger q v

def setDifferenceCount {m : ℕ} (D : Finset (ZMod m)) (δ : ZMod m) : ℕ :=
  ((D.product D).filter fun p => p.1 - p.2 = δ).card

def edgeDifferenceCount {k m : ℕ} (adj : Fin k → Fin k → Bool)
    (f : Fin k → ZMod m) (δ : ZMod m) : ℕ :=
  ((Finset.univ.product Finset.univ).filter
    fun p : Fin k × Fin k => adj p.1 p.2 = true ∧ f p.1 - f p.2 = δ).card

/-- Connectedness of the graph given by its Boolean adjacency matrix. -/
def Connected {k : ℕ} (adj : Fin k → Fin k → Bool) : Prop :=
  ∀ u w : Fin k, Relation.ReflTransGen (fun x y => adj x y = true) u w

/-- Representatives of one projective point differ by a nonzero scalar. -/
def SamePoint {K : Type} [Field K] {v : ℕ} (x y : Fin v → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ x = c • y

def IsSingerSet (K : Type) [Field K] [Fintype K] (v : ℕ)
    (q : ℕ) (D : Finset (ZMod (qInteger q v))) : Prop :=
  let m := qInteger q v
  D.card = qInteger q (v - 1) ∧
  (∀ δ : ZMod m, δ ≠ 0 → setDifferenceCount D δ = qInteger q (v - 2)) ∧
  ∃ (T : (Fin v → K) ≃ₗ[K] (Fin v → K)) (x : Fin v → K)
      (h : (Fin v → K) →ₗ[K] K),
    x ≠ 0 ∧ h ≠ 0 ∧ SamePoint ((T : (Fin v → K) → Fin v → K)^[m] x) x ∧
    (∀ y : Fin v → K, y ≠ 0 →
      ∃! a : ZMod m, SamePoint ((T : (Fin v → K) → Fin v → K)^[a.val] x) y) ∧
    ∀ a : ZMod m, a ∈ D ↔ h ((T : (Fin v → K) → Fin v → K)^[a.val] x) = 0

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (q v i : ℕ),
      Fintype.card K = q →
      let k := qInteger q (v - 1)
      1 ≤ i → i ≤ qInteger q (v - 2) →
      ∀ adj : Fin k → Fin k → Bool,
        (∀ u, adj u u = false) →
        (∀ u w, adj u w = adj w u) →
        Connected adj →
        (∀ u, (Finset.univ.filter fun w => adj u w = true).card = q * i) →
        ∃ (D : Finset (ZMod (qInteger q v))) (f : Fin k → ZMod (qInteger q v)),
          IsSingerSet K v q D ∧ Function.Injective f ∧ (∀ u, f u ∈ D) ∧
          ∀ δ : ZMod (qInteger q v), δ ≠ 0 → edgeDifferenceCount adj f δ = i := by
  sorry

end OMA.S_arxiv_1907_03194_c2
