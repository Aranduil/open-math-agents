import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction R1 of GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R3.H2.
-- Splits off three proved infinite classes of trees, leaving H4 strictly narrower:
--   H1: Trees admitting a nontrivial alpha-labeled fiber decomposition (generalized
--       Stanton-Zarnke / Koh-Rogers-Tan product lift via strong induction; subsumes all
--       uniform k-coronas, generalized combs, and caterpillar products).
--   H2: Generalized Bahls-Lake-Wertheim + Panpa-Poomsa-ard spiders S(1^a, k^(2r+1-c), (k+1)^c, L^1)
--       for all k >= 1, c <= 2r+1, a >= 0, L >= 0 (subsumes all S(1^a, 2^b, 3^c) and all
--       S(1^a, k^b, (k+1)^c) of either parity of b + c, plus one extra leg of arbitrary length L).
--   H3: Trees admitting a perfect matching (Broersma-Hoede 1999 parity lift via strong induction;
--       restores the unmatched hypothesis omitted from the parent step H4.R3.H2).
--   H4: Remaining open inductive step, strictly narrower than H4.R3.H2 by excluding H1, H2, H3
--       while retaining the non-caterpillar and four-leg spider exclusions (all S(1^a, 2^b, 3^c)
--       spiders are already subsumed by H2 at k = 2).

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1

open SimpleGraph Finset Function
open Fintype (card)

/-- Step H1: Trees admitting a nontrivial alpha-labeled fiber factor are graceful via strong
induction on the number of vertices. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ (W U : Type) (_ : Fintype W) (_ : Fintype U) (H : SimpleGraph U) (r : V → W) (c : V → U)
      (h : U → ℕ) (l : ℕ), 2 ≤ card U ∧ Bijective (fun v => (r v, c v)) ∧
      Injective h ∧ (∀ u, h u < card U) ∧
      (∀ u v, H.Adj u v → (h u ≤ l ∧ l < h v) ∨ (h v ≤ l ∧ l < h u)) ∧
      (∀ d ∈ Icc 1 (card U - 1), ∃ u v, H.Adj u v ∧ Nat.dist (h u) (h v) = d) ∧
      (∀ x y, r x = r y → (T.Adj x y ↔ H.Adj (c x) (c y))) ∧
      (∀ x y, T.Adj x y → r x ≠ r y → c x = c y)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → card W < card V → ∃ g : W → ℕ, Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- Step H2: Generalized Bahls-Lake-Wertheim spiders `S(1^a, k^(2r+1-c), (k+1)^c, L^1)` are
graceful for all `k ≥ 1`, `c ≤ 2r+1`, `a ≥ 0`, `L ≥ 0`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ (k r c a L : ℕ) (φ : V → ℕ), 1 ≤ k ∧ c ≤ 2 * r + 1 ∧ Injective φ ∧
      (∀ v, φ v ≤ a + (2 * r + 1) * k + c + L) ∧
      (∀ p ≤ a + (2 * r + 1) * k + c + L, ∃ v, φ v = p) ∧
      let d := 2 * r + 1; let q := a + d * k + c
      let E := fun x y : ℕ =>
        (x = 0 ∧ ((1 ≤ y ∧ y ≤ a + d) ∨ (1 ≤ L ∧ y = q + 1))) ∨
        (a < x ∧ x + d ≤ q ∧ y = x + d) ∨ (q < x ∧ x < q + L ∧ y = x + 1)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- Step H3: Trees admitting a perfect matching are graceful via strong induction (restoring the
unmatched hypothesis omitted in the parent step H4.R3.H2). -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ P : V → V, Involutive P ∧ ∀ x, T.Adj x (P x)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → card W < card V → ∃ g : W → ℕ, Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

/-- Step H4: Remaining open inductive step, strictly narrower than H4.R3.H2. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧ T.Adj a a' ∧ T.Adj b b' ∧
      T.Adj c c' ∧ a'≠v ∧ b'≠v ∧ c'≠v ∧ a≠b ∧ a≠c ∧ b≠c) →
    ¬(∃ (a b c d : ℕ) (φ : V → ℕ),
      (b=0 ∨ d+1=2*c ∨ d=2*c+1 ∨ (Odd b ∧ (d=2*c ∨ d=2*c+2 ∨ d+3=2*c))) ∧ Injective φ ∧
      (∀ v, φ v ≤ a+2*b+3*c+4*d) ∧ (∀ p ≤ a+2*b+3*c+4*d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x=0 ∧ 1≤y ∧ y≤a+b+c+d) ∨ (a<x ∧ x≤a+b+c+d ∧ y=x+b+c+d) ∨
        (a+2*b+c+d<x ∧ x≤a+2*b+2*c+2*d ∧ y=x+c+d) ∨ (a+2*b+3*c+2*d<x ∧ x≤a+2*b+3*c+3*d ∧ y=x+d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬(∃ (W U : Type) (_ : Fintype W) (_ : Fintype U) (H : SimpleGraph U) (r : V → W) (c : V → U)
      (h : U → ℕ) (l : ℕ), 2≤card U ∧ Bijective (fun v => (r v, c v)) ∧ Injective h ∧
      (∀ u, h u < card U) ∧ (∀ u v, H.Adj u v → (h u≤l ∧ l<h v) ∨ (h v≤l ∧ l<h u)) ∧
      (∀ d ∈ Icc 1 (card U-1), ∃ u v, H.Adj u v ∧ Nat.dist (h u) (h v) = d) ∧
      (∀ x y, r x=r y → (T.Adj x y ↔ H.Adj (c x) (c y))) ∧ (∀ x y, T.Adj x y → r x≠r y → c x=c y)) →
    ¬(∃ (k r c a L : ℕ) (φ : V → ℕ), 1≤k ∧ c≤2*r+1 ∧ Injective φ ∧
      (∀ v, φ v ≤ a+(2*r+1)*k+c+L) ∧ (∀ p ≤ a+(2*r+1)*k+c+L, ∃ v, φ v = p) ∧
      let d := 2*r+1; let q := a+d*k+c
      let E := fun x y : ℕ => (x=0 ∧ ((1≤y ∧ y≤a+d) ∨ (1≤L ∧ y=q+1))) ∨
        (a<x ∧ x+d≤q ∧ y=x+d) ∨ (q<x ∧ x<q+L ∧ y=x+1)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
    ¬(∃ P : V → V, Involutive P ∧ ∀ x, T.Adj x (P x)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → card W < card V → ∃ g : W → ℕ, Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
      ∀ d ∈ Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Injective f ∧ (∀ v, f v ≤ m) ∧ ∀ d ∈ Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3.H2 := by
  intro h₁ h₂ h₃ h₄ V _ _ T _ hT hsp _ hnot4 ih
  by_cases ha : ∃ (W U : Type) (_ : Fintype W) (_ : Fintype U) (H : SimpleGraph U) (r : V → W) (c : V → U)
      (h : U → ℕ) (l : ℕ), 2 ≤ card U ∧ Bijective (fun v => (r v, c v)) ∧
      Injective h ∧ (∀ u, h u < card U) ∧
      (∀ u v, H.Adj u v → (h u ≤ l ∧ l < h v) ∨ (h v ≤ l ∧ l < h u)) ∧
      (∀ d ∈ Icc 1 (card U - 1), ∃ u v, H.Adj u v ∧ Nat.dist (h u) (h v) = d) ∧
      (∀ x y, r x = r y → (T.Adj x y ↔ H.Adj (c x) (c y))) ∧ (∀ x y, T.Adj x y → r x ≠ r y → c x = c y)
  · exact h₁ T hT ha ih
  · by_cases hb : ∃ (k r c a L : ℕ) (φ : V → ℕ), 1 ≤ k ∧ c ≤ 2 * r + 1 ∧ Injective φ ∧
      (∀ v, φ v ≤ a + (2 * r + 1) * k + c + L) ∧ (∀ p ≤ a + (2 * r + 1) * k + c + L, ∃ v, φ v = p) ∧
      let d := 2 * r + 1; let q := a + d * k + c
      let E := fun x y : ℕ => (x = 0 ∧ ((1 ≤ y ∧ y ≤ a + d) ∨ (1 ≤ L ∧ y = q + 1))) ∨
        (a < x ∧ x + d ≤ q ∧ y = x + d) ∨ (q < x ∧ x < q + L ∧ y = x + 1)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
    · exact h₂ T hT hb
    · by_cases hm : ∃ P : V → V, Involutive P ∧ ∀ x, T.Adj x (P x)
      · exact h₃ T hT hm ih
      · exact h₄ T hT hsp hnot4 ha hb hm ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1
