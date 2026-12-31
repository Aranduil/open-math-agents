import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Credit: @sanchan

/-!
Robust Theorem E. The geometric decomposition follows steps 1–6 of the
Erdős 99 appendix cited in the stop-loss note. The interfaces use directed
unit edges. A relates parallel opposite sides traversed in the same direction.
F records the centres of the corresponding four-cycles, without multiplicity.
A track contains both orientations, including for an isolated unit edge.

The only use of diametral pairs is to control the outer walk plus face excess.
The selection estimate has no diametral graph in its statement. In particular
it can be approached independently of the extremal pair argument.
-/

namespace OMA.R_Erdos99_erdos_99_R2_H2_R1_H2_R1

open EuclideanGeometry MeasureTheory
open scoped Classical

/-- Planar face inventory. The exceptional faces have count g and total
excess σ over four sides. L counts outer sides with multiplicity. -/
def H1 : Prop :=
  ∀ X : Finset ℝ²,
    let E := (X ×ˢ X).filter fun p => dist p.1 p.2 = 1
    let A := fun e f : ℝ² × ℝ² =>
      e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ dist e.1 f.1 = 1 ∧ dist e.2 f.2 = 1
    let F := fun t : Finset (ℝ² × ℝ²) =>
      ((t ×ˢ t).filter fun p => A p.1 p.2).image fun p => midpoint ℝ p.1.1 p.2.2
    let B := Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))
    let b := (X.filter fun x => x ∈ B).card
    let m := (E.image fun p => s(p.1, p.2)).card
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c) →
    ¬ Collinear ℝ (X : Set ℝ²) →
    (∀ x ∈ X, x ∉ B → ∀ v : ℝ², v ≠ 0 →
      ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) v) →
    (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected →
    (∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      Disjoint (segment ℝ e.1 e.2) (segment ℝ f.1 f.2)) →
    (b : ℝ) ≤ Real.pi * Metric.diam (X : Set ℝ²) ∧
    ∃ g σ L : ℕ, g ≤ σ ∧ b ≤ L ∧
      (F E).card + g + X.card = m + 1 ∧
      2 * m = 4 * (F E).card + 4 * g + σ + L

/-- Opposite-side chains and their intersection graph. The first equality
counts components by subtracting two links for each four-cycle. -/
def H2 : Prop :=
  ∀ X : Finset ℝ²,
    let E := (X ×ˢ X).filter fun p => dist p.1 p.2 = 1
    let A := fun e f : ℝ² × ℝ² =>
      e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ dist e.1 f.1 = 1 ∧ dist e.2 f.2 = 1
    let F := fun t : Finset (ℝ² × ℝ²) =>
      ((t ×ˢ t).filter fun p => A p.1 p.2).image fun p => midpoint ℝ p.1.1 p.2.2
    let R := fun e f : ℝ² × ℝ² => e = f.swap ∨ e ∈ E ∧ f ∈ E ∧ A e f
    let T := E.image fun e => E.filter (Relation.EqvGen R e)
    let C := fun t u => t ≠ u ∧ (F t ∩ F u).Nonempty
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c) →
    T.card + 2 * (F E).card = (E.image fun p => s(p.1, p.2)).card ∧
    (∀ z ∈ F E, ∃ t ∈ T, ∃ u ∈ T, t ≠ u ∧ z ∈ F t ∧ z ∈ F u) ∧
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (F t ∩ F u).card ≤ 1) ∧
    (∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, C t u → C t v → ¬ C u v)

/-- Charging and confinement for long tracks, after the face budget has
been established. J is the family of long tracks. Only centres, and not
the entire rhombi, are required to lie in the thin annulus. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ X : Finset ℝ², N ≤ X.card →
    let D := Metric.diam (X : Set ℝ²)
    let E := (X ×ˢ X).filter fun p => dist p.1 p.2 = 1
    let A := fun e f : ℝ² × ℝ² =>
      e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ dist e.1 f.1 = 1 ∧ dist e.2 f.2 = 1
    let F := fun t : Finset (ℝ² × ℝ²) =>
      ((t ×ˢ t).filter fun p => A p.1 p.2).image fun p => midpoint ℝ p.1.1 p.2.2
    let R := fun e f : ℝ² × ℝ² => e = f.swap ∨ e ∈ E ∧ f ∈ E ∧ A e f
    let T := E.image fun e => E.filter (Relation.EqvGen R e)
    let J := T.filter fun t => D / 10000 ≤ ((F t).card : ℝ)
    let B := Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))
    let b := (X.filter fun x => x ∈ B).card
    let m := (E.image fun p => s(p.1, p.2)).card
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c) →
    Real.pi / (2 * Real.sqrt 3) * D ^ 2 ≤ X.card + 19 * D →
    ¬ Collinear ℝ (X : Set ℝ²) →
    (∀ x ∈ X, x ∉ B → ∀ v : ℝ², v ≠ 0 →
      ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) v) →
    (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected →
    ∀ g σ L : ℕ, g ≤ σ → b ≤ L → L + σ ≤ 2 * b →
    (F E).card + g + X.card = m + 1 →
    2 * m = 4 * (F E).card + 4 * g + σ + L →
    (b : ℝ) ≤ Real.pi * D → (T.card : ℝ) ≤ 3 * Real.pi * D →
    0.897 * D ^ 2 ≤ ((F E).card : ℝ) →
    ∃ S ⊆ J, ∃ o : ℝ²,
      ((J \ S).card : ℝ) ≤ 3 / 5 * (Real.pi * D - S.card) + 0.003 * D ∧
      ∀ t ∈ S, ((F t).card : ℝ) ≤ 0.501 * D ∧
        ∀ z ∈ F t, 0.432 * D ≤ dist z o ∧ dist z o ≤ 0.501 * D

/-- Local packing of four-cycles. One can take the open rhombi as W.
There is no density, hull, diameter or connectivity assumption here. -/
def H4 : Prop :=
  ∀ X : Finset ℝ²,
    let E := (X ×ˢ X).filter fun p => dist p.1 p.2 = 1
    let A := fun e f : ℝ² × ℝ² =>
      e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ dist e.1 f.1 = 1 ∧ dist e.2 f.2 = 1
    let F := fun t : Finset (ℝ² × ℝ²) =>
      ((t ×ˢ t).filter fun p => A p.1 p.2).image fun p => midpoint ℝ p.1.1 p.2.2
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) →
    (¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c) →
    ∃ W : ℝ² → Set ℝ², (F E : Set ℝ²).PairwiseDisjoint W ∧
      ∀ z ∈ F E, MeasurableSet (W z) ∧ W z ⊆ Metric.closedBall z 1 ∧
        Real.sqrt 3 / 2 ≤ volume.real (W z)

section Helpers
noncomputable section

private def edges (X : Finset ℝ²) :=
  (X ×ˢ X).filter fun p => dist p.1 p.2 = 1

private abbrev opposite (e f : ℝ² × ℝ²) : Prop :=
  e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ dist e.1 f.1 = 1 ∧ dist e.2 f.2 = 1

private def centres (t : Finset (ℝ² × ℝ²)) :=
  ((t ×ˢ t).filter fun p => opposite p.1 p.2).image fun p => midpoint ℝ p.1.1 p.2.2

private def tracks (E : Finset (ℝ² × ℝ²)) :=
  E.image fun e => E.filter (Relation.EqvGen
    (fun a b : ℝ² × ℝ² => a = b.swap ∨ a ∈ E ∧ b ∈ E ∧ opposite a b) e)

private def vertices (X : Finset ℝ²) :=
  X.filter fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))

private def diamPairs (X : Finset ℝ²) :=
  (X ×ˢ X).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (X : Set ℝ²)

private def pairs (E : Finset (ℝ² × ℝ²)) :=
  E.image fun z => s(z.1, z.2)


/- A diametral endpoint is extreme even in the ball about the other
endpoint. Restrict the ball to the convex hull before counting. -/
private lemma endpoint {X : Finset ℝ²} {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : dist x y = Metric.diam (X : Set ℝ²)) : x ∈ vertices X := by
  have hs : convexHull ℝ (X : Set ℝ²) ⊆
      Metric.closedBall y (Metric.diam (X : Set ℝ²)) := by
    refine convexHull_min ?_ (convex_closedBall ..)
    intro z hz
    exact Metric.mem_closedBall.mpr
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hz hy)
  refine Finset.mem_filter.mpr ⟨hx, ?_⟩
  apply inter_extremePoints_subset_extremePoints_of_subset hs
  refine ⟨subset_convexHull ℝ _ hx, ?_⟩
  rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  exact Metric.mem_sphere.mpr hxy

private lemma two_orientations (X : Finset ℝ²) :
    (diamPairs X).card = 2 * (pairs (diamPairs X)).card := by
  let f := fun p : ℝ² × ℝ² => s(p.1, p.2)
  have fiber : ∀ z ∈ (diamPairs X).image f,
      ((diamPairs X).filter fun p => f p = z).card = 2 := by
    intro z hz
    obtain ⟨⟨x, y⟩, h, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm, hne, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    have hxy : x ≠ y := hne
    have h' : (y, x) ∈ diamPairs X :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hxy.symm,
        (dist_comm y x).trans hd⟩
    have he : ((diamPairs X).filter fun p => f p = f (x, y)) =
        {(x, y), (y, x)} := by
      ext p
      have hor : f p = f (x, y) ↔ p = (x, y) ∨ p = (y, x) :=
        Sym2.mk_eq_mk_iff (p := p) (q := (x, y))
      rw [Finset.mem_filter, hor, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun hp => hp.2
      · rintro (rfl | rfl)
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨h', Or.inr rfl⟩
    rw [he, Finset.card_pair_eq_two_iff]
    exact fun hpair => hxy (congrArg Prod.fst hpair)
  calc
    _ = ∑ z ∈ (diamPairs X).image f, ((diamPairs X).filter fun p => f p = z).card :=
      Finset.card_eq_sum_card_image f _
    _ = ∑ _z ∈ (diamPairs X).image f, 2 := Finset.sum_congr rfl fiber
    _ = _ := by simp [pairs, f, mul_comm]

private lemma hull_bound (X : Finset ℝ²) (hD : 0 < Metric.diam (X : Set ℝ²)) :
    (pairs (diamPairs X)).card ≤ (vertices X).card := by
  let V := vertices X
  let D := Metric.diam (X : Set ℝ²)
  have hv : V ⊆ X := Finset.filter_subset _ _
  have hs : diamPairs X ⊆ (V ×ˢ V).filter (fun z => dist z.1 z.2 = D) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hm, _, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨endpoint hx hy hd, endpoint hy hx ((dist_comm y x).trans hd)⟩, hd⟩
  have hh := OMA.R_Erdos99_erdos_99_R2.hopf_pannwitz_aux D hD V.card V rfl
    (fun _ hx _ hy => Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hv hx) (hv hy))
  have h := (Finset.card_le_card hs).trans hh
  rw [two_orientations] at h
  change (pairs (diamPairs X)).card ≤ V.card
  omega

private lemma diameter_large {X : Finset ℝ²} (hn : 200000000 ≤ X.card)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) :
    10000 ≤ Metric.diam (X : Set ℝ²) := by
  have hne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hp := OMA.R_Erdos99_erdos_99_R2.disk_packing_lower_bound X hne hsep
  have hnr : (200000000 : ℝ) ≤ X.card := by exact_mod_cast hn
  have hpi : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hlo := mul_le_mul hpi hnr (by norm_num) Real.pi_pos.le
  by_contra! h
  have h0 : 0 ≤ Metric.diam (X : Set ℝ²) := Metric.diam_nonneg
  have hs := mul_le_mul_of_nonneg_right h.le h0
  linarith only [hp, hlo, h, hs]

/- Euler and the two counts of sides. The second inequality bounds
the number of non-quadrilateral faces even if all of them are pentagons. -/
private lemma face_budget {n m t b q g σ L τ : ℕ}
    (hrow : 2 * n ≤ m + t + 2) (ht : t ≤ b)
    (hg : g ≤ σ) (hL : b ≤ L)
    (he : q + g + n = m + 1) (hf : 2 * m = 4 * q + 4 * g + σ + L)
    (hc : τ + 2 * q = m) :
    L + σ ≤ 2 * b ∧ n ≤ q + 2 * b + 1 ∧ τ ≤ 3 * b := by
  have hid : 2 * m + L + σ + 4 = 4 * n := by omega
  have hcost : L + σ ≤ 2 * t := by omega
  have hports : 2 * τ = L + σ + 4 * g := by omega
  have hex : g ≤ b := by omega
  omega

private lemma scaled_budget {n b q τ : ℕ} {D : ℝ}
    (hD : 10000 ≤ D) (hb : (b : ℝ) ≤ Real.pi * D)
    (hd : Real.pi / (2 * Real.sqrt 3) * D ^ 2 ≤ (n : ℝ) + 19 * D)
    (hq : n ≤ q + 2 * b + 1) (ht : τ ≤ 3 * b) :
    (τ : ℝ) ≤ 3 * Real.pi * D ∧ 0.897 * D ^ 2 ≤ (q : ℝ) := by
  have htr : (τ : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast ht
  have hqr : (n : ℝ) ≤ (q : ℝ) + 2 * (b : ℝ) + 1 := by exact_mod_cast hq
  have h0 : 0 ≤ D := by linarith
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le h0
  have hc := mul_le_mul_of_nonneg_right
    OMA.R_Erdos99_erdos_99_R2_H2_R1.nine_tenths_le_pi_div (sq_nonneg D)
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hD h0]


/- A form of Mantel's argument that counts labels rather than edges.
Take a vertex of maximum degree d. Its neighbours are independent.
The other r - d vertices therefore cover every label, and each accounts
for at most d labels because distinct vertices meet at most once. -/
private def meetAt {α β : Type} [DecidableEq β] (F : α → Finset β) (a b : α) :=
  a ≠ b ∧ (F a ∩ F b).Nonempty

private lemma mantel {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (F : α → Finset β) (Q : Finset β)
    (cover : ∀ z ∈ Q, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ z ∈ F a ∧ z ∈ F b)
    (simple : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (F a ∩ F b).card ≤ 1)
    (free : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      meetAt F a b → meetAt F a c → ¬ meetAt F b c) :
    (Q.card : ℝ) ≤ (U.card : ℝ) ^ 2 / 4 := by
  by_cases hQ : Q.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hQ
    obtain ⟨a₀, ha₀, _⟩ := cover z₀ hz₀
    let N := fun a => U.filter (meetAt F a)
    let I := fun a => (N a).biUnion fun b => F a ∩ F b
    obtain ⟨v, hv, hmax⟩ :=
      Finset.exists_max_image U (fun a => (N a).card) ⟨a₀, ha₀⟩
    have hI : ∀ a ∈ U, (I a).card ≤ (N v).card := by
      intro a ha
      calc
        _ ≤ ∑ b ∈ N a, (F a ∩ F b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ N a, 1 := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨hbu, hab⟩ := Finset.mem_filter.mp hb
          exact simple a ha b hbu hab.1
        _ = (N a).card := by simp
        _ ≤ _ := hmax a ha
    have sub : Q ⊆ (U \ N v).biUnion I := by
      intro z hz
      obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := cover z hz
      have ab : meetAt F a b := ⟨hab, z, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩
      have ba : meetAt F b a := ⟨hab.symm, z, Finset.mem_inter.mpr ⟨hzb, hza⟩⟩
      by_cases h : a ∈ N v
      · have h' : b ∉ N v := fun k =>
          free v hv a ha b hb (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2 ab
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, h'⟩,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ba⟩,
            Finset.mem_inter.mpr ⟨hzb, hza⟩⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, h⟩,
          Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ab⟩,
            Finset.mem_inter.mpr ⟨hza, hzb⟩⟩⟩
    have count : Q.card ≤ (U \ N v).card * (N v).card := by
      calc
        _ ≤ _ := Finset.card_le_card sub
        _ ≤ ∑ a ∈ U \ N v, (I a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ U \ N v, (N v).card :=
          Finset.sum_le_sum fun a ha => hI a (Finset.mem_sdiff.mp ha).1
        _ = _ := by simp
    have split : ((U \ N v).card : ℝ) + (N v).card = U.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (show N v ⊆ U from Finset.filter_subset _ _)
    have cr : (Q.card : ℝ) ≤ ((U \ N v).card : ℝ) * (N v).card := by exact_mod_cast count
    rw [← split]
    nlinarith only [cr, sq_nonneg (((U \ N v).card : ℝ) - (N v).card)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma union_bound {α β : Type} [DecidableEq β] (U : Finset α) (F : α → Finset β)
    (r : ℝ) (h : ∀ a ∈ U, ((F a).card : ℝ) ≤ r) :
    ((U.biUnion F).card : ℝ) ≤ U.card * r := by
  calc
    _ ≤ ∑ a ∈ U, ((F a).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := U) (t := F))
    _ ≤ ∑ _a ∈ U, r := Finset.sum_le_sum h
    _ = _ := by simp

/- The centres lie between radii 0.432 D and 0.501 D. Allow a full
unit on each side to pass from centres to measurable regions. -/
private lemma annular_bound (Q : Finset ℝ²) (o : ℝ²) (D : ℝ) (hD : 10000 ≤ D)
    (W : ℝ² → Set ℝ²) (disj : (Q : Set ℝ²).PairwiseDisjoint W)
    (tiles : ∀ z ∈ Q, MeasurableSet (W z) ∧ W z ⊆ Metric.closedBall z 1 ∧
      Real.sqrt 3 / 2 ≤ volume.real (W z))
    (loc : ∀ z ∈ Q, 0.432 * D ≤ dist z o ∧ dist z o ≤ 0.501 * D) :
    (Q.card : ℝ) ≤ 0.235 * D ^ 2 := by
  let r := 0.4319 * D
  let R := 0.5011 * D
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hR : r ≤ R := by dsimp [r, R]; linarith
  have sub : Metric.ball o r ⊆ Metric.closedBall o R :=
    fun _ hx => Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans hR)
  have incl : (⋃ z ∈ Q, W z) ⊆ Metric.closedBall o R \ Metric.ball o r := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
    have hx1 := Metric.mem_closedBall.mp ((tiles z hz).2.1 hxz)
    obtain ⟨hl, hu⟩ := loc z hz
    constructor
    · apply Metric.mem_closedBall.mpr
      dsimp [R]
      linarith [dist_triangle x z o]
    · intro h
      have h' := Metric.mem_ball.mp h
      dsimp [r] at h'
      linarith [dist_triangle z x o, dist_comm z x]
  have hfin : ∀ z ∈ Q, volume (W z) ≠ ⊤ := fun z hz =>
    measure_ne_top_of_subset (tiles z hz).2.1 measure_closedBall_lt_top.ne
  have harea : (Q.card : ℝ) * (Real.sqrt 3 / 2) ≤ R ^ 2 * Real.pi - r ^ 2 * Real.pi := by
    calc
      _ = ∑ _z ∈ Q, Real.sqrt 3 / 2 := by simp
      _ ≤ ∑ z ∈ Q, volume.real (W z) := Finset.sum_le_sum fun z hz => (tiles z hz).2.2
      _ = volume.real (⋃ z ∈ Q, W z) :=
        (measureReal_biUnion_finset disj (fun z hz => (tiles z hz).1) hfin).symm
      _ ≤ volume.real (Metric.closedBall o R \ Metric.ball o r) :=
        measureReal_mono incl (measure_ne_top_of_subset Set.sdiff_subset measure_closedBall_lt_top.ne)
      _ = _ := by
        rw [measureReal_sdiff sub measurableSet_ball measure_closedBall_lt_top.ne,
          measureReal_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
          EuclideanSpace.volume_ball_fin_two]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
          ENNReal.toReal_ofReal (hr.trans hR), ENNReal.toReal_ofReal Real.pi_pos.le]
  have hs : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlo := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ (Q.card : ℝ) from Nat.cast_nonneg _)
  have hup := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (sq_nonneg D)
  dsimp [r, R] at harea
  linarith only [harea, hlo, hup, sq_nonneg D]


/- Truncate the selected count at 0.47 D. The annulus estimate pays for
all selected centres beyond that point as well. This keeps the linear
coefficient in the square expansion strictly larger than the cost per
selected track. -/
private lemma leading_term {D P : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ P) (hc : P ≤ 0.47 * D) :
    (3 / 5 * (Real.pi * D - P)) ^ 2 / 4 + 0.501 * D * P ≤
      9 * Real.pi ^ 2 / 100 * D ^ 2 := by
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hD
  have h : 0.09 * P + 0.501 * D ≤ 0.18 * (Real.pi * D) := by linarith
  linarith only [mul_le_mul_of_nonneg_right h hp]

private lemma gap :
    9 * Real.pi ^ 2 / 100 ≤ 0.889 ∧
    9 * Real.pi ^ 2 / 100 < Real.pi / (2 * Real.sqrt 3) := by
  have h : 9 * Real.pi ^ 2 / 100 ≤ 0.889 := by
    have hs := mul_le_mul Real.pi_lt_d4.le Real.pi_lt_d4.le Real.pi_pos.le (by norm_num)
    linarith only [hs]
  exact ⟨h, by linarith [OMA.R_Erdos99_erdos_99_R2_H2_R1.nine_tenths_le_pi_div]⟩

private lemma final_count {D P U Y Z q : ℝ} (hD : 0 < D) (hp : 0 ≤ P) (hu : 0 ≤ U)
    (charge : U ≤ 3 / 5 * (Real.pi * D - P) + 0.003 * D)
    (linear : Y ≤ P * (0.501 * D)) (area : Y ≤ 0.235 * D ^ 2)
    (short : Z ≤ 0.001 * D ^ 2) (count : q ≤ Z + Y + U ^ 2 / 4)
    (dense : 0.897 * D ^ 2 ≤ q) : False := by
  let p := min P (0.47 * D)
  have hp0 : 0 ≤ p := le_min hp (by positivity)
  have hpc : p ≤ 0.47 * D := min_le_right _ _
  have hY : Y ≤ 0.501 * D * p := by
    rcases le_total P (0.47 * D) with h | h
    · dsimp [p]
      rw [min_eq_left h, mul_comm (0.501 * D)]
      exact linear
    · dsimp [p]
      rw [min_eq_right h]
      linarith only [area, sq_nonneg D]
  let u := 3 / 5 * (Real.pi * D - p)
  have hu' : U ≤ u + 0.003 * D := by
    have h : p ≤ P := min_le_left _ _
    dsimp [u]
    linarith only [h, charge]
  have hu2 : U ≤ 2 * D := by
    linarith only [charge, hp, hD, mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hD.le]
  have hsq : U ^ 2 / 4 ≤ u ^ 2 / 4 + 0.003 * D ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hu' hu,
      mul_le_mul_of_nonneg_right hu2 hD.le, sq_nonneg (U - u)]
  have htop : u ^ 2 / 4 + 0.501 * D * p ≤ 9 * Real.pi ^ 2 / 100 * D ^ 2 :=
    leading_term hD.le hp0 hpc
  linarith only [hY, hsq, htop, short, count, dense, sq_pos_of_pos hD,
    mul_le_mul_of_nonneg_right gap.1 (sq_nonneg D)]

/- All the counting after selection is independent of the way the
opposite-side equivalence classes were constructed. -/
private lemma count_tracks {α : Type} [DecidableEq α]
    (T : Finset α) (F : α → Finset ℝ²) (Q : Finset ℝ²)
    (D : ℝ) (hD : 10000 ≤ D) (hT : (T.card : ℝ) ≤ 3 * Real.pi * D)
    (hq : 0.897 * D ^ 2 ≤ (Q.card : ℝ))
    (cover : ∀ z ∈ Q, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ z ∈ F a ∧ z ∈ F b)
    (simple : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (F a ∩ F b).card ≤ 1)
    (free : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
      meetAt F a b → meetAt F a c → ¬ meetAt F b c)
    (W : ℝ² → Set ℝ²) (hd : (Q : Set ℝ²).PairwiseDisjoint W)
    (hw : ∀ z ∈ Q, MeasurableSet (W z) ∧ W z ⊆ Metric.closedBall z 1 ∧
      Real.sqrt 3 / 2 ≤ volume.real (W z))
    (S : Finset α) (o : ℝ²)
    (charge : (((T.filter fun a => D / 10000 ≤ ((F a).card : ℝ)) \ S).card : ℝ)
      ≤ 3 / 5 * (Real.pi * D - S.card) + 0.003 * D)
    (sel : ∀ a ∈ S, ((F a).card : ℝ) ≤ 0.501 * D ∧
      ∀ z ∈ F a, 0.432 * D ≤ dist z o ∧ dist z o ≤ 0.501 * D) : False := by
  let J := T.filter fun a => D / 10000 ≤ ((F a).card : ℝ)
  let U := J \ S
  let Z := (T \ J).biUnion F
  let Y := Q ∩ S.biUnion F
  let B := Q \ (Z ∪ Y)
  have h0 : 0 < D := by linarith
  have hU : U ⊆ T := Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
  have hshort : (Z.card : ℝ) ≤ 0.001 * D ^ 2 := by
    have hcut : ∀ a ∈ T \ J, ((F a).card : ℝ) ≤ D / 10000 := by
      intro a ha
      obtain ⟨hat, hn⟩ := Finset.mem_sdiff.mp ha
      exact le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hat, h⟩)
    have hcard : ((T \ J).card : ℝ) ≤ T.card := by
      exact_mod_cast Finset.card_le_card (show T \ J ⊆ T from Finset.sdiff_subset)
    have hten : ((T \ J).card : ℝ) ≤ 10 * D := by
      linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le h0.le]
    refine (union_bound (T \ J) F _ hcut).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hten h0.le]
  have hlinear : (Y.card : ℝ) ≤ S.card * (0.501 * D) := by
    have hsub : Y ⊆ S.biUnion F := Finset.inter_subset_right
    have hle : (Y.card : ℝ) ≤ (S.biUnion F).card := by exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (union_bound S F _ fun a ha => (sel a ha).1)
  have harea : (Y.card : ℝ) ≤ 0.235 * D ^ 2 := by
    have hy : Y ⊆ Q := Finset.inter_subset_left
    refine annular_bound Y o D hD W (fun _ ha _ hb h => hd (hy ha) (hy hb) h)
      (fun z hz => hw z (hy hz)) ?_
    intro z hz
    obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2
    exact (sel a ha).2 z hza
  have hres : ∀ z ∈ B, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ z ∈ F a ∧ z ∈ F b := by
    intro z hz
    obtain ⟨hzq, hn⟩ := Finset.mem_sdiff.mp hz
    have keep : ∀ a ∈ T, z ∈ F a → a ∈ U := by
      intro a ha hza
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · by_contra h
        exact hn (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_sdiff.mpr ⟨ha, h⟩, hza⟩)))
      · intro h
        exact hn (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨hzq, Finset.mem_biUnion.mpr ⟨a, h, hza⟩⟩)))
    obtain ⟨a, ha, b, hb, hab, hza, hzb⟩ := cover z hzq
    exact ⟨a, keep a ha hza, b, keep b hb hzb, hab, hza, hzb⟩
  have hB := mantel U F B hres
    (fun a ha b hb => simple a (hU ha) b (hU hb))
    (fun a ha b hb c hc => free a (hU ha) b (hU hb) c (hU hc))
  have hs : Q ⊆ (Z ∪ Y) ∪ B := by
    intro z hz
    by_cases h : z ∈ Z ∪ Y
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
  have hsum : Q.card ≤ Z.card + Y.card + B.card :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Z Y) _))
  have hr : (Q.card : ℝ) ≤ (Z.card : ℝ) + Y.card + B.card := by exact_mod_cast hsum
  exact final_count (P := S.card) (U := U.card) h0 (by positivity) (by positivity)
    charge hlinear harea hshort (by linarith only [hr, hB]) hq


private lemma planar_edges {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (htri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c) :
    ∀ e ∈ edges X, ∀ f ∈ edges X, e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      Disjoint (segment ℝ e.1 e.2) (segment ℝ f.1 f.2) := by
  intro e he f hf
  obtain ⟨hem, heu⟩ := Finset.mem_filter.mp he
  obtain ⟨hfm, hfu⟩ := Finset.mem_filter.mp hf
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hem
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hfm
  exact OMA.R_Erdos99_erdos_99_R2.unit_segments_disjoint X hsep htri ha hb hc hd heu hfu

end
end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos99_erdos_99_R2_H2_R1.H2 := by
  intro faces chains selection packing
  obtain ⟨N, selectTracks⟩ := selection
  refine ⟨max N 200000000, ?_⟩
  intro X hn hsep htri hdens hcol hfan hconn hrow
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hD := diameter_large hn₂ hsep
  have hDpos : 0 < Metric.diam (X : Set ℝ²) := by linarith only [hD]
  have ht := hull_bound X hDpos
  obtain ⟨hb, g, σ, L, hg, hL, he, hf⟩ :=
    faces X hsep htri hcol hfan hconn (planar_edges hsep htri)
  obtain ⟨hc, cover, simple, free⟩ := chains X hsep htri
  obtain ⟨hcost, hq, hτ⟩ := face_budget hrow ht hg hL he hf hc
  obtain ⟨hT, hQ⟩ := scaled_budget hD hb hdens hq hτ
  obtain ⟨S, _, o, charge, sel⟩ :=
    selectTracks X hn₁ hsep htri hdens hcol hfan hconn g σ L hg hL hcost he hf hb hT hQ
  obtain ⟨W, hd, hw⟩ := packing X hsep htri
  exact count_tracks (tracks (edges X)) centres (centres (edges X))
    (Metric.diam (X : Set ℝ²)) hD hT hQ cover simple free W hd hw S o charge sel

end OMA.R_Erdos99_erdos_99_R2_H2_R1_H2_R1
