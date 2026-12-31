import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Lone-Edge `H(n) = 19` Elimination of `147 ≤ n ≤ 155` and Sharpened `n - 89 ≤ |C|` Cover Bound

Strengthens `...H2.R1.H1.R1.H2` (`106 ≤ n ≤ 155`, lone-edge `K_4`-free `Erdos151.H n = 19`) in two ways:

1. **Unconditional elimination of all 9 top orders `147 ≤ n ≤ 155`**:
   Using a self-contained elementary proof of `e(G) ≥ 5n - 10α(G)` for triangle-free graphs
   (`10 * |S| ≤ total G S + 20 * k`) together with a one-step `rest_total` degree-deficit bump at
   `(k = 9, n = 26)` (`102 → 104`) and the even-degree-sum (`W + 2`) sharpening of `@Brian-Otten`'s
   `RamseyWeight151` (PR #378027), we verify `R(3, 20) ≤ 147` (`20 ≤ Erdos151.H n` for all `n ≥ 147`),
   immediately refuting `Erdos151.H n = 19` on `147 ≤ n ≤ 155`.

2. **Tightened lone-edge vertex-cover lower bound `n - 89 ≤ C.card` (+43 vertices)**:
   For any lone-edge vertex cover `C`, every triangle-free subset `U ⊆ Cᶜ` contains no lone edges of `G`,
   so `Uᶜ` is a clique transversal of `G` (`|U| ≤ 18`). Transferring the isolated-vertex zero-charge
   refinement `4 * m + T(v) ≤ (H + 1)^2 = 400` of `@Brian-Otten`'s `FirstCharge`/`SecondCharge`
   local-triangle method + KNS `(31, 23)` to `G[Cᶜ]` forces `n - C.card ≤ 89`, tightening
   `n - 132 ≤ C.card` to `n - 89 ≤ C.card` across all surviving orders `106 ≤ n ≤ 146`.

Mathematical credits:
- `RamseyWeight151` certificate architecture and `LocalTriangle` (`FirstCharge`/`SecondCharge`)
  method adapted from `@Brian-Otten` (PR #378027).
- Upstream reduction framework and KNS/lone-edge invariants from `@Exten298`, `@volcase`, and `@hkalodner`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

section

namespace RamseyWeight151Sharp

open Finset SimpleGraph

private def slot (t n : ℕ) := t >>> (32 * n)
private def lb (t n : ℕ) := (slot t n / 65536) % 65536
private def mulA (t n : ℕ) := (slot t n / 256) % 256
private def mulB (t n : ℕ) := slot t n % 256

private def verify (k r t s u : ℕ) : Bool :=
  decide (0 < s) && decide (lb u 0 = 0) &&
  (List.range (r + k + 1)).all fun n =>
    decide (lb u n % 2 = 0) &&
    (decide (n < s) || decide (mulA u n = 0)) &&
    ((decide (n < s) && decide (lb u n + 20 * k ≤ 10 * n)) ||
      (List.range (k + 1)).all fun d =>
        decide (n ≤ d) || decide (r + d < n) ||
          decide (mulA u n * lb u n + mulB u n * (n * d) <
            mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1))))

private lemma verify_spec {k r t s u n : ℕ} (h : verify k r t s u = true)
    (hn : n < r + k + 1) :
    lb u n % 2 = 0 ∧
    (n < s ∨ mulA u n = 0) ∧
    ((n < s ∧ lb u n + 20 * k ≤ 10 * n) ∨
      ∀ d, d < k + 1 → d < n → n ≤ r + d →
        mulA u n * lb u n + mulB u n * (n * d) <
          mulA u n * (n * d + 2) + mulB u n * (2 * d * d + lb t (n - d - 1))) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨heven, left⟩, right⟩ := h.2 n hn
  refine ⟨heven, left, ?_⟩
  rcases right with hlin | hlp
  · exact Or.inl hlin
  · refine Or.inr fun d hd hd' hr => ?_
    exact (hlp d hd).resolve_left (not_or.mpr ⟨not_le.mpr hd', not_lt.mpr hr⟩)

private lemma verified_bound {V : Type} (A : Finset V) (d : V → ℕ)
    (k r t s u n W : ℕ) (check : verify k r t s u = true)
    (hn : A.card = n) (hw : (∑ x ∈ A, d x) = W) (hWev : Even W)
    (h5n10 : 10 * n ≤ W + 20 * k)
    (hd : ∀ x ∈ A, d x < k + 1 ∧ d x < n ∧ n ≤ r + d x)
    (havg : (∑ x ∈ A, (2 * d x * d x + lb t (n - d x - 1))) ≤ n * W) :
    n < s ∧ lb u n ≤ W := by
  by_cases hp : n = 0
  · rw [hp]
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
    exact ⟨check.1.1, by rw [check.1.2]; exact Nat.zero_le _⟩
  have he : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := he
  have hi := hd x hx
  obtain ⟨heven, left, right⟩ := verify_spec check (show n < r + k + 1 by omega)
  rcases right with ⟨hns, hlin⟩ | hlp
  · exact ⟨hns, by omega⟩
  · have each (v : V) (hv : v ∈ A) :=
      hlp (d v) (hd v hv).1 (hd v hv).2.1 (hd v hv).2.2
    have hsum := Finset.sum_lt_sum_of_nonempty (show A.Nonempty from ⟨x, hx⟩) each
    rw [sum_add_distrib] at havg
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hw, hn] at hsum
    have hstrict : mulA u n * lb u n < mulA u n * (W + 2) := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
      linarith only [hsum, Nat.mul_le_mul_left (mulB u n) havg]
    have hlt2 : lb u n < W + 2 := lt_of_mul_lt_mul_left hstrict (Nat.zero_le _)
    obtain ⟨qW, hqW⟩ := hWev
    refine ⟨left.resolve_right ?_, by omega⟩
    intro ha
    simp [ha] at hstrict

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

private def Avoid (k : ℕ) : Prop :=
  ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card < k

private def deg (x : V) := (S.filter (G.Adj x)).card

private def total := ∑ x ∈ S, deg G S x

private def rest (x : V) := S.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)

omit [DecidableEq V] in
private lemma deg_sum (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  simp only [deg, ← sum_filter, sum_const, smul_eq_mul, mul_one]

private lemma total_even : Even (total G S) := by
  classical
  have hcard : total G S = ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card := by
    simp only [total, deg_sum, card_filter, sum_product]
  rw [hcard]
  clear hcard
  suffices h : ∃ k, ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card = k + k from h
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨k, hk⟩ := ih
      let cross := s.filter (G.Adj a)
      have hsplit : ((insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2)).card =
          ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card + cross.card + cross.card := by
        have h1 : (insert a s ×ˢ insert a s).filter (fun p => G.Adj p.1 p.2) =
            (s ×ˢ s).filter (fun p => G.Adj p.1 p.2) ∪
              (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          ext ⟨x, y⟩
          simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image, cross, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
            · exact (G.loopless.irrefl _ hxy).elim
            · exact Or.inr (Or.inl ⟨y, ⟨hy, hxy⟩, rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨x, ⟨hx, hxy.symm⟩, rfl, rfl⟩)
            · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
          · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩)
            · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
            · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
            · exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hab.symm⟩
        have hd1 : Disjoint (cross.image (fun b => (a, b))) (cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨b1, hb1, he1⟩ := mem_image.mp h1
          obtain ⟨b2, hb2, he2⟩ := mem_image.mp h2
          have : b2 = a := (Prod.mk.inj he2).1.trans (Prod.mk.inj he1).1.symm
          exact ha (this ▸ (mem_filter.mp hb2).1)
        have hd2 : Disjoint ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2))
            (cross.image (fun b => (a, b)) ∪ cross.image (fun b => (b, a))) := by
          rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
          obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp h1).1
          rcases mem_union.mp h2 with h2 | h2
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).1 ▸ hx)
          · obtain ⟨b, _, he⟩ := mem_image.mp h2; exact ha ((Prod.mk.inj he).2 ▸ hy)
        rw [h1, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        omega
      refine ⟨k + cross.card, ?_⟩
      rw [hsplit, hk]; omega

omit [DecidableEq V] in
private lemma degree_lt {k : ℕ} (tri : G.CliqueFree 3) (avo : Avoid G S k) (x : V) :
    deg G S x < k := by
  apply avo _ (filter_subset _ _)
  exact (G.isIndepSet_neighborSet_of_triangleFree tri x).mono
    (fun _ h => (mem_filter.mp h).2)

private lemma rest_size (x : V) (hx : x ∈ S) :
    (rest G S x).card + deg G S x + 1 = S.card := by
  have h : rest G S x = (S.filter (fun y => ¬ G.Adj x y)).erase x := by
    ext y; simp [rest, and_left_comm]
  have hmem : x ∈ S.filter (fun y => ¬ G.Adj x y) := by simp [hx]
  have he := card_erase_add_one hmem
  have ht := card_filter_add_card_filter_not (s := S) (G.Adj x)
  rw [h, deg]; omega

private lemma rest_avoid {k : ℕ} (avo : Avoid G S (k + 1)) (x : V) (hx : x ∈ S) :
    Avoid G (rest G S x) k := by
  intro I hI hi
  have hmem (y : V) (hy : y ∈ I) : y ∈ S ∧ y ≠ x ∧ ¬ G.Adj x y := mem_filter.mp (hI hy)
  have hxI : x ∉ I := fun h => (hmem x h).2.1 rfl
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with hyx | hyi <;> rcases mem_insert.mp hz with hzx | hzi
    · exact (hne (hyx.trans hzx.symm)).elim
    · rw [hyx]; exact (hmem _ hzi).2.2
    · rw [hzx]; exact fun h => (hmem _ hyi).2.2 h.symm
    · exact hi hyi hzi hne
  have h := avo (insert x I) (insert_subset hx (fun _ hy => (hmem _ hy).1)) hind
  rw [card_insert_of_notMem hxI] at h; omega

private lemma rest_total (tri : G.CliqueFree 3) (x : V) :
    total G (rest G S x) +
      2 * (∑ y ∈ S, if G.Adj x y then deg G S y else 0) = total G S := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  let p := fun y => y ≠ x ∧ ¬ G.Adj x y
  have bsym (z y : V) : b z y = b y z := by simp only [b, G.adj_comm z y]
  have point (y z : V) :
      (if p y then (if p z then b y z else 0) else 0) +
      (if G.Adj x y then b y z else 0) + (if G.Adj x z then b z y else 0) = b y z := by
    rw [bsym z y]
    by_cases h : G.Adj y z
    · have hind : ¬ (G.Adj x y ∧ G.Adj x z) := fun h' =>
        (G.isIndepSet_neighborSet_of_triangleFree tri x) h'.1 h'.2 h.ne h
      by_cases hxy : G.Adj x y
      · have hxz : ¬ G.Adj x z := fun hz => hind ⟨hxy, hz⟩
        simp [p, hxy, hxz]
      by_cases hxz : G.Adj x z
      · simp [p, hxy, hxz]
      have hx : y ≠ x := fun hy => hxz (hy ▸ h)
      have hx' : z ≠ x := fun hz => hxy (hz ▸ h.symm)
      simp [p, hx, hx', hxy, hxz]
    simp [b, h]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have swap : (∑ y ∈ S, ∑ z ∈ S, if G.Adj x z then b z y else 0) =
      (∑ y ∈ S, ∑ z ∈ S, if G.Adj x y then b y z else 0) := sum_comm
  simp only [sum_add_distrib, swap, sum_ite_irrel, sum_const_zero, add_assoc, ← two_mul] at summed
  simp only [total, rest, deg_sum, sum_filter]
  exact summed

private lemma sum_rest_total (tri : G.CliqueFree 3) :
    (∑ x ∈ S, (2 * deg G S x * deg G S x + total G (rest G S x))) = S.card * total G S := by
  have hs := sum_congr (s₁ := S) rfl fun x _ => rest_total G S tri x
  have hz : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then deg G S y else 0) =
      ∑ y ∈ S, deg G S y * deg G S y := by
    have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
        (if G.Adj y x then 1 else 0) * deg G S y := by
      by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
    rw [sum_comm]
    simp only [hcond, ← sum_mul, ← deg_sum]
  simp only [sum_add_distrib, ← mul_sum, hz, sum_const, smul_eq_mul] at hs
  rw [sum_add_distrib, add_comm]
  simp only [mul_assoc, ← mul_sum]
  exact hs

/- Self-contained proof of e(G) ≥ 5n - 10α(G) (10 * |S| ≤ total G S + 20 * k) -/

private def cnbhd (I : Finset V) : Finset V :=
  S.filter (fun y => y ∈ I ∨ ∃ x ∈ I, G.Adj x y)

private lemma cnbhd_subset (I : Finset V) : cnbhd G S I ⊆ S := filter_subset _ _

private lemma subset_cnbhd {I : Finset V} (hIS : I ⊆ S) : I ⊆ cnbhd G S I :=
  fun _ hy => mem_filter.mpr ⟨hIS hy, Or.inl hy⟩

private lemma avoid_sdiff_cnbhd {I : Finset V} {k : ℕ}
    (hIS : I ⊆ S) (hI : G.IsIndepSet (I : Set V)) (avo : Avoid G S (k + 1)) :
    I.card ≤ k ∧ Avoid G (S \ cnbhd G S I) (k + 1 - I.card) := by
  have hIk : I.card < k + 1 := avo I hIS hI
  refine ⟨by omega, fun J hJ hJind => ?_⟩
  have hJS : J ⊆ S := fun y hy => (mem_sdiff.mp (hJ hy)).1
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro y hyI hyJ
    exact (mem_sdiff.mp (hJ hyJ)).2 (subset_cnbhd G S hIS hyI)
  have hunion : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [coe_union, Set.mem_union, mem_coe] at ha hb
    rcases ha with haI | haJ <;> rcases hb with hbI | hbJ
    · exact hI haI hbI hab hadj
    · exact (mem_sdiff.mp (hJ hbJ)).2 (mem_filter.mpr ⟨hJS hbJ, Or.inr ⟨a, haI, hadj⟩⟩)
    · exact (mem_sdiff.mp (hJ haJ)).2 (mem_filter.mpr ⟨hJS haJ, Or.inr ⟨b, hbI, hadj.symm⟩⟩)
    · exact hJind haJ hbJ hab hadj
  have hlt := avo (I ∪ J) (union_subset hIS hJS) hunion
  rw [card_union_of_disjoint hdisj] at hlt
  omega

private lemma total_sdiff_eq {X : Finset V} (hXS : X ⊆ S) :
    total G (S \ X) + 2 * (∑ x ∈ X, deg G S x) = total G S + total G X := by
  let b := fun y z => if G.Adj y z then (1 : ℕ) else 0
  have bsym (y z : V) : b y z = b z y := by simp only [b, G.adj_comm y z]
  have point (y z : V) :
      (if y ∉ X then (if z ∉ X then b y z else 0) else 0) +
      (if y ∈ X then b y z else 0) + (if z ∈ X then b z y else 0) =
      b y z + (if y ∈ X then (if z ∈ X then b y z else 0) else 0) := by
    rw [bsym z y]
    by_cases hy : y ∈ X <;> by_cases hz : z ∈ X <;> simp [hy, hz]
  have summed := sum_congr (s₁ := S) rfl fun y _ => sum_congr (s₁ := S) rfl fun z _ => point y z
  have h1 : (∑ y ∈ S, ∑ z ∈ S, if y ∉ X then (if z ∉ X then b y z else 0) else 0) = total G (S \ X) := by
    have hsdiff : S \ X = S.filter (fun y => y ∉ X) := by ext y; simp
    simp only [total, deg_sum, hsdiff, sum_filter, b, sum_ite_irrel, sum_const_zero]
  have h2 : (∑ y ∈ S, ∑ z ∈ S, if y ∈ X then b y z else 0) = ∑ x ∈ X, deg G S x := by
    have hfilt : S.filter (fun y => y ∈ X) = X := by ext y; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hXS h, h⟩⟩
    conv_rhs => rw [← hfilt]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    simp only [deg_sum, b, sum_ite_irrel, sum_const_zero]
  have h3 : (∑ y ∈ S, ∑ z ∈ S, if z ∈ X then b z y else 0) = ∑ x ∈ X, deg G S x := by
    rw [sum_comm]; exact h2
  have h4 : (∑ y ∈ S, ∑ z ∈ S, if y ∈ X then (if z ∈ X then b y z else 0) else 0) = total G X := by
    have hfilt : S.filter (fun y => y ∈ X) = X := by ext y; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hXS h, h⟩⟩
    rw [total]; conv_rhs => rw [← hfilt]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ X
    · simp only [hy, ↓reduceIte, deg_sum, b]
      rw [← sum_filter, hfilt]
    · simp [hy]
  have h5 : (∑ y ∈ S, ∑ z ∈ S, b y z) = total G S := by simp only [total, deg_sum, b]
  simp only [sum_add_distrib] at summed
  rw [h1, h2, h3, h4, h5] at summed
  omega

omit [DecidableEq V] in
private lemma total_le_sum_deg {X : Finset V} (hXS : X ⊆ S) :
    total G X ≤ ∑ x ∈ X, deg G S x :=
  sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hXS)

omit [DecidableEq V] in
private lemma deg_le_of_subset {A B : Finset V} (x : V) (hAB : A ⊆ B) :
    deg G A x ≤ deg G B x :=
  card_le_card (filter_subset_filter _ hAB)

omit [DecidableRel G.Adj] in
private lemma not_adj_of_tri {a b c : V} (tri : G.CliqueFree 3)
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc => tri {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma card_insert_le_add {a : V} {s : Finset V} {n : ℕ}
    (h : s.card ≤ n) : (insert a s).card ≤ n + 1 :=
  (card_insert_le a s).trans (Nat.add_le_add_right h 1)

private lemma sum_toFinset_le_list_sum (f : V → ℕ) (l : List V) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [insert_eq_of_mem ha]; exact ih.trans (Nat.le_add_left _ _)
    · rw [sum_insert ha]; exact Nat.add_le_add_left ih (f a)

private lemma nodup_of_toFinset_card_eq {l : List V} (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · have ha' : a ∈ t.toFinset := List.mem_toFinset.mpr ha
      rw [insert_eq_of_mem ha'] at h
      have := List.toFinset_card_le t; omega
    · have ha' : a ∉ t.toFinset := by simpa using ha
      rw [card_insert_of_notMem ha'] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private lemma triple_swap23 (a b c : V) : ({a, b, c} : Finset V) = {a, c, b} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap12 (a b c : V) : ({a, b, c} : Finset V) = {b, a, c} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot1 (a b c : V) : ({a, b, c} : Finset V) = {c, a, b} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot2 (a b c : V) : ({a, b, c} : Finset V) = {b, c, a} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_dedup13 (a b : V) : ({a, b, a} : Finset V) = {a, b} := by
  ext t; simp only [mem_insert, mem_singleton]; tauto

private lemma mem_of_filter_eq3 {x t1 t2 t3 y : V}
    (h : S.filter (G.Adj x) = {t1, t2, t3}) (hy : y ∈ ({t1, t2, t3} : Finset V)) :
    y ∈ S ∧ G.Adj x y :=
  mem_filter.mp (h ▸ hy)

private lemma third_nbr_of_deg3 (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    {x y1 y2 : V} (hx : x ∈ S) (hy1 : y1 ∈ S) (hy2 : y2 ∈ S)
    (h12 : y1 ≠ y2) (hx1 : G.Adj x y1) (hx2 : G.Adj x y2) :
    ∃ y3 ∈ S, y3 ≠ y1 ∧ y3 ≠ y2 ∧ G.Adj x y3 ∧ S.filter (G.Adj x) = {y1, y2, y3} := by
  have h3 : (S.filter (G.Adj x)).card = 3 := hdeg3 x hx
  have hsub : ({y1, y2} : Finset V) ⊆ S.filter (G.Adj x) := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨hy1, hx1⟩
    · exact mem_filter.mpr ⟨hy2, hx2⟩
  have hlt : ({y1, y2} : Finset V).card < (S.filter (G.Adj x)).card := by
    rw [card_pair h12, h3]; omega
  obtain ⟨y3, hy3f, hy3not⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hy3not
  obtain ⟨hy3S, hx3⟩ := mem_filter.mp hy3f
  refine ⟨y3, hy3S, hy3not.1, hy3not.2, hx3, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hy1, hx1⟩
    · exact mem_filter.mpr ⟨hy2, hx2⟩
    · exact hy3f
  · rw [card_insert_of_notMem (by simp [h12, Ne.symm hy3not.1]), card_pair (Ne.symm hy3not.2), h3]

private lemma no_c4_of_kill3 (tri : G.CliqueFree 3)
    (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    (kill_3reg : ∀ I ⊆ S, I.Nonempty → G.IsIndepSet (I : Set V) →
      4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False)
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∈ S) (hv2 : v2 ∈ S)
    (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (h11 : G.Adj u1 v1) (h12 : G.Adj u1 v2) (h21 : G.Adj u2 v1) : ¬ G.Adj u2 v2 := by
  intro h22
  have hnot_v12 : ¬ G.Adj v1 v2 := not_adj_of_tri G tri h11 h12
  let I : Finset V := {v1, v2}
  have hIS : I ⊆ S := by
    intro z hz; simp only [I, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz <;> subst z <;> assumption
  have hIc : I.card = 2 := card_pair hv12
  have hIind : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy
    simp only [I, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnot_v12
    · exact fun h => hnot_v12 h.symm
    · exact (hxy rfl).elim
  obtain ⟨a3, _, _, _, _, hNv1⟩ := third_nbr_of_deg3 G S hdeg3 hv1 hu1 hu2 hu12 h11.symm h21.symm
  obtain ⟨b3, _, _, _, _, hNv2⟩ := third_nbr_of_deg3 G S hdeg3 hv2 hu1 hu2 hu12 h12.symm h22.symm
  let X := cnbhd G S I
  have hXsub : X ⊆ {v1, v2, u1, u2, a3, b3} := by
    intro x hx
    obtain ⟨hxS, hxI | ⟨w, hwI, hwx⟩⟩ := mem_filter.mp hx
    · simp only [I, mem_insert, mem_singleton] at hxI
      rcases hxI with h | h <;> simp [h]
    · simp only [I, mem_insert, mem_singleton] at hwI
      rcases hwI with hw | hw
      · rw [hw] at hwx
        have hmem : x ∈ S.filter (G.Adj v1) := mem_filter.mpr ⟨hxS, hwx⟩
        rw [hNv1] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwx
        have hmem : x ∈ S.filter (G.Adj v2) := mem_filter.mpr ⟨hxS, hwx⟩
        rw [hNv2] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
  have hXle6 : X.card ≤ 6 := (card_le_card hXsub).trans (by
    repeat apply card_insert_le_add
    exact (card_singleton _).le)
  have htot_le : total G X ≤ 3 * X.card := by
    calc total G X ≤ ∑ x ∈ X, deg G S x := total_le_sum_deg G S (cnbhd_subset G S I)
      _ = 3 * X.card := by rw [sum_congr rfl fun x hx => hdeg3 x (cnbhd_subset G S I hx), sum_const, smul_eq_mul, Nat.mul_comm]
  by_cases hX5 : X.card ≤ 5
  · dsimp only [X] at hX5 htot_le
    exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc]; omega)
  · have hX6 : X.card = 6 := by omega
    by_cases ht16 : total G X ≤ 16
    · dsimp only [X] at hX6 ht16
      exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc, hX6]; omega)
    · obtain ⟨qt, hqt⟩ := total_even G X
      have ht18 : total G X = 18 := by omega
      have hall_in : ∀ x ∈ X, S.filter (G.Adj x) ⊆ X := by
        intro x hx
        have hdx : deg G X x = 3 := by
          by_contra hne
          have hlt : deg G X x < 3 := lt_of_le_of_ne ((deg_le_of_subset G x (cnbhd_subset G S I)).trans (hdeg3 x (cnbhd_subset G S I hx)).le) hne
          have hsum_lt : total G X < ∑ _y ∈ X, 3 :=
            sum_lt_sum (fun y hy => (deg_le_of_subset G y (cnbhd_subset G S I)).trans (hdeg3 y (cnbhd_subset G S I hy)).le) ⟨x, hx, hlt⟩
          rw [sum_const, smul_eq_mul, hX6] at hsum_lt; omega
        have hsub' : X.filter (G.Adj x) ⊆ S.filter (G.Adj x) := filter_subset_filter _ (cnbhd_subset G S I)
        have heq' : X.filter (G.Adj x) = S.filter (G.Adj x) :=
          eq_of_subset_of_card_le hsub' (by change deg G S x ≤ deg G X x; rw [hdeg3 x (cnbhd_subset G S I hx), hdx])
        rw [← heq']; exact filter_subset _ _
      let I' := S.filter (G.Adj v1)
      have hI'S : I' ⊆ S := filter_subset _ _
      have hI'c : I'.card = 3 := hdeg3 v1 hv1
      have hI'ind : G.IsIndepSet (I' : Set V) :=
        (G.isIndepSet_neighborSet_of_triangleFree tri v1).mono fun _ h => (mem_filter.mp h).2
      have hI'X : I' ⊆ X := hall_in v1 (subset_cnbhd G S hIS (by simp [I]))
      have hX'sub : cnbhd G S I' ⊆ X := by
        intro y hy
        obtain ⟨hyS, hyI' | ⟨w, hwI', hwy⟩⟩ := mem_filter.mp hy
        · exact hI'X hyI'
        · exact hall_in w (hI'X hwI') (mem_filter.mpr ⟨hyS, hwy⟩)
      have hX'card : (cnbhd G S I').card ≤ 6 := (card_le_card hX'sub).trans hX6.le
      have htotX' : total G (cnbhd G S I') ≤ 3 * (cnbhd G S I').card := by
        calc total G (cnbhd G S I') ≤ ∑ x ∈ cnbhd G S I', deg G S x := total_le_sum_deg G S (cnbhd_subset G S I')
          _ = 3 * (cnbhd G S I').card := by
                rw [sum_congr rfl fun x hx => hdeg3 x (cnbhd_subset G S I' hx), sum_const, smul_eq_mul, Nat.mul_comm]
      exact kill_3reg I' hI'S (card_pos.mp (by omega)) hI'ind (by rw [hI'c]; omega)

private lemma no_c5_star_of_no_c4 (tri : G.CliqueFree 3)
    (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    (kill_3reg : ∀ I ⊆ S, I.Nonempty → G.IsIndepSet (I : Set V) →
      4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False)
    (no_c4 : ∀ {u1 u2 v1 v2 : V}, u1 ∈ S → u2 ∈ S → v1 ∈ S → v2 ∈ S →
      u1 ≠ u2 → v1 ≠ v2 → G.Adj u1 v1 → G.Adj u1 v2 → G.Adj u2 v1 → ¬ G.Adj u2 v2)
    {v0 v1 v2 v3 v4 x0 x3 : V}
    (hv0 : v0 ∈ S) (hv1 : v1 ∈ S) (hv2 : v2 ∈ S) (hv3 : v3 ∈ S) (hv4 : v4 ∈ S)
    (hx0 : x0 ∈ S) (hx3 : x3 ∈ S)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (ex0 : G.Adj v0 x0) (hx01 : x0 ≠ v1) (hx04 : x0 ≠ v4)
    (ex3 : G.Adj v3 x3) (hx32 : x3 ≠ v2) (hx34 : x3 ≠ v4) :
    ¬ G.Adj x0 x3 := by
  intro hstar
  have hv02 : v0 ≠ v2 := fun h => by subst h; exact not_adj_of_tri G tri e34.symm e40 e23.symm
  have hv13 : v1 ≠ v3 := fun h => by subst h; exact not_adj_of_tri G tri e40.symm e01 e34.symm
  have hv14 : v1 ≠ v4 := fun h => by subst h; exact not_adj_of_tri G tri e12.symm e23 e34.symm
  have hv24 : v2 ≠ v4 := fun h => by subst h; exact not_adj_of_tri G tri e01.symm e12 e40.symm
  have hv1x0 : v1 ≠ x0 := hx01.symm
  have hv3x0 : v3 ≠ x0 := fun h => by subst h; exact not_adj_of_tri G tri e34.symm e40 ex0.symm
  have hna13 : ¬ G.Adj v1 v3 := fun h => not_adj_of_tri G tri e12.symm e23 h
  have hna1x0 : ¬ G.Adj v1 x0 := fun h => not_adj_of_tri G tri e01 ex0 h
  have hna3x0' : ¬ G.Adj v3 x0 := fun h => not_adj_of_tri G tri ex3.symm hstar.symm h
  let I : Finset V := {v1, v3, x0}
  have hIS : I ⊆ S := by
    intro z hz; simp only [I, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz <;> subst z <;> assumption
  have hIc : I.card = 3 := by rw [card_insert_of_notMem (by simp [hv13, hv1x0]), card_pair hv3x0]
  have hIind : G.IsIndepSet (I : Set V) := by
    intro a ha b hb hab
    simp only [I, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hna13
    · exact hna1x0
    · exact fun h => hna13 h.symm
    · exact (hab rfl).elim
    · exact hna3x0'
    · exact fun h => hna1x0 h.symm
    · exact fun h => hna3x0' h.symm
    · exact (hab rfl).elim
  obtain ⟨x1, hx1S, hx10, hx12, ex1, hNv1⟩ := third_nbr_of_deg3 G S hdeg3 hv1 hv0 hv2 hv02 e01.symm e12
  have hv0x3 : v0 ≠ x3 := fun h => by subst h; exact not_adj_of_tri G tri e34 ex3 e40
  obtain ⟨y2, hy2S, hy20, hy2x3, ey2, hNx0⟩ := third_nbr_of_deg3 G S hdeg3 hx0 hv0 hx3 hv0x3 ex0.symm hstar
  have hNv3 : S.filter (G.Adj v3) = {v2, v4, x3} := by
    symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz | hz <;> subst z
      · exact mem_filter.mpr ⟨hv2, e23.symm⟩
      · exact mem_filter.mpr ⟨hv4, e34⟩
      · exact mem_filter.mpr ⟨hx3, ex3⟩
    · rw [card_insert_of_notMem (by simp [hv24, hx32.symm]), card_pair hx34.symm]
      exact (hdeg3 v3 hv3).le
  let X := cnbhd G S I
  have hXsub : X ⊆ {v0, v1, v2, v3, v4, x0, x1, x3, y2} := by
    intro z hz
    obtain ⟨hzS, hzI | ⟨w, hwI, hwz⟩⟩ := mem_filter.mp hz
    · simp only [I, mem_insert, mem_singleton] at hzI
      rcases hzI with h | h | h <;> simp [h]
    · simp only [I, mem_insert, mem_singleton] at hwI
      rcases hwI with hw | hw | hw
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj v1) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNv1] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj v3) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNv3] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj x0) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNx0] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
  have hXle9 : X.card ≤ 9 := (card_le_card hXsub).trans (by
    repeat apply card_insert_le_add
    exact (card_singleton _).le)
  by_cases hX8 : X.card ≤ 8
  · have htotX : total G X ≤ 3 * X.card := by
      calc total G X ≤ ∑ x ∈ X, deg G S x := total_le_sum_deg G S (cnbhd_subset G S I)
        _ = 3 * X.card := by rw [sum_congr rfl fun x hx => hdeg3 x (cnbhd_subset G S I hx), sum_const, smul_eq_mul, Nat.mul_comm]
    dsimp only [X] at hX8 htotX
    exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc]; omega)
  · have hX9 : X.card = 9 := by omega
    have hXeq : X = {v0, v1, v2, v3, v4, x0, x1, x3, y2} := by
      apply eq_of_subset_of_card_le hXsub
      have hle9' : ({v0, v1, v2, v3, v4, x0, x1, x3, y2} : Finset V).card ≤ 9 := by
        repeat apply card_insert_le_add
        exact (card_singleton _).le
      omega
    have hdeg_v4 : deg G X v4 ≤ 2 := by
      have hsub4 : X.filter (G.Adj v4) ⊆ {v0, v3} := by
        intro z hz
        obtain ⟨hzX, h4z⟩ := mem_filter.mp hz
        rw [hXeq] at hzX
        simp only [mem_insert, mem_singleton] at hzX ⊢
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · left; rfl
        · exact (not_adj_of_tri G tri e40.symm e01 h4z).elim
        · exact (not_adj_of_tri G tri e34 e23.symm h4z).elim
        · right; rfl
        · exact (G.loopless.irrefl _ h4z).elim
        · exact (not_adj_of_tri G tri e40.symm ex0 h4z).elim
        · exact (no_c4 hv4 hv1 hv0 hx1S hv14.symm hx10.symm e40 h4z e01.symm ex1).elim
        · exact (not_adj_of_tri G tri e34 ex3 h4z).elim
        · exact (no_c4 hv4 hx0 hv0 hy2S hx04.symm hy20.symm e40 h4z ex0.symm ey2).elim
      exact (card_le_card hsub4).trans ((card_insert_le _ _).trans (by simp))
    have hdeg_v2 : deg G X v2 ≤ 2 + (if G.Adj v2 y2 then 1 else 0) := by
      have hsub2 : X.filter (G.Adj v2) ⊆ {v1, v3} ∪ (if G.Adj v2 y2 then ({y2} : Finset V) else ∅) := by
        intro z hz
        obtain ⟨hzX, h2z⟩ := mem_filter.mp hz
        rw [hXeq] at hzX
        simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (not_adj_of_tri G tri e12 e01.symm h2z).elim
        · exact mem_union_left _ (by simp)
        · exact (G.loopless.irrefl _ h2z).elim
        · exact mem_union_left _ (by simp)
        · exact (not_adj_of_tri G tri e23.symm e34 h2z).elim
        · exact (no_c4 hv0 hv2 hv1 hx0 hv02 hx01.symm e01 ex0 e12.symm h2z).elim
        · exact (not_adj_of_tri G tri e12 ex1 h2z).elim
        · exact (not_adj_of_tri G tri e23.symm ex3 h2z).elim
        · exact mem_union_right _ (by simp [h2z])
      calc deg G X v2 ≤ ({v1, v3} ∪ (if G.Adj v2 y2 then ({y2} : Finset V) else ∅)).card := card_le_card hsub2
        _ ≤ ({v1, v3} : Finset V).card + (if G.Adj v2 y2 then ({y2} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ 2 + (if G.Adj v2 y2 then 1 else 0) := by
            have h2c : ({v1, v3} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
            split <;> simp <;> omega
    have hdeg_x1 : deg G X x1 ≤ 1 + (if G.Adj x1 x3 then 1 else 0) + (if G.Adj x1 y2 then 1 else 0) := by
      have hsub1 : X.filter (G.Adj x1) ⊆
          {v1} ∪ (if G.Adj x1 x3 then ({x3} : Finset V) else ∅) ∪ (if G.Adj x1 y2 then ({y2} : Finset V) else ∅) := by
        intro z hz
        obtain ⟨hzX, h1z⟩ := mem_filter.mp hz
        rw [hXeq] at hzX
        simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (not_adj_of_tri G tri ex1 e01.symm h1z).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact (not_adj_of_tri G tri ex1 e12 h1z).elim
        · exact (no_c4 hv1 hv3 hv2 hx1S hv13 hx12.symm e12 ex1 e23.symm h1z.symm).elim
        · exact (no_c4 hv4 hv1 hv0 hx1S hv14.symm hx10.symm e40 h1z.symm e01.symm ex1).elim
        · exact (no_c4 hv1 hx0 hv0 hx1S hx01.symm hx10.symm e01.symm ex1 ex0.symm h1z.symm).elim
        · exact (G.loopless.irrefl _ h1z).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [h1z]))
        · exact mem_union_right _ (by simp [h1z])
      calc deg G X x1 ≤ _ := card_le_card hsub1
        _ ≤ ({v1} ∪ (if G.Adj x1 x3 then ({x3} : Finset V) else ∅)).card +
              (if G.Adj x1 y2 then ({y2} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({v1} : Finset V).card + (if G.Adj x1 x3 then ({x3} : Finset V) else ∅).card +
              (if G.Adj x1 y2 then ({y2} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj x1 x3 then 1 else 0) + (if G.Adj x1 y2 then 1 else 0) := by
            split <;> split <;> simp
    have hdeg_x3 : deg G X x3 ≤ 2 + (if G.Adj x1 x3 then 1 else 0) := by
      have hsub3 : X.filter (G.Adj x3) ⊆ {v3, x0} ∪ (if G.Adj x1 x3 then ({x1} : Finset V) else ∅) := by
        intro z hz
        obtain ⟨hzX, h3z⟩ := mem_filter.mp hz
        rw [hXeq] at hzX
        simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (not_adj_of_tri G tri hstar ex0.symm h3z).elim
        · exact (no_c4 hv1 hv3 hv2 hx3 hv13 hx32.symm e12 h3z.symm e23.symm ex3).elim
        · exact (not_adj_of_tri G tri ex3 e23.symm h3z).elim
        · exact mem_union_left _ (by simp)
        · exact (not_adj_of_tri G tri ex3 e34 h3z).elim
        · exact mem_union_left _ (by simp)
        · exact mem_union_right _ (by simp [h3z.symm])
        · exact (G.loopless.irrefl _ h3z).elim
        · exact (not_adj_of_tri G tri hstar ey2 h3z).elim
      calc deg G X x3 ≤ ({v3, x0} ∪ (if G.Adj x1 x3 then ({x1} : Finset V) else ∅)).card := card_le_card hsub3
        _ ≤ ({v3, x0} : Finset V).card + (if G.Adj x1 x3 then ({x1} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ 2 + (if G.Adj x1 x3 then 1 else 0) := by
            have h2c : ({v3, x0} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
            split <;> simp <;> omega
    have hdeg_y2 : deg G X y2 ≤ 1 + (if G.Adj v2 y2 then 1 else 0) + (if G.Adj x1 y2 then 1 else 0) := by
      have hsuby : X.filter (G.Adj y2) ⊆
          {x0} ∪ (if G.Adj v2 y2 then ({v2} : Finset V) else ∅) ∪ (if G.Adj x1 y2 then ({x1} : Finset V) else ∅) := by
        intro z hz
        obtain ⟨hzX, hyz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX
        simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (not_adj_of_tri G tri ey2 ex0.symm hyz).elim
        · exact (no_c4 hv1 hx0 hv0 hy2S hx01.symm hy20.symm e01.symm hyz.symm ex0.symm ey2).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [hyz.symm]))
        · exact (no_c4 hv3 hx0 hx3 hy2S hv3x0 hy2x3.symm ex3 hyz.symm hstar ey2).elim
        · exact (no_c4 hv4 hx0 hv0 hy2S hx04.symm hy20.symm e40 hyz.symm ex0.symm ey2).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact mem_union_right _ (by simp [hyz.symm])
        · exact (not_adj_of_tri G tri ey2 hstar hyz).elim
        · exact (G.loopless.irrefl _ hyz).elim
      calc deg G X y2 ≤ _ := card_le_card hsuby
        _ ≤ ({x0} ∪ (if G.Adj v2 y2 then ({v2} : Finset V) else ∅)).card +
              (if G.Adj x1 y2 then ({x1} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({x0} : Finset V).card + (if G.Adj v2 y2 then ({v2} : Finset V) else ∅).card +
              (if G.Adj x1 y2 then ({x1} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj v2 y2 then 1 else 0) + (if G.Adj x1 y2 then 1 else 0) := by
            split <;> split <;> simp
    have hnot_both : ¬ (G.Adj v2 y2 ∧ G.Adj x1 y2) := by
      rintro ⟨h1, h2⟩
      have hv1y2 : v1 ≠ y2 := fun h => by subst h; exact not_adj_of_tri G tri e01 ex0 ey2.symm
      exact no_c4 hv1 hy2S hv2 hx1S hv1y2 hx12.symm e12 ex1 h1.symm h2.symm
    have htot_list : total G X ≤
        deg G X v0 + deg G X v1 + deg G X v3 + deg G X x0 +
        deg G X v4 + deg G X v2 + deg G X x1 + deg G X x3 + deg G X y2 := by
      have hle_sub : total G X ≤ ∑ t ∈ ([v0, v1, v2, v3, v4, x0, x1, x3, y2] : List V).toFinset, deg G X t :=
        sum_le_sum_of_subset fun t ht => by
          rw [hXeq] at ht; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
          simpa only [mem_insert, mem_singleton] using ht
      have hs := sum_toFinset_le_list_sum (deg G X) [v0, v1, v2, v3, v4, x0, x1, x3, y2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      omega
    have hd3 : ∀ u ∈ X, deg G X u ≤ 3 := fun u hu =>
      (deg_le_of_subset G u (cnbhd_subset G S I)).trans (hdeg3 u (cnbhd_subset G S I hu)).le
    have hdv0 : deg G X v0 ≤ 3 := hd3 v0 (hXeq ▸ by simp)
    have hdv1 : deg G X v1 ≤ 3 := hd3 v1 (hXeq ▸ by simp)
    have hdv3 : deg G X v3 ≤ 3 := hd3 v3 (hXeq ▸ by simp)
    have hdx0 : deg G X x0 ≤ 3 := hd3 x0 (hXeq ▸ by simp)
    have htot24 : total G X ≤ 24 := by
      by_cases hA : G.Adj v2 y2 <;> by_cases hB : G.Adj x1 y2 <;> by_cases hC : G.Adj x1 x3
      · exact (hnot_both ⟨hA, hB⟩).elim
      all_goals (simp [hA, hB, hC] at hdeg_v2 hdeg_x1 hdeg_x3 hdeg_y2; omega)
    dsimp only [X] at hX9 htot24
    exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc, hX9]; omega)

private lemma kill_two_match_of_no_c5 (tri : G.CliqueFree 3)
    (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    (kill_3reg : ∀ I ⊆ S, I.Nonempty → G.IsIndepSet (I : Set V) →
      4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False)
    (no_c4 : ∀ {u1 u2 v1 v2 : V}, u1 ∈ S → u2 ∈ S → v1 ∈ S → v2 ∈ S →
      u1 ≠ u2 → v1 ≠ v2 → G.Adj u1 v1 → G.Adj u1 v2 → G.Adj u2 v1 → ¬ G.Adj u2 v2)
    (no_c5_star : ∀ {v0 v1 v2 v3 v4 x0 x3 : V},
      v0 ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S → v4 ∈ S → x0 ∈ S → x3 ∈ S →
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
      G.Adj v0 x0 → x0 ≠ v1 → x0 ≠ v4 → G.Adj v3 x3 → x3 ≠ v2 → x3 ≠ v4 → ¬ G.Adj x0 x3)
    {v a b c a1 a2 b1 b2 c1 c2 : V}
    (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha1 : a1 ∈ S) (ha2 : a2 ∈ S) (hb1 : b1 ∈ S) (hb2 : b2 ∈ S) (hc1 : c1 ∈ S) (hc2 : c2 ∈ S)
    (hNv : S.filter (G.Adj v) = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNa : S.filter (G.Adj a) = {v, a1, a2}) (ha12 : a1 ≠ a2)
    (hNb : S.filter (G.Adj b) = {v, b1, b2}) (hb12 : b1 ≠ b2)
    (hNc : S.filter (G.Adj c) = {v, c1, c2}) (hc12 : c1 ≠ c2)
    (ea1b1 : G.Adj a1 b1) (ea2c1 : G.Adj a2 c1) : False := by
  have hva : G.Adj v a := (mem_of_filter_eq3 G S hNv (by simp)).2
  have hvb : G.Adj v b := (mem_of_filter_eq3 G S hNv (by simp)).2
  have hvc : G.Adj v c := (mem_of_filter_eq3 G S hNv (by simp)).2
  have haa1 : G.Adj a a1 := (mem_of_filter_eq3 G S hNa (by simp)).2
  have haa2 : G.Adj a a2 := (mem_of_filter_eq3 G S hNa (by simp)).2
  have hbb1 : G.Adj b b1 := (mem_of_filter_eq3 G S hNb (by simp)).2
  have hbb2 : G.Adj b b2 := (mem_of_filter_eq3 G S hNb (by simp)).2
  have hcc1 : G.Adj c c1 := (mem_of_filter_eq3 G S hNc (by simp)).2
  have hcc2 : G.Adj c c2 := (mem_of_filter_eq3 G S hNc (by simp)).2
  have hd_va1 : a1 ≠ v := fun h => by subst h; exact not_adj_of_tri G tri hvb ea1b1 hbb1
  have hd_va2 : a2 ≠ v := fun h => by subst h; exact not_adj_of_tri G tri hvc ea2c1 hcc1
  have hd_vb2 : b2 ≠ v := by
    intro h
    have hc3 : ({v, b1, b2} : Finset V).card = 3 := by rw [← hNb]; exact hdeg3 b hb
    rw [h] at hc3
    have : ({v, b1, v} : Finset V) = {v, b1} := triple_dedup13 v b1
    rw [this] at hc3; have := card_insert_le v {b1}; simp at this; omega
  have hd_vc2 : c2 ≠ v := by
    intro h
    have hc3 : ({v, c1, c2} : Finset V).card = 3 := by rw [← hNc]; exact hdeg3 c hc
    rw [h] at hc3
    have : ({v, c1, v} : Finset V) = {v, c1} := triple_dedup13 v c1
    rw [this] at hc3; have := card_insert_le v {c1}; simp at this; omega
  have hab1 : a ≠ b1 := fun h => by subst h; exact not_adj_of_tri G tri hva.symm hbb1.symm hvb
  have hac1 : a ≠ c1 := fun h => by subst h; exact not_adj_of_tri G tri hva.symm hcc1.symm hvc
  obtain ⟨u1, hu1S, hu1a, hu1b1, ea1u1, hNa1⟩ := third_nbr_of_deg3 G S hdeg3 ha1 ha hb1 hab1 haa1.symm ea1b1
  obtain ⟨u2, hu2S, hu2a, hu2c1, ea2u2, hNa2⟩ := third_nbr_of_deg3 G S hdeg3 ha2 ha hc1 hac1 haa2.symm ea2c1
  have hba1 : b ≠ a1 := fun h => by subst h; exact not_adj_of_tri G tri hva hvb haa1
  have hba2 : b ≠ a2 := fun h => by subst h; exact not_adj_of_tri G tri hva hvb haa2
  have hca1 : c ≠ a1 := fun h => by subst h; exact not_adj_of_tri G tri hva hvc haa1
  have hca2 : c ≠ a2 := fun h => by subst h; exact not_adj_of_tri G tri hva hvc haa2
  have hna_bc : ¬ G.Adj b c := not_adj_of_tri G tri hvb hvc
  have hna_a12 : ¬ G.Adj a1 a2 := not_adj_of_tri G tri haa1 haa2
  have hna_ba1 : ¬ G.Adj b a1 := fun h => not_adj_of_tri G tri hbb1 h ea1b1.symm
  have hna_ba2 : ¬ G.Adj b a2 := fun h => no_c4 hv ha2 ha hb hd_va2.symm hab hva hvb haa2.symm h.symm
  have hna_ca1 : ¬ G.Adj c a1 := fun h => no_c4 hv ha1 ha hc hd_va1.symm hac hva hvc haa1.symm h.symm
  have hna_ca2 : ¬ G.Adj c a2 := fun h => not_adj_of_tri G tri hcc1 h ea2c1.symm
  let I : Finset V := {b, c, a1, a2}
  have hIS : I ⊆ S := by
    intro z hz; simp only [I, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> subst z <;> assumption
  have hIc : I.card = 4 := by
    rw [card_insert_of_notMem (by simp [hbc, hba1, hba2]),
        card_insert_of_notMem (by simp [hca1, hca2]), card_pair ha12]
  have hIind : G.IsIndepSet (I : Set V) := by
    intro x hx y hy hxy
    simp only [I, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hna_bc
    · exact hna_ba1
    · exact hna_ba2
    · exact fun h => hna_bc h.symm
    · exact (hxy rfl).elim
    · exact hna_ca1
    · exact hna_ca2
    · exact fun h => hna_ba1 h.symm
    · exact fun h => hna_ca1 h.symm
    · exact (hxy rfl).elim
    · exact hna_a12
    · exact fun h => hna_ba2 h.symm
    · exact fun h => hna_ca2 h.symm
    · exact fun h => hna_a12 h.symm
    · exact (hxy rfl).elim
  let X := cnbhd G S I
  have hXsub : X ⊆ {v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2} := by
    intro z hz
    obtain ⟨hzS, hzI | ⟨w, hwI, hwz⟩⟩ := mem_filter.mp hz
    · simp only [I, mem_insert, mem_singleton] at hzI
      rcases hzI with h | h | h | h <;> simp [h]
    · simp only [I, mem_insert, mem_singleton] at hwI
      rcases hwI with hw | hw | hw | hw
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj b) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNb] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj c) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNc] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj a1) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNa1] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hw] at hwz
        have hmem : z ∈ S.filter (G.Adj a2) := mem_filter.mpr ⟨hzS, hwz⟩
        rw [hNa2] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
  have hXle12 : X.card ≤ 12 := (card_le_card hXsub).trans (by
    repeat apply card_insert_le_add
    exact (card_singleton _).le)
  by_cases hX11 : X.card ≤ 11
  · have htotX : total G X ≤ 3 * X.card := by
      calc total G X ≤ ∑ x ∈ X, deg G S x := total_le_sum_deg G S (cnbhd_subset G S I)
        _ = 3 * X.card := by rw [sum_congr rfl fun x hx => hdeg3 x (cnbhd_subset G S I hx), sum_const, smul_eq_mul, Nat.mul_comm]
    dsimp only [X] at hX11 htotX
    exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc]; omega)
  · have hX12 : X.card = 12 := by omega
    have hXeq : X = {v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2} := by
      apply eq_of_subset_of_card_le hXsub
      have hle12' : ({v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2} : Finset V).card ≤ 12 := by
        repeat apply card_insert_le_add
        exact (card_singleton _).le
      omega
    have hna_b1c1' : ¬ G.Adj b1 c1 := fun h =>
      no_c5_star hv ha ha2 hc1 hc hb hb1
        hva haa2 ea2c1 hcc1.symm hvc.symm hvb hab.symm hbc h.symm
        (fun e => by subst e; exact not_adj_of_tri G tri haa1 haa2 ea1b1)
        (fun e => by subst e; exact hna_bc hbb1) hbb1
    have hna_b1c2' : ¬ G.Adj b1 c2 := fun h =>
      no_c5_star hv ha ha1 hb1 hb hc hc2
        hva haa1 ea1b1 hbb1.symm hvb.symm hvc hac.symm hbc.symm h
        (fun e => by subst e; exact hna_ca1 hcc2)
        (fun e => by subst e; exact hna_bc hcc2.symm) hcc2
    have hna_b1u2 : ¬ G.Adj b1 u2 := fun h =>
      no_c5_star ha hv hb hb1 ha1 ha2 hu2S
        hva.symm hvb hbb1 ea1b1.symm haa1.symm haa2 hd_va2 ha12.symm h
        (fun e => by subst e; exact hna_ba2 ea2u2.symm)
        (fun e => by subst e; exact hna_a12 ea2u2.symm) ea2u2
    have hna_c1b2 : ¬ G.Adj c1 b2 := fun h =>
      no_c5_star hv ha ha2 hc1 hc hb hb2
        hva haa2 ea2c1 hcc1.symm hvc.symm hvb hab.symm hbc h
        (fun e => by subst e; exact hna_ba2 hbb2)
        (fun e => by subst e; exact hna_bc hbb2) hbb2
    have hna_c1u1 : ¬ G.Adj c1 u1 := fun h =>
      no_c5_star ha hv hc hc1 ha2 ha1 hu1S
        hva.symm hvc hcc1 ea2c1.symm haa2.symm haa1 hd_va1 ha12 h
        (fun e => by subst e; exact hna_ca1 ea1u1.symm)
        (fun e => by subst e; exact hna_a12 ea1u1) ea1u1
    have hna_b2u1 : ¬ G.Adj b2 u1 := fun h =>
      no_c5_star hb hv ha ha1 hb1 hb2 hu1S
        hvb.symm hva haa1 ea1b1 hbb1.symm hbb2 hd_vb2 hb12.symm ea1u1 hu1a hu1b1 h
    have hna_c2u2 : ¬ G.Adj c2 u2 := fun h =>
      no_c5_star hc hv ha ha2 hc1 hc2 hu2S
        hvc.symm hva haa2 ea2c1 hcc1.symm hcc2 hd_vc2 hc12.symm ea2u2 hu2a hu2c1 h
    have h12_nodup : ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).Nodup := by
      have htoF : ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).toFinset = X := by
        rw [hXeq]; ext z; simp
      have hlen : ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).length = 12 := rfl
      have hcard_eq : ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).toFinset.card =
          ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).length := by rw [htoF, hX12, hlen]
      exact nodup_of_toFinset_card_eq hcard_eq
    have hne_of_idx : ∀ i j : Fin 12, i ≠ j →
        ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V)[i.val] ≠
        ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V)[j.val] :=
      fun i j hij => (List.nodup_iff_injective_get.mp h12_nodup).ne hij
    have hnot_in_N : ∀ {w z : V} {t1 t2 t3 : V},
        S.filter (G.Adj w) = {t1, t2, t3} → z ∈ S → z ≠ t1 → z ≠ t2 → z ≠ t3 → ¬ G.Adj w z := by
      intro w z t1 t2 t3 hNw hzS h1 h2 h3 hadj
      have hm : z ∈ S.filter (G.Adj w) := mem_filter.mpr ⟨hzS, hadj⟩
      rw [hNw] at hm; simp only [mem_insert, mem_singleton] at hm
      rcases hm with h | h | h <;> contradiction
    have hdeg_b1 : deg G X b1 ≤ 2 := by
      have hsub : X.filter (G.Adj b1) ⊆ {b, a1} := by
        intro z hz; obtain ⟨hzX, hbz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hb1 (hne_of_idx 6 1 (by decide)) (hne_of_idx 6 2 (by decide)) (hne_of_idx 6 3 (by decide)) hbz.symm).elim
        · exact (hnot_in_N hNa hb1 (hne_of_idx 6 0 (by decide)) (hne_of_idx 6 4 (by decide)) (hne_of_idx 6 5 (by decide)) hbz.symm).elim
        · left; rfl
        · exact (hnot_in_N hNc hb1 (hne_of_idx 6 0 (by decide)) (hne_of_idx 6 8 (by decide)) (hne_of_idx 6 9 (by decide)) hbz.symm).elim
        · right; rfl
        · exact (hnot_in_N hNa2 hb1 (hne_of_idx 6 1 (by decide)) (hne_of_idx 6 8 (by decide)) (hne_of_idx 6 11 (by decide)) hbz.symm).elim
        · exact (G.loopless.irrefl _ hbz).elim
        · exact (not_adj_of_tri G tri hbb1 hbb2 hbz).elim
        · exact (hna_b1c1' hbz).elim
        · exact (hna_b1c2' hbz).elim
        · exact (not_adj_of_tri G tri ea1b1 ea1u1 hbz).elim
        · exact (hna_b1u2 hbz).elim
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    have hdeg_c1 : deg G X c1 ≤ 2 := by
      have hsub : X.filter (G.Adj c1) ⊆ {c, a2} := by
        intro z hz; obtain ⟨hzX, hcz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX ⊢
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hc1 (hne_of_idx 8 1 (by decide)) (hne_of_idx 8 2 (by decide)) (hne_of_idx 8 3 (by decide)) hcz.symm).elim
        · exact (hnot_in_N hNa hc1 (hne_of_idx 8 0 (by decide)) (hne_of_idx 8 4 (by decide)) (hne_of_idx 8 5 (by decide)) hcz.symm).elim
        · exact (hnot_in_N hNb hc1 (hne_of_idx 8 0 (by decide)) (hne_of_idx 8 6 (by decide)) (hne_of_idx 8 7 (by decide)) hcz.symm).elim
        · left; rfl
        · exact (hnot_in_N hNa1 hc1 (hne_of_idx 8 1 (by decide)) (hne_of_idx 8 6 (by decide)) (hne_of_idx 8 10 (by decide)) hcz.symm).elim
        · right; rfl
        · exact (hna_b1c1' hcz.symm).elim
        · exact (hna_c1b2 hcz).elim
        · exact (G.loopless.irrefl _ hcz).elim
        · exact (not_adj_of_tri G tri hcc1 hcc2 hcz).elim
        · exact (hna_c1u1 hcz).elim
        · exact (not_adj_of_tri G tri ea2c1 ea2u2 hcz).elim
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    have hdeg_b2 : deg G X b2 ≤ 1 + (if G.Adj b2 c2 then 1 else 0) + (if G.Adj b2 u2 then 1 else 0) := by
      have hsub : X.filter (G.Adj b2) ⊆
          {b} ∪ (if G.Adj b2 c2 then ({c2} : Finset V) else ∅) ∪ (if G.Adj b2 u2 then ({u2} : Finset V) else ∅) := by
        intro z hz; obtain ⟨hzX, hbz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hb2 (hne_of_idx 7 1 (by decide)) (hne_of_idx 7 2 (by decide)) (hne_of_idx 7 3 (by decide)) hbz.symm).elim
        · exact (hnot_in_N hNa hb2 (hne_of_idx 7 0 (by decide)) (hne_of_idx 7 4 (by decide)) (hne_of_idx 7 5 (by decide)) hbz.symm).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact (hnot_in_N hNc hb2 (hne_of_idx 7 0 (by decide)) (hne_of_idx 7 8 (by decide)) (hne_of_idx 7 9 (by decide)) hbz.symm).elim
        · exact (hnot_in_N hNa1 hb2 (hne_of_idx 7 1 (by decide)) (hne_of_idx 7 6 (by decide)) (hne_of_idx 7 10 (by decide)) hbz.symm).elim
        · exact (hnot_in_N hNa2 hb2 (hne_of_idx 7 1 (by decide)) (hne_of_idx 7 8 (by decide)) (hne_of_idx 7 11 (by decide)) hbz.symm).elim
        · exact (not_adj_of_tri G tri hbb1 hbb2 hbz.symm).elim
        · exact (G.loopless.irrefl _ hbz).elim
        · exact (hna_c1b2 hbz.symm).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [hbz]))
        · exact (hna_b2u1 hbz).elim
        · exact mem_union_right _ (by simp [hbz])
      calc deg G X b2 ≤ _ := card_le_card hsub
        _ ≤ ({b} ∪ (if G.Adj b2 c2 then ({c2} : Finset V) else ∅)).card +
              (if G.Adj b2 u2 then ({u2} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({b} : Finset V).card + (if G.Adj b2 c2 then ({c2} : Finset V) else ∅).card +
              (if G.Adj b2 u2 then ({u2} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj b2 c2 then 1 else 0) + (if G.Adj b2 u2 then 1 else 0) := by
            split <;> split <;> simp
    have hdeg_c2 : deg G X c2 ≤ 1 + (if G.Adj b2 c2 then 1 else 0) + (if G.Adj c2 u1 then 1 else 0) := by
      have hsub : X.filter (G.Adj c2) ⊆
          {c} ∪ (if G.Adj b2 c2 then ({b2} : Finset V) else ∅) ∪ (if G.Adj c2 u1 then ({u1} : Finset V) else ∅) := by
        intro z hz; obtain ⟨hzX, hcz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hc2 (hne_of_idx 9 1 (by decide)) (hne_of_idx 9 2 (by decide)) (hne_of_idx 9 3 (by decide)) hcz.symm).elim
        · exact (hnot_in_N hNa hc2 (hne_of_idx 9 0 (by decide)) (hne_of_idx 9 4 (by decide)) (hne_of_idx 9 5 (by decide)) hcz.symm).elim
        · exact (hnot_in_N hNb hc2 (hne_of_idx 9 0 (by decide)) (hne_of_idx 9 6 (by decide)) (hne_of_idx 9 7 (by decide)) hcz.symm).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact (hnot_in_N hNa1 hc2 (hne_of_idx 9 1 (by decide)) (hne_of_idx 9 6 (by decide)) (hne_of_idx 9 10 (by decide)) hcz.symm).elim
        · exact (hnot_in_N hNa2 hc2 (hne_of_idx 9 1 (by decide)) (hne_of_idx 9 8 (by decide)) (hne_of_idx 9 11 (by decide)) hcz.symm).elim
        · exact (hna_b1c2' hcz.symm).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [hcz.symm]))
        · exact (not_adj_of_tri G tri hcc1 hcc2 hcz.symm).elim
        · exact (G.loopless.irrefl _ hcz).elim
        · exact mem_union_right _ (by simp [hcz])
        · exact (hna_c2u2 hcz).elim
      calc deg G X c2 ≤ _ := card_le_card hsub
        _ ≤ ({c} ∪ (if G.Adj b2 c2 then ({b2} : Finset V) else ∅)).card +
              (if G.Adj c2 u1 then ({u1} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({c} : Finset V).card + (if G.Adj b2 c2 then ({b2} : Finset V) else ∅).card +
              (if G.Adj c2 u1 then ({u1} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj b2 c2 then 1 else 0) + (if G.Adj c2 u1 then 1 else 0) := by
            split <;> split <;> simp
    have hdeg_u1 : deg G X u1 ≤ 1 + (if G.Adj c2 u1 then 1 else 0) + (if G.Adj u1 u2 then 1 else 0) := by
      have hsub : X.filter (G.Adj u1) ⊆
          {a1} ∪ (if G.Adj c2 u1 then ({c2} : Finset V) else ∅) ∪ (if G.Adj u1 u2 then ({u2} : Finset V) else ∅) := by
        intro z hz; obtain ⟨hzX, huz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hu1S (hne_of_idx 10 1 (by decide)) (hne_of_idx 10 2 (by decide)) (hne_of_idx 10 3 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNa hu1S (hne_of_idx 10 0 (by decide)) (hne_of_idx 10 4 (by decide)) (hne_of_idx 10 5 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNb hu1S (hne_of_idx 10 0 (by decide)) (hne_of_idx 10 6 (by decide)) (hne_of_idx 10 7 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNc hu1S (hne_of_idx 10 0 (by decide)) (hne_of_idx 10 8 (by decide)) (hne_of_idx 10 9 (by decide)) huz.symm).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact (hnot_in_N hNa2 hu1S (hne_of_idx 10 1 (by decide)) (hne_of_idx 10 8 (by decide)) (hne_of_idx 10 11 (by decide)) huz.symm).elim
        · exact (not_adj_of_tri G tri ea1b1 ea1u1 huz.symm).elim
        · exact (hna_b2u1 huz.symm).elim
        · exact (hna_c1u1 huz.symm).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [huz.symm]))
        · exact (G.loopless.irrefl _ huz).elim
        · exact mem_union_right _ (by simp [huz])
      calc deg G X u1 ≤ _ := card_le_card hsub
        _ ≤ ({a1} ∪ (if G.Adj c2 u1 then ({c2} : Finset V) else ∅)).card +
              (if G.Adj u1 u2 then ({u2} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({a1} : Finset V).card + (if G.Adj c2 u1 then ({c2} : Finset V) else ∅).card +
              (if G.Adj u1 u2 then ({u2} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj c2 u1 then 1 else 0) + (if G.Adj u1 u2 then 1 else 0) := by
            split <;> split <;> simp
    have hdeg_u2 : deg G X u2 ≤ 1 + (if G.Adj b2 u2 then 1 else 0) + (if G.Adj u1 u2 then 1 else 0) := by
      have hsub : X.filter (G.Adj u2) ⊆
          {a2} ∪ (if G.Adj b2 u2 then ({b2} : Finset V) else ∅) ∪ (if G.Adj u1 u2 then ({u1} : Finset V) else ∅) := by
        intro z hz; obtain ⟨hzX, huz⟩ := mem_filter.mp hz
        rw [hXeq] at hzX; simp only [mem_insert, mem_singleton] at hzX
        rcases hzX with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
        · exact (hnot_in_N hNv hu2S (hne_of_idx 11 1 (by decide)) (hne_of_idx 11 2 (by decide)) (hne_of_idx 11 3 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNa hu2S (hne_of_idx 11 0 (by decide)) (hne_of_idx 11 4 (by decide)) (hne_of_idx 11 5 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNb hu2S (hne_of_idx 11 0 (by decide)) (hne_of_idx 11 6 (by decide)) (hne_of_idx 11 7 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNc hu2S (hne_of_idx 11 0 (by decide)) (hne_of_idx 11 8 (by decide)) (hne_of_idx 11 9 (by decide)) huz.symm).elim
        · exact (hnot_in_N hNa1 hu2S (hne_of_idx 11 1 (by decide)) (hne_of_idx 11 6 (by decide)) (hne_of_idx 11 10 (by decide)) huz.symm).elim
        · exact mem_union_left _ (mem_union_left _ (by simp))
        · exact (hna_b1u2 huz.symm).elim
        · exact mem_union_left _ (mem_union_right _ (by simp [huz.symm]))
        · exact (not_adj_of_tri G tri ea2c1 ea2u2 huz.symm).elim
        · exact (hna_c2u2 huz.symm).elim
        · exact mem_union_right _ (by simp [huz.symm])
        · exact (G.loopless.irrefl _ huz).elim
      calc deg G X u2 ≤ _ := card_le_card hsub
        _ ≤ ({a2} ∪ (if G.Adj b2 u2 then ({b2} : Finset V) else ∅)).card +
              (if G.Adj u1 u2 then ({u1} : Finset V) else ∅).card := card_union_le _ _
        _ ≤ ({a2} : Finset V).card + (if G.Adj b2 u2 then ({b2} : Finset V) else ∅).card +
              (if G.Adj u1 u2 then ({u1} : Finset V) else ∅).card := Nat.add_le_add_right (card_union_le _ _) _
        _ ≤ 1 + (if G.Adj b2 u2 then 1 else 0) + (if G.Adj u1 u2 then 1 else 0) := by
            split <;> split <;> simp
    have hnot4 : ¬ (G.Adj b2 c2 ∧ G.Adj b2 u2 ∧ G.Adj c2 u1 ∧ G.Adj u1 u2) := by
      rintro ⟨h1, h2, h3, h4⟩
      exact no_c4 hb2 hu1S hc2 hu2S (hne_of_idx 7 10 (by decide)) (hne_of_idx 9 11 (by decide))
        h1 h2 h3.symm h4
    have htot_list : total G X ≤
        deg G X v + deg G X a + deg G X b + deg G X c + deg G X a1 + deg G X a2 +
        deg G X b1 + deg G X c1 + deg G X b2 + deg G X c2 + deg G X u1 + deg G X u2 := by
      have hle_sub : total G X ≤ ∑ t ∈ ([v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2] : List V).toFinset, deg G X t :=
        sum_le_sum_of_subset fun t ht => by
          rw [hXeq] at ht; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
          simpa only [mem_insert, mem_singleton] using ht
      have hs := sum_toFinset_le_list_sum (deg G X) [v, a, b, c, a1, a2, b1, b2, c1, c2, u1, u2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
      omega
    have hd3 : ∀ w ∈ X, deg G X w ≤ 3 := fun w hw =>
      (deg_le_of_subset G w (cnbhd_subset G S I)).trans (hdeg3 w (cnbhd_subset G S I hw)).le
    have hdv := hd3 v (hXeq ▸ by simp)
    have hda := hd3 a (hXeq ▸ by simp)
    have hdb := hd3 b (hXeq ▸ by simp)
    have hdc := hd3 c (hXeq ▸ by simp)
    have hda1 := hd3 a1 (hXeq ▸ by simp)
    have hda2 := hd3 a2 (hXeq ▸ by simp)
    have htot32 : total G X ≤ 32 := by
      by_cases h1 : G.Adj b2 c2 <;> by_cases h2 : G.Adj b2 u2 <;>
        by_cases h3 : G.Adj c2 u1 <;> by_cases h4 : G.Adj u1 u2
      · exact (hnot4 ⟨h1, h2, h3, h4⟩).elim
      all_goals (simp [h1, h2, h3, h4] at hdeg_b2 hdeg_c2 hdeg_u1 hdeg_u2; omega)
    dsimp only [X] at hX12 htot32
    exact kill_3reg I hIS (card_pos.mp (by omega)) hIind (by rw [hIc, hX12]; omega)

private lemma kill_at_most_one_of_no_c5 (tri : G.CliqueFree 3)
    (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    (kill_3reg : ∀ I ⊆ S, I.Nonempty → G.IsIndepSet (I : Set V) →
      4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False)
    (no_c4 : ∀ {u1 u2 v1 v2 : V}, u1 ∈ S → u2 ∈ S → v1 ∈ S → v2 ∈ S →
      u1 ≠ u2 → v1 ≠ v2 → G.Adj u1 v1 → G.Adj u1 v2 → G.Adj u2 v1 → ¬ G.Adj u2 v2)
    (no_c5_star : ∀ {v0 v1 v2 v3 v4 x0 x3 : V},
      v0 ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S → v4 ∈ S → x0 ∈ S → x3 ∈ S →
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
      G.Adj v0 x0 → x0 ≠ v1 → x0 ≠ v4 → G.Adj v3 x3 → x3 ≠ v2 → x3 ≠ v4 → ¬ G.Adj x0 x3)
    {v x y z x1 x2 y1 y2 z1 z2 : V}
    (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hy1 : y1 ∈ S) (hy2 : y2 ∈ S) (hz1 : z1 ∈ S) (hz2 : z2 ∈ S)
    (hNv' : S.filter (G.Adj v) = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNx' : S.filter (G.Adj x) = {v, x1, x2}) (hx12 : x1 ≠ x2)
    (hNy' : S.filter (G.Adj y) = {v, y1, y2}) (hy12 : y1 ≠ y2)
    (hNz' : S.filter (G.Adj z) = {v, z1, z2}) (_hz12 : z1 ≠ z2)
    (hnoXZ : ¬ (G.Adj x1 z1 ∨ G.Adj x1 z2 ∨ G.Adj x2 z1 ∨ G.Adj x2 z2))
    (hnoYZ : ¬ (G.Adj y1 z1 ∨ G.Adj y1 z2 ∨ G.Adj y2 z1 ∨ G.Adj y2 z2)) : False := by
  have hvx : G.Adj v x := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have hvy : G.Adj v y := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have hvz : G.Adj v z := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have hxx1 : G.Adj x x1 := (mem_of_filter_eq3 G S hNx' (by simp)).2
  have hxx2 : G.Adj x x2 := (mem_of_filter_eq3 G S hNx' (by simp)).2
  have hyy1 : G.Adj y y1 := (mem_of_filter_eq3 G S hNy' (by simp)).2
  have hyy2 : G.Adj y y2 := (mem_of_filter_eq3 G S hNy' (by simp)).2
  have hzz1 : G.Adj z z1 := (mem_of_filter_eq3 G S hNz' (by simp)).2
  have hzz2 : G.Adj z z2 := (mem_of_filter_eq3 G S hNz' (by simp)).2
  let I0 : Finset V := {x, y, z}
  have hI0S : I0 ⊆ S := by
    intro w hw; simp only [I0, mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw <;> subst w <;> assumption
  have hI0c : I0.card = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hI0ind : G.IsIndepSet (I0 : Set V) :=
    (G.isIndepSet_neighborSet_of_triangleFree tri v).mono fun w hw => by
      have : w ∈ S.filter (G.Adj v) := hNv'.symm ▸ hw
      exact (mem_filter.mp this).2
  let B := cnbhd G S I0
  have hBsub : B ⊆ {v, x, y, z, x1, x2, y1, y2, z1, z2} := by
    intro w hw
    obtain ⟨hwS, hwI | ⟨p, hpI, hpw⟩⟩ := mem_filter.mp hw
    · simp only [I0, mem_insert, mem_singleton] at hwI
      rcases hwI with h | h | h <;> simp [h]
    · simp only [I0, mem_insert, mem_singleton] at hpI
      rcases hpI with hp | hp | hp
      · rw [hp] at hpw
        have hmem : w ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hwS, hpw⟩
        rw [hNx'] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hp] at hpw
        have hmem : w ∈ S.filter (G.Adj y) := mem_filter.mpr ⟨hwS, hpw⟩
        rw [hNy'] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
      · rw [hp] at hpw
        have hmem : w ∈ S.filter (G.Adj z) := mem_filter.mpr ⟨hwS, hpw⟩
        rw [hNz'] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h <;> simp [h]
  have hBle10 : B.card ≤ 10 := (card_le_card hBsub).trans (by
    repeat apply card_insert_le_add
    exact (card_singleton _).le)
  have hBgt20 : 20 < total G B := by
    by_contra! hle20
    dsimp only [B] at hBle10 hle20
    exact kill_3reg I0 hI0S (card_pos.mp (by omega)) hI0ind (by rw [hI0c]; omega)
  have hno_same_pair : ∀ x1' x2' y1' y2' : V,
      x1' ∈ S → x2' ∈ S → y1' ∈ S → y2' ∈ S →
      S.filter (G.Adj x) = {v, x1', x2'} → x1' ≠ x2' →
      S.filter (G.Adj y) = {v, y1', y2'} → y1' ≠ y2' →
      G.Adj x1' y1' → ¬ G.Adj x1' y2' ∧ ¬ G.Adj x2' y1' ∧ ¬ G.Adj x2' y2' := by
    intro x1' x2' y1' y2' hx1' hx2' hy1' hy2' hNx'' hx12' hNy'' hy12' h11
    have hxx1' : G.Adj x x1' := (mem_of_filter_eq3 G S hNx'' (by simp)).2
    have hxx2' : G.Adj x x2' := (mem_of_filter_eq3 G S hNx'' (by simp)).2
    have hyy1' : G.Adj y y1' := (mem_of_filter_eq3 G S hNy'' (by simp)).2
    have hyy2' : G.Adj y y2' := (mem_of_filter_eq3 G S hNy'' (by simp)).2
    have hne_xy1 : x1' ≠ y := fun h => by subst h; exact not_adj_of_tri G tri hvx hvy hxx1'
    have hne_yx1 : y1' ≠ x := fun h => by subst h; exact not_adj_of_tri G tri hvx hvy hyy1'.symm
    have hne_x2v : x2' ≠ v := by
      intro h
      have hc3 : ({v, x1', x2'} : Finset V).card = 3 := by rw [← hNx'']; exact hdeg3 x hx
      rw [h] at hc3
      have : ({v, x1', v} : Finset V) = {v, x1'} := triple_dedup13 v x1'
      rw [this] at hc3; have := card_insert_le v {x1'}; simp at this; omega
    have hne_y2v : y2' ≠ v := by
      intro h
      have hc3 : ({v, y1', y2'} : Finset V).card = 3 := by rw [← hNy'']; exact hdeg3 y hy
      rw [h] at hc3
      have : ({v, y1', v} : Finset V) = {v, y1'} := triple_dedup13 v y1'
      rw [this] at hc3; have := card_insert_le v {y1'}; simp at this; omega
    refine ⟨?_, ?_, ?_⟩
    · exact fun h12 => no_c4 hx1' hy hy1' hy2' hne_xy1 hy12' h11 h12 hyy1' hyy2'
    · exact fun h21 => no_c4 hy1' hx hx1' hx2' hne_yx1 hx12' h11.symm h21.symm hxx1' hxx2'
    · exact fun h22 => no_c5_star hx hx1' hy1' hy hv hx2' hy2'
        hxx1' h11 hyy1'.symm hvy.symm hvx hxx2' hx12'.symm hne_x2v hyy2' hy12'.symm hne_y2v h22
  have hpair_uniq : ∃ xa ∈ ({x1, x2} : Finset V), ∃ yb ∈ ({y1, y2} : Finset V),
      ∀ u ∈ ({x1, x2} : Finset V), ∀ w ∈ ({y1, y2} : Finset V), G.Adj u w → u = xa ∧ w = yb := by
    have hNx_sw : S.filter (G.Adj x) = {v, x2, x1} := hNx'.trans (triple_swap23 v x1 x2)
    have hNy_sw : S.filter (G.Adj y) = {v, y2, y1} := hNy'.trans (triple_swap23 v y1 y2)
    by_cases h11 : G.Adj x1 y1
    · refine ⟨x1, by simp, y1, by simp, fun u hu w hw huw => ?_⟩
      have hn := hno_same_pair x1 x2 y1 y2 hx1 hx2 hy1 hy2 hNx' hx12 hNy' hy12 h11
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w
      · exact ⟨rfl, rfl⟩
      · exact (hn.1 huw).elim
      · exact (hn.2.1 huw).elim
      · exact (hn.2.2 huw).elim
    by_cases h12 : G.Adj x1 y2
    · refine ⟨x1, by simp, y2, by simp, fun u hu w hw huw => ?_⟩
      have hn := hno_same_pair x1 x2 y2 y1 hx1 hx2 hy2 hy1 hNx' hx12 hNy_sw hy12.symm h12
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w
      · exact (hn.1 huw).elim
      · exact ⟨rfl, rfl⟩
      · exact (hn.2.2 huw).elim
      · exact (hn.2.1 huw).elim
    by_cases h21 : G.Adj x2 y1
    · refine ⟨x2, by simp, y1, by simp, fun u hu w hw huw => ?_⟩
      have hn := hno_same_pair x2 x1 y1 y2 hx2 hx1 hy1 hy2 hNx_sw hx12.symm hNy' hy12 h21
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w
      · exact (hn.2.1 huw).elim
      · exact (hn.2.2 huw).elim
      · exact ⟨rfl, rfl⟩
      · exact (hn.1 huw).elim
    by_cases h22 : G.Adj x2 y2
    · refine ⟨x2, by simp, y2, by simp, fun u hu w hw huw => ?_⟩
      have hn := hno_same_pair x2 x1 y2 y1 hx2 hx1 hy2 hy1 hNx_sw hx12.symm hNy_sw hy12.symm h22
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w
      · exact (hn.2.2 huw).elim
      · exact (hn.2.1 huw).elim
      · exact (hn.1 huw).elim
      · exact ⟨rfl, rfl⟩
    exact ⟨x1, by simp, y1, by simp, fun u hu w hw huw => by
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w <;> contradiction⟩
  obtain ⟨xa, _, yb, _, huniq⟩ := hpair_uniq
  have hnot_v : ∀ w ∈ ({x1, x2, y1, y2, z1, z2} : Finset V), ¬ G.Adj v w := by
    intro w hw hadj
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw | hw <;> subst w
    · exact not_adj_of_tri G tri hvx.symm hxx1 hadj
    · exact not_adj_of_tri G tri hvx.symm hxx2 hadj
    · exact not_adj_of_tri G tri hvy.symm hyy1 hadj
    · exact not_adj_of_tri G tri hvy.symm hyy2 hadj
    · exact not_adj_of_tri G tri hvz.symm hzz1 hadj
    · exact not_adj_of_tri G tri hvz.symm hzz2 hadj
  have hne_v_of_eq3 : ∀ {p u1 u2 : V}, p ∈ S → S.filter (G.Adj p) = {v, u1, u2} → u1 ≠ v ∧ u2 ≠ v := by
    intro p u1 u2 hp hNp
    have hc3 : ({v, u1, u2} : Finset V).card = 3 := by rw [← hNp]; exact hdeg3 p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hc3; have : ({v, v, u2} : Finset V) = {v, u2} := by ext t; simp
      rw [this] at hc3; have := card_insert_le v {u2}; simp at this; omega
    · rw [h] at hc3; have : ({v, u1, v} : Finset V) = {v, u1} := triple_dedup13 v u1
      rw [this] at hc3; have := card_insert_le v {u1}; simp at this; omega
  have hne_x1v : x1 ≠ v := (hne_v_of_eq3 hx hNx').1
  have hne_x2v : x2 ≠ v := (hne_v_of_eq3 hx hNx').2
  have hne_y1v : y1 ≠ v := (hne_v_of_eq3 hy hNy').1
  have hne_y2v : y2 ≠ v := (hne_v_of_eq3 hy hNy').2
  have hne_z1v : z1 ≠ v := (hne_v_of_eq3 hz hNz').1
  have hne_z2v : z2 ≠ v := (hne_v_of_eq3 hz hNz').2
  have hnot_cross_parent : ∀ u p q : V, u ∈ S → p ∈ S → q ∈ S →
      u ≠ v → p ≠ q → G.Adj v p → G.Adj v q → G.Adj p u → ¬ G.Adj q u :=
    fun _ _ _ hu hp hq huv hpq hvp hvq hpu hqu =>
      no_c4 hp hq hv hu hpq huv.symm hvp.symm hpu hvq.symm hqu
  have hnot_z1 : ∀ w ∈ B, G.Adj z1 w → w = z := by
    intro w hw hzw
    have hw' := hBsub hw; simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' <;> subst w
    · exact (hnot_v z1 (by simp) hzw.symm).elim
    · exact (hnot_cross_parent z1 z x hz1 hz hx hne_z1v hxz.symm hvz hvx hzz1 hzw.symm).elim
    · exact (hnot_cross_parent z1 z y hz1 hz hy hne_z1v hyz.symm hvz hvy hzz1 hzw.symm).elim
    · rfl
    · exact (hnoXZ (Or.inl hzw.symm)).elim
    · exact (hnoXZ (Or.inr (Or.inr (Or.inl hzw.symm)))).elim
    · exact (hnoYZ (Or.inl hzw.symm)).elim
    · exact (hnoYZ (Or.inr (Or.inr (Or.inl hzw.symm)))).elim
    · exact (G.loopless.irrefl _ hzw).elim
    · exact (not_adj_of_tri G tri hzz1 hzz2 hzw).elim
  have hnot_z2 : ∀ w ∈ B, G.Adj z2 w → w = z := by
    intro w hw hzw
    have hw' := hBsub hw; simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' <;> subst w
    · exact (hnot_v z2 (by simp) hzw.symm).elim
    · exact (hnot_cross_parent z2 z x hz2 hz hx hne_z2v hxz.symm hvz hvx hzz2 hzw.symm).elim
    · exact (hnot_cross_parent z2 z y hz2 hz hy hne_z2v hyz.symm hvz hvy hzz2 hzw.symm).elim
    · rfl
    · exact (hnoXZ (Or.inr (Or.inl hzw.symm))).elim
    · exact (hnoXZ (Or.inr (Or.inr (Or.inr hzw.symm)))).elim
    · exact (hnoYZ (Or.inr (Or.inl hzw.symm))).elim
    · exact (hnoYZ (Or.inr (Or.inr (Or.inr hzw.symm)))).elim
    · exact (not_adj_of_tri G tri hzz1 hzz2 hzw.symm).elim
    · exact (G.loopless.irrefl _ hzw).elim
  have hdz1 : deg G B z1 ≤ 1 := (card_le_card (s := B.filter (G.Adj z1)) (t := {z}) fun w hw => by
    simp [hnot_z1 w (mem_filter.mp hw).1 (mem_filter.mp hw).2]).trans (by simp)
  have hdz2 : deg G B z2 ≤ 1 := (card_le_card (s := B.filter (G.Adj z2)) (t := {z}) fun w hw => by
    simp [hnot_z2 w (mem_filter.mp hw).1 (mem_filter.mp hw).2]).trans (by simp)
  have hdx_i : ∀ u ∈ ({x1, x2} : Finset V), deg G B u ≤ 1 + (if u = xa then 1 else 0) := by
    intro u hu
    have huS : u ∈ S := by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] <;> assumption
    have huv : u ≠ v := by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] <;> assumption
    have hxu : G.Adj x u := by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] <;> assumption
    have hsub : B.filter (G.Adj u) ⊆ {x} ∪ (if u = xa then ({yb} : Finset V) else ∅) := by
      intro w hw; obtain ⟨hwB, huw⟩ := mem_filter.mp hw
      have hw' := hBsub hwB; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' | hw' <;> subst w
      · exact (hnot_v u (by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> simp [h]) huw.symm).elim
      · exact mem_union_left _ (by simp)
      · exact (hnot_cross_parent u x y huS hx hy huv hxy hvx hvy hxu huw.symm).elim
      · exact (hnot_cross_parent u x z huS hx hz huv hxz hvx hvz hxu huw.symm).elim
      · exact False.elim (by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] at huw; exact G.loopless.irrefl _ huw; exact not_adj_of_tri G tri hxx1 hxx2 huw.symm)
      · exact False.elim (by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] at huw; exact not_adj_of_tri G tri hxx1 hxx2 huw; exact G.loopless.irrefl _ huw)
      · obtain ⟨h1, h2⟩ := huniq u hu y1 (by simp) huw
        exact mem_union_right _ (by simp [h1, h2])
      · obtain ⟨h1, h2⟩ := huniq u hu y2 (by simp) huw
        exact mem_union_right _ (by simp [h1, h2])
      · exact (hnoXZ (by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] at huw; exact Or.inl huw; exact Or.inr (Or.inr (Or.inl huw)))).elim
      · exact (hnoXZ (by simp only [mem_insert, mem_singleton] at hu; rcases hu with h | h <;> rw [h] at huw; exact Or.inr (Or.inl huw); exact Or.inr (Or.inr (Or.inr huw)))).elim
    calc deg G B u ≤ ({x} ∪ (if u = xa then ({yb} : Finset V) else ∅)).card := card_le_card hsub
      _ ≤ ({x} : Finset V).card + (if u = xa then ({yb} : Finset V) else ∅).card := card_union_le _ _
      _ ≤ 1 + (if u = xa then 1 else 0) := by split <;> simp
  have hdy_i : ∀ w ∈ ({y1, y2} : Finset V), deg G B w ≤ 1 + (if w = yb then 1 else 0) := by
    intro w hw
    have hwS : w ∈ S := by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] <;> assumption
    have hwv : w ≠ v := by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] <;> assumption
    have hyw : G.Adj y w := by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] <;> assumption
    have hsub : B.filter (G.Adj w) ⊆ {y} ∪ (if w = yb then ({xa} : Finset V) else ∅) := by
      intro t ht; obtain ⟨htB, hwt⟩ := mem_filter.mp ht
      have ht' := hBsub htB; simp only [mem_insert, mem_singleton] at ht'
      rcases ht' with ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' <;> subst t
      · exact (hnot_v w (by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> simp [h]) hwt.symm).elim
      · exact (hnot_cross_parent w y x hwS hy hx hwv hxy.symm hvy hvx hyw hwt.symm).elim
      · exact mem_union_left _ (by simp)
      · exact (hnot_cross_parent w y z hwS hy hz hwv hyz hvy hvz hyw hwt.symm).elim
      · obtain ⟨h1, h2⟩ := huniq x1 (by simp) w hw hwt.symm
        exact mem_union_right _ (by simp [h1, h2])
      · obtain ⟨h1, h2⟩ := huniq x2 (by simp) w hw hwt.symm
        exact mem_union_right _ (by simp [h1, h2])
      · exact False.elim (by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] at hwt; exact G.loopless.irrefl _ hwt; exact not_adj_of_tri G tri hyy1 hyy2 hwt.symm)
      · exact False.elim (by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] at hwt; exact not_adj_of_tri G tri hyy1 hyy2 hwt; exact G.loopless.irrefl _ hwt)
      · exact (hnoYZ (by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] at hwt; exact Or.inl hwt; exact Or.inr (Or.inr (Or.inl hwt)))).elim
      · exact (hnoYZ (by simp only [mem_insert, mem_singleton] at hw; rcases hw with h | h <;> rw [h] at hwt; exact Or.inr (Or.inl hwt); exact Or.inr (Or.inr (Or.inr hwt)))).elim
    calc deg G B w ≤ ({y} ∪ (if w = yb then ({xa} : Finset V) else ∅)).card := card_le_card hsub
      _ ≤ ({y} : Finset V).card + (if w = yb then ({xa} : Finset V) else ∅).card := card_union_le _ _
      _ ≤ 1 + (if w = yb then 1 else 0) := by split <;> simp
  have hdx1' := hdx_i x1 (by simp)
  have hdx2' := hdx_i x2 (by simp)
  have hdy1' := hdy_i y1 (by simp)
  have hdy2' := hdy_i y2 (by simp)
  have hS2_le8 : deg G B x1 + deg G B x2 + deg G B y1 + deg G B y2 + deg G B z1 + deg G B z2 ≤ 8 := by
    have h12x : (if x1 = xa then 1 else 0) + (if x2 = xa then 1 else 0) ≤ 1 := by
      by_cases h1 : x1 = xa
      · have h2 : x2 ≠ xa := fun e => hx12 (h1.trans e.symm)
        simp [h1, h2]
      · by_cases h2 : x2 = xa <;> simp [h1, h2]
    have h12y : (if y1 = yb then 1 else 0) + (if y2 = yb then 1 else 0) ≤ 1 := by
      by_cases h1 : y1 = yb
      · have h2 : y2 ≠ yb := fun e => hy12 (h1.trans e.symm)
        simp [h1, h2]
      · by_cases h2 : y2 = yb <;> simp [h1, h2]
    omega
  have htot_list : total G B ≤
      deg G B v + deg G B x + deg G B y + deg G B z +
      deg G B x1 + deg G B x2 + deg G B y1 + deg G B y2 + deg G B z1 + deg G B z2 := by
    have hle_sub : total G B ≤ ∑ t ∈ ([v, x, y, z, x1, x2, y1, y2, z1, z2] : List V).toFinset, deg G B t :=
      sum_le_sum_of_subset (fun t ht => by
        have := hBsub ht; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        simpa only [mem_insert, mem_singleton] using this)
    have hms := sum_toFinset_le_list_sum (deg G B) [v, x, y, z, x1, x2, y1, y2, z1, z2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hms
    omega
  have hdv : deg G B v ≤ 3 := (deg_le_of_subset G v (cnbhd_subset G S I0)).trans (hdeg3 v hv).le
  have hdx : deg G B x ≤ 3 := (deg_le_of_subset G x (cnbhd_subset G S I0)).trans (hdeg3 x hx).le
  have hdy : deg G B y ≤ 3 := (deg_le_of_subset G y (cnbhd_subset G S I0)).trans (hdeg3 y hy).le
  have hdz : deg G B z ≤ 3 := (deg_le_of_subset G z (cnbhd_subset G S I0)).trans (hdeg3 z hz).le
  omega

private lemma kill_pair_from_of_no_c5 (tri : G.CliqueFree 3)
    (hdeg3 : ∀ v ∈ S, deg G S v = 3)
    (kill_3reg : ∀ I ⊆ S, I.Nonempty → G.IsIndepSet (I : Set V) →
      4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False)
    (no_c4 : ∀ {u1 u2 v1 v2 : V}, u1 ∈ S → u2 ∈ S → v1 ∈ S → v2 ∈ S →
      u1 ≠ u2 → v1 ≠ v2 → G.Adj u1 v1 → G.Adj u1 v2 → G.Adj u2 v1 → ¬ G.Adj u2 v2)
    (no_c5_star : ∀ {v0 v1 v2 v3 v4 x0 x3 : V},
      v0 ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S → v4 ∈ S → x0 ∈ S → x3 ∈ S →
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
      G.Adj v0 x0 → x0 ≠ v1 → x0 ≠ v4 → G.Adj v3 x3 → x3 ≠ v2 → x3 ≠ v4 → ¬ G.Adj x0 x3)
    {v x y z x1 x2 y1 y2 z1 z2 : V}
    (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hy1 : y1 ∈ S) (hy2 : y2 ∈ S) (hz1 : z1 ∈ S) (hz2 : z2 ∈ S)
    (hNv' : S.filter (G.Adj v) = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNx' : S.filter (G.Adj x) = {v, x1, x2}) (hx12 : x1 ≠ x2)
    (hNy' : S.filter (G.Adj y) = {v, y1, y2}) (hy12 : y1 ≠ y2)
    (hNz' : S.filter (G.Adj z) = {v, z1, z2}) (hz12 : z1 ≠ z2)
    (hAB : G.Adj x1 y1 ∨ G.Adj x1 y2 ∨ G.Adj x2 y1 ∨ G.Adj x2 y2)
    (hAC : G.Adj x1 z1 ∨ G.Adj x1 z2 ∨ G.Adj x2 z1 ∨ G.Adj x2 z2) : False := by
  have hvx : G.Adj v x := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have hvy : G.Adj v y := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have hvz : G.Adj v z := (mem_of_filter_eq3 G S hNv' (by simp)).2
  have no_share : ∀ {u1 u2 w1 w2 p1 p2 : V},
      u1 ∈ S → u2 ∈ S → w1 ∈ S → w2 ∈ S → p1 ∈ S → p2 ∈ S →
      S.filter (G.Adj x) = {v, u1, u2} → u1 ≠ u2 →
      S.filter (G.Adj y) = {v, w1, w2} → w1 ≠ w2 →
      S.filter (G.Adj z) = {v, p1, p2} → p1 ≠ p2 →
      G.Adj u1 w1 → ¬ G.Adj u1 p1 := by
    intro u1 u2 w1 w2 p1 p2 hu1 _ hw1 _ hp1 _ hNu _ hNw _ hNp _ h1 h2
    have hxu1 : G.Adj x u1 := (mem_of_filter_eq3 G S hNu (by simp)).2
    have hyw1 : G.Adj y w1 := (mem_of_filter_eq3 G S hNw (by simp)).2
    have hzp1 : G.Adj z p1 := (mem_of_filter_eq3 G S hNp (by simp)).2
    have hp1x : p1 ≠ x := fun h => by subst h; exact not_adj_of_tri G tri hvx hvz hzp1.symm
    have hp1w1 : p1 ≠ w1 := fun h => by
      subst p1
      have hwv : w1 ≠ v := by
        intro hv0
        have hc3 : ({v, w1, w2} : Finset V).card = 3 := by rw [← hNw]; exact hdeg3 y hy
        rw [hv0] at hc3
        have : ({v, v, w2} : Finset V) = {v, w2} := by ext t; simp
        rw [this] at hc3; have := card_insert_le v {w2}; simp at this; omega
      exact no_c4 hy hz hv hw1 hyz hwv.symm hvy.symm hyw1 hvz.symm hzp1
    exact no_c5_star hv hy hw1 hu1 hx hz hp1
      hvy hyw1 h1.symm hxu1.symm hvx.symm hvz hyz.symm hxz.symm h2 hp1w1 hp1x hzp1
  have hNx_sw : S.filter (G.Adj x) = {v, x2, x1} := hNx'.trans (triple_swap23 v x1 x2)
  have hNy_sw : S.filter (G.Adj y) = {v, y2, y1} := hNy'.trans (triple_swap23 v y1 y2)
  have hNz_sw : S.filter (G.Adj z) = {v, z2, z1} := hNz'.trans (triple_swap23 v z1 z2)
  have hAC_sw : G.Adj x2 z1 ∨ G.Adj x2 z2 ∨ G.Adj x1 z1 ∨ G.Adj x1 z2 := by
    rcases hAC with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  have hAB' : ∃ u1 u2 w1 w2, u1 ∈ S ∧ u2 ∈ S ∧ w1 ∈ S ∧ w2 ∈ S ∧
      S.filter (G.Adj x) = {v, u1, u2} ∧ u1 ≠ u2 ∧
      S.filter (G.Adj y) = {v, w1, w2} ∧ w1 ≠ w2 ∧
      G.Adj u1 w1 ∧ (G.Adj u1 z1 ∨ G.Adj u1 z2 ∨ G.Adj u2 z1 ∨ G.Adj u2 z2) := by
    rcases hAB with h | h | h | h
    · exact ⟨x1, x2, y1, y2, hx1, hx2, hy1, hy2, hNx', hx12, hNy', hy12, h, hAC⟩
    · exact ⟨x1, x2, y2, y1, hx1, hx2, hy2, hy1, hNx', hx12, hNy_sw, hy12.symm, h, hAC⟩
    · exact ⟨x2, x1, y1, y2, hx2, hx1, hy1, hy2, hNx_sw, hx12.symm, hNy', hy12, h, hAC_sw⟩
    · exact ⟨x2, x1, y2, y1, hx2, hx1, hy2, hy1, hNx_sw, hx12.symm, hNy_sw, hy12.symm, h, hAC_sw⟩
  obtain ⟨u1, u2, w1, w2, hu1, hu2, hw1, hw2, hNu, hu12, hNw, hw12, h1, hAC'⟩ := hAB'
  have hAC'' : ∃ p1 p2, p1 ∈ S ∧ p2 ∈ S ∧ S.filter (G.Adj z) = {v, p1, p2} ∧ p1 ≠ p2 ∧
      (G.Adj u1 p1 ∨ G.Adj u2 p1) := by
    rcases hAC' with h | h | h | h
    · exact ⟨z1, z2, hz1, hz2, hNz', hz12, Or.inl h⟩
    · exact ⟨z2, z1, hz2, hz1, hNz_sw, hz12.symm, Or.inl h⟩
    · exact ⟨z1, z2, hz1, hz2, hNz', hz12, Or.inr h⟩
    · exact ⟨z2, z1, hz2, hz1, hNz_sw, hz12.symm, Or.inr h⟩
  obtain ⟨p1, p2, hp1, hp2, hNp, hp12, h2 | h2⟩ := hAC''
  · exact no_share hu1 hu2 hw1 hw2 hp1 hp2 hNu hu12 hNw hw12 hNp hp12 h1 h2
  · exact kill_two_match_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
      hv hx hy hz hu1 hu2 hw1 hw2 hp1 hp2 hNv' hxy hxz hyz hNu hu12 hNw hw12 hNp hp12 h1 h2

private lemma total_ge_10n_sub_20k (tri : G.CliqueFree 3) :
    ∀ (m : ℕ) (S : Finset V) (k : ℕ), S.card = m → Avoid G S (k + 1) →
      10 * S.card ≤ total G S + 20 * k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S k hSm avo
    by_contra! hbad
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      subst hempty; simp at hbad
    have hk_pos : 1 ≤ k := by
      by_contra! hk0
      have hk' : k = 0 := by omega
      subst hk'
      obtain ⟨v, hv⟩ := hSne
      have h1 := avo {v} (singleton_subset_iff.mpr hv) (by
        intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim)
      simp at h1
    have kill_by_indep : ∀ (I : Finset V), I ⊆ S → I.Nonempty → G.IsIndepSet (I : Set V) →
        10 * (cnbhd G S I).card + total G (cnbhd G S I) ≤
          2 * (∑ x ∈ cnbhd G S I, deg G S x) + 20 * I.card → False := by
      intro I hIS hIne hIind hineq
      obtain ⟨hIk, havo'⟩ := avoid_sdiff_cnbhd G S hIS hIind avo
      let X := cnbhd G S I
      have hXS : X ⊆ S := cnbhd_subset G S I
      have hXpos : 0 < X.card := lt_of_lt_of_le (card_pos.mpr hIne) (card_le_card (subset_cnbhd G S hIS))
      have hcard : (S \ X).card + X.card = S.card := card_sdiff_add_card_eq_card hXS
      have hlt : (S \ X).card < m := by omega
      have havo'' : Avoid G (S \ X) ((k - I.card) + 1) := by
        convert havo' using 1; omega
      have hih := ih (S \ X).card hlt (S \ X) (k - I.card) rfl havo''
      have htot := total_sdiff_eq G S hXS
      dsimp only [X] at hcard htot hih
      omega
    have hstep1 : ∀ v ∈ S, (∑ y ∈ S, if G.Adj v y then deg G S y else 0) + 6 ≤ 5 * deg G S v := by
      intro v hv
      have hrs := rest_size G S v hv
      have hlt : (rest G S v).card < m := by omega
      have hrav : Avoid G (rest G S v) ((k - 1) + 1) := by
        have := rest_avoid G S avo v hv
        convert this using 1; omega
      have hih := ih (rest G S v).card hlt (rest G S v) (k - 1) rfl hrav
      have hrt := rest_total G S tri v
      obtain ⟨q, hq⟩ := total_even G S
      omega
    have hsum_deg2 : ∑ v ∈ S, (∑ y ∈ S, if G.Adj v y then deg G S y else 0) =
        ∑ v ∈ S, deg G S v * deg G S v := by
      have hcond (x y : V) : (if G.Adj x y then deg G S y else 0) =
          (if G.Adj y x then 1 else 0) * deg G S y := by
        by_cases h : G.Adj x y <;> simp [G.adj_comm y x, h]
      rw [sum_comm]
      simp only [hcond, ← sum_mul, ← deg_sum]
    have hquad_nonneg : ∀ v ∈ S, (0 : ℤ) ≤ ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) := by
      intro v _
      have hd : deg G S v ≤ 2 ∨ 3 ≤ deg G S v := by omega
      rcases hd with h2 | h3
      · have : (deg G S v : ℤ) ≤ 2 := by exact_mod_cast h2
        nlinarith
      · have : (3 : ℤ) ≤ (deg G S v : ℤ) := by exact_mod_cast h3
        nlinarith
    have hsum_quad : ∑ v ∈ S, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) ≤ 0 := by
      have h1 := sum_le_sum hstep1
      rw [sum_add_distrib, hsum_deg2, sum_const, smul_eq_mul, ← mul_sum] at h1
      have h1z : (∑ v ∈ S, (deg G S v : ℤ) * (deg G S v : ℤ)) + (S.card : ℤ) * 6 ≤
          5 * ∑ v ∈ S, (deg G S v : ℤ) := by exact_mod_cast h1
      have hexp : ∑ v ∈ S, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) =
          (∑ v ∈ S, (deg G S v : ℤ) * (deg G S v : ℤ)) - 5 * (∑ v ∈ S, (deg G S v : ℤ)) + (S.card : ℤ) * 6 := by
        have hpt : ∀ v, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) =
            (deg G S v : ℤ) * (deg G S v : ℤ) - 5 * (deg G S v : ℤ) + 6 := fun v => by ring
        simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      linarith
    have hdeg_23 : ∀ v ∈ S, deg G S v = 2 ∨ deg G S v = 3 := by
      intro v hv
      have h0 : ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) = 0 := by
        have hsum_eq : ∑ u ∈ S, ((deg G S u : ℤ) - 2) * ((deg G S u : ℤ) - 3) = 0 :=
          le_antisymm hsum_quad (sum_nonneg hquad_nonneg)
        exact (sum_eq_zero_iff_of_nonneg hquad_nonneg).mp hsum_eq v hv
      rcases mul_eq_zero.mp h0 with h2 | h3
      · left; omega
      · right; omega
    have hstep1_eq : ∀ v ∈ S, (∑ y ∈ S, if G.Adj v y then deg G S y else 0) + 6 = 5 * deg G S v := by
      have hsum_eq : ∑ v ∈ S, ((∑ y ∈ S, if G.Adj v y then deg G S y else 0) + 6) =
          ∑ v ∈ S, (5 * deg G S v) := by
        rw [sum_add_distrib, hsum_deg2, sum_const, smul_eq_mul, ← mul_sum]
        have hq0 : ∑ v ∈ S, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) = 0 :=
          sum_eq_zero fun v hv => by rcases hdeg_23 v hv with h | h <;> simp [h]
        have hexp : ∑ v ∈ S, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) =
            (∑ v ∈ S, (deg G S v : ℤ) * (deg G S v : ℤ)) - 5 * (∑ v ∈ S, (deg G S v : ℤ)) + (S.card : ℤ) * 6 := by
          have hpt : ∀ v, ((deg G S v : ℤ) - 2) * ((deg G S v : ℤ) - 3) =
              (deg G S v : ℤ) * (deg G S v : ℤ) - 5 * (deg G S v : ℤ) + 6 := fun v => by ring
          simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        have hz : (∑ v ∈ S, (deg G S v : ℤ) * (deg G S v : ℤ)) + (S.card : ℤ) * 6 =
            5 * ∑ v ∈ S, (deg G S v : ℤ) := by linarith
        exact_mod_cast hz
      intro v hv
      by_contra hne
      have hlt : (∑ y ∈ S, if G.Adj v y then deg G S y else 0) + 6 < 5 * deg G S v :=
        lt_of_le_of_ne (hstep1 v hv) hne
      have hsum_lt := sum_lt_sum hstep1 ⟨v, hv, hlt⟩
      omega
    have hnbr_deg2 : ∀ v ∈ S, deg G S v = 2 → ∀ y ∈ S, G.Adj v y → deg G S y = 2 := by
      intro v hv hdv y hy hvy
      have heq := hstep1_eq v hv
      have heq' : (∑ u ∈ S.filter (G.Adj v), deg G S u) + 6 = 5 * 2 := by
        simpa [sum_filter, hdv] using heq
      have hle : ∀ u ∈ S.filter (G.Adj v), 2 ≤ deg G S u := fun u hu => by
        rcases hdeg_23 u (mem_filter.mp hu).1 with h2 | h3 <;> omega
      have hsum2 : ∑ _u ∈ S.filter (G.Adj v), 2 = 4 := by
        rw [sum_const, smul_eq_mul]; change deg G S v * 2 = 4; rw [hdv]
      by_contra hne
      have hge3 : 3 ≤ deg G S y := by rcases hdeg_23 y hy with h2 | h3 <;> omega
      have hgt := sum_lt_sum hle ⟨y, mem_filter.mpr ⟨hy, hvy⟩, by omega⟩
      rw [hsum2] at hgt
      omega
    have hdeg3 : ∀ v ∈ S, deg G S v = 3 := by
      intro v hv
      rcases hdeg_23 v hv with h2 | h3
      · exfalso
        let I := S.filter (G.Adj v)
        have hIS : I ⊆ S := filter_subset _ _
        have hIc : I.card = 2 := h2
        have hIind : G.IsIndepSet (I : Set V) :=
          (G.isIndepSet_neighborSet_of_triangleFree tri v).mono fun _ h => (mem_filter.mp h).2
        obtain ⟨a, b, hab, hIeq⟩ := card_eq_two.mp hIc
        have haI : a ∈ I := hIeq ▸ by simp
        have hbI : b ∈ I := hIeq ▸ by simp
        have haS : a ∈ S := hIS haI
        have hbS : b ∈ S := hIS hbI
        have hva : G.Adj v a := (mem_filter.mp haI).2
        have hvb : G.Adj v b := (mem_filter.mp hbI).2
        have hda : deg G S a = 2 := hnbr_deg2 v hv h2 a haS hva
        have hdb : deg G S b = 2 := hnbr_deg2 v hv h2 b hbS hvb
        let X := cnbhd G S I
        have hXdeg : ∀ x ∈ X, deg G S x = 2 := by
          intro x hx
          obtain ⟨hxS, hxI | ⟨u, huI, hux⟩⟩ := mem_filter.mp hx
          · exact hnbr_deg2 v hv h2 x hxS (mem_filter.mp hxI).2
          · have hu2 : deg G S u = 2 := hnbr_deg2 v hv h2 u (hIS huI) (mem_filter.mp huI).2
            exact hnbr_deg2 u (hIS huI) hu2 x hxS hux
        have hXsub : X ⊆ {a, b, v} ∪ ((S.filter (G.Adj a)).erase v) ∪ ((S.filter (G.Adj b)).erase v) := by
          intro x hx
          obtain ⟨hxS, hxI | ⟨u, huI, hux⟩⟩ := mem_filter.mp hx
          · rw [hIeq, mem_insert, mem_singleton] at hxI
            rcases hxI with h | h <;> simp [h]
          · rw [hIeq, mem_insert, mem_singleton] at huI
            by_cases hxv : x = v
            · subst hxv; simp
            · rcases huI with hu | hu <;> rw [hu] at hux
              · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨hxS, hux⟩⟩))
              · exact mem_union_right _ (mem_erase.mpr ⟨hxv, mem_filter.mpr ⟨hxS, hux⟩⟩)
        have hvNa : v ∈ S.filter (G.Adj a) := mem_filter.mpr ⟨hv, hva.symm⟩
        have hvNb : v ∈ S.filter (G.Adj b) := mem_filter.mpr ⟨hv, hvb.symm⟩
        have hXcard : X.card ≤ 5 := by
          calc X.card ≤ ({a, b, v} ∪ ((S.filter (G.Adj a)).erase v) ∪ ((S.filter (G.Adj b)).erase v)).card :=
                card_le_card hXsub
            _ ≤ ({a, b, v} ∪ ((S.filter (G.Adj a)).erase v)).card + ((S.filter (G.Adj b)).erase v).card :=
                card_union_le _ _
            _ ≤ ({a, b, v} : Finset V).card + ((S.filter (G.Adj a)).erase v).card +
                  ((S.filter (G.Adj b)).erase v).card := Nat.add_le_add_right (card_union_le _ _) _
            _ ≤ 3 + 1 + 1 := by
                have h3 : ({a, b, v} : Finset V).card ≤ 3 :=
                  (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
                have ha1 : ((S.filter (G.Adj a)).erase v).card = 1 := by
                  rw [card_erase_of_mem hvNa]; change deg G S a - 1 = 1; omega
                have hb1 : ((S.filter (G.Adj b)).erase v).card = 1 := by
                  rw [card_erase_of_mem hvNb]; change deg G S b - 1 = 1; omega
                omega
        have hsumX : ∑ x ∈ X, deg G S x = 2 * X.card := by
          rw [sum_congr rfl hXdeg, sum_const, smul_eq_mul, Nat.mul_comm]
        have htotX : total G X ≤ 2 * X.card := (total_le_sum_deg G S (cnbhd_subset G S I)).trans hsumX.le
        dsimp only [X] at hXcard hsumX htotX
        exact kill_by_indep I hIS (card_pos.mp (by omega)) hIind (by rw [hsumX, hIc]; omega)
      · exact h3
    have kill_3reg : ∀ (I : Finset V), I ⊆ S → I.Nonempty → G.IsIndepSet (I : Set V) →
        4 * (cnbhd G S I).card + total G (cnbhd G S I) ≤ 20 * I.card → False := by
      intro I hIS hIne hIind hle
      have hsumX : ∑ x ∈ cnbhd G S I, deg G S x = 3 * (cnbhd G S I).card := by
        rw [sum_congr rfl fun x hx => hdeg3 x (cnbhd_subset G S I hx), sum_const, smul_eq_mul, Nat.mul_comm]
      exact kill_by_indep I hIS hIne hIind (by rw [hsumX]; omega)
    have no_c4 : ∀ {u1 u2 v1 v2 : V}, u1 ∈ S → u2 ∈ S → v1 ∈ S → v2 ∈ S →
        u1 ≠ u2 → v1 ≠ v2 → G.Adj u1 v1 → G.Adj u1 v2 → G.Adj u2 v1 → ¬ G.Adj u2 v2 :=
      fun hu1 hu2 hv1 hv2 hu12 hv12 h11 h12 h21 =>
        no_c4_of_kill3 G S tri hdeg3 kill_3reg hu1 hu2 hv1 hv2 hu12 hv12 h11 h12 h21
    have no_c5_star : ∀ {v0 v1 v2 v3 v4 x0 x3 : V},
        v0 ∈ S → v1 ∈ S → v2 ∈ S → v3 ∈ S → v4 ∈ S → x0 ∈ S → x3 ∈ S →
        G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
        G.Adj v0 x0 → x0 ≠ v1 → x0 ≠ v4 → G.Adj v3 x3 → x3 ≠ v2 → x3 ≠ v4 → ¬ G.Adj x0 x3 :=
      fun hv0 hv1 hv2 hv3 hv4 hx0 hx3 e01 e12 e23 e34 e40 ex0 hx01 hx04 ex3 hx32 hx34 =>
        no_c5_star_of_no_c4 G S tri hdeg3 kill_3reg no_c4 hv0 hv1 hv2 hv3 hv4 hx0 hx3
          e01 e12 e23 e34 e40 ex0 hx01 hx04 ex3 hx32 hx34
    obtain ⟨v, hv⟩ := hSne
    obtain ⟨a, b, c, hab, hac, hbc, hNv⟩ := card_eq_three.mp (hdeg3 v hv)
    have haS : a ∈ S := (mem_of_filter_eq3 G S hNv (by simp)).1
    have hbS : b ∈ S := (mem_of_filter_eq3 G S hNv (by simp)).1
    have hcS : c ∈ S := (mem_of_filter_eq3 G S hNv (by simp)).1
    have hva : G.Adj v a := (mem_of_filter_eq3 G S hNv (by simp)).2
    have hvb : G.Adj v b := (mem_of_filter_eq3 G S hNv (by simp)).2
    have hvc : G.Adj v c := (mem_of_filter_eq3 G S hNv (by simp)).2
    have get_two : ∀ x ∈ S, G.Adj v x → ∃ x1 x2 : V, x1 ∈ S ∧ x2 ∈ S ∧ x1 ≠ x2 ∧
        S.filter (G.Adj x) = {v, x1, x2} := by
      intro x hx hvx
      have hvNx : v ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hv, hvx.symm⟩
      have he2 : ((S.filter (G.Adj x)).erase v).card = 2 := by
        rw [card_erase_of_mem hvNx]; change deg G S x - 1 = 2; rw [hdeg3 x hx]
      obtain ⟨x1, x2, hx12, heq⟩ := card_eq_two.mp he2
      have hx1 : x1 ∈ (S.filter (G.Adj x)).erase v := heq ▸ by simp
      have hx2 : x2 ∈ (S.filter (G.Adj x)).erase v := heq ▸ by simp
      refine ⟨x1, x2, (mem_filter.mp (mem_of_mem_erase hx1)).1, (mem_filter.mp (mem_of_mem_erase hx2)).1, hx12, ?_⟩
      rw [← insert_erase hvNx, heq]
    obtain ⟨a1, a2, ha1, ha2, ha12, hNa⟩ := get_two a haS hva
    obtain ⟨b1, b2, hb1, hb2, hb12, hNb⟩ := get_two b hbS hvb
    obtain ⟨c1, c2, hc1, hc2, hc12, hNc⟩ := get_two c hcS hvc
    let eAB : Prop := G.Adj a1 b1 ∨ G.Adj a1 b2 ∨ G.Adj a2 b1 ∨ G.Adj a2 b2
    let eAC : Prop := G.Adj a1 c1 ∨ G.Adj a1 c2 ∨ G.Adj a2 c1 ∨ G.Adj a2 c2
    let eBC : Prop := G.Adj b1 c1 ∨ G.Adj b1 c2 ∨ G.Adj b2 c1 ∨ G.Adj b2 c2
    have hNv_b : S.filter (G.Adj v) = {b, a, c} := hNv.trans (triple_swap12 a b c)
    have hNv_c : S.filter (G.Adj v) = {c, a, b} := hNv.trans (triple_rot1 a b c)
    have hNv_ac : S.filter (G.Adj v) = {a, c, b} := hNv.trans (triple_swap23 a b c)
    have hNv_bc : S.filter (G.Adj v) = {b, c, a} := hNv.trans (triple_rot2 a b c)
    by_cases hAB : eAB
    · by_cases hAC : eAC
      · exact kill_pair_from_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
          hv haS hbS hcS ha1 ha2 hb1 hb2 hc1 hc2 hNv hab hac hbc hNa ha12 hNb hb12 hNc hc12 hAB hAC
      · by_cases hBC : eBC
        · have hBA : G.Adj b1 a1 ∨ G.Adj b1 a2 ∨ G.Adj b2 a1 ∨ G.Adj b2 a2 := by
            rcases hAB with h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inr h.symm))
          exact kill_pair_from_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
            hv hbS haS hcS hb1 hb2 ha1 ha2 hc1 hc2 hNv_b hab.symm hbc hac hNb hb12 hNa ha12 hNc hc12 hBA hBC
        · exact kill_at_most_one_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
            hv haS hbS hcS ha1 ha2 hb1 hb2 hc1 hc2 hNv hab hac hbc hNa ha12 hNb hb12 hNc hc12 hAC hBC
    · by_cases hAC : eAC
      · by_cases hBC : eBC
        · have hCA : G.Adj c1 a1 ∨ G.Adj c1 a2 ∨ G.Adj c2 a1 ∨ G.Adj c2 a2 := by
            rcases hAC with h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inr h.symm))
          have hCB : G.Adj c1 b1 ∨ G.Adj c1 b2 ∨ G.Adj c2 b1 ∨ G.Adj c2 b2 := by
            rcases hBC with h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inr h.symm))
          exact kill_pair_from_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
            hv hcS haS hbS hc1 hc2 ha1 ha2 hb1 hb2 hNv_c hac.symm hbc.symm hab hNc hc12 hNa ha12 hNb hb12 hCA hCB
        · have hnoCB : ¬ (G.Adj c1 b1 ∨ G.Adj c1 b2 ∨ G.Adj c2 b1 ∨ G.Adj c2 b2) := fun h => hBC (by
            rcases h with h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inr h.symm)))
          exact kill_at_most_one_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
            hv haS hcS hbS ha1 ha2 hc1 hc2 hb1 hb2 hNv_ac hac hab hbc.symm hNa ha12 hNc hc12 hNb hb12 hAB hnoCB
      · have hnoBA : ¬ (G.Adj b1 a1 ∨ G.Adj b1 a2 ∨ G.Adj b2 a1 ∨ G.Adj b2 a2) := fun h => hAB (by
          rcases h with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm)))
        have hnoCA : ¬ (G.Adj c1 a1 ∨ G.Adj c1 a2 ∨ G.Adj c2 a1 ∨ G.Adj c2 a2) := fun h => hAC (by
          rcases h with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm)))
        exact kill_at_most_one_of_no_c5 G S tri hdeg3 kill_3reg no_c4 no_c5_star
          hv hbS hcS haS hb1 hb2 hc1 hc2 ha1 ha2 hNv_bc hbc hab.symm hac.symm hNb hb12 hNc hc12 hNa ha12 hnoBA hnoCA

/- Step induction and Ramsey threshold tables -/

private lemma cert_next {k r t s u : ℕ} (check : verify k r t s u = true)
    (tri : G.CliqueFree 3)
    (prev : ∀ T : Finset V, Avoid G T k → T.card < r ∧ lb t T.card ≤ total G T)
    (S : Finset V) (avo : Avoid G S (k + 1)) :
    S.card < s ∧ lb u S.card ≤ total G S := by
  have hd : ∀ x ∈ S, deg G S x < k + 1 ∧ deg G S x < S.card ∧ S.card ≤ r + deg G S x := by
    intro x hx
    have hlt := degree_lt G S tri avo x
    have hrs := rest_size G S x hx
    have hr := (prev (rest G S x) (rest_avoid G S avo x hx)).1
    omega
  have havg : (∑ x ∈ S, (2 * deg G S x * deg G S x + lb t (S.card - deg G S x - 1))) ≤
      S.card * total G S := by
    rw [← sum_rest_total G S tri]
    refine sum_le_sum fun x hx => ?_
    have hrs := rest_size G S x hx
    have hlb := (prev (rest G S x) (rest_avoid G S avo x hx)).2
    have heq : S.card - deg G S x - 1 = (rest G S x).card := by omega
    rw [heq]
    exact Nat.add_le_add_left hlb _
  exact verified_bound S (deg G S) k r t s u S.card (total G S) check rfl rfl
    (total_even G S) (total_ge_10n_sub_20k G tri S.card S k rfl avo) hd havg

private def tab1 : ℕ := 0x100
private lemma base_case (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (avo : Avoid G S 1) :
    S.card < 1 ∧ lb tab1 S.card ≤ total G S := by
  have hempty : S = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hne
    have h1 := avo {v} (singleton_subset_iff.mpr hv) (by
      intro a ha b hb hne; simp at ha hb; exact (hne (ha.trans hb.symm)).elim)
    simp at h1
  subst hempty
  exact ⟨by simp, by simp [total, lb, slot, tab1]⟩

private def tab2 : ℕ := 0x201000000010000000100
private lemma row2 : verify 1 1 tab1 3 tab2 = true := by decide +kernel
private def tab3 : ℕ := 0xa01000004010000020101000001000000010000000100
private lemma row3 : verify 2 3 tab2 6 tab3 = true := by decide +kernel
private def tab4 : ℕ := 0x100140100000c010100060101000401010002010100000100000001000000010000000100
private lemma row4 : verify 3 6 tab3 9 tab4 = true := by decide +kernel
private def tab5 : ℕ := 0x34010000280100001e010000140100000e0101000801010006010100040101000201010000010000000100000001000000010000000100
private lemma row5 : verify 4 9 tab4 14 tab5 = true := by decide +kernel
private def tab6 : ℕ := 0x1005a0102004c0102003e02030032010000280100001e01000016010100100101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100
private lemma row6 : verify 5 14 tab5 19 tab6 = true := by decide +kernel
private def tab7 : ℕ := 0x1000000010084020300720203006202030054020300480304003c01000032010000280100001e01000018010100120101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100
private lemma row7 : verify 6 19 tab6 24 tab7 = true := by decide +kernel
private def tab8 : ℕ := 0x10000000100c2090e00ac0203009a0203008a0508007a0203006c0304005c02030052040500460100003c0100003201000028010000200101001a010100140101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100
private lemma row8 : verify 7 24 tab7 30 tab8 = true := by decide +kernel
private def tab9 : ℕ := 0x100000001011802030102030500ec020300d8020300c4020300b2020300a00304008e0203008205070074030400660304005c05060050010000460100003c0100003201000028010000220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row9 : verify 8 30 tab8 37 tab9 = true := by decide +kernel
private def tab9b : ℕ := 0x100000001011802030102030500ec020300d8020300c4020300b2020300a00304008e0203008205070074030400680100005c05060050010000460100003c0100003201000028010000220101001c01010016010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100

private lemma bump_9_26_tab_eq :
    (List.range 37).all (fun n => decide (n = 26) || decide (lb tab9b n = lb tab9 n)) = true := by
  decide +kernel

private lemma bump_9_26_lin :
    (List.range 9).all (fun d =>
      decide (94 + 2 * d ≤ 2 * d * d + lb tab8 (25 - d)) &&
      (decide (d = 2) || decide (d = 3) || decide (d = 4) ||
        decide (94 + 2 * d + 6 ≤ 2 * d * d + lb tab8 (25 - d)))) = true := by
  decide +kernel

private lemma bump_9_26 (G : SimpleGraph V) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (hrow8 : ∀ T : Finset V, Avoid G T 8 → T.card < 30 ∧ lb tab8 T.card ≤ total G T)
    (hrow9 : ∀ T : Finset V, Avoid G T 9 → T.card < 37 ∧ lb tab9 T.card ≤ total G T)
    (S : Finset V) (avo : Avoid G S 9) :
    S.card < 37 ∧ lb tab9b S.card ≤ total G S := by
  obtain ⟨hcard37, hlb9⟩ := hrow9 S avo
  refine ⟨hcard37, ?_⟩
  by_cases h26 : S.card = 26
  · have hlb9_26 : lb tab9 26 = 102 := by decide
    have hlb9b_26 : lb tab9b 26 = 104 := by decide
    rw [h26, hlb9_26] at hlb9
    rw [h26, hlb9b_26]
    by_contra! hlt
    obtain ⟨qW, hqW⟩ := total_even G S
    have hW : total G S = 102 := by omega
    have hlin_all : ∀ d < 9, 94 + 2 * d ≤ 2 * d * d + lb tab8 (25 - d) ∧
        (d ≠ 2 → d ≠ 3 → d ≠ 4 → 94 + 2 * d + 6 ≤ 2 * d * d + lb tab8 (25 - d)) := by
      have hspec := bump_9_26_lin
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hspec
      intro d hd
      obtain ⟨h1, h2⟩ := hspec d hd
      refine ⟨h1, fun hn2 hn3 hn4 => ?_⟩
      rcases h2 with ((h | h) | h) | h
      · exact (hn2 h).elim
      · exact (hn3 h).elim
      · exact (hn4 h).elim
      · exact h
    have hsum_ub : ∑ v ∈ S, (2 * deg G S v * deg G S v + lb tab8 (25 - deg G S v)) ≤ 2652 := by
      calc ∑ v ∈ S, (2 * deg G S v * deg G S v + lb tab8 (25 - deg G S v))
          ≤ ∑ v ∈ S, (2 * deg G S v * deg G S v + total G (rest G S v)) := by
            refine sum_le_sum fun v hv => ?_
            have hrs := rest_size G S v hv
            have hlb := (hrow8 (rest G S v) (rest_avoid G S avo v hv)).2
            have heq : 25 - deg G S v = (rest G S v).card := by omega
            rw [heq]
            exact Nat.add_le_add_left hlb _
        _ = S.card * total G S := sum_rest_total G S tri
        _ = 2652 := by rw [h26, hW]
    have hsum_lin : ∑ v ∈ S, (94 + 2 * deg G S v) = 2648 := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
      change S.card * 94 + 2 * total G S = 2648
      rw [h26, hW]
    have hdeg_234 : ∀ v ∈ S, deg G S v = 2 ∨ deg G S v = 3 ∨ deg G S v = 4 := by
      intro v hv
      by_contra hnot
      push Not at hnot
      have hdv9 : deg G S v < 9 := degree_lt G S tri avo v
      have hv_ex := (hlin_all (deg G S v) hdv9).2 hnot.1 hnot.2.1 hnot.2.2
      have hsum_ge : 2648 + 6 ≤ ∑ u ∈ S, (2 * deg G S u * deg G S u + lb tab8 (25 - deg G S u)) := by
        rw [← hsum_lin, ← add_sum_erase _ _ hv, ← add_sum_erase _ (fun u => 2 * deg G S u * deg G S u + lb tab8 (25 - deg G S u)) hv]
        have herase : ∑ u ∈ S.erase v, (94 + 2 * deg G S u) ≤
            ∑ u ∈ S.erase v, (2 * deg G S u * deg G S u + lb tab8 (25 - deg G S u)) :=
          sum_le_sum fun u hu => (hlin_all (deg G S u) (degree_lt G S tri avo u)).1
        omega
      omega
    have hex_le3 : ∃ u ∈ S, deg G S u ≤ 3 := by
      by_contra hall4
      push Not at hall4
      have h4 : ∀ v ∈ S, deg G S v = 4 := fun v hv => by
        have := hall4 v hv
        rcases hdeg_234 v hv with h | h | h <;> omega
      have htot4 : total G S = 104 := by
        rw [total, sum_congr rfl h4, sum_const, smul_eq_mul, h26]
      omega
    obtain ⟨u, huS, hdu3⟩ := hex_le3
    have hsum_def : ∑ v ∈ S, (4 - deg G S v) = 2 := by
      have hadd : (∑ v ∈ S, (4 - deg G S v)) + total G S = ∑ _v ∈ S, 4 := by
        rw [total, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        rcases hdeg_234 v hv with h | h | h <;> omega
      rw [sum_const, smul_eq_mul, h26, hW] at hadd
      omega
    have hdef_nbr : ∑ y ∈ S.filter (G.Adj u), (4 - deg G S y) ≤ 2 - (4 - deg G S u) := by
      have hsub : S.filter (G.Adj u) ⊆ S.erase u := by
        intro y hy
        obtain ⟨hyS, huy⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨fun h => G.loopless.irrefl u (h ▸ huy), hyS⟩
      have hle := sum_le_sum_of_subset (f := fun y => 4 - deg G S y) hsub
      have her := add_sum_erase S (fun y => 4 - deg G S y) huS
      omega
    have hnbr_sum : 4 * deg G S u - (2 - (4 - deg G S u)) ≤
        ∑ y ∈ S, if G.Adj u y then deg G S y else 0 := by
      have hsf : (∑ y ∈ S, if G.Adj u y then deg G S y else 0) =
          ∑ y ∈ S.filter (G.Adj u), deg G S y := (sum_filter _ _).symm
      rw [hsf]
      have hadd : (∑ y ∈ S.filter (G.Adj u), (4 - deg G S y)) +
          (∑ y ∈ S.filter (G.Adj u), deg G S y) = ∑ _y ∈ S.filter (G.Adj u), 4 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y hy => ?_
        rcases hdeg_234 y (mem_filter.mp hy).1 with h | h | h <;> omega
      rw [sum_const, smul_eq_mul] at hadd
      change (∑ y ∈ S.filter (G.Adj u), (4 - deg G S y)) +
        (∑ y ∈ S.filter (G.Adj u), deg G S y) = deg G S u * 4 at hadd
      omega
    have hrt := rest_total G S tri u
    have hrs := rest_size G S u huS
    have hrlb := (hrow8 (rest G S u) (rest_avoid G S avo u huS)).2
    have hlb8_23 : lb tab8 23 = 92 := by decide
    have hlb8_22 : lb tab8 22 = 82 := by decide
    rcases hdeg_234 u huS with h2 | h3 | h4
    · have hrc : (rest G S u).card = 23 := by omega
      rw [hrc, hlb8_23] at hrlb
      omega
    · have hrc : (rest G S u).card = 22 := by omega
      rw [hrc, hlb8_22] at hrlb
      omega
    · omega
  · have hspec := bump_9_26_tab_eq
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hspec
    have heq : lb tab9b S.card = lb tab9 S.card := (hspec S.card hcard37).resolve_left h26
    rw [heq]; exact hlb9

private def tab10 : ℕ := 0x1000000010000000101760203015c020301440304012c0203011603040100030400ec040500d6020300c8050700b8030400a80304009a0405008c0405007e04050070030400660607005a01000050010000460100003c010000320100002a010100240101001e0101001801010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row10 : verify 9 37 tab9b 44 tab10 = true := by decide +kernel
private def tab11 : ℕ := 0x1000000010000000101f2080b01d4020301b80203019e030401840304016c030401540e11013c070b012a050701180d110104030400f0030400e0030400d0030400c0040500b0040500a207080094070900880506007a04050070070800640100005a01000050010000460100003c010000320100002c01010026010100200101001a0101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row11 : verify 10 44 tab10 52 tab11 = true := by decide +kernel
private def tab12 : ℕ := 0x10000000100000001029005070270050702500304023428350216030401fa030401de0d1001c6070a01b0070a0198030401820405016a04050154030401420b0e012e0304011c04050108030400f8060700e6040500d6040500c6030400ba050600aa0506009c03040090040500840506007a0f11006e010000640100005a01000050010000460100003c010000340101002e01010028010100220101001c010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row12 : verify 11 52 tab11 61 tab12 = true := by decide +kernel
private def tab13 : ℕ := 0x100000001000000010000000103360a0d0314192202f21e2902d0070902b205070296090d027a0304025e07090242030402280709020c040501f2040501da050701c4030401ac03040198070901820506016a030401580405014404050132232c011e0405010e070800fe040500ee050600dc040500ce050600c0050600b41d2200a60405009a0506008e06070084191c00780100006e010000640100005a01000050010000460100003c01000036010100300101002a010100240101001e01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row13 : verify 12 61 tab12 70 tab13 = true := by decide +kernel
private def tab14 : ℕ := 0x10000000100000001000000010000000103e4050703c2050703a01b26037e1319035c0304033c080b031c030402fc040502dc070902be030402a2070902880d11026c040502500304023a0709022004050206050601ec030401d6040501c0040501ac13180196050601800506016e090b015c161b014804050136050601240809011204050104101300f4040500e6050600d8080900ca060700bc050600b0050600a4060700980708008c01000082010000780100006e010000640100005a01000050010000460100003e01010038010100320101002c01010026010100200101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row14 : verify 13 70 tab13 79 tab14 = true := by decide +kernel
private def tab15 : ℕ := 0x10000000100000001000000010000000104c00304049a030404740304044e0304042803040404030403e20b0f03c0030403a00304038211160360040503400405032403040308070902ea040502cc040502b0050602940709027a040502600304024a0f130232090b021805060200050601ea040501d6040501c20b0d01aa040501980d0f0184060701700607015c0405014c0506013c0809012c1114011c0607010c050600fc050600ee070800e0050600d4070800c6060700b8060700ac050600a2080900960100008c01000082010000780100006e010000640100005a0100005001000046010000400101003a010100340101002e01010028010100220101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row15 : verify 14 79 tab14 89 tab15 = true := by decide +kernel
private def tab16 : ℕ := 0x10000000100000001000000010000000105c40203059c030405740304054c0304052603040502030404dc070904b4030404900405046e0304044c0304042c07090408040503e6040503c60f1303a40405038404050366040503480405032c03040312040502f8202702da050602be050602a20405028a04050274151a025c040502440607022a0405021605060200050601ea060701d4060701be050601ac0506019a050601880506017605060164050601540809014207080132060701220607011204050106060700f8090a00e8070800da060700ce050600c2060700b6060700ac090a00a0010000960100008c01000082010000780100006e010000640100005a0100005001000048010100420101003c01010036010100300101002a010100240101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row16 : verify 15 89 tab15 100 tab16 = true := by decide +kernel
private def tab17 : ℕ := 0x1000000010000000100000001000000010000000106dc030406ae040506820a0d0658030406300a0d06080a0d05e0030405ba0b0e05900405056a3d4c05441920051e040504f6040504d2040504ae0405048c040504680405044a151a042a0405040c040503ee090b03cc040503ac0506038e1519036e040503520304033a0405032005060304050602ea060702cc040502b60405029e050602860b0d026c050602540506023c050602280506021405060200050601ea050601d8060701c4060701b2060701a00f11018c0607017a0607016a090a0158070801480506013a0607012c090a011a0607010c090a00fe070800f2080900e4070800d8060700cc070800c0070800b60a0b00aa010000a0010000960100008c01000082010000780100006e010000640100005a010000500100004a010100440101003e01010038010100320101002c01010026010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row17 : verify 16 100 tab16 111 tab17 = true := by decide +kernel
private def tab18 : ℕ := 0x100000001000000010000000100000001000000010000000107fa171e07ca0405079a0304076e0709074204050716040506ea0d1006bc040506920405066a2129064004050618040505f0040505cc070905a8040505840405056204050540151a051a050604f4050604d0040504ae0506048c0607046a0405044c0405043004050412050603f40b0d03d6050603b6060703960405037e04050364101303480506032c06070310050602f6050602dc060702c4050602ae05060298050602800506026a08090254050602400708022a0506021605060202060701ee090a01da080901c6050601b4070801a2060701900506018005060172070801600a0b014e060701400708013005060124070801160c0d0108080900fa070800ee080900e0050600d6070800ca080900c00b0c00b4010000aa010000a0010000960100008c01000082010000780100006e010000640100005a010000520101004c01010046010100400101003a010100340101002e0101002801010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a010100080101000601010004010100020101000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row18 : verify 17 111 tab17 122 tab18 = true := by decide +kernel
private def tab19 : ℕ := 0x100000001000000010000000100000001000000010000000109400405090e040508de040508b00405088004050852171d0824171d07f6070907cc070907a20405077a0f1307500709072804050702040506d8222906ac0506068205060658040506320405060c050605e6050605c00405059e0405057e0405055c0405053a04050518040504f6050604d4060704b0060704900405047404050456050604380506041a060703fa060703dc050603be050603a2050603880b0d036e050603561317033c060703220506030a060702f2060702da050602c4060702ac05060296060702800607026a060702540607023e060702280506021607080202060701ee060701dc060701cc0b0d01bc080901a8080901960b0c0186080901760a0b016606070158070801480708013a0708012c0b0c011e070801100a0b0102060700f8090a00ea060700e0080900d4090a00ca0c0d00be010000b4010000aa010000a0010000960100008c01000082010000780100006e010000640100005a010000540101004e01010048010100420101003c01010036010100300101002a0101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a01010008010100060101000401010002010100000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row19 : verify 18 122 tab18 134 tab19 = true := by decide +kernel
private def tab20 : ℕ := 0x10000000100000001000000010000000100000001000000010ac604050a9407090a6407090a340a0d0a04070909d4040509a60709097a394a094c171d091c090b08ea050608ba090b088a0506085c0f13083004050804040507da090b07ae050607840405075e1e25073804050712040506ec090b06c40405069e04050678050606520506062c06070604050605e0040505c0040505a01317057e0e11055c0506053a06070518070804f6060704d4060704b405060494050604780b0d045a0506043e050604240b0d0406050603ea050603d0060703b63740039a06070380050603680607034e050603360607031e06070306070802ee070802d6070802be070802a6070802920607027c06070268080902520607023e0506022c0506021c070802080a0b01f4090a01e0060701ce060701be070801ae0b0c019e0809018e0a0b017e0809016e0708015e07080150080901420a0b01340e0f01260708011a0b0c010c06070102090a00f4060700ea090a00de0a0b00d40d0e00c8010000be010000b4010000aa010000a0010000960100008c01000082010000780100006e010000640100005c01010056010100500101004a010100440101003e01010038010100320101002c010100260101002401010022010100200101001e0101001c0101001a01010018010100160101001401010012010100100101000e0101000c0101000a0101000801010006010100040101000201010000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100
private lemma row20 : verify 19 134 tab19 147 tab20 = true := by decide +kernel

private lemma terminal20 (G : SimpleGraph V) [DecidableRel G.Adj] (tri : G.CliqueFree 3) :
    ∀ S : Finset V, Avoid G S 20 → S.card < 147 ∧ lb tab20 S.card ≤ total G S := by
  have c1 := base_case G
  have c2 := cert_next G row2 tri c1
  have c3 := cert_next G row3 tri c2
  have c4 := cert_next G row4 tri c3
  have c5 := cert_next G row5 tri c4
  have c6 := cert_next G row6 tri c5
  have c7 := cert_next G row7 tri c6
  have c8 := cert_next G row8 tri c7
  have c9 := cert_next G row9 tri c8
  have c9b := bump_9_26 G tri c8 c9
  have c10 := cert_next G row10 tri c9b
  have c11 := cert_next G row11 tri c10
  have c12 := cert_next G row12 tri c11
  have c13 := cert_next G row13 tri c12
  have c14 := cert_next G row14 tri c13
  have c15 := cert_next G row15 tri c14
  have c16 := cert_next G row16 tri c15
  have c17 := cert_next G row17 tri c16
  have c18 := cert_next G row18 tri c17
  have c19 := cert_next G row19 tri c18
  have c20 := cert_next G row20 tri c19
  exact c20

private lemma threshold_of_avoid {n k : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ¬ Avoid G Finset.univ k) :
    k ≤ Erdos151.H n := by
  classical
  have hmem : k ∈ { m : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet m s } := by
    intro G hcf
    by_contra hno
    apply h G hcf
    intro I _ hI
    by_contra hge
    push Not at hge
    obtain ⟨J, hJI, hJk⟩ := Finset.exists_subset_card_eq hge
    exact hno ⟨J, hI.mono (Finset.coe_subset.mpr hJI), hJk⟩
  have hbdd : BddAbove { m : ℕ | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet m s } := by
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨s, _, hsc⟩ := hm (⊥ : SimpleGraph (Fin n)) (by
      intro t ht
      have hle : t.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact ht.1 ha hb hab
      have := ht.2; omega)
    have : s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ s)
    simp at this; omega
  exact le_csSup hbdd hmem

private lemma threshold20 {n : ℕ} (hn : 147 ≤ n) : 20 ≤ Erdos151.H n :=
  threshold_of_avoid fun G hcf havo => by
    classical
    have hlt := (terminal20 G hcf Finset.univ havo).1
    simp at hlt; omega

end RamseyWeight151Sharp


namespace LocalTriangleUniv

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

variable {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {x y z : Fin n}

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {K A : Finset (Fin n)} (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

-- Part A: Universal `4 * n ≤ h^2 + h + 2` (generalizing `@Brian-Otten`'s `induced_charge_bound`)
private lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

private lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  exact hxy a (mem_erase.mpr ⟨fun e => hn (e ▸ hxa), ha⟩)
    b (mem_erase.mpr ⟨fun e => hn (e ▸ hxb), hb⟩) hxa hxb hab

private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

private lemma four_le (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall); omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree; omega
  omega

private lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := fun a ha b hb c hc =>
    h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := fun hx' =>
    hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

private lemma assigned_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) :
    ∃ z ∈ T.filter (G.Adj y), G.Adj x z := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    by_cases hay : a = y
    · subst a; exact hn ⟨b, mem_filter.mpr ⟨hb, hab⟩, hxb⟩
    by_cases hby : b = y
    · subst b; exact hn ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hxa⟩
    exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab
  have hle := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hle
  omega

private lemma assigned_card_le_deg (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card := by
  let A := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ A) : u ∉ T := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ A) : Assign G T u y := (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ A) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have hex : ∀ u ∈ A, ∃ z ∈ T.filter (G.Adj y), G.Adj u z :=
    fun _ hu => assigned_edge h hm (outside hu) (assigned hu)
  let _ : Nonempty (Fin n) := ⟨y⟩
  choose! f hf huf using hex
  change A.card ≤ (T.filter (G.Adj y)).card
  refine Finset.card_le_card_of_injOn f (fun u hu => hf u hu) ?_
  intro u hu v hv heq
  by_contra hne
  have huv := adj_of_same_assign h hm hy (outside hu) (outside hv)
    (assigned hu) (assigned hv) hne
  have hz : f u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf u hu)).2⟩
  have hvz : G.Adj v (f u) := by rw [heq]; exact huf v hv
  exact free_neighbors h4 y u (neighbor hu) v (neighbor hv) (f u) hz ⟨huv, huf u hu, hvz⟩

private lemma induced_charge_gen {T U : Finset (Fin n)} {dmax : ℕ}
    (h4 : G.CliqueFree 4) (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hTU : T ⊆ U) (hd : ∀ y ∈ T, (U.filter (G.Adj y)).card ≤ dmax) :
    4 * U.card ≤ (dmax + 4) * T.card := by
  let A := U \ T
  have hsub : A ⊆ univ \ T := sdiff_subset_sdiff_left T (subset_univ U)
  have hrow : ∀ x ∈ A, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card :=
    fun _ hx => four_le h hm (mem_sdiff.mp hx).2
  have hcol : ∀ y ∈ T, (A.filter (G.Adj y)).card +
      (A.filter (fun x => Assign G T x y)).card ≤ dmax := by
    intro y hy
    have ha : (A.filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card :=
      (card_le_card (filter_subset_filter _ hsub)).trans (assigned_card_le_deg h4 h hm hy)
    have hs : A.filter (G.Adj y) ⊆ (U.filter (G.Adj y)) \ (T.filter (G.Adj y)) := by
      intro z hz
      obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
      obtain ⟨hzU, hzT⟩ := mem_sdiff.mp hzA
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzU, hyz⟩, fun hzt => hzT (mem_filter.mp hzt).1⟩
    have hsum := Nat.add_le_add (card_le_card hs) ha
    rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) hTU)] at hsum
    exact hsum.trans (hd y hy)
  have hcount : 4 * A.card ≤ dmax * T.card := by
    calc 4 * A.card = ∑ _x ∈ A, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ A, ((T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card) := sum_le_sum hrow
      _ = ∑ y ∈ T, ((A.filter (G.Adj y)).card + (A.filter (fun x => Assign G T x y)).card) := by
            rw [sum_add_distrib, sum_add_distrib, transpose_edges G A T, transpose_count A T (Assign G T)]
      _ ≤ ∑ _y ∈ T, dmax := sum_le_sum hcol
      _ = dmax * T.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsize : A.card + T.card = U.card := card_sdiff_add_card_eq_card hTU
  nlinarith

private lemma induced_charge_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) :
    4 * n ≤ h * h + h + 2 := by
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = h - 1
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    change T.card = h - 1 at hv
    have hf : Free G T := free_neighbors h4 v
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs => (hcap S hs).trans hv.ge
    have hsub : T ⊆ univ.erase v := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, mem_univ _⟩
    have hdeg : ∀ y ∈ T, ((univ.erase v).filter (G.Adj y)).card ≤ h - 2 := by
      intro y hy
      have hvy : v ∈ univ.filter (G.Adj y) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩
      rw [filter_erase, card_erase_of_mem hvy]
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm hsub hdeg
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hv] at hb
    have hpos : 1 ≤ n := by
      have := Fintype.card_pos_iff.mpr ⟨v⟩; simp only [Fintype.card_fin] at this; omega
    zify [hh, hpos, show 1 ≤ h by omega] at hb ⊢
    nlinarith
  · let A := (univ : Finset (Fin n)).powerset.filter (Free G)
    have ha : A.Nonempty := ⟨∅, by simp [A, Free]⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A Finset.card ha
    have hf : Free G T := (mem_filter.mp hT).2
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs⟩)
    have hdeg : ∀ y ∈ T, (univ.filter (G.Adj y)).card ≤ h - 2 := by
      intro y _
      have hne : (univ.filter (G.Adj y)).card ≠ h - 1 := fun he => high ⟨y, he⟩
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm (subset_univ T) hdeg
    rw [card_univ, Fintype.card_fin] at hb
    have hTc := hcap T hf
    zify [hh, show 1 ≤ h by omega] at hb hTc ⊢
    nlinarith

-- Part B: Universal `∀ v, 4 * n + deg(v) + T(v) ≤ h^2 + 3 * h` (generalizing `@Brian-Otten`'s `weighted_bound`)
private lemma blocking_edge (h : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    (hx : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {p q : Fin n} (hxy : G.Adj x y) (hyp : G.Adj y p)
    (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ x ∉ S, ¬ Free G (insert x S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {h : ℕ} (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

private lemma weighted_bound_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [show ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card = 0 from hT0]
    have h4n := induced_charge_universal hh h4 hd hcap
    have hdv := hd v
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    have hdg : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) ≤ (h - 1) * S.card := by
      rw [transpose_edges, ← sum_add_distrib]
      have hcol : ∀ y ∈ S, ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := by
        intro y _
        have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
          intro z hz
          obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
          obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
        have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
        rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
        have := hd y; omega
      calc _ ≤ ∑ _y ∈ S, (h - 1) := sum_le_sum hcol
        _ = (h - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, show 1 ≤ h by omega] at hdg hcol hrow hlink hsize hquad ⊢
    nlinarith

private lemma isolated_no_firstCharge {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hs : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    {x y : Fin n} (hx : x ∉ S) (hy0 : (S.filter (G.Adj y)).card = 0) :
    ¬ FirstCharge G S x y := by
  intro hfc
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge hs hm hx
  by_cases hay : a = y
  · subst hay
    have hmem : b ∈ S.filter (G.Adj a) := mem_filter.mpr ⟨hb, hab⟩
    exact absurd (card_pos.mpr ⟨b, hmem⟩) (by omega)
  · by_cases hby : b = y
    · subst hby
      have hmem : a ∈ S.filter (G.Adj b) := mem_filter.mpr ⟨ha, hab.symm⟩
      exact absurd (card_pos.mpr ⟨a, hmem⟩) (by omega)
    · exact hfc.2.1 a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab

 /- Sharpened universal local-triangle bound: 4 * n + T(v) ≤ (h + 1)^2 -/
private lemma weighted_bound_tight {h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let N := univ.filter (G.Adj v)
  let T := ∑ y ∈ N, (N.filter (G.Adj y)).card
  change 4 * n + T ≤ (h + 1) * (h + 1)
  by_cases hT0 : T = 0
  · have h4n := induced_charge_universal (by omega) h4 hd hcap
    nlinarith
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := by
      intro hvS
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy => by
        rw [card_eq_zero]; ext z
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hz hyz
        exact hs v hvS y (hvs hy) z (hvs hz) ⟨(mem_filter.mp hy).2, (mem_filter.mp hz).2, hyz⟩
      have : T = 0 := sum_eq_zero hzero
      exact hT0 this
    have hScap := hcap S hs
    have hdeg_split : ∀ y ∈ S,
        ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := fun y _ => by
      have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
        intro z hz
        obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
        obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
      have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
      rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
      have := hd y; omega
    -- Per-column weight w(y) = 2 * d_out(y) + |A(y)| + |B(y)| + 2 * |S|
    let w : Fin n → ℕ := fun y =>
      2 * ((univ \ S).filter (G.Adj y)).card +
      ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card
    -- On S \ N: w(y) <= 4 * h - 4 (saving 2 per vertex via isolated_no_firstCharge!)
    have hw_out : ∀ y ∈ S \ N, w y ≤ 4 * h - 4 := fun y hy => by
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      have hds := hdeg_split y hyS
      by_cases hy0 : (S.filter (G.Adj y)).card = 0
      · have hA0 : ((univ \ S).filter (fun x => FirstCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0
        have hB0 : ((univ \ S).filter (fun x => SecondCharge G S x y)).card = 0 := by
          rw [card_eq_zero]; ext x
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx hsc
          exact isolated_no_firstCharge hs hm (mem_sdiff.mp hx).2 hy0 hsc.1
        dsimp only [w]; omega
      · have hcol := column_bound_gen (by omega) h4 hcap hs hyS
        dsimp only [w]; omega
    -- On N: w(y) + 2 * d_N(y) <= 4 * h - 2
    have hw_in : ∀ y ∈ N, w y + 2 * (N.filter (G.Adj y)).card ≤ 4 * h - 2 := fun y hy => by
      have hyS : y ∈ S := hvs hy
      have hds := hdeg_split y hyS
      have hNS : (N.filter (G.Adj y)).card ≤ (S.filter (G.Adj y)).card :=
        card_le_card (filter_subset_filter (G.Adj y) hvs)
      have hcol := column_bound_gen (by omega) h4 hcap hs hyS
      dsimp only [w]; omega
    have hsum_out : ∑ y ∈ S \ N, w y ≤ (S \ N).card * (4 * h - 4) := by
      calc ∑ y ∈ S \ N, w y ≤ ∑ _y ∈ S \ N, (4 * h - 4) := sum_le_sum hw_out
        _ = (S \ N).card * (4 * h - 4) := by rw [sum_const, smul_eq_mul]
    have hsum_in : (∑ y ∈ N, w y) + 2 * T ≤ N.card * (4 * h - 2) := by
      have h1 := sum_le_sum hw_in
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul] at h1
      exact h1
    have hsum_S : (∑ y ∈ S, w y) + 2 * T ≤ S.card * (4 * h - 4) + 2 * N.card := by
      have hpart := sum_sdiff hvs (f := w)
      have hcard := card_sdiff_add_card_eq_card hvs
      have hadd := Nat.add_le_add hsum_out hsum_in
      rw [← add_assoc, hpart] at hadd
      have hrhs : (S \ N).card * (4 * h - 4) + N.card * (4 * h - 2) =
          S.card * (4 * h - 4) + 2 * N.card := by
        have h44 : 4 ≤ 4 * h := by omega
        have h42 : 2 ≤ 4 * h := by omega
        zify [h44, h42] at hcard ⊢; nlinarith
      omega
    have hsum_w_eq : ∑ y ∈ S, w y =
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) := by
      dsimp only [w]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum,
          sum_const, smul_eq_mul, transpose_edges G (univ \ S) S,
          transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    rw [hsum_w_eq] at hsum_S
    have h44 : 4 ≤ 4 * h := by omega
    have h1h : 1 ≤ h := by omega
    zify [h44, h1h] at hScap hsum_S hrow hsize ⊢
    nlinarith


private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

private lemma exists_vertex_link_ge {G : SimpleGraph (Fin n)} (tri_lb : ℕ)
    (hcount : tri_lb * n < 3 * (G.cliqueFinset 3).card) :
    ∃ v : Fin n, 2 * (tri_lb + 1) ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hex : ∃ v : Fin n, tri_lb + 1 ≤ ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    by_contra! h
    have hsum : 3 * (G.cliqueFinset 3).card ≤ tri_lb * n := by
      calc 3 * (G.cliqueFinset 3).card
          = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
            have pt (K) (hK : K ∈ G.cliqueFinset 3) : (univ.filter (fun v => v ∈ K)).card = 3 := by
              have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
              rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
            rw [sum_congr rfl pt]; simp [Nat.mul_comm]
        _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
        _ ≤ ∑ _v : Fin n, tri_lb := sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
        _ = tri_lb * n := by simp [Nat.mul_comm]
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
  let N := univ.filter (G.Adj v)
  have link (K) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
    obtain ⟨hc, hvK⟩ := mem_filter.mp hK
    have hk := mem_cliqueFinset_iff.mp hc
    have he : N.filter (fun u => u ∈ K) = K.erase v := by
      ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
    rw [he, card_erase_of_mem hvK, hk.card_eq]
  have upper (y) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
    have hne := (mem_filter.mp hy).2.ne
    apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
    apply card_le_card
    intro K hK
    obtain ⟨ht, hyK⟩ := mem_filter.mp hK
    obtain ⟨hc, hvK⟩ := mem_filter.mp ht
    have hk := mem_cliqueFinset_iff.mp hc
    have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hvK, hyK, hz]
    · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
      simp [hne, Ne.symm hz'.1]
  calc 2 * (tri_lb + 1) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hv
    _ = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
    _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ _ := sum_le_sum upper


private lemma transversal_of_free_subset {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hf : Free G T)
    (hlone : ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hlone a (sub ha) b (sub hb) ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

/- Universal cover transfer -/
private lemma cover_transfer_universal {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    4 * (n - C.card) ≤ h * h + h + 2 ∧
    ∀ v ∉ C, 4 * (n - C.card) +
      (∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (h + 1) * (h + 1) := by
  let m := n - C.card
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  refine ⟨induced_charge_universal (by omega) hG'_4 hG'_deg hG'_cap, fun v hvC => ?_⟩
  let iv : Fin m := e.symm ⟨v, hvC⟩
  have hiv : emb iv = v := by change (e (e.symm ⟨v, hvC⟩)).val = v; simp
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap iv
  have hmap_N : (univ.filter (G'.Adj iv)).map emb = Cᶜ.filter (G.Adj v) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_compl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(e i).property, ?_⟩
      simpa [G', hiv] using hi
    · rintro ⟨hxC, hvx⟩
      refine ⟨e.symm ⟨x, hxC⟩, ?_, ?_⟩
      · show G.Adj (emb iv) (emb (e.symm ⟨x, hxC⟩))
        have hx' : emb (e.symm ⟨x, hxC⟩) = x := by change (e (e.symm ⟨x, hxC⟩)).val = x; simp
        rwa [hiv, hx']
      · change (e (e.symm ⟨x, hxC⟩)).val = x; simp
  have hT_eq : ∑ y ∈ univ.filter (G'.Adj iv), ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card =
      ∑ y ∈ Cᶜ.filter (G.Adj v), ((Cᶜ.filter (G.Adj v)).filter (G.Adj y)).card := by
    rw [← hmap_N, Finset.sum_map]
    refine sum_congr rfl fun y _ => ?_
    have hsub_map : ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).map emb =
        ((univ.filter (G'.Adj iv)).map emb).filter (G.Adj (emb y)) := by
      ext z
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨u, ⟨hu, hyu⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, hyu⟩
      · rintro ⟨⟨u, hu, rfl⟩, hyu⟩
        exact ⟨u, ⟨hu, hyu⟩, rfl⟩
    rw [← card_map emb, hsub_map]
  have hwb' : 4 * m + ∑ y ∈ univ.filter (G'.Adj iv),
      ((univ.filter (G'.Adj iv)).filter (G'.Adj y)).card ≤ (h + 1) * (h + 1) := by
    convert hwb
  rw [hT_eq] at hwb'
  exact hwb'

private lemma cover_kns_close {n h m0 t0 tri_lb m_min : ℕ} {G : SimpleGraph (Fin n)}
    (hh : 2 ≤ h)
    (h4 : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - h)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (hkns : ∀ m0' t0', 3 ≤ m0' → m0' ≤ n - C.card →
      (∀ t, 20 * m0' ≤ 27 * (h - 1) + 6 * t → t0' ≤ t) →
      t0' * (n - C.card).choose 3 ≤
        m0'.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)
    (hm0_3 : 3 ≤ m0) (hm0_le : m0 ≤ m_min)
    (ht0_ok : ∀ t, 20 * m0 ≤ 27 * (h - 1) + 6 * t → t0 ≤ t)
    (hnum : 2 * m0.choose 3 * tri_lb < t0 * (m_min - 1) * (m_min - 2))
    (hcontra : (h + 1) * (h + 1) < 4 * m_min + 2 * (tri_lb + 1)) :
    n - (m_min - 1) ≤ C.card := by
  by_contra! hlt
  let m := n - C.card
  have hm_ge : m_min ≤ m := by omega
  have hcard_compl : Fintype.card {x : Fin n // x ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : Fin m ≃ {x : Fin n // x ∉ C} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let emb : Fin m ↪ Fin n := ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hG'_4 : G'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  have hG'_deg : ∀ v : Fin m, (univ.filter (G'.Adj v)).card < h := by
    intro v
    have hmap : (univ.filter (G'.Adj v)).map emb ⊆ univ.filter (G.Adj (emb v)) := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hle := card_le_card hmap
    rw [card_map] at hle
    exact lt_of_le_of_lt hle (hdeg (emb v))
  have hG'_cap : ∀ U : Finset (Fin m), Free G' U → U.card ≤ h - 1 := by
    intro U hU
    have hfree : Free G (U.map emb) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
      exact hU a' ha' b' hb' c' hc' ⟨hab, hac, hbc⟩
    have hlone : ∀ a ∈ U.map emb, ∀ b ∈ U.map emb, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b := by
      intro a ha b hb hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      by_contra hno
      rcases hC (emb a') (emb b') hab hno with haC | hbC
      · exact (e a').property haC
      · exact (e b').property hbC
    have htr := transversal_of_free_subset hfree hlone
    rw [card_map] at htr
    omega
  have htri_eq : (G'.cliqueFinset 3).card = ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    apply Finset.card_bij (fun T _ => T.map emb)
    · intro T hT
      rw [mem_cliqueFinset_iff] at hT
      rw [mem_filter, mem_cliqueFinset_iff]
      refine ⟨⟨?_, by rw [card_map, hT.2]⟩, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
        exact hT.1 ha hb (fun h => hxy (congrArg emb h))
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨a, _, rfl⟩ := mem_map.mp hx
        exact (e a).property hxC
    · intro T1 _ T2 _ hEq
      ext a
      have := congrArg (fun S => emb a ∈ S) hEq
      simpa [mem_map] using this
    · intro T hT
      obtain ⟨hTcl, hTdisj⟩ := mem_filter.mp hT
      rw [mem_cliqueFinset_iff] at hTcl
      have hnotC : ∀ x ∈ T, x ∉ C := fun x hx hxC => (Finset.disjoint_left.mp hTdisj) hx hxC
      let T' : Finset (Fin m) := univ.filter (fun i => emb i ∈ T)
      have hmap_eq : T'.map emb = T := by
        ext x
        simp only [T', mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          refine ⟨e.symm ⟨x, hnotC x hx⟩, ?_, ?_⟩
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val ∈ T; simpa using hx
          · change (e (e.symm ⟨x, hnotC x hx⟩)).val = x; simp
      refine ⟨T', ?_, hmap_eq⟩
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        exact hTcl.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (emb.injective h))
      · have := congrArg Finset.card hmap_eq
        rw [card_map, hTcl.2] at this
        exact this
  have hl := hkns m0 t0 hm0_3 (by omega) ht0_ok
  rw [← htri_eq] at hl
  have hsix := six_mul_choose_three m
  have hlow : m * (m_min - 1) * (m_min - 2) ≤ 6 * m.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have htri : tri_lb * m < 3 * (G'.cliqueFinset 3).card := by
    have hm_pos : 0 < m := by omega
    have hmul : 2 * m0.choose 3 * (tri_lb * m) < 2 * m0.choose 3 * (3 * (G'.cliqueFinset 3).card) := by
      have h1 : t0 * (m * (m_min - 1) * (m_min - 2)) ≤ 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by
        calc t0 * (m * (m_min - 1) * (m_min - 2))
            ≤ t0 * (6 * m.choose 3) := Nat.mul_le_mul_left t0 hlow
          _ = 6 * (t0 * m.choose 3) := by ring
          _ ≤ 6 * (m0.choose 3 * (G'.cliqueFinset 3).card) := Nat.mul_le_mul_left 6 hl
          _ = 6 * m0.choose 3 * (G'.cliqueFinset 3).card := by ring
      have h2 : 2 * m0.choose 3 * tri_lb * m < t0 * (m_min - 1) * (m_min - 2) * m :=
        Nat.mul_lt_mul_of_pos_right hnum hm_pos
      linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨v, hv⟩ := exists_vertex_link_ge tri_lb htri
  have hwb := weighted_bound_tight hh hG'_4 hG'_deg hG'_cap v
  let T := ∑ y ∈ univ.filter (G'.Adj v), ((univ.filter (G'.Adj v)).filter (G'.Adj y)).card
  have hT_ge : 2 * (tri_lb + 1) ≤ T := by convert hv
  have hwb' : 4 * m + T ≤ (h + 1) * (h + 1) := by convert hwb
  omega

end LocalTriangleUniv

end

open Finset SimpleGraph
open scoped Classical

/-- Residual lone-edge `K_4`-free graphs at `Erdos151.H n = 19` on `106 ≤ n ≤ 145` (`147 ≤ n ≤ 155`
eliminated via `R(3, 20) ≤ 147`), carrying the sharpened cover lower bound `n - 89 ≤ C.card`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 19 → 106 ≤ n → n ≤ 145 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 19) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 89 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
    cliqueTransversalNumber G ≤ n - 19

/-- Top surviving order `n = 146` of lone-edge `K_4`-free `Erdos151.H n = 19` (`147 ≤ n ≤ 155`
eliminated via `R(3, 20) ≤ 147`), carrying `57 ≤ C.card` (`146 - 89 ≤ C.card`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 146)),
    Erdos151.H 146 = 19 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin 146),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 19) →
    (¬ ∃ R : SimpleGraph (Fin 146), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 145 = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 146), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin 146),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      57 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ 146 - C.card →
        (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
        t0 * (146 - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card)) →
    cliqueTransversalNumber G ≤ 146 - 19

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hlo h146 n hH h106 _h155 G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases hge147 : 147 ≤ n
  · have h20 := RamseyWeight151Sharp.threshold20 hge147
    omega
  · by_contra hfail
    have hcov' : ∀ C : Finset (Fin n),
        (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
        n - 89 ≤ C.card ∧
        (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
          (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
          t0 * (n - C.card).choose 3 ≤
            m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) := fun C hC => by
      obtain ⟨_, hkns, _⟩ := hcov C hC
      have h89 := LocalTriangleUniv.cover_kns_close (h := 19) (m0 := 31) (t0 := 23) (tri_lb := 20) (m_min := 90)
        (by decide) h4 hdeg hfail C hC hkns (by decide) (by decide) (fun t ht => by omega) (by decide) (by decide)
      exact ⟨h89, hkns⟩
    by_cases hn146 : n = 146
    · subst hn146
      exact hfail (h146 G hH h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')
    · exact hfail (hlo n hH h106 (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov')

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
