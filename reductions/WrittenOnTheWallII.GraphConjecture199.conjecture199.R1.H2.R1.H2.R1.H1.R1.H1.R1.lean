-- Credit: @tals202
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

/-!
Structural reduction for the compact triangle-free five-cycle leaf of Written on the Wall II #199.

We prove three general structural theorems valid across the entire compact leaf (`κ ≥ 4`,
`|V| ≤ 5(κ - 1)`):
1. Double-star deficit bound: for any independent set `I`,
   `(2 * κ + 1) * |I| + 2 * κ + 1 ≤ |V| * (κ + 1)`,
   yielding `2 * κ + 5 ≤ |V|` when `κ + 2 ≤ α(G)`.
2. Full 1-toughness: every nonempty cut `U` satisfies `c(G - U) ≤ |U|`, strictly upgrading the
   scatter bound `c(G - U) ≤ |U| + 1`.
3. Dominating longest path: whenever `|V| ≤ 3 * κ + 2`, every longest path `L` has an independent
   complement `V \ V(L)`.

This splits the sharpened 1-tough compact leaf into two genuinely non-vacuous regimes:
- `H1`: the dense 1-tough regime `2 * κ + 5 ≤ |V| ≤ 3 * κ` (which automatically forces `5 ≤ κ`
  and supplies a dominating longest path);
- `H2`: the sparse 1-tough regime `3 * κ < |V| ≤ 5 * (κ - 1)`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem singleton_tree (v : V) : (G.induce ({v} : Set V)).IsTree := by
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem star_isTree (v : V) (S : Finset V)
    (hind : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ x ∈ S, G.Adj v x) :
    (G.induce (↑(insert v S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : (↑(insert v (∅ : Finset V)) : Set V) = {v} := by ext y; simp
    rw [hs]
    exact singleton_tree (G := G) v
  | @insert x S hx ih =>
    have hvx := hadj x (mem_insert_self x S)
    have hS : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) :=
      hind.mono (by simpa only [coe_insert] using Set.subset_insert x (S : Set V))
    have hT := ih hS (fun y hy => hadj y (mem_insert_of_mem hy))
    rw [insert_comm]
    apply hT.induce_insert_of_unique_adj (by simp [hx, hvx.ne.symm])
      (mem_insert_self v S) hvx.symm
    intro y hy hxy
    rcases mem_insert.mp hy with rfl | hy
    · rfl
    · exact (hind (mem_insert_self x S) (mem_insert_of_mem hy) hxy.ne hxy).elim

private theorem edge_indep_neighbors_sum_le [DecidableRel G.Adj]
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {u v : V} (hu : u ∉ I) (hv : v ∉ I) (huv : G.Adj u v) :
    (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ vertexConnectivity G := by
  let S : Finset V := G.neighborFinset u ∩ I
  let T : Finset V := G.neighborFinset v ∩ I
  have hSi : G.IsIndepSet (S : Set V) :=
    hI.mono (by simp [S, Set.inter_subset_right])
  have hTi : G.IsIndepSet (T : Set V) :=
    hI.mono (by simp [T, Set.inter_subset_right])
  have hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
    intro x hx y hy
    have hxI : x ∈ I := (mem_inter.mp hx).2
    have hyI : y ∈ I := (mem_inter.mp hy).2
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1
    have hne : x ≠ y := by
      intro e
      subst e
      exact isIndepSet_neighborSet_of_triangleFree G htri x hux.symm hvy.symm huv.ne huv
    exact ⟨hne, hI hxI hyI hne⟩
  have hs : ∀ x ∈ S, G.Adj u x ∧ ¬ G.Adj v x := by
    intro x hx
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
    exact ⟨hux, fun hvx => isIndepSet_neighborSet_of_triangleFree G htri u huv hux hvx.ne hvx⟩
  have ht' : ∀ y ∈ T, G.Adj v y ∧ ¬ G.Adj u y := by
    intro y hy
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1
    exact ⟨hvy, fun huy => isIndepSet_neighborSet_of_triangleFree G htri v huv.symm hvy huy.ne huy⟩
  have hSv : v ∉ S := fun h => hv (mem_inter.mp h).2
  have hTu : u ∉ T := fun h => hu (mem_inter.mp h).2
  have hds := double_star_bound u v huv S T hSi hTi hST hs ht' hSv hTu
  omega

private theorem deficit_arith {k p q a b : ℕ}
    (hk : 3 ≤ k) (hpq : p + q ≤ k)
    (ha : k ≤ a + p + 1) (hb : k ≤ b + q + 1) :
    2 * k + 1 ≤ (2 * k + 2 - (p + q)) + a * (p + 1) + b * (q + 1) := by
  by_cases hpk : p = k
  · have hq0 : q = 0 := by omega
    subst hpk; subst hq0
    have hb' : k - 1 ≤ b := by omega
    have h1 : k - 1 ≤ b * 1 := by omega
    omega
  · by_cases hqk : q = k
    · have hp0 : p = 0 := by omega
      subst hqk; subst hp0
      have ha' : k - 1 ≤ a := by omega
      omega
    · have hp1 : p ≤ k - 1 := by omega
      have hq1 : q ≤ k - 1 := by omega
      have ha' : k - 1 - p ≤ a := by omega
      have hb' : k - 1 - q ≤ b := by omega
      have hma : (k - 1 - p) * (p + 1) ≤ a * (p + 1) := Nat.mul_le_mul_right _ ha'
      have hmb : (k - 1 - q) * (q + 1) ≤ b * (q + 1) := Nat.mul_le_mul_right _ hb'
      zify [hp1, hq1, (show p + q ≤ 2 * k + 2 by omega)] at hma hmb ⊢
      by_cases hsum : p + q ≤ k - 1
      · have hsum' : (p : ℤ) + q ≤ (k : ℤ) - 1 := by omega
        have hp_nn : (0 : ℤ) ≤ p := by omega
        have hq_nn : (0 : ℤ) ≤ q := by omega
        have hkp : (0 : ℤ) ≤ (k : ℤ) - 1 - p := by omega
        have hkq : (0 : ℤ) ≤ (k : ℤ) - 1 - q := by omega
        nlinarith
      · have hsum_eq : (p : ℤ) + q = k := by omega
        have hp_pos : (1 : ℤ) ≤ p := by omega
        have hq_pos : (1 : ℤ) ≤ q := by omega
        have hprod : (k : ℤ) - 1 ≤ (p : ℤ) * q := by nlinarith
        nlinarith

/-- Double-star deficit bound: in a non-bipartite triangle-free graph with `3 ≤ κ` and
`tree(G) - 2 ≤ κ`, every independent set `I` satisfies
`(2 * κ + 1) * |I| + 2 * κ + 1 ≤ |V| * (κ + 1)`. -/
theorem double_star_indep_bound
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (2 * vertexConnectivity G + 1) * I.card + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) := by
  classical
  set k := vertexConnectivity G
  let U : Finset V := Iᶜ
  have hUedge : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v := by
    by_contra! hUind
    have hbip : G.IsBipartiteWith (I : Set V) (U : Set V) := by
      refine ⟨Set.disjoint_left.mpr (fun x hxI hxU => (mem_compl.mp hxU) hxI), ?_⟩
      intro x y hxy
      by_cases hx : x ∈ I
      · refine Or.inl ⟨hx, ?_⟩
        by_contra hy
        have hyI : y ∈ I := by simpa [U] using hy
        exact hI hx hyI hxy.ne hxy
      · have hxU : x ∈ U := by simpa [U] using hx
        refine Or.inr ⟨hxU, ?_⟩
        by_contra hy
        have hyU : y ∈ U := by simpa [U] using hy
        exact hUind x hxU y hyU hxy
    exact hbi hbip.isBipartite
  obtain ⟨u, huU, v, hvU, huv⟩ := hUedge
  have huI : u ∉ I := mem_compl.mp huU
  have hvI : v ∉ I := mem_compl.mp hvU
  let S : Finset V := G.neighborFinset u ∩ I
  let T : Finset V := G.neighborFinset v ∩ I
  let A : Finset V := (G.neighborFinset u ∩ U).erase v
  let B : Finset V := (G.neighborFinset v ∩ U).erase u
  let U2 : Finset V := (U.erase u).erase v
  let R : Finset V := U2 \ (A ∪ B)
  have hpq : S.card + T.card ≤ k :=
    edge_indep_neighbors_sum_le ht htri hI huI hvI huv
  have hA_sub : A ⊆ U2 := by
    intro x hx
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hx' := mem_inter.mp (mem_erase.mp hx).2
    have hxu : x ≠ u := ((G.mem_neighborFinset u x).mp hx'.1).ne.symm
    exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx'.2⟩⟩
  have hB_sub : B ⊆ U2 := by
    intro x hx
    have hxu : x ≠ u := (mem_erase.mp hx).1
    have hx' := mem_inter.mp (mem_erase.mp hx).2
    have hxv : x ≠ v := ((G.mem_neighborFinset v x).mp hx'.1).ne.symm
    exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx'.2⟩⟩
  have hAB_disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp (mem_erase.mp hxA).2).1
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (mem_inter.mp (mem_erase.mp hxB).2).1
    exact isIndepSet_neighborSet_of_triangleFree G htri x hux.symm hvx.symm huv.ne huv
  have hAB_sub : A ∪ B ⊆ U2 := union_subset hA_sub hB_sub
  have hv_mem_nu : v ∈ G.neighborFinset u ∩ U :=
    mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvU⟩
  have hu_mem_nv : u ∈ G.neighborFinset v ∩ U :=
    mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huU⟩
  have hdu_split : (G.neighborFinset u).card = S.card + (A.card + 1) := by
    have hdisj : Disjoint (G.neighborFinset u ∩ I) (G.neighborFinset u ∩ U) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (mem_compl.mp (mem_inter.mp hx2).2) (mem_inter.mp hx1).2
    have hunion : G.neighborFinset u = (G.neighborFinset u ∩ I) ∪ (G.neighborFinset u ∩ U) := by
      ext x
      simp only [mem_union, mem_inter, U, mem_compl]
      tauto
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj] at hcard
    have ha1 : A.card + 1 = (G.neighborFinset u ∩ U).card := card_erase_add_one hv_mem_nu
    dsimp [S]
    omega
  have hdv_split : (G.neighborFinset v).card = T.card + (B.card + 1) := by
    have hdisj : Disjoint (G.neighborFinset v ∩ I) (G.neighborFinset v ∩ U) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (mem_compl.mp (mem_inter.mp hx2).2) (mem_inter.mp hx1).2
    have hunion : G.neighborFinset v = (G.neighborFinset v ∩ I) ∪ (G.neighborFinset v ∩ U) := by
      ext x
      simp only [mem_union, mem_inter, U, mem_compl]
      tauto
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj] at hcard
    have hb1 : B.card + 1 = (G.neighborFinset v ∩ U).card := card_erase_add_one hu_mem_nv
    dsimp [T]
    omega
  have ha_ge : k ≤ A.card + S.card + 1 := by
    have := connectivity_le_neighbor_card (G := G) u
    omega
  have hb_ge : k ≤ B.card + T.card + 1 := by
    have := connectivity_le_neighbor_card (G := G) v
    omega
  have hA_bound : ∀ x ∈ A, (G.neighborFinset x ∩ I).card + S.card ≤ k := by
    intro x hx
    have hx' := mem_inter.mp (mem_erase.mp hx).2
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx'.1
    have hxI : x ∉ I := mem_compl.mp hx'.2
    have h := edge_indep_neighbors_sum_le ht htri hI huI hxI hux
    dsimp [S]
    omega
  have hB_bound : ∀ y ∈ B, (G.neighborFinset y ∩ I).card + T.card ≤ k := by
    intro y hy
    have hy' := mem_inter.mp (mem_erase.mp hy).2
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy'.1
    have hyI : y ∉ I := mem_compl.mp hy'.2
    have h := edge_indep_neighbors_sum_le ht htri hI hvI hyI hvy
    dsimp [T]
    omega
  have hR_bound : ∀ w ∈ R, (G.neighborFinset w ∩ I).card ≤ k + 1 := by
    intro w _
    exact (card_le_card inter_subset_left).trans
      (neighbor_card_le_connectivity_add_one htri ht w)
  let f : V → ℕ := fun w => (G.neighborFinset w ∩ I).card
  have hvU' : v ∈ U.erase u := mem_erase.mpr ⟨huv.ne.symm, hvU⟩
  have hU_card : U.card = 2 + A.card + B.card + R.card := by
    have h1 : U2.card + 1 = (U.erase u).card := card_erase_add_one hvU'
    have h2 : (U.erase u).card + 1 = U.card := card_erase_add_one huU
    have h3 : R.card + (A ∪ B).card = U2.card := card_sdiff_add_card_eq_card hAB_sub
    rw [card_union_of_disjoint hAB_disj] at h3
    omega
  have hsum_split : ∑ w ∈ U, f w =
      S.card + T.card + (∑ x ∈ A, f x) + (∑ y ∈ B, f y) + ∑ w ∈ R, f w := by
    have h1 := sum_erase_add (s := U) f huU
    have h2 := sum_erase_add (s := U.erase u) f hvU'
    have h3 : (∑ w ∈ R, f w) + ∑ w ∈ A ∪ B, f w = ∑ w ∈ U2, f w :=
      sum_sdiff hAB_sub
    have h4 : ∑ w ∈ A ∪ B, f w = (∑ x ∈ A, f x) + ∑ y ∈ B, f y :=
      sum_union hAB_disj
    change ∑ w ∈ U, f w = f u + f v + (∑ x ∈ A, f x) + (∑ y ∈ B, f y) + ∑ w ∈ R, f w
    omega
  have hsumA : (∑ x ∈ A, f x) + A.card * S.card ≤ A.card * k := by
    calc (∑ x ∈ A, f x) + A.card * S.card
        = (∑ x ∈ A, f x) + ∑ _x ∈ A, S.card := by simp
      _ = ∑ x ∈ A, (f x + S.card) := by rw [← sum_add_distrib]
      _ ≤ ∑ _x ∈ A, k := sum_le_sum fun x hx => hA_bound x hx
      _ = A.card * k := by simp
  have hsumB : (∑ y ∈ B, f y) + B.card * T.card ≤ B.card * k := by
    calc (∑ y ∈ B, f y) + B.card * T.card
        = (∑ y ∈ B, f y) + ∑ _y ∈ B, T.card := by simp
      _ = ∑ y ∈ B, (f y + T.card) := by rw [← sum_add_distrib]
      _ ≤ ∑ _y ∈ B, k := sum_le_sum fun y hy => hB_bound y hy
      _ = B.card * k := by simp
  have hsumR : ∑ w ∈ R, f w ≤ R.card * (k + 1) := by
    calc ∑ w ∈ R, f w ≤ ∑ _w ∈ R, (k + 1) := sum_le_sum fun w hw => hR_bound w hw
      _ = R.card * (k + 1) := by simp
  have hdef := deficit_arith hk hpq ha_ge hb_ge
  have hsum_hi : (∑ w ∈ U, f w) + (2 * k + 1) ≤ U.card * (k + 1) := by
    have hmul : U.card * (k + 1) =
        2 * (k + 1) + A.card * (k + 1) + B.card * (k + 1) + R.card * (k + 1) := by
      rw [hU_card]
      ring
    have hA' : (∑ x ∈ A, f x) + A.card * (S.card + 1) ≤ A.card * (k + 1) := by
      have : A.card * (S.card + 1) = A.card * S.card + A.card := by ring
      have : A.card * (k + 1) = A.card * k + A.card := by ring
      omega
    have hB' : (∑ y ∈ B, f y) + B.card * (T.card + 1) ≤ B.card * (k + 1) := by
      have : B.card * (T.card + 1) = B.card * T.card + B.card := by ring
      have : B.card * (k + 1) = B.card * k + B.card := by ring
      omega
    omega
  have hdouble : (∑ x ∈ I, (G.neighborFinset x).card) = ∑ w ∈ U, f w := by
    have hL : (∑ x ∈ I, (G.neighborFinset x).card) =
        ∑ x ∈ I, ∑ w ∈ U, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [sum_boole]
      congr 1
      ext w
      simp only [mem_filter, G.mem_neighborFinset, U, mem_compl]
      constructor
      · intro hxw
        exact ⟨fun hwI => hI hx hwI hxw.ne hxw, hxw⟩
      · exact fun h => h.2
    have hR : (∑ w ∈ U, f w) = ∑ w ∈ U, ∑ x ∈ I, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      congr 1
      ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    rw [hL, hR, sum_comm]
  have hsum_lo : I.card * k ≤ ∑ w ∈ U, f w := by
    rw [← hdouble]
    calc I.card * k = ∑ _x ∈ I, k := by simp
      _ ≤ ∑ x ∈ I, (G.neighborFinset x).card :=
        sum_le_sum fun x _ => connectivity_le_neighbor_card (G := G) x
  have hIU : I.card + U.card = Fintype.card V := by
    dsimp [U]
    rw [card_compl]
    have hle : I.card ≤ Fintype.card V := card_le_univ I
    omega
  have h1 : I.card * k + (2 * k + 1) ≤ U.card * (k + 1) := by omega
  have h2 : Fintype.card V * (k + 1) = I.card * (k + 1) + U.card * (k + 1) := by
    rw [← hIU]; ring
  have h3 : (2 * k + 1) * I.card = I.card * k + I.card * (k + 1) := by ring
  omega

/-- Corollary of the double-star deficit bound for the independence number of `G`. -/
theorem double_star_indepNum_bound
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3) :
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have h := double_star_indep_bound hk ht hbi htri I hI.isIndepSet
  rwa [hI.card_eq] at h

/-- Any non-bipartite triangle-free graph with `3 ≤ κ`, `κ + 2 ≤ α(G)`, and `tree(G) - 2 ≤ κ`
has at least `2 * κ + 5` vertices. -/
theorem two_mul_connectivity_add_five_le_card
    (hk : 3 ≤ vertexConnectivity G)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3) :
    2 * vertexConnectivity G + 5 ≤ Fintype.card V := by
  set k := vertexConnectivity G
  have h := double_star_indepNum_bound hk ht hbi htri
  have h1 : (2 * k + 1) * (k + 2) + 2 * k + 1 ≤ Fintype.card V * (k + 1) := by
    have hm : (2 * k + 1) * (k + 2) ≤ (2 * k + 1) * G.indepNum :=
      Nat.mul_le_mul_left _ halpha
    omega
  by_contra! hlt
  have hle : Fintype.card V ≤ 2 * k + 4 := by omega
  have h2 : Fintype.card V * (k + 1) ≤ (2 * k + 4) * (k + 1) :=
    Nat.mul_le_mul_right _ hle
  nlinarith

/-- Full 1-toughness in the compact triangle-free leaf (`|V| ≤ 5(κ - 1)`):
every nonempty vertex cut `U` leaves at most `|U|` connected components. -/
theorem one_tough_of_compact
    (hk : 4 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hscatter : ∀ U : Finset V,
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V ≤ 5 * (vertexConnectivity G - 1)) :
    ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card := by
  classical
  set k := vertexConnectivity G
  intro U hUne
  by_contra! hgt
  have hsc := hscatter U
  let K := G.induce ((U : Set V)ᶜ)
  let Ctype := K.ConnectedComponent
  have hC_card : Fintype.card Ctype = U.card + 1 := by
    have heq : Nat.card Ctype = Fintype.card Ctype := Nat.card_eq_fintype_card
    omega
  have hK_not_conn : ¬ K.Connected := by
    intro hconn
    haveI : Nonempty ↥((U : Set V)ᶜ) := hconn.nonempty
    haveI : Subsingleton Ctype := ⟨fun c₁ c₂ => by
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      exact ConnectedComponent.eq.mpr (hconn x y)⟩
    have hle1 : Fintype.card Ctype ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have hUpos : 1 ≤ U.card := card_pos.mpr hUne
    omega
  have hk_le_U : k ≤ U.card := by
    by_contra! hlt
    exact hK_not_conn (connected_of_card_lt_vertexConnectivity U hlt)
  by_cases hedge : ∃ a b : ↥((U : Set V)ᶜ), K.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    let c₁ : Ctype := K.connectedComponentMk a
    let Cfin (c : Ctype) : Finset V :=
      univ.filter (fun v => ∃ hv : v ∈ ((U : Set V)ᶜ), K.connectedComponentMk ⟨v, hv⟩ = c)
    have hCfin_mem (c : Ctype) (v : V) :
        v ∈ Cfin c ↔ ∃ hv : v ∈ ((U : Set V)ᶜ), K.connectedComponentMk ⟨v, hv⟩ = c := by
      simp [Cfin]
    have hCfin_sub_compl (c : Ctype) : Cfin c ⊆ Uᶜ := by
      intro v hv
      obtain ⟨hv', _⟩ := (hCfin_mem c v).mp hv
      exact mem_compl.mpr hv'
    have hCfin_disj : ∀ c c' : Ctype, c ≠ c' → Disjoint (Cfin c) (Cfin c') := by
      intro c c' hne
      apply Finset.disjoint_left.mpr
      intro v hv1 hv2
      obtain ⟨hv1', he1⟩ := (hCfin_mem c v).mp hv1
      obtain ⟨hv2', he2⟩ := (hCfin_mem c' v).mp hv2
      exact hne (he1.symm.trans he2)
    have hCfin_nonempty (c : Ctype) : (Cfin c).Nonempty := by
      obtain ⟨x, rfl⟩ := c.exists_rep
      exact ⟨x.val, (hCfin_mem _ x.val).mpr ⟨x.property, rfl⟩⟩
    have hCfin_no_cross {c c' : Ctype} (hne : c ≠ c') {x y : V}
        (hx : x ∈ Cfin c) (hy : y ∈ Cfin c') : ¬ G.Adj x y := by
      intro hxy
      obtain ⟨hx', hex⟩ := (hCfin_mem c x).mp hx
      obtain ⟨hy', hey⟩ := (hCfin_mem c' y).mp hy
      have hadjK : K.Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := hxy
      have heq : K.connectedComponentMk ⟨x, hx'⟩ = K.connectedComponentMk ⟨y, hy'⟩ :=
        ConnectedComponent.eq.mpr hadjK.reachable
      exact hne (hex.symm.trans (heq.trans hey))
    have hCfin_closed {c : Ctype} {x y : V}
        (hx : x ∈ Cfin c) (hy : y ∉ U) (hxy : G.Adj x y) : y ∈ Cfin c := by
      obtain ⟨hx', hex⟩ := (hCfin_mem c x).mp hx
      have hy' : y ∈ ((U : Set V)ᶜ) := hy
      have hadjK : K.Adj ⟨x, hx'⟩ ⟨y, hy'⟩ := hxy
      refine (hCfin_mem c y).mpr ⟨hy', ?_⟩
      exact (ConnectedComponent.eq.mpr hadjK.symm.reachable).trans hex
    let touch (u : V) (c : Ctype) : Prop := ∃ x ∈ Cfin c, G.Adj u x
    let Q (u : V) : Finset Ctype := univ.filter (fun c => touch u c)
    let Ncut (c : Ctype) : Finset V := U.filter (fun u => touch u c)
    have hNcut_ge (c : Ctype) : k ≤ (Ncut c).card := by
      by_contra! hlt
      have hconnS := connected_of_card_lt_vertexConnectivity (Ncut c) hlt
      obtain ⟨x, hx⟩ := hCfin_nonempty c
      have hother : ∃ c' : Ctype, c' ≠ c := by
        by_contra! hall
        haveI : Subsingleton Ctype := ⟨fun p q => (hall p).trans (hall q).symm⟩
        have hle1 : Fintype.card Ctype ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr inferInstance
        omega
      obtain ⟨c', hcc'⟩ := hother
      obtain ⟨y, hy⟩ := hCfin_nonempty c'
      have hxS : x ∉ Ncut c := fun h =>
        (mem_compl.mp (hCfin_sub_compl c hx)) (mem_filter.mp h).1
      have hyS : y ∉ Ncut c := fun h =>
        (mem_compl.mp (hCfin_sub_compl c' hy)) (mem_filter.mp h).1
      let W := G.induce ((Ncut c : Set V)ᶜ)
      have hreach := (W.reachable_iff_reflTransGen ⟨x, hxS⟩ ⟨y, hyS⟩).mp
        (hconnS ⟨x, hxS⟩ ⟨y, hyS⟩)
      have hstay : ∀ z : ↥((Ncut c : Set V)ᶜ),
          Relation.ReflTransGen W.Adj ⟨x, hxS⟩ z → z.val ∈ Cfin c := by
        intro z hz
        induction hz with
        | refl => exact hx
        | tail _ hadj ih =>
          rename_i p q
          have hpq : G.Adj p.val q.val := hadj
          by_cases hqU : q.val ∈ U
          · exfalso
            exact q.property (mem_filter.mpr ⟨hqU, p.val, ih, hpq.symm⟩)
          · exact hCfin_closed ih hqU hpq
      have hyc := hstay ⟨y, hyS⟩ hreach
      exact Finset.disjoint_left.mp (hCfin_disj c c' hcc'.symm) hyc hy
    let S : Finset V := Ncut c₁
    have hk_le_s : k ≤ S.card := hNcut_ge c₁
    have hC1_ge : 2 * k ≤ (Cfin c₁).card + S.card := by
      have ha1 : a.val ∈ Cfin c₁ := (hCfin_mem c₁ a.val).mpr ⟨a.property, rfl⟩
      have hb1 : b.val ∈ Cfin c₁ :=
        (hCfin_mem c₁ b.val).mpr ⟨b.property, ConnectedComponent.eq.mpr hab.symm.reachable⟩
      have hdisj_ab : Disjoint (G.neighborFinset a.val) (G.neighborFinset b.val) := by
        apply Finset.disjoint_left.mpr
        intro z hza hzb
        have haz : G.Adj a.val z := (G.mem_neighborFinset a.val z).mp hza
        have hbz : G.Adj b.val z := (G.mem_neighborFinset b.val z).mp hzb
        exact isIndepSet_neighborSet_of_triangleFree G htri z haz.symm hbz.symm hab.ne hab
      have hsub_a : G.neighborFinset a.val ⊆ Cfin c₁ ∪ S := by
        intro z hz
        have haz : G.Adj a.val z := (G.mem_neighborFinset a.val z).mp hz
        by_cases hzU : z ∈ U
        · exact mem_union_right _ (mem_filter.mpr ⟨hzU, a.val, ha1, haz.symm⟩)
        · exact mem_union_left _ (hCfin_closed ha1 hzU haz)
      have hsub_b : G.neighborFinset b.val ⊆ Cfin c₁ ∪ S := by
        intro z hz
        have hbz : G.Adj b.val z := (G.mem_neighborFinset b.val z).mp hz
        by_cases hzU : z ∈ U
        · exact mem_union_right _ (mem_filter.mpr ⟨hzU, b.val, hb1, hbz.symm⟩)
        · exact mem_union_left _ (hCfin_closed hb1 hzU hbz)
      have hdisj_CS : Disjoint (Cfin c₁) S := by
        apply Finset.disjoint_left.mpr
        intro z hz1 hz2
        exact (mem_compl.mp (hCfin_sub_compl c₁ hz1)) (mem_filter.mp hz2).1
      have hcard_un := card_le_card (union_subset hsub_a hsub_b)
      rw [card_union_of_disjoint hdisj_ab, card_union_of_disjoint hdisj_CS] at hcard_un
      have hda := connectivity_le_neighbor_card (G := G) a.val
      have hdb := connectivity_le_neighbor_card (G := G) b.val
      omega
    have hQ_le_all (u : V) : (Q u).card ≤ k + 1 := by
      have hex : ∀ c ∈ Q u, ∃ x ∈ Cfin c, G.Adj u x := fun c hc => (mem_filter.mp hc).2
      choose f hf_mem hf_adj using hex
      let L : Finset V := (Q u).attach.image (fun p => f p.1 p.2)
      have hfinj : Function.Injective (fun p : {c // c ∈ Q u} => f p.1 p.2) := by
        intro p q hpq
        by_contra hne
        have hcne : p.1 ≠ q.1 := fun e => hne (Subtype.ext e)
        have hmem_p := hf_mem p.1 p.2
        have hmem_q := hf_mem q.1 q.2
        rw [hpq] at hmem_p
        exact Finset.disjoint_left.mp (hCfin_disj p.1 q.1 hcne) hmem_p hmem_q
      have hLcard : L.card = (Q u).card := by
        rw [card_image_of_injective _ hfinj, card_attach]
      have hLind : (L : Set V).Pairwise (fun x y => ¬ G.Adj x y) := by
        intro x hx y hy hxy
        obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        obtain ⟨q, _, rfl⟩ := mem_image.mp hy
        have hcne : p.1 ≠ q.1 := fun e => hxy (congrArg (fun r : {c // c ∈ Q u} => f r.1 r.2) (Subtype.ext e))
        exact hCfin_no_cross hcne (hf_mem p.1 p.2) (hf_mem q.1 q.2)
      have hLadj : ∀ x ∈ L, G.Adj u x := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        exact hf_adj p.1 p.2
      have hsb := star_bound u L hLind hLadj
      omega
    have hQ_le_S (u : V) (huS : u ∈ S) : (Q u).card ≤ k := by
      have huU : u ∈ U := (mem_filter.mp huS).1
      have hc1Q : c₁ ∈ Q u := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp huS).2⟩
      have hex : ∀ c ∈ Q u, ∃ x ∈ Cfin c, G.Adj u x := fun c hc => (mem_filter.mp hc).2
      choose f hf_mem hf_adj using hex
      let L : Finset V := (Q u).attach.image (fun p => f p.1 p.2)
      have hfinj : Function.Injective (fun p : {c // c ∈ Q u} => f p.1 p.2) := by
        intro p q hpq
        by_contra hne
        have hcne : p.1 ≠ q.1 := fun e => hne (Subtype.ext e)
        have hmem_p := hf_mem p.1 p.2
        have hmem_q := hf_mem q.1 q.2
        rw [hpq] at hmem_p
        exact Finset.disjoint_left.mp (hCfin_disj p.1 q.1 hcne) hmem_p hmem_q
      have hLcard : L.card = (Q u).card := by
        rw [card_image_of_injective _ hfinj, card_attach]
      have hLind : (L : Set V).Pairwise (fun x y => ¬ G.Adj x y) := by
        intro x hx y hy hxy
        obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        obtain ⟨q, _, rfl⟩ := mem_image.mp hy
        have hcne : p.1 ≠ q.1 := fun e => hxy (congrArg (fun r : {c // c ∈ Q u} => f r.1 r.2) (Subtype.ext e))
        exact hCfin_no_cross hcne (hf_mem p.1 p.2) (hf_mem q.1 q.2)
      have hLadj : ∀ x ∈ L, G.Adj u x := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        exact hf_adj p.1 p.2
      let x₀ : V := f c₁ hc1Q
      have hx0_C1 : x₀ ∈ Cfin c₁ := hf_mem c₁ hc1Q
      have hx0_L : x₀ ∈ L := mem_image.mpr ⟨⟨c₁, hc1Q⟩, mem_attach _ _, rfl⟩
      have hux0 : G.Adj u x₀ := hf_adj c₁ hc1Q
      have hx0_nb : ∃ y ∈ Cfin c₁, G.Adj x₀ y := by
        obtain ⟨hx0', hex0⟩ := (hCfin_mem c₁ x₀).mp hx0_C1
        by_cases hxa : (⟨x₀, hx0'⟩ : ↥((U : Set V)ᶜ)) = a
        · refine ⟨b.val, (hCfin_mem c₁ b.val).mpr
            ⟨b.property, ConnectedComponent.eq.mpr hab.symm.reachable⟩, ?_⟩
          have hval : x₀ = a.val := congrArg Subtype.val hxa
          rw [hval]
          exact hab
        · have hreach : K.Reachable ⟨x₀, hx0'⟩ a := ConnectedComponent.eq.mp hex0
          obtain ⟨w⟩ := hreach
          cases w with
          | nil => exact (hxa rfl).elim
          | @cons _ z _ hxz _ =>
            refine ⟨z.val, (hCfin_mem c₁ z.val).mpr ⟨z.property, ?_⟩, hxz⟩
            exact (ConnectedComponent.eq.mpr hxz.symm.reachable).trans hex0
      obtain ⟨y, hyC1, hx0y⟩ := hx0_nb
      have hnuy : ¬ G.Adj u y :=
        isIndepSet_neighborSet_of_triangleFree G htri x₀ hux0.symm hx0y
          (fun e => (mem_compl.mp (hCfin_sub_compl c₁ hyC1)) (e ▸ huU))
      have hyu : y ≠ u := fun e => (mem_compl.mp (hCfin_sub_compl c₁ hyC1)) (e ▸ huU)
      have hyL : y ∉ L := fun h => hnuy (hLadj y h)
      have hstar := star_isTree u L hLind hLadj
      have hT_big : (G.induce (↑(insert y (insert u L)) : Set V)).IsTree := by
        apply hstar.induce_insert_of_unique_adj (by simp [hyu, hyL])
          (mem_insert_of_mem hx0_L) hx0y.symm
        intro w hw hyw
        rcases mem_insert.mp hw with rfl | hwL
        · exact (hnuy hyw.symm).elim
        · obtain ⟨p, _, rfl⟩ := mem_image.mp hwL
          by_cases hpc1 : p.1 = c₁
          · subst hpc1; rfl
          · exact (hCfin_no_cross (Ne.symm hpc1) hyC1 (hf_mem p.1 p.2) hyw).elim
      have huL : u ∉ L := fun h => (hLadj u h).ne rfl
      have hcardT := card_le_largestInducedTreeSize hT_big
      rw [card_insert_of_notMem (by simp [hyu, hyL]), card_insert_of_notMem huL, hLcard] at hcardT
      omega
    have hdouble_Q : ∑ c : Ctype, (Ncut c).card = ∑ u ∈ U, (Q u).card := by
      have hL : ∑ c : Ctype, (Ncut c).card =
          ∑ c : Ctype, ∑ u ∈ U, if touch u c then 1 else 0 := by
        apply sum_congr rfl
        intro c _
        rw [sum_boole]
      have hR : ∑ u ∈ U, (Q u).card =
          ∑ u ∈ U, ∑ c : Ctype, if touch u c then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        rw [sum_boole]
      rw [hL, hR, sum_comm]
    have hsum_lo : (U.card + 1) * k ≤ ∑ u ∈ U, (Q u).card := by
      rw [← hdouble_Q, ← hC_card]
      calc Fintype.card Ctype * k = ∑ _c : Ctype, k := by simp
        _ ≤ ∑ c : Ctype, (Ncut c).card := sum_le_sum fun c _ => hNcut_ge c
    have hS_sub_U : S ⊆ U := filter_subset _ U
    have hsum_hi : ∑ u ∈ U, (Q u).card ≤ S.card * k + (U \ S).card * (k + 1) := by
      have hsplit := sum_sdiff (f := fun u => (Q u).card) hS_sub_U
      have h1 : ∑ u ∈ S, (Q u).card ≤ S.card * k := by
        calc ∑ u ∈ S, (Q u).card ≤ ∑ _u ∈ S, k := sum_le_sum fun u hu => hQ_le_S u hu
          _ = S.card * k := by simp
      have h2 : ∑ u ∈ U \ S, (Q u).card ≤ (U \ S).card * (k + 1) := by
        calc ∑ u ∈ U \ S, (Q u).card ≤ ∑ _u ∈ U \ S, (k + 1) :=
              sum_le_sum fun u _ => hQ_le_all u
          _ = (U \ S).card * (k + 1) := by simp
      omega
    have hUS_card : (U \ S).card + S.card = U.card := card_sdiff_add_card_eq_card hS_sub_U
    have hks_le_U : k + S.card ≤ U.card := by
      have hmul1 : (U.card + 1) * k = U.card * k + k := by ring
      have hmul2 : S.card * k + (U \ S).card * (k + 1) = U.card * k + (U \ S).card := by
        rw [← hUS_card]; ring
      omega
    have hUcompl_ge : (Cfin c₁).card + U.card ≤ Uᶜ.card := by
      have hdisj_all : (univ : Finset Ctype).PairwiseDisjoint Cfin :=
        fun c _ c' _ hne => hCfin_disj c c' hne
      have hsub_all : (univ : Finset Ctype).biUnion Cfin ⊆ Uᶜ := by
        intro v hv
        obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hv
        exact hCfin_sub_compl c hvc
      have hcard_bi := card_le_card hsub_all
      rw [card_biUnion hdisj_all] at hcard_bi
      have hsplit_c1 := sum_erase_add (s := (univ : Finset Ctype))
        (fun c => (Cfin c).card) (mem_univ c₁)
      have hrest : (univ.erase c₁).card ≤ ∑ c ∈ univ.erase c₁, (Cfin c).card := by
        calc (univ.erase c₁).card = ∑ _c ∈ univ.erase c₁, 1 := by simp
          _ ≤ ∑ c ∈ univ.erase c₁, (Cfin c).card :=
            sum_le_sum fun c _ => card_pos.mpr (hCfin_nonempty c)
      have herase_card : (univ.erase c₁).card = U.card := by
        rw [card_erase_of_mem (mem_univ c₁), card_univ, hC_card]
        omega
      omega
    have hV_split : U.card + Uᶜ.card = Fintype.card V := by
      rw [card_compl]
      have := card_le_univ U
      omega
    omega
  · push Not at hedge
    have hI_ind : G.IsIndepSet (Uᶜ : Set V) := by
      intro x hx y hy hne hxy
      have hx' : x ∈ ((U : Set V)ᶜ) := mem_compl.mp hx
      have hy' : y ∈ ((U : Set V)ᶜ) := mem_compl.mp hy
      exact hedge ⟨x, hx'⟩ ⟨y, hy'⟩ hxy
    have hcomp_inj : Function.Injective (fun x : ↥((U : Set V)ᶜ) => K.connectedComponentMk x) := by
      intro x y hxy
      have hreach := (K.reachable_iff_reflTransGen x y).mp (ConnectedComponent.eq.mp hxy)
      cases hreach with
      | refl => rfl
      | tail _ hadj => exact (hedge _ _ hadj).elim
    have hcomp_surj : Function.Surjective (fun x : ↥((U : Set V)ᶜ) => K.connectedComponentMk x) :=
      fun c => c.exists_rep
    have hUc_card : Uᶜ.card = U.card + 1 := by
      have h1 : Fintype.card ↥((U : Set V)ᶜ) = Fintype.card Ctype :=
        Fintype.card_of_bijective ⟨hcomp_inj, hcomp_surj⟩
      have h2 : Fintype.card ↥((U : Set V)ᶜ) = Uᶜ.card := by
        rw [Fintype.card_coe]
        congr 1
        ext x
        simp
      omega
    have hV_eq : Fintype.card V = 2 * U.card + 1 := by
      have hsplit : U.card + Uᶜ.card = Fintype.card V := by
        rw [card_compl]
        have := card_le_univ U
        omega
      omega
    have hds := double_star_indep_bound (by omega) ht hbi htri Uᶜ hI_ind
    rw [hUc_card, hV_eq] at hds
    have hmul1 : (2 * k + 1) * (U.card + 1) + 2 * k + 1 =
        2 * k * U.card + U.card + 4 * k + 2 := by ring
    have hmul2 : (2 * U.card + 1) * (k + 1) =
        2 * k * U.card + 2 * U.card + k + 1 := by ring
    omega

private theorem chain_reverse_nodup {L : List V} (hn : L.Nodup) : L.reverse.Nodup :=
  List.nodup_reverse.mpr hn

private theorem chain_reverse_isChain {L : List V} (hc : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)

private theorem not_adj_second_of_longest_chain_edge
    {L : List V} (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    {v₁ v₂ : V} {rest : List V} (hL : L = v₁ :: v₂ :: rest)
    {w w' : V} (hw : w ∉ L) (hw' : w' ∉ L) (hww' : G.Adj w w') :
    ¬ G.Adj v₂ w := by
  intro hv2w
  subst hL
  have hn_tail : (v₂ :: rest).Nodup := (List.nodup_cons.mp hn).2
  have hc_tail : (v₂ :: rest).IsChain G.Adj := hc.tail
  have hw_tail : w ∉ v₂ :: rest := fun h => hw (List.mem_cons_of_mem _ h)
  have hw'_tail : w' ∉ v₂ :: rest := fun h => hw' (List.mem_cons_of_mem _ h)
  have hQ_nd : (w' :: w :: v₂ :: rest).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hww'.ne.symm, hw'_tail],
      List.nodup_cons.mpr ⟨hw_tail, hn_tail⟩⟩
  have hQ_ch : (w' :: w :: v₂ :: rest).IsChain G.Adj :=
    (hc_tail.cons (by intro b hb; simp at hb; subst hb; exact hv2w.symm)).cons
      (by intro b hb; simp at hb; subst hb; exact hww'.symm)
  have hlen := hm (w' :: w :: v₂ :: rest) hQ_nd hQ_ch
  simp at hlen

/-- Whenever a connected triangle-free graph has `2 ≤ κ` and `|V| ≤ 3 * κ + 2`,
every longest path is dominating (its complement is an independent set). -/
theorem dominating_longest_path_of_card_le
    (hG : G.Connected) (hk : 2 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V ≤ 3 * vertexConnectivity G + 2) :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length) ∧
      ∀ u v : V, u ∉ L → v ∉ L → ¬ G.Adj u v := by
  classical
  haveI : Nonempty V := hG.nonempty
  obtain ⟨L, hLne, hLnd, hLch, hLmax⟩ := exists_longest_chain (G := G)
  refine ⟨L, hLne, hLnd, hLch, hLmax, ?_⟩
  by_contra! hedge
  obtain ⟨a, b, haL, hbL, hab⟩ := hedge
  set k := vertexConnectivity G
  let Out : Set V := {v : V | v ∉ L}
  let Gout := G.induce Out
  let Hfin : Finset V :=
    univ.filter (fun x => ∃ hx : x ∈ Out, Gout.Reachable ⟨a, haL⟩ ⟨x, hx⟩)
  have hH_mem (x : V) : x ∈ Hfin ↔ ∃ hx : x ∈ Out, Gout.Reachable ⟨a, haL⟩ ⟨x, hx⟩ := by
    simp [Hfin]
  have haH : a ∈ Hfin := (hH_mem a).mpr ⟨haL, Reachable.refl _⟩
  have hbH : b ∈ Hfin :=
    (hH_mem b).mpr ⟨hbL, SimpleGraph.Adj.reachable (show Gout.Adj ⟨a, haL⟩ ⟨b, hbL⟩ from hab)⟩
  have hH_disj_L : ∀ x ∈ Hfin, x ∉ L := fun x hx => ((hH_mem x).mp hx).1
  have hH_closed : ∀ x ∈ Hfin, ∀ y ∉ L, G.Adj x y → y ∈ Hfin := by
    intro x hx y hyL hxy
    obtain ⟨hx', hrx⟩ := (hH_mem x).mp hx
    exact (hH_mem y).mpr ⟨hyL, hrx.trans (show Gout.Adj ⟨x, hx'⟩ ⟨y, hyL⟩ from hxy).reachable⟩
  have hH_has_nb : ∀ x ∈ Hfin, ∃ y ∈ Hfin, G.Adj x y := by
    intro x hx
    obtain ⟨hx', hrx⟩ := (hH_mem x).mp hx
    by_cases hxa : (⟨x, hx'⟩ : ↥Out) = ⟨a, haL⟩
    · have hxval : x = a := congrArg Subtype.val hxa
      exact ⟨b, hbH, hxval ▸ hab⟩
    · obtain ⟨w⟩ := hrx.symm
      cases w with
      | nil => exact (hxa rfl).elim
      | @cons _ z _ hxz _ =>
        exact ⟨z.val, hH_closed x hx z.val z.property hxz, hxz⟩
  have hH_conn : (G.induce (Hfin : Set V)).Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨hx', hrx⟩ := (hH_mem x.val).mp x.property
    obtain ⟨hy', hry⟩ := (hH_mem y.val).mp y.property
    have hxy : Gout.Reachable ⟨x.val, hx'⟩ ⟨y.val, hy'⟩ := hrx.symm.trans hry
    have hrt := (Gout.reachable_iff_reflTransGen _ _).mp hxy
    have hlift : ∀ z : ↥Out, Relation.ReflTransGen Gout.Adj ⟨x.val, hx'⟩ z →
        ∃ hz : z.val ∈ Hfin, (G.induce (Hfin : Set V)).Reachable x ⟨z.val, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact ⟨x.property, Reachable.refl x⟩
      | tail _ hadj ih =>
        rename_i p q
        obtain ⟨hpH, hxp⟩ := ih
        have hqH : q.val ∈ Hfin := hH_closed p.val hpH q.val q.property hadj
        have hpq : (G.induce (Hfin : Set V)).Adj ⟨p.val, hpH⟩ ⟨q.val, hqH⟩ := hadj
        exact ⟨hqH, hxp.trans hpq.reachable⟩
    obtain ⟨_, hreach⟩ := hlift ⟨y.val, hy'⟩ hrt
    exact hreach
  let S : Finset V := L.toFinset.filter (fun v => ∃ w ∈ Hfin, G.Adj v w)
  have hS_iff (v : V) : v ∈ S ↔ v ∈ L ∧ ∃ w ∈ Hfin, G.Adj v w := by
    simp [S]
  obtain ⟨v₁, hv₁_head⟩ := List.ne_nil_iff_exists_cons.mp hLne
  obtain ⟨rest₁, hL_cons⟩ := hv₁_head
  have hv₁_head' : L.head? = some v₁ := by simp [hL_cons]
  have hv₁_mem : v₁ ∈ L := by simp [hL_cons]
  have hv₁_na : ∀ x ∈ Hfin, ¬ G.Adj v₁ x := fun x hx =>
    (longest_chain_endpoints hLnd hLch hLmax (hH_disj_L x hx)).1 v₁ hv₁_head'
  have hk_le_S : k ≤ S.card :=
    longest_chain_attachment_card L (Hfin : Set V) v₁ ⟨a, haH⟩ hH_disj_L hH_closed
      hv₁_mem hv₁_na S hS_iff
  have hH_ge : 2 * k ≤ Hfin.card + S.card := by
    have hdisj_ab : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      apply Finset.disjoint_left.mpr
      intro z hza hzb
      have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hza
      have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hzb
      exact isIndepSet_neighborSet_of_triangleFree G htri z haz.symm hbz.symm hab.ne hab
    have hsub_a : G.neighborFinset a ⊆ Hfin ∪ S := by
      intro z hz
      have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      by_cases hzL : z ∈ L
      · exact mem_union_right _ ((hS_iff z).mpr ⟨hzL, a, haH, haz.symm⟩)
      · exact mem_union_left _ (hH_closed a haH z hzL haz)
    have hsub_b : G.neighborFinset b ⊆ Hfin ∪ S := by
      intro z hz
      have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hz
      by_cases hzL : z ∈ L
      · exact mem_union_right _ ((hS_iff z).mpr ⟨hzL, b, hbH, hbz.symm⟩)
      · exact mem_union_left _ (hH_closed b hbH z hzL hbz)
    have hdisj_HS : Disjoint Hfin S := by
      apply Finset.disjoint_left.mpr
      intro z hzH hzS
      exact hH_disj_L z hzH ((hS_iff z).mp hzS).1
    have hcard_un := card_le_card (union_subset hsub_a hsub_b)
    rw [card_union_of_disjoint hdisj_ab, card_union_of_disjoint hdisj_HS] at hcard_un
    have hda := connectivity_le_neighbor_card (G := G) a
    have hdb := connectivity_le_neighbor_card (G := G) b
    omega
  let I : Finset ℕ := S.image (fun v => L.idxOf v)
  have hI_card : I.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hxL := ((hS_iff x).mp hx).1
    have hyL := ((hS_iff y).mp hy).1
    have hx' := List.getElem?_idxOf hxL
    have hy' := List.getElem?_idxOf hyL
    rw [hxy, hy'] at hx'
    exact (Option.some.inj hx').symm
  have hI_lt : ∀ i ∈ I, i < L.length := by
    intro i hi
    obtain ⟨v, hvS, rfl⟩ := mem_image.mp hi
    exact List.idxOf_lt_length_of_mem ((hS_iff v).mp hvS).1
  have hI_no_zero : 0 ∉ I := by
    intro h0
    obtain ⟨v, hvS, hv0⟩ := mem_image.mp h0
    obtain ⟨hvL, w, hwH, hvw⟩ := (hS_iff v).mp hvS
    have hv_eq : v = v₁ := by
      have h1 := List.getElem?_idxOf hvL
      rw [hv0, hL_cons] at h1
      simpa using h1.symm
    exact hv₁_na w hwH (hv_eq ▸ hvw)
  have hI_no_one : 1 ∉ I := by
    intro h1
    obtain ⟨v, hvS, hv1⟩ := mem_image.mp h1
    obtain ⟨hvL, w, hwH, hvw⟩ := (hS_iff v).mp hvS
    have hlen2 : 1 < L.length := by
      rw [← hv1]
      exact List.idxOf_lt_length_of_mem hvL
    cases rest₁ with
    | nil => simp [hL_cons] at hlen2
    | cons v₂ rest₂ =>
      have hv_eq : v = v₂ := by
        have hget := List.getElem?_idxOf hvL
        rw [hv1, hL_cons] at hget
        simpa using hget.symm
      obtain ⟨w', hw'H, hww'⟩ := hH_has_nb w hwH
      exact not_adj_second_of_longest_chain_edge hLnd hLch hLmax hL_cons
        (hH_disj_L w hwH) (hH_disj_L w' hw'H) hww' (hv_eq ▸ hvw)
  have hI_no_last : L.length - 1 ∉ I := by
    intro hlast
    obtain ⟨v, hvS, hvlast⟩ := mem_image.mp hlast
    obtain ⟨hvL, w, hwH, hvw⟩ := (hS_iff v).mp hvS
    have hlast_eq : L.getLast? = some v := by
      rw [List.getLast?_eq_getElem?]
      rw [← hvlast]
      exact List.getElem?_idxOf hvL
    exact (longest_chain_endpoints hLnd hLch hLmax (hH_disj_L w hwH)).2 v hlast_eq hvw
  have hI_no_penult : L.length - 2 ∉ I := by
    intro hpen
    obtain ⟨v, hvS, hvpen⟩ := mem_image.mp hpen
    obtain ⟨hvL, w, hwH, hvw⟩ := (hS_iff v).mp hvS
    have hlen_ge : 2 ≤ L.length := by
      have hlt : 2 ≤ L.idxOf v := by
        have h0 : L.idxOf v ≠ 0 := fun e => hI_no_zero (e ▸ mem_image_of_mem _ hvS)
        have h1 : L.idxOf v ≠ 1 := fun e => hI_no_one (e ▸ mem_image_of_mem _ hvS)
        omega
      have := List.idxOf_lt_length_of_mem hvL
      omega
    have hLr_nd : L.reverse.Nodup := chain_reverse_nodup hLnd
    have hLr_ch : L.reverse.IsChain G.Adj := chain_reverse_isChain hLch
    have hLr_max : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.reverse.length := by
      intro Q hQn hQc
      rw [List.length_reverse]
      exact hLmax Q hQn hQc
    have hLr_len : 2 ≤ L.reverse.length := by simpa using hlen_ge
    cases hLr_eq : L.reverse with
    | nil => simp [hLr_eq] at hLr_len
    | cons u₁ r₁ =>
      cases r₁ with
      | nil => simp [hLr_eq] at hLr_len
      | cons u₂ r₂ =>
        have hv_eq : v = u₂ := by
          have h1 : L.reverse[1]? = some u₂ := by simp [hLr_eq]
          have h2 : L.reverse[1]? = L[L.length - 1 - 1]? := by
            rw [List.getElem?_reverse (by omega)]
          have h3 : L[L.length - 2]? = some v := by
            rw [← hvpen]
            exact List.getElem?_idxOf hvL
          have hidx : L.length - 1 - 1 = L.length - 2 := by omega
          rw [hidx, h3] at h2
          exact (Option.some.inj (h2.symm.trans h1))
        obtain ⟨w', hw'H, hww'⟩ := hH_has_nb w hwH
        have hw_r : w ∉ L.reverse := by simpa using hH_disj_L w hwH
        have hw'_r : w' ∉ L.reverse := by simpa using hH_disj_L w' hw'H
        exact not_adj_second_of_longest_chain_edge hLr_nd hLr_ch hLr_max hLr_eq
          hw_r hw'_r hww' (hv_eq ▸ hvw)
  have hI_no_consec : ∀ i ∈ I, i + 1 ∉ I := by
    intro i hi hi1
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hyS, hy_idx⟩ := mem_image.mp hi1
    obtain ⟨hxL, c, hcH, hxc⟩ := (hS_iff x).mp hxS
    obtain ⟨hyL, d, hdH, hyd⟩ := (hS_iff y).mp hyS
    set idx := L.idxOf x
    have hidx_lt : idx + 1 < L.length := by
      rw [← hy_idx]
      exact List.idxOf_lt_length_of_mem hyL
    let A := L.take (idx + 1)
    let D := L.drop (idx + 1)
    have hAD_eq : A ++ D = L := List.take_append_drop (idx + 1) L
    have hAn : A.Nodup := (hAD_eq ▸ hLnd : (A ++ D).Nodup).of_append_left
    have hDn : D.Nodup := (hAD_eq ▸ hLnd : (A ++ D).Nodup).of_append_right
    have hAc : A.IsChain G.Adj := (hAD_eq ▸ hLch : (A ++ D).IsChain G.Adj).left_of_append
    have hDc : D.IsChain G.Adj := (hAD_eq ▸ hLch : (A ++ D).IsChain G.Adj).right_of_append
    have hAD_disj : A.Disjoint D := (List.nodup_append.mp (hAD_eq ▸ hLnd)).2.2
    have hAl : A.getLast? = some x := by
      rw [List.getLast?_eq_getElem?]
      have hAlen : A.length = idx + 1 := List.length_take_of_le (by omega)
      rw [hAlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]
      exact List.getElem?_idxOf hxL
    have hDh : D.head? = some y := by
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, ← hy_idx]
      exact List.getElem?_idxOf hyL
    obtain ⟨p, hp⟩ := (hH_conn ⟨c, hcH⟩ ⟨d, hdH⟩).exists_isPath
    let q := p.map (SimpleGraph.Embedding.induce (Hfin : Set V)).toHom
    let M : List V := q.support
    have hMn : M.Nodup := by
      dsimp [M, q]
      rw [Walk.support_map]
      exact hp.support_nodup.map Subtype.val_injective
    have hMc : M.IsChain G.Adj := q.isChain_adj_support
    have hMh : M.head? = some c := by
      dsimp [M]
      rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
      rfl
    have hMl : M.getLast? = some d := by
      dsimp [M]
      rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
      rfl
    have hM_in_H : ∀ z ∈ M, z ∈ Hfin := by
      intro z hz
      dsimp [M, q] at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    have hAM : A.Disjoint M := by
      intro z hzA hzM
      exact hH_disj_L z (hM_in_H z hzM) (hAD_eq ▸ List.mem_append_left D hzA)
    have hMD : M.Disjoint D := by
      intro z hzM hzD
      exact hH_disj_L z (hM_in_H z hzM) (hAD_eq ▸ List.mem_append_right A hzD)
    have hAD_max : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ (A ++ D).length := by
      rw [hAD_eq]; exact hLmax
    exact longest_chain_no_detour_gap hAn hDn hMn hAc hDc hMc hAD_disj hAM hMD
      hAl hDh hMh hMl hxc hyd.symm hAD_max
  have hI_len : 2 * I.card + 3 ≤ L.length := by
    have hI_nonempty : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hI_nonempty
    have hi₀_ge2 : 2 ≤ i₀ := by
      have h0 : i₀ ≠ 0 := fun e => hI_no_zero (e ▸ hi₀)
      have h1 : i₀ ≠ 1 := fun e => hI_no_one (e ▸ hi₀)
      omega
    have hL_ge5 : 5 ≤ L.length := by
      have hlt := hI_lt i₀ hi₀
      have hn1 : i₀ ≠ L.length - 1 := fun e => hI_no_last (e ▸ hi₀)
      have hn2 : i₀ ≠ L.length - 2 := fun e => hI_no_penult (e ▸ hi₀)
      omega
    let I1 : Finset ℕ := I.image (· + 1)
    have hdisj_II1 : Disjoint I I1 := by
      apply Finset.disjoint_left.mpr
      intro m hmI hmI1
      obtain ⟨j, hjI, rfl⟩ := mem_image.mp hmI1
      exact hI_no_consec j hjI hmI
    have hI_sub : I ⊆ Finset.Ico 2 (L.length - 1) := by
      intro i hi
      have hlt := hI_lt i hi
      have h0 : i ≠ 0 := fun e => hI_no_zero (e ▸ hi)
      have h1 : i ≠ 1 := fun e => hI_no_one (e ▸ hi)
      have hn1 : i ≠ L.length - 1 := fun e => hI_no_last (e ▸ hi)
      have hn2 : i ≠ L.length - 2 := fun e => hI_no_penult (e ▸ hi)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hI1_sub : I1 ⊆ Finset.Ico 2 (L.length - 1) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      have hlt := hI_lt i hi
      have h0 : i ≠ 0 := fun e => hI_no_zero (e ▸ hi)
      have h1 : i ≠ 1 := fun e => hI_no_one (e ▸ hi)
      have hn1 : i ≠ L.length - 1 := fun e => hI_no_last (e ▸ hi)
      have hn2 : i ≠ L.length - 2 := fun e => hI_no_penult (e ▸ hi)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcard_un := card_le_card (union_subset hI_sub hI1_sub)
    rw [card_union_of_disjoint hdisj_II1, card_image_of_injective _ Nat.succ_injective,
      Nat.card_Ico] at hcard_un
    omega
  have hLH_disj : Disjoint L.toFinset Hfin := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzH
    exact hH_disj_L z hzH (List.mem_toFinset.mp hzL)
  have hLH_card : L.length + Hfin.card ≤ Fintype.card V := by
    have h1 := card_le_univ (L.toFinset ∪ Hfin)
    rw [card_union_of_disjoint hLH_disj, List.toFinset_card_of_nodup hLnd] at h1
    exact h1
  omega

end

/-- The dense 1-tough compact regime (`5 ≤ κ`, `2 * κ + 5 ≤ |V| ≤ 3 * κ`), equipped with
1-toughness, the double-star deficit bound, and a dominating longest path. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    2 * vertexConnectivity G + 5 ≤ Fintype.card V →
    Fintype.card V ≤ 3 * vertexConnectivity G →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    (∃ L : List V, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length) ∧
      ∀ u v : V, u ∉ L → v ∉ L → ¬ G.Adj u v) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The sparse 1-tough compact regime (`3 * κ < |V| ≤ 5 * (κ - 1)`), equipped with
1-toughness and the double-star deficit bound. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 4 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    3 * vertexConnectivity G < Fintype.card V →
    Fintype.card V ≤ 5 * (vertexConnectivity G - 1) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hdense hsparse V _ _ G hG hGc hk halpha ht hscatter hbi htri hdiam hcard hc5
  have hds := double_star_indepNum_bound (by omega) ht hbi htri
  have hlo := two_mul_connectivity_add_five_le_card (by omega) halpha ht hbi htri
  have htough := one_tough_of_compact hk ht hscatter hbi htri hcard
  by_cases hle : Fintype.card V ≤ 3 * vertexConnectivity G
  · have hk5 : 5 ≤ vertexConnectivity G := by omega
    have hdom := dominating_longest_path_of_card_le hG (by omega) htri (by omega)
    exact hdense G hG hGc hk5 halpha ht htough hbi htri hdiam hds hlo hle hc5 hdom
  · push Not at hle
    exact hsparse G hG hGc hk halpha ht htough hbi htri hdiam hds hle hcard hc5

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1
