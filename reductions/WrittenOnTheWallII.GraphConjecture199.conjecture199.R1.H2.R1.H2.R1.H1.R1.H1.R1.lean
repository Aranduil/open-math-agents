-- Credit: @tals202
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

/-!
Structural reduction for the compact triangle-free five-cycle leaf of Written on the Wall II #199.

We prove four general structural theorems across the compact leaf (`κ ≥ 4`, `|V| ≤ 5(κ - 1)`):
1. Double-star deficit bound: for any independent set `I`,
   `(2 * κ + 1) * |I| + 2 * κ + 1 ≤ |V| * (κ + 1)`,
   yielding `2 * κ + 5 ≤ |V|` when `κ + 2 ≤ α(G)`.
2. Full 1-toughness: every nonempty cut `U` satisfies `c(G - U) ≤ |U|`, strictly upgrading the
   scatter bound `c(G - U) ≤ |U| + 1`.
3. Dominating longest path: whenever `|V| ≤ 3 * κ + 2`, every longest path `L` has an independent
   complement `V \ V(L)`.
4. Elimination of connectivity `κ = 4`: no non-bipartite triangle-free graph satisfies `κ = 4`,
   `α(G) ≥ 6`, `tree(G) ≤ 6`, and `|V| ≤ 15`, forcing `5 ≤ κ` across the entire compact leaf.

This splits the sharpened `κ ≥ 5` 1-tough compact leaf into two genuinely non-vacuous regimes:
- `H1`: the dense 1-tough regime `5 ≤ κ`, `2 * κ + 5 ≤ |V| ≤ 3 * κ`, with a dominating longest path;
- `H2`: the sparse 1-tough regime `5 ≤ κ`, `3 * κ < |V| ≤ 5 * (κ - 1)`.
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
  dsimp [S, T] at hds
  omega

private theorem deficit_arith {k p q a b : ℕ}
    (hk : 3 ≤ k) (hpq : p + q ≤ k)
    (ha : k ≤ a + p + 1) (hb : k ≤ b + q + 1) :
    2 * k + 1 ≤ (2 * k + 2 - (p + q)) + a * (p + 1) + b * (q + 1) := by
  by_cases hpk : p = k
  · have hq0 : q = 0 := by omega
    subst p; subst q
    have hb' : k - 1 ≤ b := by omega
    have h1 : k - 1 ≤ b * 1 := by omega
    omega
  · by_cases hqk : q = k
    · have hp0 : p = 0 := by omega
      subst q; subst hp0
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
    rw [hcard, ← ha1]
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
    rw [hcard, ← hb1]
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
    have h3 : (∑ w ∈ R, f w) + ∑ w ∈ A ∪ B, f w = ∑ w ∈ (U.erase u).erase v, f w :=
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
      dsimp [f]
      rw [sum_boole]
      simp only [Nat.cast_id]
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
  have h : (2 * k + 1) * G.indepNum + 2 * k + 1 ≤ Fintype.card V * (k + 1) :=
    double_star_indepNum_bound hk ht hbi htri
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
    have hsc' : Nat.card Ctype ≤ U.card + 1 := hsc
    have hgt' : U.card < Nat.card Ctype := hgt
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
        | @tail p q _ hadj ih =>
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
        exact isIndepSet_neighborSet_of_triangleFree G htri z haz.symm hbz.symm
          (fun e => hab.ne (Subtype.ext e)) hab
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
        have hpq' : f p.1 p.2 = f q.1 q.2 := hpq
        exact Finset.disjoint_left.mp (hCfin_disj p.1 q.1 hcne) (hpq' ▸ hmem_p) hmem_q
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
        have hpq' : f p.1 p.2 = f q.1 q.2 := hpq
        exact Finset.disjoint_left.mp (hCfin_disj p.1 q.1 hcne) (hpq' ▸ hmem_p) hmem_q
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
        · have hstep : ∀ (s t : ↥((U : Set V)ᶜ)), s ≠ t → K.Reachable s t → ∃ z, K.Adj s z := by
            intro s t hst ⟨w⟩
            cases w with
            | nil => exact (hst rfl).elim
            | @cons _ z _ hsz _ => exact ⟨z, hsz⟩
          obtain ⟨z, hxz⟩ := hstep ⟨x₀, hx0'⟩ a hxa (ConnectedComponent.eq.mp hex0)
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
          · have hp_eq : p = ⟨c₁, hc1Q⟩ := Subtype.ext hpc1
            rw [hp_eq]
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
        dsimp [Ncut]
        rw [Finset.card_filter]
      have hR : ∑ u ∈ U, (Q u).card =
          ∑ u ∈ U, ∑ c : Ctype, if touch u c then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        dsimp [Q]
        rw [Finset.card_filter]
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
      have hdisj_all : Set.PairwiseDisjoint (univ : Finset Ctype) Cfin :=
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
    have hI_ind : G.IsIndepSet (↑(Uᶜ) : Set V) := by
      intro x hx y hy _ hxy
      have hx' : x ∈ ((U : Set V)ᶜ) := mem_compl.mp (mem_coe.mp hx)
      have hy' : y ∈ ((U : Set V)ᶜ) := mem_compl.mp (mem_coe.mp hy)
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
        rw [Fintype.card_subtype]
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
    have hds : (2 * k + 1) * Uᶜ.card + 2 * k + 1 ≤ Fintype.card V * (k + 1) :=
      double_star_indep_bound (by omega) ht hbi htri Uᶜ hI_ind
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
    haveI : Nonempty ↥(Hfin : Set V) := ⟨⟨a, haH⟩⟩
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
      | @tail p q _ hadj ih =>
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
    have hxy' : L.idxOf x = L.idxOf y := hxy
    rw [hxy', hy'] at hx'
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
    have hAD_disj : A.Disjoint D := fun z hzA hzD =>
      (List.nodup_append.mp (hAD_eq ▸ hLnd)).2.2 z hzA z hzD rfl
    have hAl : A.getLast? = some x := by
      rw [List.getLast?_eq_getElem?]
      have hAlen : A.length = idx + 1 := List.length_take_of_le (by omega)
      rw [hAlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega)]
      exact List.getElem?_idxOf hxL
    have hDh : D.head? = some y := by
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero, ← hy_idx]
      exact List.getElem?_idxOf hyL
    obtain ⟨p, hp⟩ := (hH_conn ⟨c, hcH⟩ ⟨d, hdH⟩).exists_isPath
    let q : G.Walk c d := p.map (SimpleGraph.Embedding.induce (Hfin : Set V)).toHom
    let M : List V := q.support
    have hMn : M.Nodup := by
      change (p.map (SimpleGraph.Embedding.induce (Hfin : Set V)).toHom).support.Nodup
      rw [Walk.support_map]
      exact hp.support_nodup.map Subtype.val_injective
    have hMc : M.IsChain G.Adj := q.isChain_adj_support
    have hMh : M.head? = some c := by
      rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
    have hMl : M.getLast? = some d := by
      rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
    have hM_in_H : ∀ z ∈ M, z ∈ Hfin := by
      intro z hz
      change z ∈ (p.map (SimpleGraph.Embedding.induce (Hfin : Set V)).toHom).support at hz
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


private theorem star_plus_one_leaf_bound (z u x : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ w ∈ S, G.Adj z w)
    (hzu : u ≠ z) (huS : u ∉ S) (hnzu : ¬ G.Adj u z)
    (hxS : x ∈ S) (hux : G.Adj u x) (huniq : ∀ w ∈ S, G.Adj u w → w = x) :
    S.card + 2 ≤ largestInducedTreeSize G := by
  have hzS : z ∉ S := fun h => (hadj z h).ne rfl
  have hstar := star_isTree z S hSi hadj
  have hT : (G.induce (↑(insert u (insert z S)) : Set V)).IsTree := by
    apply hstar.induce_insert_of_unique_adj (by simp [hzu, huS])
      (mem_insert_of_mem hxS) hux
    intro w hw huw
    rcases mem_insert.mp hw with rfl | hwS
    · exact (hnzu huw).elim
    · exact huniq w hwS huw
  have hcard := card_le_largestInducedTreeSize hT
  rw [card_insert_of_notMem (by simp [hzu, huS]), card_insert_of_notMem hzS] at hcard
  omega

private theorem star_plus_two_indep_leaves_bound (z u₁ u₂ x₁ x₂ : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ w ∈ S, G.Adj z w)
    (hu12 : u₁ ≠ u₂) (hnu12 : ¬ G.Adj u₁ u₂)
    (hzu1 : u₁ ≠ z) (hu1S : u₁ ∉ S) (hnzu1 : ¬ G.Adj u₁ z)
    (hzu2 : u₂ ≠ z) (hu2S : u₂ ∉ S) (hnzu2 : ¬ G.Adj u₂ z)
    (hx1S : x₁ ∈ S) (hu1x1 : G.Adj u₁ x₁) (huniq1 : ∀ w ∈ S, G.Adj u₁ w → w = x₁)
    (hx2S : x₂ ∈ S) (hu2x2 : G.Adj u₂ x₂) (huniq2 : ∀ w ∈ S, G.Adj u₂ w → w = x₂) :
    S.card + 3 ≤ largestInducedTreeSize G := by
  have hzS : z ∉ S := fun h => (hadj z h).ne rfl
  have hstar := star_isTree z S hSi hadj
  have hT1 : (G.induce (↑(insert u₁ (insert z S)) : Set V)).IsTree := by
    apply hstar.induce_insert_of_unique_adj (by simp [hzu1, hu1S])
      (mem_insert_of_mem hx1S) hu1x1
    intro w hw huw
    rcases mem_insert.mp hw with rfl | hwS
    · exact (hnzu1 huw).elim
    · exact huniq1 w hwS huw
  have hT2 : (G.induce (↑(insert u₂ (insert u₁ (insert z S))) : Set V)).IsTree := by
    apply hT1.induce_insert_of_unique_adj (by simp [hu12.symm, hzu2, hu2S])
      (mem_insert_of_mem (mem_insert_of_mem hx2S)) hu2x2
    intro w hw huw
    rcases mem_insert.mp hw with rfl | hw1
    · exact (hnu12 huw.symm).elim
    · rcases mem_insert.mp hw1 with rfl | hwS
      · exact (hnzu2 huw).elim
      · exact huniq2 w hwS huw
  have hcard := card_le_largestInducedTreeSize hT2
  rw [card_insert_of_notMem (by simp [hu12.symm, hzu2, hu2S]),
    card_insert_of_notMem (by simp [hzu1, hu1S]), card_insert_of_notMem hzS] at hcard
  omega

private theorem star_plus_edge_tail_bound (z u v x : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ w ∈ S, G.Adj z w)
    (huv : G.Adj u v)
    (hzu : u ≠ z) (huS : u ∉ S) (hnzu : ¬ G.Adj u z)
    (hzv : v ≠ z) (hvS : v ∉ S) (hnzv : ¬ G.Adj v z)
    (hxS : x ∈ S) (hux : G.Adj u x) (huniq : ∀ w ∈ S, G.Adj u w → w = x)
    (hvnoS : ∀ w ∈ S, ¬ G.Adj v w) :
    S.card + 3 ≤ largestInducedTreeSize G := by
  have hzS : z ∉ S := fun h => (hadj z h).ne rfl
  have hstar := star_isTree z S hSi hadj
  have hT1 : (G.induce (↑(insert u (insert z S)) : Set V)).IsTree := by
    apply hstar.induce_insert_of_unique_adj (by simp [hzu, huS])
      (mem_insert_of_mem hxS) hux
    intro w hw huw
    rcases mem_insert.mp hw with rfl | hwS
    · exact (hnzu huw).elim
    · exact huniq w hwS huw
  have hT2 : (G.induce (↑(insert v (insert u (insert z S))) : Set V)).IsTree := by
    apply hT1.induce_insert_of_unique_adj (by simp [huv.ne.symm, hzv, hvS])
      (mem_insert_self u _) huv.symm
    intro w hw hvw
    rcases mem_insert.mp hw with rfl | hw1
    · rfl
    · rcases mem_insert.mp hw1 with rfl | hwS
      · exact (hnzv hvw).elim
      · exact (hvnoS w hwS hvw).elim
  have hcard := card_le_largestInducedTreeSize hT2
  rw [card_insert_of_notMem (by simp [huv.ne.symm, hzv, hvS]),
    card_insert_of_notMem (by simp [hzu, huS]), card_insert_of_notMem hzS] at hcard
  omega

private theorem star_plus_path3_tail_bound (z u v y x : V) (S : Finset V)
    (hSi : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hadj : ∀ w ∈ S, G.Adj z w)
    (huv : G.Adj u v) (hvy : G.Adj v y)
    (hzu : u ≠ z) (huS : u ∉ S) (hnzu : ¬ G.Adj u z)
    (hzv : v ≠ z) (hvS : v ∉ S) (hnzv : ¬ G.Adj v z)
    (hzy : y ≠ z) (hyS : y ∉ S) (hnzy : ¬ G.Adj y z)
    (hyu : y ≠ u) (hnyu : ¬ G.Adj y u)
    (hxS : x ∈ S) (hux : G.Adj u x) (huniq : ∀ w ∈ S, G.Adj u w → w = x)
    (hvnoS : ∀ w ∈ S, ¬ G.Adj v w) (hynoS : ∀ w ∈ S, ¬ G.Adj y w) :
    S.card + 4 ≤ largestInducedTreeSize G := by
  have hzS : z ∉ S := fun h => (hadj z h).ne rfl
  have hstar := star_isTree z S hSi hadj
  have hT1 : (G.induce (↑(insert u (insert z S)) : Set V)).IsTree := by
    apply hstar.induce_insert_of_unique_adj (by simp [hzu, huS])
      (mem_insert_of_mem hxS) hux
    intro w hw huw
    rcases mem_insert.mp hw with rfl | hwS
    · exact (hnzu huw).elim
    · exact huniq w hwS huw
  have hT2 : (G.induce (↑(insert v (insert u (insert z S))) : Set V)).IsTree := by
    apply hT1.induce_insert_of_unique_adj (by simp [huv.ne.symm, hzv, hvS])
      (mem_insert_self u _) huv.symm
    intro w hw hvw
    rcases mem_insert.mp hw with rfl | hw1
    · rfl
    · rcases mem_insert.mp hw1 with rfl | hwS
      · exact (hnzv hvw).elim
      · exact (hvnoS w hwS hvw).elim
  have hT3 : (G.induce (↑(insert y (insert v (insert u (insert z S)))) : Set V)).IsTree := by
    apply hT2.induce_insert_of_unique_adj (by simp [hvy.ne.symm, hyu, hzy, hyS])
      (mem_insert_self v _) hvy.symm
    intro w hw hyw
    rcases mem_insert.mp hw with rfl | hw1
    · rfl
    · rcases mem_insert.mp hw1 with rfl | hw2
      · exact (hnyu hyw).elim
      · rcases mem_insert.mp hw2 with rfl | hwS
        · exact (hnzy hyw).elim
        · exact (hynoS w hwS hyw).elim
  have hcard := card_le_largestInducedTreeSize hT3
  rw [card_insert_of_notMem (by simp [hvy.ne.symm, hyu, hzy, hyS]),
    card_insert_of_notMem (by simp [huv.ne.symm, hzv, hvS]),
    card_insert_of_notMem (by simp [hzu, huS]), card_insert_of_notMem hzS] at hcard
  omega

omit [Fintype V] in
private theorem path5_isTree (a b c d e : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnae : ¬ G.Adj a e)
    (hnbd : ¬ G.Adj b d) (hnbe : ¬ G.Adj b e) (hnce : ¬ G.Adj c e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    (G.induce (↑({a, b, c, d, e} : Finset V) : Set V)).IsTree := by
  have t1 : (G.induce (↑({e} : Finset V) : Set V)).IsTree := by
    rw [coe_singleton]; exact singleton_tree (G := G) e
  have t2 : (G.induce (↑({d, e} : Finset V) : Set V)).IsTree := by
    apply t1.induce_insert_of_unique_adj (by simp [hde.ne]) (by simp) hde
    intro y hy _; simpa using hy
  have t3 : (G.induce (↑({c, d, e} : Finset V) : Set V)).IsTree := by
    apply t2.induce_insert_of_unique_adj (by simp [hcd.ne, hce]) (by simp) hcd
    intro y hy hcy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact (hnce hcy).elim
  have t4 : (G.induce (↑({b, c, d, e} : Finset V) : Set V)).IsTree := by
    apply t3.induce_insert_of_unique_adj (by simp [hbc.ne, hbd, hbe]) (by simp) hbc
    intro y hy hby
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rfl
    · exact (hnbd hby).elim
    · exact (hnbe hby).elim
  apply t4.induce_insert_of_unique_adj (by simp [hab.ne, hac, had, hae]) (by simp) hab
  intro y hy hay
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · exact (hnac hay).elim
  · exact (hnad hay).elim
  · exact (hnae hay).elim

private theorem c6_erase_isTree [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : Finset V) (hC_card : C.card = 6)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hC_deg2 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 2)
    (q : V) (hq : q ∈ C) :
    (G.induce (↑(C.erase q) : Set V)).IsTree := by
  have hnb_eq (v : V) (hv : v ∈ C) (x y : V) (hxy : x ≠ y)
      (hx : x ∈ G.neighborFinset v ∩ C) (hy : y ∈ G.neighborFinset v ∩ C) :
      G.neighborFinset v ∩ C = {x, y} := by
    symm
    apply eq_of_subset_of_card_le
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simpa using hxy), card_singleton, hC_deg2 v hv]
  have hclosed_no_proper (S : Finset V) (hSC : S ⊆ C) (hSne : S.Nonempty) (hSlt : S.card < 6)
      (hScl : ∀ v ∈ S, G.neighborFinset v ∩ C ⊆ S) : False := by
    have hnot : (C \ S).Nonempty := by
      have hsd := card_sdiff_add_card_eq_card hSC
      rw [← card_pos]; omega
    obtain ⟨s0, hs0⟩ := hSne
    obtain ⟨t0, ht0⟩ := hnot
    have ht0C : t0 ∈ C := (mem_sdiff.mp ht0).1
    have ht0S : t0 ∉ S := (mem_sdiff.mp ht0).2
    have hreach := ((G.induce (C : Set V)).reachable_iff_reflTransGen
      ⟨s0, hSC hs0⟩ ⟨t0, ht0C⟩).mp (hC_conn ⟨s0, hSC hs0⟩ ⟨t0, ht0C⟩)
    have hstay : ∀ z : ↥(C : Set V),
        Relation.ReflTransGen (G.induce (C : Set V)).Adj ⟨s0, hSC hs0⟩ z → z.val ∈ S := by
      intro z hz
      induction hz with
      | refl => exact hs0
      | @tail p r _ hadj ih =>
        have hpr : G.Adj p.val r.val := hadj
        exact hScl p.val ih (mem_inter.mpr ⟨(G.mem_neighborFinset p.val r.val).mpr hpr, r.property⟩)
    exact ht0S (hstay ⟨t0, ht0C⟩ hreach)
  obtain ⟨a, haq, e, heq, hae⟩ := Finset.one_lt_card.mp (by rw [hC_deg2 q hq]; omega)
  have haC : a ∈ C := (mem_inter.mp haq).2
  have heC : e ∈ C := (mem_inter.mp heq).2
  have hqa : G.Adj q a := (G.mem_neighborFinset q a).mp (mem_inter.mp haq).1
  have hqe : G.Adj q e := (G.mem_neighborFinset q e).mp (mem_inter.mp heq).1
  have hnae : ¬ G.Adj a e :=
    isIndepSet_neighborSet_of_triangleFree G htri q hqa hqe hae
  have hNq : G.neighborFinset q ∩ C = {a, e} := hnb_eq q hq a e hae haq heq
  have hqa_mem : q ∈ G.neighborFinset a ∩ C :=
    mem_inter.mpr ⟨(G.mem_neighborFinset a q).mpr hqa.symm, hq⟩
  have hb_ex : ((G.neighborFinset a ∩ C).erase q).Nonempty := by
    rw [← card_pos, card_erase_of_mem hqa_mem, hC_deg2 a haC]; omega
  obtain ⟨b, hb'⟩ := hb_ex
  have hbq : b ≠ q := (mem_erase.mp hb').1
  have hba_mem : b ∈ G.neighborFinset a ∩ C := (mem_erase.mp hb').2
  have hbC : b ∈ C := (mem_inter.mp hba_mem).2
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (mem_inter.mp hba_mem).1
  have hbe : b ≠ e := fun h => hnae (h ▸ hab)
  have hnbq : ¬ G.Adj b q :=
    isIndepSet_neighborSet_of_triangleFree G htri a hab hqa.symm hbq
  have hNa : G.neighborFinset a ∩ C = {q, b} := hnb_eq a haC q b hbq.symm hqa_mem hba_mem
  have hqe_mem : q ∈ G.neighborFinset e ∩ C :=
    mem_inter.mpr ⟨(G.mem_neighborFinset e q).mpr hqe.symm, hq⟩
  have hd_ex : ((G.neighborFinset e ∩ C).erase q).Nonempty := by
    rw [← card_pos, card_erase_of_mem hqe_mem, hC_deg2 e heC]; omega
  obtain ⟨d, hd'⟩ := hd_ex
  have hdq : d ≠ q := (mem_erase.mp hd').1
  have hde_mem : d ∈ G.neighborFinset e ∩ C := (mem_erase.mp hd').2
  have hdC : d ∈ C := (mem_inter.mp hde_mem).2
  have hed : G.Adj e d := (G.mem_neighborFinset e d).mp (mem_inter.mp hde_mem).1
  have hda : d ≠ a := fun h => hnae (h ▸ hed.symm)
  have hndq : ¬ G.Adj d q :=
    isIndepSet_neighborSet_of_triangleFree G htri e hed hqe.symm hdq
  have hNe : G.neighborFinset e ∩ C = {q, d} := hnb_eq e heC q d hdq.symm hqe_mem hde_mem
  have hbd : b ≠ d := by
    intro hbd_eq
    subst hbd_eq
    have hNb : G.neighborFinset b ∩ C = {a, e} := hnb_eq b hbC a e hae
      (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset b e).mpr hed.symm, heC⟩)
    apply hclosed_no_proper {q, a, b, e}
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · exact ⟨q, by simp⟩
    · have h4 : ({q, a, b, e} : Finset V).card ≤ 4 := by
        calc ({q, a, b, e} : Finset V).card
            ≤ ({a, b, e} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ ({b, e} : Finset V).card + 2 := by have := card_insert_le a {b, e}; omega
          _ ≤ ({e} : Finset V).card + 3 := by have := card_insert_le b {e}; omega
          _ = 4 := by simp
      omega
    · intro v hv w hw
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · rw [hNq] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNa] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNb] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNe] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
  have hnbe : ¬ G.Adj b e := by
    intro hbe_adj
    have h : b ∈ G.neighborFinset e ∩ C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset e b).mpr hbe_adj.symm, hbC⟩
    rw [hNe] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hbq rfl
    · exact hbd rfl
  have hnad : ¬ G.Adj a d := by
    intro had_adj
    have h : d ∈ G.neighborFinset a ∩ C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset a d).mpr had_adj, hdC⟩
    rw [hNa] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hdq rfl
    · exact hbd.symm rfl
  have hnbd : ¬ G.Adj b d := by
    intro hbd_adj
    have hNb : G.neighborFinset b ∩ C = {a, d} := hnb_eq b hbC a d hda.symm
      (mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset b d).mpr hbd_adj, hdC⟩)
    have hNd : G.neighborFinset d ∩ C = {b, e} := hnb_eq d hdC b e hbe
      (mem_inter.mpr ⟨(G.mem_neighborFinset d b).mpr hbd_adj.symm, hbC⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset d e).mpr hed.symm, heC⟩)
    apply hclosed_no_proper {q, a, b, d, e}
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact ⟨q, by simp⟩
    · have h5 : ({q, a, b, d, e} : Finset V).card ≤ 5 := by
        calc ({q, a, b, d, e} : Finset V).card
            ≤ ({a, b, d, e} : Finset V).card + 1 := card_insert_le _ _
          _ ≤ ({b, d, e} : Finset V).card + 2 := by have := card_insert_le a {b, d, e}; omega
          _ ≤ ({d, e} : Finset V).card + 3 := by have := card_insert_le b {d, e}; omega
          _ ≤ ({e} : Finset V).card + 4 := by have := card_insert_le d {e}; omega
          _ = 5 := by simp
      omega
    · intro v hv w hw
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · rw [hNq] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNa] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNb] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNd] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hNe] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
  have hab_mem : a ∈ G.neighborFinset b ∩ C :=
    mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC⟩
  have hc_ex : ((G.neighborFinset b ∩ C).erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem hab_mem, hC_deg2 b hbC]; omega
  obtain ⟨c, hc'⟩ := hc_ex
  have hca : c ≠ a := (mem_erase.mp hc').1
  have hcb_mem : c ∈ G.neighborFinset b ∩ C := (mem_erase.mp hc').2
  have hcC : c ∈ C := (mem_inter.mp hcb_mem).2
  have hbc : G.Adj b c := (G.mem_neighborFinset b c).mp (mem_inter.mp hcb_mem).1
  have hcq : c ≠ q := fun h => hnbq (h ▸ hbc)
  have hcb : c ≠ b := hbc.ne.symm
  have hcd_ne : c ≠ d := fun h => hnbd (h ▸ hbc)
  have hce : c ≠ e := fun h => hnbe (h ▸ hbc)
  have hnac : ¬ G.Adj a c := by
    intro hac_adj
    have h : c ∈ G.neighborFinset a ∩ C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac_adj, hcC⟩
    rw [hNa] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hcq rfl
    · exact hcb rfl
  have hnce : ¬ G.Adj c e := by
    intro hce_adj
    have h : c ∈ G.neighborFinset e ∩ C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset e c).mpr hce_adj.symm, hcC⟩
    rw [hNe] at h; simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact hcq rfl
    · exact hcd_ne rfl
  have hC_eq : ({q, a, b, c, d, e} : Finset V) = C := by
    apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hqa.ne, hbq.symm, hcq.symm, hdq.symm, hqe.ne]),
        card_insert_of_notMem (by simp [hab.ne, hca.symm, hda.symm, hae]),
        card_insert_of_notMem (by simp [hbc.ne, hbd, hbe]),
        card_insert_of_notMem (by simp [hcd_ne, hce]),
        card_insert_of_notMem (by simp [hed.ne.symm]), card_singleton, hC_card]
  have hcd : G.Adj c d := by
    have hed_mem : e ∈ G.neighborFinset d ∩ C :=
      mem_inter.mpr ⟨(G.mem_neighborFinset d e).mpr hed.symm, heC⟩
    have hx_ex : ((G.neighborFinset d ∩ C).erase e).Nonempty := by
      rw [← card_pos, card_erase_of_mem hed_mem, hC_deg2 d hdC]; omega
    obtain ⟨x, hx'⟩ := hx_ex
    have hxe : x ≠ e := (mem_erase.mp hx').1
    have hx_mem : x ∈ G.neighborFinset d ∩ C := (mem_erase.mp hx').2
    have hdx : G.Adj d x := (G.mem_neighborFinset d x).mp (mem_inter.mp hx_mem).1
    have hxC : x ∈ ({q, a, b, c, d, e} : Finset V) := hC_eq.symm ▸ (mem_inter.mp hx_mem).2
    simp only [mem_insert, mem_singleton] at hxC
    rcases hxC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hndq hdx).elim
    · exact (hnad hdx.symm).elim
    · exact (hnbd hdx.symm).elim
    · exact hdx.symm
    · exact (hdx.ne rfl).elim
    · exact (hxe rfl).elim
  have hCer : C.erase q = {a, b, c, d, e} := by
    rw [← hC_eq]
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxq, rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact (hxq rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨hqa.ne.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hbq, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hcq, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hdq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact ⟨hqe.ne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  rw [hCer]
  exact path5_isTree a b c d e hab hbc hcd hed.symm
    hnac hnad hnae hnbd hnbe hnce hca.symm hda.symm hae hbd hbe hce

private theorem c4_structure [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : Finset V) (hC_card : C.card = 4)
    (hC_deg2 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = C ∧ A.card = 2 ∧ B.card = 2 ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧
      ∀ S : Finset V, S ⊆ C → G.IsIndepSet (S : Set V) → S.card ≤ 2 ∧ (S.card = 2 → S = A ∨ S = B) := by
  obtain ⟨u, huC⟩ := card_pos.mp (by omega : 0 < C.card)
  let B : Finset V := G.neighborFinset u ∩ C
  let A : Finset V := C \ B
  have hBC : B ⊆ C := inter_subset_right
  have hB_card : B.card = 2 := hC_deg2 u huC
  have hA_card : A.card = 2 := by
    have := card_sdiff_add_card_eq_card hBC
    dsimp [A]; omega
  have hdisj : Disjoint A B := disjoint_sdiff_self_left
  have hunion : A ∪ B = C := sdiff_union_of_subset hBC
  have hB_ind : G.IsIndepSet (B : Set V) := fun x hx y hy hne =>
    isIndepSet_neighborSet_of_triangleFree G htri u
      ((G.mem_neighborFinset u x).mp (mem_inter.mp hx).1)
      ((G.mem_neighborFinset u y).mp (mem_inter.mp hy).1) hne
  have hA_adj_B : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    have hB_eq : ∀ b ∈ B, G.neighborFinset b ∩ C = A := by
      intro b hb
      have hbC : b ∈ C := hBC hb
      have hsub : G.neighborFinset b ∩ C ⊆ A := by
        intro x hx
        have hxC : x ∈ C := (mem_inter.mp hx).2
        have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp (mem_inter.mp hx).1
        refine mem_sdiff.mpr ⟨hxC, fun hxB => ?_⟩
        exact hB_ind hb hxB hbx.ne hbx
      exact eq_of_subset_of_card_le hsub (by rw [hA_card, hC_deg2 b hbC])
    intro a ha b hb
    have ha' : a ∈ G.neighborFinset b ∩ C := by rw [hB_eq b hb]; exact ha
    exact ((G.mem_neighborFinset b a).mp (mem_inter.mp ha').1).symm
  have hA_ind : G.IsIndepSet (A : Set V) := by
    obtain ⟨b, hbB⟩ := card_pos.mp (by omega : 0 < B.card)
    intro x hx y hy hne
    exact isIndepSet_neighborSet_of_triangleFree G htri b
      (hA_adj_B x hx b hbB).symm (hA_adj_B y hy b hbB).symm hne
  refine ⟨A, B, hdisj, hunion, hA_card, hB_card, hA_ind, hB_ind, hA_adj_B, ?_⟩
  intro S hSC hSind
  by_cases hSA : (S ∩ A).Nonempty
  · obtain ⟨a, ha⟩ := hSA
    have haS : a ∈ S := (mem_inter.mp ha).1
    have haA : a ∈ A := (mem_inter.mp ha).2
    have hsubA : S ⊆ A := by
      intro x hx
      have hxC : x ∈ A ∪ B := hunion.symm ▸ hSC hx
      rcases mem_union.mp hxC with hxA | hxB
      · exact hxA
      · have hab := hA_adj_B a haA x hxB
        exact (hSind haS hx hab.ne hab).elim
    have hle : S.card ≤ 2 := (card_le_card hsubA).trans (by rw [hA_card])
    exact ⟨hle, fun h2 => Or.inl (eq_of_subset_of_card_le hsubA (by rw [hA_card, h2]))⟩
  · have hsubB : S ⊆ B := by
      intro x hx
      have hxC : x ∈ A ∪ B := hunion.symm ▸ hSC hx
      rcases mem_union.mp hxC with hxA | hxB
      · exact (hSA ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩).elim
      · exact hxB
    have hle : S.card ≤ 2 := (card_le_card hsubB).trans (by rw [hB_card])
    exact ⟨hle, fun h2 => Or.inr (eq_of_subset_of_card_le hsubB (by rw [hB_card, h2]))⟩

private theorem indep_card_le_two_of_deg2_card5 [DecidableRel G.Adj]
    (C : Finset V) (hC_card : C.card = 5)
    (hC_deg2 : ∀ v ∈ C, (G.neighborFinset v ∩ C).card = 2)
    (S : Finset V) (hSC : S ⊆ C) (hSind : G.IsIndepSet (S : Set V)) :
    S.card ≤ 2 := by
  by_contra! hgt
  have hge3 : 3 ≤ S.card := by omega
  have hCS_le : (C \ S).card ≤ 2 := by
    have := card_sdiff_add_card_eq_card hSC; omega
  have hdouble : ∑ u ∈ S, (G.neighborFinset u ∩ (C \ S)).card =
      ∑ v ∈ C \ S, (G.neighborFinset v ∩ S).card := by
    have hL : ∑ u ∈ S, (G.neighborFinset u ∩ (C \ S)).card =
        ∑ u ∈ S, ∑ v ∈ C \ S, if G.Adj u v then 1 else 0 := by
      apply sum_congr rfl; intro u _
      rw [← Finset.card_filter]; congr 1; ext v
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ v ∈ C \ S, (G.neighborFinset v ∩ S).card =
        ∑ v ∈ C \ S, ∑ u ∈ S, if G.Adj u v then 1 else 0 := by
      apply sum_congr rfl; intro v _
      rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hlo : 6 ≤ ∑ u ∈ S, (G.neighborFinset u ∩ (C \ S)).card := by
    have heq : ∀ u ∈ S, G.neighborFinset u ∩ (C \ S) = G.neighborFinset u ∩ C := by
      intro u hu
      ext v
      simp only [mem_inter, mem_sdiff, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, fun hvS => hSind hu hvS a.ne a⟩⟩
    calc 6 ≤ 2 * S.card := by omega
      _ = ∑ _u ∈ S, 2 := by simp [mul_comm]
      _ = ∑ u ∈ S, (G.neighborFinset u ∩ (C \ S)).card := by
        apply sum_congr rfl; intro u hu; rw [heq u hu, hC_deg2 u (hSC hu)]
  have hhi : ∑ v ∈ C \ S, (G.neighborFinset v ∩ S).card ≤ 4 := by
    calc ∑ v ∈ C \ S, (G.neighborFinset v ∩ S).card
        ≤ ∑ v ∈ C \ S, (G.neighborFinset v ∩ C).card :=
          sum_le_sum fun v _ => card_le_card (inter_subset_inter subset_rfl hSC)
      _ = ∑ _v ∈ C \ S, 2 := sum_congr rfl fun v hv => hC_deg2 v (mem_sdiff.mp hv).1
      _ = (C \ S).card * 2 := by simp
      _ ≤ 4 := by omega
  omega

private theorem k4_kill_alpha7 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (I C U0 : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (hI7 : I.card = 7) (hC4 : C.card = 4) (hU0_4 : U0.card = 4)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_deg5 : ∀ z ∈ U0, (G.neighborFinset z).card = 5)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_deg2 : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2)
    (hC_dI2 : ∀ u ∈ C, (G.neighborFinset u ∩ I).card = 2)
    (hcross : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x → (G.neighborFinset x ∩ U0).card ≤ 2) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hC4_ind⟩ := c4_structure htri C hC4 hC_deg2
  let IC : Finset V := I.filter (fun x => (G.neighborFinset x ∩ C).Nonempty)
  have hdouble_CI : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
      ∑ x ∈ I, (G.neighborFinset x ∩ C).card := by
    have hL : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
        ∑ u ∈ C, ∑ x ∈ I, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ C).card =
        ∑ x ∈ I, ∑ u ∈ C, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hdouble_U0I : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card =
      ∑ x ∈ I, (G.neighborFinset x ∩ U0).card := by
    have hL : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card =
        ∑ z ∈ U0, ∑ x ∈ I, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro z _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card =
        ∑ x ∈ I, ∑ z ∈ U0, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext z
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hIC_ge4 : 4 ≤ IC.card := by
    have hsum8 : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = 8 := by
      calc ∑ u ∈ C, (G.neighborFinset u ∩ I).card = ∑ _u ∈ C, 2 := sum_congr rfl fun u hu => hC_dI2 u hu
        _ = 8 := by simp [hC4]
    have hhi : ∑ x ∈ I, (G.neighborFinset x ∩ C).card ≤ 2 * IC.card := by
      calc ∑ x ∈ I, (G.neighborFinset x ∩ C).card
          = ∑ x ∈ IC, (G.neighborFinset x ∩ C).card := by
            symm; apply sum_subset (filter_subset _ I)
            intro x hxI hxIC
            simp only [IC, mem_filter, not_and] at hxIC
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hxIC hxI))
        _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x _ => by
            have hS_ind : G.IsIndepSet (↑(G.neighborFinset x ∩ C) : Set V) := fun a ha b hb hne =>
              isIndepSet_neighborSet_of_triangleFree G htri x
                ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
                ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
            exact (hC4_ind _ inter_subset_right hS_ind).1
        _ = 2 * IC.card := by simp [mul_comm]
    omega
  have heU0_20 : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = 20 := by
    rw [← hdouble_U0I]
    calc ∑ z ∈ U0, (G.neighborFinset z ∩ I).card = ∑ _z ∈ U0, 5 := sum_congr rfl fun z hz => by
          rw [inter_eq_left.mpr (hU0_subI z hz), hU0_deg5 z hz]
      _ = 20 := by simp [hU0_4]
  have hIC_sub : IC ⊆ I := filter_subset _ I
  have hsum_IC_U0 : ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card ≤ 2 * IC.card := by
    calc ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card
        ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x hx => by
          obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
          exact hcross u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
            ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
      _ = 2 * IC.card := by simp [mul_comm]
  have hsum_rest_U0 : ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card ≤ 4 * (I \ IC).card := by
    calc ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card
        ≤ ∑ _x ∈ I \ IC, 4 := sum_le_sum fun x _ =>
          (card_le_card inter_subset_right).trans (by rw [hU0_4])
      _ = 4 * (I \ IC).card := by simp [mul_comm]
  have hsplit_I := sum_sdiff (f := fun x => (G.neighborFinset x ∩ U0).card) hIC_sub
  have hcard_I := card_sdiff_add_card_eq_card hIC_sub
  have hrest_card : (I \ IC).card = 3 := by omega
  have hrest_all4 : ∀ y ∈ I \ IC, (G.neighborFinset y ∩ U0).card = 4 := by
    intro y hy
    by_contra hne4
    have hle3 : (G.neighborFinset y ∩ U0).card ≤ 3 := by
      have := (card_le_card (inter_subset_right (s₁ := G.neighborFinset y) (s₂ := U0))).trans (by rw [hU0_4])
      omega
    have h1 := sum_erase_add (s := I \ IC) (fun x => (G.neighborFinset x ∩ U0).card) hy
    have h2 : ∑ x ∈ (I \ IC).erase y, (G.neighborFinset x ∩ U0).card ≤ 4 * ((I \ IC).card - 1) := by
      calc ∑ x ∈ (I \ IC).erase y, (G.neighborFinset x ∩ U0).card
          ≤ ∑ _x ∈ (I \ IC).erase y, 4 := sum_le_sum fun x _ =>
            (card_le_card inter_subset_right).trans (by rw [hU0_4])
        _ = 4 * ((I \ IC).erase y).card := by simp [mul_comm]
        _ = 4 * ((I \ IC).card - 1) := by rw [card_erase_of_mem hy]
    omega
  obtain ⟨z, hzU0⟩ := card_pos.mp (by omega : 0 < U0.card)
  have hrest_sub_Nz : I \ IC ⊆ G.neighborFinset z := by
    intro y hy
    have heq : G.neighborFinset y ∩ U0 = U0 :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hrest_all4 y hy, hU0_4])
    have hz' : z ∈ G.neighborFinset y ∩ U0 := heq.symm ▸ hzU0
    exact (G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp (mem_inter.mp hz').1).symm
  have hx1_ex : (G.neighborFinset z \ (I \ IC)).Nonempty := by
    have := card_sdiff_add_card_eq_card hrest_sub_Nz
    rw [← card_pos]; have := hU0_deg5 z hzU0; omega
  obtain ⟨x₁, hx1⟩ := hx1_ex
  have hx1_Nz : x₁ ∈ G.neighborFinset z := (mem_sdiff.mp hx1).1
  have hx1_IC : x₁ ∈ IC := by
    by_contra hnot
    exact (mem_sdiff.mp hx1).2 (mem_sdiff.mpr ⟨hU0_subI z hzU0 hx1_Nz, hnot⟩)
  obtain ⟨u, hu⟩ := (mem_filter.mp hx1_IC).2
  have huC : u ∈ C := (mem_inter.mp hu).2
  have hx1u : G.Adj x₁ u := (G.mem_neighborFinset x₁ u).mp (mem_inter.mp hu).1
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [hC_deg2 u huC]; omega : 0 < (G.neighborFinset u ∩ C).card)
  have hvC : v ∈ C := (mem_inter.mp hv).2
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
  let S : Finset V := insert x₁ (I \ IC)
  have hS_sub_Nz : S ⊆ G.neighborFinset z := insert_subset hx1_Nz hrest_sub_Nz
  have hS_card : S.card = 4 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hx1).2, hrest_card]
  have hnoC_rest : ∀ y ∈ I \ IC, ∀ w ∈ C, ¬ G.Adj y w := by
    intro y hy w hw hyw
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
      ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hyw, hw⟩⟩⟩)
  have h7 := star_plus_edge_tail_bound z u v x₁ S
    (fun a ha b hb hne => hI_ind (hU0_subI z hzU0 (hS_sub_Nz ha)) (hU0_subI z hzU0 (hS_sub_Nz hb)) hne)
    (fun w hw => (G.mem_neighborFinset z w).mp (hS_sub_Nz hw))
    huv
    (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ huC) hzU0)
    (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 (hS_sub_Nz h)) huC)
    (fun h => hU0_noC z hzU0 u huC h.symm)
    (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hvC) hzU0)
    (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 (hS_sub_Nz h)) hvC)
    (fun h => hU0_noC z hzU0 v hvC h.symm)
    (mem_insert_self x₁ _) hx1u.symm
    (fun w hw huw => by
      rcases mem_insert.mp hw with rfl | hw'
      · rfl
      · exact (hnoC_rest w hw' u huC huw.symm).elim)
    (fun w hw hvw => by
      rcases mem_insert.mp hw with rfl | hw'
      · exact isIndepSet_neighborSet_of_triangleFree G htri u hx1u.symm huv hvw.ne.symm hvw.symm
      · exact hnoC_rest w hw' v hvC hvw.symm)
  omega

private theorem k4_kill_n14 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (I C U0 : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (hI6 : I.card = 6) (hC4 : C.card = 4) (hU0_4 : U0.card = 4)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_deg4 : ∀ z ∈ U0, (G.neighborFinset z).card = 4)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_deg2 : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2)
    (hC_dI2 : ∀ u ∈ C, (G.neighborFinset u ∩ I).card = 2)
    (hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card)
    (hcross : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x → (G.neighborFinset x ∩ U0).card ≤ 2) : False := by
  obtain ⟨A, B, hAB_disj, hAB_un, hA_card, hB_card, _, _, hAB_adj, hC4_ind⟩ :=
    c4_structure htri C hC4 hC_deg2
  let IC : Finset V := I.filter (fun x => (G.neighborFinset x ∩ C).Nonempty)
  have hdouble_CI : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
      ∑ x ∈ I, (G.neighborFinset x ∩ C).card := by
    have hL : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
        ∑ u ∈ C, ∑ x ∈ I, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ C).card =
        ∑ x ∈ I, ∑ u ∈ C, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hdouble_U0I : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card =
      ∑ x ∈ I, (G.neighborFinset x ∩ U0).card := by
    have hL : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card =
        ∑ z ∈ U0, ∑ x ∈ I, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro z _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card =
        ∑ x ∈ I, ∑ z ∈ U0, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext z
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hIC_ge4 : 4 ≤ IC.card := by
    have hsum8 : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = 8 := by
      calc ∑ u ∈ C, (G.neighborFinset u ∩ I).card = ∑ _u ∈ C, 2 := sum_congr rfl fun u hu => hC_dI2 u hu
        _ = 8 := by simp [hC4]
    have hhi : ∑ x ∈ I, (G.neighborFinset x ∩ C).card ≤ 2 * IC.card := by
      calc ∑ x ∈ I, (G.neighborFinset x ∩ C).card
          = ∑ x ∈ IC, (G.neighborFinset x ∩ C).card := by
            symm; apply sum_subset (filter_subset _ I)
            intro x hxI hxIC
            simp only [IC, mem_filter, not_and] at hxIC
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hxIC hxI))
        _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x _ => by
            have hS_ind : G.IsIndepSet (↑(G.neighborFinset x ∩ C) : Set V) := fun a ha b hb hne =>
              isIndepSet_neighborSet_of_triangleFree G htri x
                ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
                ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
            exact (hC4_ind _ inter_subset_right hS_ind).1
        _ = 2 * IC.card := by simp [mul_comm]
    omega
  have heU0_16 : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = 16 := by
    rw [← hdouble_U0I]
    calc ∑ z ∈ U0, (G.neighborFinset z ∩ I).card = ∑ _z ∈ U0, 4 := sum_congr rfl fun z hz => by
          rw [inter_eq_left.mpr (hU0_subI z hz), hU0_deg4 z hz]
      _ = 16 := by simp [hU0_4]
  have hIC_sub : IC ⊆ I := filter_subset _ I
  have hsum_IC_U0 : ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card ≤ 2 * IC.card := by
    calc ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card
        ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x hx => by
          obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
          exact hcross u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
            ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
      _ = 2 * IC.card := by simp [mul_comm]
  have hsum_rest_U0 : ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card ≤ 4 * (I \ IC).card := by
    calc ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card
        ≤ ∑ _x ∈ I \ IC, 4 := sum_le_sum fun x _ =>
          (card_le_card inter_subset_right).trans (by rw [hU0_4])
      _ = 4 * (I \ IC).card := by simp [mul_comm]
  have hsplit_I := sum_sdiff (f := fun x => (G.neighborFinset x ∩ U0).card) hIC_sub
  have hcard_I := card_sdiff_add_card_eq_card hIC_sub
  have hrest_card : (I \ IC).card = 2 := by omega
  have hrest_all4 : ∀ y ∈ I \ IC, (G.neighborFinset y ∩ U0).card = 4 := by
    intro y hy
    by_contra hne4
    have hle3 : (G.neighborFinset y ∩ U0).card ≤ 3 := by
      have := (card_le_card (inter_subset_right (s₁ := G.neighborFinset y) (s₂ := U0))).trans (by rw [hU0_4])
      omega
    have h1 := sum_erase_add (s := I \ IC) (fun x => (G.neighborFinset x ∩ U0).card) hy
    have h2 : ∑ x ∈ (I \ IC).erase y, (G.neighborFinset x ∩ U0).card ≤ 4 * ((I \ IC).card - 1) := by
      calc ∑ x ∈ (I \ IC).erase y, (G.neighborFinset x ∩ U0).card
          ≤ ∑ _x ∈ (I \ IC).erase y, 4 := sum_le_sum fun x _ =>
            (card_le_card inter_subset_right).trans (by rw [hU0_4])
        _ = 4 * ((I \ IC).erase y).card := by simp [mul_comm]
        _ = 4 * ((I \ IC).card - 1) := by rw [card_erase_of_mem hy]
    omega
  have hIC_allC2 : ∀ x ∈ IC, (G.neighborFinset x ∩ C).card = 2 := by
    intro x hx
    obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
    have hcr := hcross u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
      ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
    have hS_ind : G.IsIndepSet (↑(G.neighborFinset x ∩ C) : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri x
        ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
    have hle2 := (hC4_ind _ inter_subset_right hS_ind).1
    have hsp := hI_split x (mem_filter.mp hx).1
    have hdx := hdeg_lo x
    omega
  have hIC_side : ∀ x ∈ IC, G.neighborFinset x ∩ C = A ∨ G.neighborFinset x ∩ C = B := by
    intro x hx
    have hS_ind : G.IsIndepSet (↑(G.neighborFinset x ∩ C) : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri x
        ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
    exact (hC4_ind _ inter_subset_right hS_ind).2 (hIC_allC2 x hx)
  obtain ⟨z, hzU0⟩ := card_pos.mp (by omega : 0 < U0.card)
  have hrest_sub_Nz : I \ IC ⊆ G.neighborFinset z := by
    intro y hy
    have heq : G.neighborFinset y ∩ U0 = U0 :=
      eq_of_subset_of_card_le inter_subset_right (by rw [hrest_all4 y hy, hU0_4])
    have hz' : z ∈ G.neighborFinset y ∩ U0 := heq.symm ▸ hzU0
    exact (G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp (mem_inter.mp hz').1).symm
  have hNz_diff_card : (G.neighborFinset z \ (I \ IC)).card = 2 := by
    have := card_sdiff_add_card_eq_card hrest_sub_Nz
    have := hU0_deg4 z hzU0; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset z \ (I \ IC)).card)
  have hp_Nz : p ∈ G.neighborFinset z := (mem_sdiff.mp hp).1
  have hq_Nz : q ∈ G.neighborFinset z := (mem_sdiff.mp hq).1
  have hp_IC : p ∈ IC := by
    by_contra hn; exact (mem_sdiff.mp hp).2 (mem_sdiff.mpr ⟨hU0_subI z hzU0 hp_Nz, hn⟩)
  have hq_IC : q ∈ IC := by
    by_contra hn; exact (mem_sdiff.mp hq).2 (mem_sdiff.mpr ⟨hU0_subI z hzU0 hq_Nz, hn⟩)
  have hNz_eq : G.neighborFinset z = insert p (insert q (I \ IC)) := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hp_Nz (insert_subset hq_Nz hrest_sub_Nz)
    · rw [card_insert_of_notMem (by simp [hpq, (mem_sdiff.mp hp).2]),
        card_insert_of_notMem (mem_sdiff.mp hq).2, hrest_card, hU0_deg4 z hzU0]
  have hnoC_rest : ∀ y ∈ I \ IC, ∀ w ∈ C, ¬ G.Adj y w := by
    intro y hy w hw hyw
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
      ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hyw, hw⟩⟩⟩)
  by_cases hsame : G.neighborFinset p ∩ C = G.neighborFinset q ∩ C
  · have hx3_ex : ∃ x₃ ∈ IC, G.neighborFinset x₃ ∩ C ≠ G.neighborFinset p ∩ C := by
      obtain ⟨u_other, hu_otherC, hu_other_not⟩ : ∃ u ∈ C, u ∉ G.neighborFinset p ∩ C := by
        rcases hIC_side p hp_IC with hpA | hpB
        · obtain ⟨b, hbB⟩ := card_pos.mp (by omega : 0 < B.card)
          exact ⟨b, hAB_un ▸ mem_union_right A hbB,
            fun h => Finset.disjoint_left.mp hAB_disj (hpA ▸ h) hbB⟩
        · obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < A.card)
          exact ⟨a, hAB_un ▸ mem_union_left B haA,
            fun h => Finset.disjoint_left.mp hAB_disj haA (hpB ▸ h)⟩
      obtain ⟨x₃, hx3⟩ := card_pos.mp (by rw [hC_dI2 u_other hu_otherC]; omega :
        0 < (G.neighborFinset u_other ∩ I).card)
      have hx3I : x₃ ∈ I := (mem_inter.mp hx3).2
      have hux3 : G.Adj u_other x₃ := (G.mem_neighborFinset u_other x₃).mp (mem_inter.mp hx3).1
      have hx3IC : x₃ ∈ IC := mem_filter.mpr ⟨hx3I,
        ⟨u_other, mem_inter.mpr ⟨(G.mem_neighborFinset x₃ u_other).mpr hux3.symm, hu_otherC⟩⟩⟩
      refine ⟨x₃, hx3IC, fun heq => hu_other_not ?_⟩
      rw [← heq]
      exact mem_inter.mpr ⟨(G.mem_neighborFinset x₃ u_other).mpr hux3.symm, hu_otherC⟩
    obtain ⟨x₃, hx3IC, hx3_ne_side⟩ := hx3_ex
    have hx3_not_Nz : x₃ ∉ G.neighborFinset z := by
      rw [hNz_eq]; intro h; simp only [mem_insert] at h
      rcases h with rfl | rfl | hrest
      · exact hx3_ne_side rfl
      · exact hx3_ne_side hsame.symm
      · exact (mem_sdiff.mp hrest).2 hx3IC
    obtain ⟨u, hu⟩ := card_pos.mp (by rw [hIC_allC2 p hp_IC]; omega : 0 < (G.neighborFinset p ∩ C).card)
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hIC_allC2 x₃ hx3IC]; omega : 0 < (G.neighborFinset x₃ ∩ C).card)
    have huC : u ∈ C := (mem_inter.mp hu).2
    have hvC : v ∈ C := (mem_inter.mp hv).2
    have hpu : G.Adj p u := (G.mem_neighborFinset p u).mp (mem_inter.mp hu).1
    have hx3v : G.Adj x₃ v := (G.mem_neighborFinset x₃ v).mp (mem_inter.mp hv).1
    have huv_adj : G.Adj u v ∧ ¬ G.Adj p v ∧ ¬ G.Adj x₃ u := by
      rcases hIC_side p hp_IC with hpA | hpB <;> rcases hIC_side x₃ hx3IC with hxA | hxB
      · exact (hx3_ne_side (hxA.trans hpA.symm)).elim
      · have huA : u ∈ A := hpA ▸ hu; have hvB : v ∈ B := hxB ▸ hv
        refine ⟨hAB_adj u huA v hvB, ?_, ?_⟩
        · intro hpv; exact Finset.disjoint_left.mp hAB_disj
            (hpA ▸ mem_inter.mpr ⟨(G.mem_neighborFinset p v).mpr hpv, hvC⟩) hvB
        · intro hx3u; exact Finset.disjoint_left.mp hAB_disj huA
            (hxB ▸ mem_inter.mpr ⟨(G.mem_neighborFinset x₃ u).mpr hx3u, huC⟩)
      · have huB : u ∈ B := hpB ▸ hu; have hvA : v ∈ A := hxA ▸ hv
        refine ⟨(hAB_adj v hvA u huB).symm, ?_, ?_⟩
        · intro hpv; exact Finset.disjoint_left.mp hAB_disj hvA
            (hpB ▸ mem_inter.mpr ⟨(G.mem_neighborFinset p v).mpr hpv, hvC⟩)
        · intro hx3u; exact Finset.disjoint_left.mp hAB_disj
            (hxA ▸ mem_inter.mpr ⟨(G.mem_neighborFinset x₃ u).mpr hx3u, huC⟩) huB
      · exact (hx3_ne_side (hxB.trans hpB.symm)).elim
    let S : Finset V := insert p (I \ IC)
    have hS_sub_Nz : S ⊆ G.neighborFinset z := insert_subset hp_Nz hrest_sub_Nz
    have hS_card : S.card = 3 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hp).2, hrest_card]
    have hx3I : x₃ ∈ I := (mem_filter.mp hx3IC).1
    have h7 := star_plus_path3_tail_bound z u v x₃ p S
      (fun a ha b hb hne => hI_ind (hU0_subI z hzU0 (hS_sub_Nz ha)) (hU0_subI z hzU0 (hS_sub_Nz hb)) hne)
      (fun w hw => (G.mem_neighborFinset z w).mp (hS_sub_Nz hw))
      huv_adj.1 hx3v.symm
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ huC) hzU0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 (hS_sub_Nz h)) huC)
      (fun h => hU0_noC z hzU0 u huC h.symm)
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hvC) hzU0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 (hS_sub_Nz h)) hvC)
      (fun h => hU0_noC z hzU0 v hvC h.symm)
      (fun e => Finset.disjoint_left.mp hIU0_disj (e ▸ hx3I) hzU0)
      (fun h => hx3_not_Nz (hS_sub_Nz h))
      (fun h => hx3_not_Nz ((G.mem_neighborFinset z x₃).mpr h.symm))
      (fun e => Finset.disjoint_left.mp hIC_disj (e ▸ hx3I) huC)
      huv_adj.2.2
      (mem_insert_self p _) hpu.symm
      (fun w hw huw => by
        rcases mem_insert.mp hw with rfl | hw'
        · rfl
        · exact (hnoC_rest w hw' u huC huw.symm).elim)
      (fun w hw hvw => by
        rcases mem_insert.mp hw with rfl | hw'
        · exact huv_adj.2.1 hvw.symm
        · exact hnoC_rest w hw' v hvC hvw.symm)
      (fun w hw hx3w => hI_ind hx3I (hU0_subI z hzU0 (hS_sub_Nz hw)) hx3w.ne hx3w)
    omega
  · obtain ⟨u₁, hu1, u₂, hu2, hu12⟩ := Finset.one_lt_card.mp (by rw [hIC_allC2 p hp_IC]; omega)
    have hu1C : u₁ ∈ C := (mem_inter.mp hu1).2
    have hu2C : u₂ ∈ C := (mem_inter.mp hu2).2
    have hpu1 : G.Adj p u₁ := (G.mem_neighborFinset p u₁).mp (mem_inter.mp hu1).1
    have hpu2 : G.Adj p u₂ := (G.mem_neighborFinset p u₂).mp (mem_inter.mp hu2).1
    have hnu12 : ¬ G.Adj u₁ u₂ :=
      isIndepSet_neighborSet_of_triangleFree G htri p hpu1 hpu2 hu12
    have hq_no : ∀ u ∈ G.neighborFinset p ∩ C, ¬ G.Adj q u := by
      intro u hu hqu
      have hu' : u ∈ G.neighborFinset q ∩ C :=
        mem_inter.mpr ⟨(G.mem_neighborFinset q u).mpr hqu, (mem_inter.mp hu).2⟩
      rcases hIC_side p hp_IC with hpA | hpB <;> rcases hIC_side q hq_IC with hqA | hqB
      · exact hsame (hpA.trans hqA.symm)
      · exact Finset.disjoint_left.mp hAB_disj (hpA ▸ hu) (hqB ▸ hu')
      · exact Finset.disjoint_left.mp hAB_disj (hqA ▸ hu') (hpB ▸ hu)
      · exact hsame (hpB.trans hqB.symm)
    have h7 := star_plus_two_indep_leaves_bound z u₁ u₂ p p (G.neighborFinset z)
      (fun a ha b hb hne => hI_ind (hU0_subI z hzU0 ha) (hU0_subI z hzU0 hb) hne)
      (fun w hw => (G.mem_neighborFinset z w).mp hw)
      hu12 hnu12
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hu1C) hzU0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 h) hu1C)
      (fun h => hU0_noC z hzU0 u₁ hu1C h.symm)
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hu2C) hzU0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hU0_subI z hzU0 h) hu2C)
      (fun h => hU0_noC z hzU0 u₂ hu2C h.symm)
      hp_Nz hpu1.symm
      (fun w hw huw => by
        rw [hNz_eq] at hw; simp only [mem_insert] at hw
        rcases hw with rfl | rfl | hrest
        · rfl
        · exact (hq_no u₁ hu1 huw.symm).elim
        · exact (hnoC_rest w hrest u₁ hu1C huw.symm).elim)
      hp_Nz hpu2.symm
      (fun w hw huw => by
        rw [hNz_eq] at hw; simp only [mem_insert] at hw
        rcases hw with rfl | rfl | hrest
        · rfl
        · exact (hq_no u₂ hu2 huw.symm).elim
        · exact (hnoC_rest w hrest u₂ hu2C huw.symm).elim)
    have := hU0_deg4 z hzU0
    omega

private theorem k4_U0_all_deg4 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v : V, (G.neighborFinset v).card ≤ 5)
    (I C U0 : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (hI6 : I.card = 6) (hC_ge4 : 4 ≤ C.card) (hCU0_le9 : C.card + U0.card ≤ 9)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card)
    (hC_bounds : ∀ w ∈ C, 1 ≤ (G.neighborFinset w ∩ I).card ∧
      (G.neighborFinset w ∩ I).card ≤ 3 ∧ 1 ≤ (G.neighborFinset w ∩ C).card)
    (hC_edge_dI : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ 4)
    (hC4_deg : C.card = 4 → ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2 ∧
      (G.neighborFinset u ∩ I).card = 2)
    (hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card)
    (hcross : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x →
      (G.neighborFinset x ∩ U0).card + (G.neighborFinset u ∩ C).card ≤ 4)
    (hbudget : (∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card)) +
      (∑ z ∈ U0, (5 - (G.neighborFinset z ∩ I).card)) ≤ 21) :
    ∀ z ∈ U0, (G.neighborFinset z).card = 4 := by
  intro z hzU0
  by_contra hne4
  have hdz5 : (G.neighborFinset z).card = 5 := by have := hdeg_lo z; have := hdeg_hi z; omega
  have hNz_subI : G.neighborFinset z ⊆ I := hU0_subI z hzU0
  have hI_sdiff_card : (I \ G.neighborFinset z).card = 1 := by
    have := card_sdiff_add_card_eq_card hNz_subI; omega
  obtain ⟨x₀, hx0_eq⟩ := Finset.card_eq_one.mp hI_sdiff_card
  have hx0_mem : x₀ ∈ I \ G.neighborFinset z := hx0_eq.symm ▸ mem_singleton_self x₀
  have hx0I : x₀ ∈ I := (mem_sdiff.mp hx0_mem).1
  have hx0_not_Nz : x₀ ∉ G.neighborFinset z := (mem_sdiff.mp hx0_mem).2
  have hNz_eq : G.neighborFinset z = I.erase x₀ := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hx0_not_Nz (e ▸ hx), hNz_subI hx⟩
    · rw [card_erase_of_mem hx0I, hI6, hdz5]
  have hno_uniq : ∀ w ∈ C, (G.neighborFinset w ∩ G.neighborFinset z).card ≠ 1 := by
    intro w hwC h1
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ G.neighborFinset w ∩ G.neighborFinset z := hx_eq.symm ▸ mem_singleton_self x
    have h7 := star_plus_one_leaf_bound z w x (G.neighborFinset z)
      (fun a ha b hb hne => hI_ind (hNz_subI ha) (hNz_subI hb) hne)
      (fun a ha => (G.mem_neighborFinset z a).mp ha)
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hwC) hzU0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hNz_subI h) hwC)
      (fun h => hU0_noC z hzU0 w hwC h.symm)
      (mem_inter.mp hx_mem).2 ((G.mem_neighborFinset w x).mp (mem_inter.mp hx_mem).1)
      (fun y hy hwy => by
        have hy' : y ∈ G.neighborFinset w ∩ G.neighborFinset z :=
          mem_inter.mpr ⟨(G.mem_neighborFinset w y).mpr hwy, hy⟩
        rw [hx_eq] at hy'; exact mem_singleton.mp hy')
    omega
  let C1 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 1)
  let C2 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 2)
  let C3 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 3)
  have hC1_x0 : ∀ u ∈ C1, G.neighborFinset u ∩ I = {x₀} := by
    intro u hu
    have huC := (mem_filter.mp hu).1
    have hu1 : (G.neighborFinset u ∩ I).card = 1 := (mem_filter.mp hu).2
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hu1
    have hx_mem : x ∈ G.neighborFinset u ∩ I := hx_eq.symm ▸ mem_singleton_self x
    by_cases hxx : x = x₀
    · rwa [hxx] at hx_eq
    · exfalso
      apply hno_uniq u huC
      have heq : G.neighborFinset u ∩ G.neighborFinset z = {x} := by
        ext y; rw [hNz_eq]; simp only [mem_inter, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hy1, _, hyI⟩
          have : y ∈ G.neighborFinset u ∩ I := mem_inter.mpr ⟨hy1, hyI⟩
          rw [hx_eq] at this; exact mem_singleton.mp this
        · rintro rfl
          exact ⟨(mem_inter.mp hx_mem).1, hxx, (mem_inter.mp hx_mem).2⟩
      rw [heq, card_singleton]
  have hC2_nox0 : ∀ w ∈ C2, x₀ ∉ G.neighborFinset w ∩ I := by
    intro w hw hx0w
    have hwC := (mem_filter.mp hw).1
    have hw2 : (G.neighborFinset w ∩ I).card = 2 := (mem_filter.mp hw).2
    apply hno_uniq w hwC
    have heq : G.neighborFinset w ∩ G.neighborFinset z = (G.neighborFinset w ∩ I).erase x₀ := by
      ext y; rw [hNz_eq]; simp only [mem_inter, mem_erase]; tauto
    rw [heq, card_erase_of_mem hx0w, hw2]
  have hC3_nox0 : ∀ w ∈ C3, x₀ ∉ G.neighborFinset w ∩ I := by
    intro w hw hx0w
    have hwC := (mem_filter.mp hw).1
    have hw3 : (G.neighborFinset w ∩ I).card = 3 := (mem_filter.mp hw).2
    obtain ⟨u, hu⟩ := card_pos.mp (hC_bounds w hwC).2.2
    have huC : u ∈ C := (mem_inter.mp hu).2
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (mem_inter.mp hu).1
    have hu1 : u ∈ C1 := mem_filter.mpr ⟨huC, by
      have := hC_edge_dI w hwC u huC hwu; have := (hC_bounds u huC).1; omega⟩
    have hux0 : G.Adj u x₀ := (G.mem_neighborFinset u x₀).mp
      (mem_inter.mp ((hC1_x0 u hu1).symm ▸ mem_singleton_self x₀)).1
    have hwx0 : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp (mem_inter.mp hx0w).1
    exact isIndepSet_neighborSet_of_triangleFree G htri x₀ hwx0.symm hux0.symm hwu.ne hwu
  by_cases hC1_ne : C1.Nonempty
  · have hNCx0_eq : G.neighborFinset x₀ ∩ C = C1 := by
      ext w; simp only [mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨hxw, hwC⟩
        have hwb := hC_bounds w hwC
        by_cases h1 : (G.neighborFinset w ∩ I).card = 1
        · exact mem_filter.mpr ⟨hwC, h1⟩
        · by_cases h2 : (G.neighborFinset w ∩ I).card = 2
          · exact (hC2_nox0 w (mem_filter.mpr ⟨hwC, h2⟩)
              (mem_inter.mpr ⟨(G.mem_neighborFinset w x₀).mpr hxw.symm, hx0I⟩)).elim
          · exact (hC3_nox0 w (mem_filter.mpr ⟨hwC, by omega⟩)
              (mem_inter.mpr ⟨(G.mem_neighborFinset w x₀).mpr hxw.symm, hx0I⟩)).elim
      · intro hw1
        have hwC := (mem_filter.mp hw1).1
        have hwx0 : G.Adj w x₀ := (G.mem_neighborFinset w x₀).mp
          (mem_inter.mp ((hC1_x0 w hw1).symm ▸ mem_singleton_self x₀)).1
        exact ⟨hwx0.symm, hwC⟩
    obtain ⟨u1, hu1⟩ := hC1_ne
    have hu1C := (mem_filter.mp hu1).1
    have hu1x0 : G.Adj u1 x₀ := (G.mem_neighborFinset u1 x₀).mp
      (mem_inter.mp ((hC1_x0 u1 hu1).symm ▸ mem_singleton_self x₀)).1
    have hC1_ge3 : 3 ≤ C1.card := by
      have hcr := hcross u1 hu1C x₀ hx0I hu1x0
      have hsp := hI_split x₀ hx0I
      have hdx := hdeg_lo x₀
      have hdu1 : 3 ≤ (G.neighborFinset u1 ∩ C).card := by
        have := hdeg_lo u1; have := hC_split u1 hu1C; have := (mem_filter.mp hu1).2; omega
      rw [hNCx0_eq] at hsp
      omega
    have hC1_ind : G.IsIndepSet (C1 : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri x₀
        ((G.mem_neighborFinset x₀ a).mp (mem_inter.mp (hNCx0_eq.symm ▸ ha)).1)
        ((G.mem_neighborFinset x₀ b).mp (mem_inter.mp (hNCx0_eq.symm ▸ hb)).1) hne
    have hC1_nb_sub : ∀ u ∈ C1, G.neighborFinset u ∩ C ⊆ C2 ∪ C3 := by
      intro u hu y hy
      have hyC := (mem_inter.mp hy).2
      have huy := (G.mem_neighborFinset u y).mp (mem_inter.mp hy).1
      have hwb := hC_bounds y hyC
      by_cases h1 : (G.neighborFinset y ∩ I).card = 1
      · exact (hC1_ind hu (mem_filter.mpr ⟨hyC, h1⟩) huy.ne huy).elim
      · by_cases h2 : (G.neighborFinset y ∩ I).card = 2
        · exact mem_union_left _ (mem_filter.mpr ⟨hyC, h2⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hyC, by omega⟩)
    have hdouble_1_23 : ∑ u ∈ C1, (G.neighborFinset u ∩ (C2 ∪ C3)).card =
        ∑ w ∈ C2 ∪ C3, (G.neighborFinset w ∩ C1).card := by
      have hL : ∑ u ∈ C1, (G.neighborFinset u ∩ (C2 ∪ C3)).card =
          ∑ u ∈ C1, ∑ w ∈ C2 ∪ C3, if G.Adj u w then 1 else 0 := by
        apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext w
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
      have hR : ∑ w ∈ C2 ∪ C3, (G.neighborFinset w ∩ C1).card =
          ∑ w ∈ C2 ∪ C3, ∑ u ∈ C1, if G.Adj u w then 1 else 0 := by
        apply sum_congr rfl; intro w _; rw [← Finset.card_filter]; congr 1; ext u
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
      rw [hL, hR, sum_comm]
    have h23_disj : Disjoint C2 C3 := by
      apply Finset.disjoint_left.mpr; intro w h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h3C1_le : 3 * C1.card ≤ 3 * C2.card + 2 * C3.card := by
      have hlo : 3 * C1.card ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ (C2 ∪ C3)).card := by
        calc 3 * C1.card = ∑ _u ∈ C1, 3 := by simp [mul_comm]
          _ ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ (C2 ∪ C3)).card := sum_le_sum fun u hu => by
              have huC := (mem_filter.mp hu).1
              have hdu : 3 ≤ (G.neighborFinset u ∩ C).card := by
                have := hdeg_lo u; have := hC_split u huC; have := (mem_filter.mp hu).2; omega
              have hsub : G.neighborFinset u ∩ C ⊆ G.neighborFinset u ∩ (C2 ∪ C3) :=
                fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1, hC1_nb_sub u hu hy⟩
              exact hdu.trans (card_le_card hsub)
      have hhi : ∑ w ∈ C2 ∪ C3, (G.neighborFinset w ∩ C1).card ≤ 3 * C2.card + 2 * C3.card := by
        rw [sum_union h23_disj]
        have h2 : ∑ w ∈ C2, (G.neighborFinset w ∩ C1).card ≤ 3 * C2.card := by
          calc ∑ w ∈ C2, (G.neighborFinset w ∩ C1).card
              ≤ ∑ w ∈ C2, (G.neighborFinset w ∩ C).card := sum_le_sum fun w _ =>
                card_le_card (inter_subset_inter subset_rfl (filter_subset _ C))
            _ ≤ ∑ _w ∈ C2, 3 := sum_le_sum fun w hw => by
                have := hdeg_hi w; have := hC_split w (mem_filter.mp hw).1; have := (mem_filter.mp hw).2; omega
            _ = 3 * C2.card := by simp [mul_comm]
        have h3 : ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card ≤ 2 * C3.card := by
          calc ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card
              ≤ ∑ w ∈ C3, (G.neighborFinset w ∩ C).card := sum_le_sum fun w _ =>
                card_le_card (inter_subset_inter subset_rfl (filter_subset _ C))
            _ ≤ ∑ _w ∈ C3, 2 := sum_le_sum fun w hw => by
                have := hdeg_hi w; have := hC_split w (mem_filter.mp hw).1; have := (mem_filter.mp hw).2; omega
            _ = 2 * C3.card := by simp [mul_comm]
        omega
      omega
    have hDC_eq : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) =
        4 * C1.card + 3 * C2.card + 2 * C3.card := by
      have h1_23 : Disjoint C1 (C2 ∪ C3) := by
        apply Finset.disjoint_left.mpr; intro w h1 h2
        have := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hun : C1 ∪ (C2 ∪ C3) = C := by
        ext w; simp only [mem_union, mem_filter, C1, C2, C3]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw; have := hC_bounds w hw
          by_cases h1 : (G.neighborFinset w ∩ I).card = 1
          · exact Or.inl ⟨hw, h1⟩
          · by_cases h2 : (G.neighborFinset w ∩ I).card = 2
            · exact Or.inr (Or.inl ⟨hw, h2⟩)
            · exact Or.inr (Or.inr ⟨hw, by omega⟩)
      rw [← hun, sum_union h1_23, sum_union h23_disj]
      have s1 : ∑ w ∈ C1, (5 - (G.neighborFinset w ∩ I).card) = 4 * C1.card := by
        calc _ = ∑ _w ∈ C1, 4 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 4 * C1.card := by simp [mul_comm]
      have s2 : ∑ w ∈ C2, (5 - (G.neighborFinset w ∩ I).card) = 3 * C2.card := by
        calc _ = ∑ _w ∈ C2, 3 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 3 * C2.card := by simp [mul_comm]
      have s3 : ∑ w ∈ C3, (5 - (G.neighborFinset w ∩ I).card) = 2 * C3.card := by
        calc _ = ∑ _w ∈ C3, 2 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 2 * C3.card := by simp [mul_comm]
      omega
    have hC1_eq3 : C1.card = 3 := by omega
    have hU0_all5' : ∀ z' ∈ U0, (G.neighborFinset z').card = 5 := by
      intro z' hz'
      have h0 : ∑ w ∈ U0, (5 - (G.neighborFinset w ∩ I).card) = 0 := by omega
      have hle := single_le_sum (f := fun w => 5 - (G.neighborFinset w ∩ I).card) (fun _ _ => Nat.zero_le _) hz'
      rw [inter_eq_left.mpr (hU0_subI z' hz')] at hle
      have := hdeg_hi z'; omega
    have hx0_noU0 : (G.neighborFinset x₀ ∩ U0).card = 0 := by
      rw [Finset.card_eq_zero]
      ext z'
      simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false, not_and]
      intro hx0z' hz'U0
      have hNz'_subI := hU0_subI z' hz'U0
      have hu1_uniq : ∀ w ∈ G.neighborFinset z', G.Adj u1 w → w = x₀ := by
        intro w hw hu1w
        have hwI : w ∈ G.neighborFinset u1 ∩ I :=
          mem_inter.mpr ⟨(G.mem_neighborFinset u1 w).mpr hu1w, hNz'_subI hw⟩
        rw [hC1_x0 u1 hu1] at hwI; exact mem_singleton.mp hwI
      have h7 := star_plus_one_leaf_bound z' u1 x₀ (G.neighborFinset z')
        (fun a ha b hb hne => hI_ind (hNz'_subI ha) (hNz'_subI hb) hne)
        (fun a ha => (G.mem_neighborFinset z' a).mp ha)
        (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hu1C) hz'U0)
        (fun h => Finset.disjoint_left.mp hIC_disj (hNz'_subI h) hu1C)
        (fun h => hU0_noC z' hz'U0 u1 hu1C h.symm)
        ((G.mem_neighborFinset z' x₀).mpr hx0z'.symm) hu1x0 hu1_uniq
      have := hU0_all5' z' hz'U0; omega
    have hsp := hI_split x₀ hx0I
    rw [hNCx0_eq, hx0_noU0] at hsp
    have := hdeg_lo x₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hC1_ne
    have hx0_noC : (G.neighborFinset x₀ ∩ C).card = 0 := by
      rw [Finset.card_eq_zero]
      ext w
      simp only [mem_inter, G.mem_neighborFinset, notMem_empty, iff_false, not_and]
      intro hxw hwC
      have hwb := hC_bounds w hwC
      by_cases h1 : (G.neighborFinset w ∩ I).card = 1
      · have : w ∈ C1 := mem_filter.mpr ⟨hwC, h1⟩
        rw [hC1_ne] at this; exact notMem_empty w this
      · by_cases h2 : (G.neighborFinset w ∩ I).card = 2
        · exact hC2_nox0 w (mem_filter.mpr ⟨hwC, h2⟩)
            (mem_inter.mpr ⟨(G.mem_neighborFinset w x₀).mpr hxw.symm, hx0I⟩)
        · exact hC3_nox0 w (mem_filter.mpr ⟨hwC, by omega⟩)
            (mem_inter.mpr ⟨(G.mem_neighborFinset w x₀).mpr hxw.symm, hx0I⟩)
    have hx0_sub : G.neighborFinset x₀ ∩ U0 ⊆ U0.erase z := by
      intro y hy
      have hyU0 := (mem_inter.mp hy).2
      have hxy := (G.mem_neighborFinset x₀ y).mp (mem_inter.mp hy).1
      exact mem_erase.mpr ⟨fun e => hx0_not_Nz ((G.mem_neighborFinset z x₀).mpr (e ▸ hxy.symm)), hyU0⟩
    have hU0_ge5 : 5 ≤ U0.card := by
      have hsp := hI_split x₀ hx0I
      rw [hx0_noC] at hsp
      have hdx := hdeg_lo x₀
      have hc := card_le_card hx0_sub
      rw [card_erase_of_mem hzU0] at hc
      omega
    have hU0_5 : U0.card = 5 := by omega
    have hC4 : C.card = 4 := by omega
    obtain ⟨_, _, _, _, _, _, _, _, _, hC4_ind⟩ := c4_structure htri C hC4 (fun v hv => (hC4_deg hC4 v hv).1)
    let IC : Finset V := I.filter (fun x => (G.neighborFinset x ∩ C).Nonempty)
    have hdouble_CI : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
        ∑ x ∈ I, (G.neighborFinset x ∩ C).card := by
      have hL : ∑ u ∈ C, (G.neighborFinset u ∩ I).card =
          ∑ u ∈ C, ∑ x ∈ I, if G.Adj u x then 1 else 0 := by
        apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext x
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
      have hR : ∑ x ∈ I, (G.neighborFinset x ∩ C).card =
          ∑ x ∈ I, ∑ u ∈ C, if G.Adj u x then 1 else 0 := by
        apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext u
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
      rw [hL, hR, sum_comm]
    have hdouble_U0I : ∑ z' ∈ U0, (G.neighborFinset z' ∩ I).card =
        ∑ x ∈ I, (G.neighborFinset x ∩ U0).card := by
      have hL : ∑ z' ∈ U0, (G.neighborFinset z' ∩ I).card =
          ∑ z' ∈ U0, ∑ x ∈ I, if G.Adj z' x then 1 else 0 := by
        apply sum_congr rfl; intro z' _; rw [← Finset.card_filter]; congr 1; ext x
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
      have hR : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card =
          ∑ x ∈ I, ∑ z' ∈ U0, if G.Adj z' x then 1 else 0 := by
        apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext z'
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
      rw [hL, hR, sum_comm]
    have hIC_ge4 : 4 ≤ IC.card := by
      have hsum8 : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = 8 := by
        calc _ = ∑ _u ∈ C, 2 := sum_congr rfl fun u hu => (hC4_deg hC4 u hu).2
          _ = 8 := by simp [hC4]
      have hhi : ∑ x ∈ I, (G.neighborFinset x ∩ C).card ≤ 2 * IC.card := by
        calc ∑ x ∈ I, (G.neighborFinset x ∩ C).card
            = ∑ x ∈ IC, (G.neighborFinset x ∩ C).card := by
              symm; apply sum_subset (filter_subset _ I)
              intro x hxI hxIC
              simp only [IC, mem_filter, not_and] at hxIC
              exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hxIC hxI))
          _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x _ => by
              have hS_ind : G.IsIndepSet (↑(G.neighborFinset x ∩ C) : Set V) := fun a ha b hb hne =>
                isIndepSet_neighborSet_of_triangleFree G htri x
                  ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
                  ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
              exact (hC4_ind _ inter_subset_right hS_ind).1
          _ = 2 * IC.card := by simp [mul_comm]
      omega
    have hx0_not_IC : x₀ ∉ IC := by
      intro h; obtain ⟨w, hw⟩ := (mem_filter.mp h).2
      have := card_pos.mpr ⟨w, hw⟩; omega
    have heU0_lo : 21 ≤ ∑ x ∈ I, (G.neighborFinset x ∩ U0).card := by
      rw [← hdouble_U0I]
      have h1 := sum_erase_add (s := U0) (fun z' => (G.neighborFinset z' ∩ I).card) hzU0
      have h2 : 16 ≤ ∑ z' ∈ U0.erase z, (G.neighborFinset z' ∩ I).card := by
        calc 16 = 4 * (U0.erase z).card := by rw [card_erase_of_mem hzU0, hU0_5]
          _ = ∑ _z' ∈ U0.erase z, 4 := by simp [mul_comm]
          _ ≤ ∑ z' ∈ U0.erase z, (G.neighborFinset z' ∩ I).card := sum_le_sum fun z' hz' => by
              rw [inter_eq_left.mpr (hU0_subI z' (mem_erase.mp hz').2)]; exact hdeg_lo z'
      rw [inter_eq_left.mpr (hU0_subI z hzU0), hdz5] at h1
      omega
    have hsum_IC_U0 : ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card ≤ 2 * IC.card := by
      calc ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card
          ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x hx => by
            obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
            have hcr := hcross u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
              ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
            have hdu2 := (hC4_deg hC4 u (mem_inter.mp hu).2).1
            omega
        _ = 2 * IC.card := by simp [mul_comm]
    have hx0_le4 : (G.neighborFinset x₀ ∩ U0).card ≤ 4 := by
      have := card_le_card hx0_sub; rw [card_erase_of_mem hzU0, hU0_5] at this; exact this
    have hx0_in_diff : x₀ ∈ I \ IC := mem_sdiff.mpr ⟨hx0I, hx0_not_IC⟩
    have hsum_diff : ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card ≤ 4 + 5 * ((I \ IC).card - 1) := by
      have h1 := sum_erase_add (s := I \ IC) (fun x => (G.neighborFinset x ∩ U0).card) hx0_in_diff
      have h2 : ∑ x ∈ (I \ IC).erase x₀, (G.neighborFinset x ∩ U0).card ≤ 5 * ((I \ IC).card - 1) := by
        calc ∑ x ∈ (I \ IC).erase x₀, (G.neighborFinset x ∩ U0).card
            ≤ ∑ _x ∈ (I \ IC).erase x₀, 5 := sum_le_sum fun x _ =>
              (card_le_card inter_subset_right).trans (by rw [hU0_5])
          _ = 5 * ((I \ IC).erase x₀).card := by simp [mul_comm]
          _ = 5 * ((I \ IC).card - 1) := by rw [card_erase_of_mem hx0_in_diff]
      omega
    have hIC_sub : IC ⊆ I := filter_subset _ I
    have hsplit_I := sum_sdiff (f := fun x => (G.neighborFinset x ∩ U0).card) hIC_sub
    have hcard_I := card_sdiff_add_card_eq_card hIC_sub
    have hpos_diff : 1 ≤ (I \ IC).card := card_pos.mpr ⟨x₀, hx0_in_diff⟩
    omega

private theorem k4_kill_bip33 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v : V, (G.neighborFinset v).card ≤ 5)
    (I C U0 L R : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (hI6 : I.card = 6) (hU0_3 : U0.card = 3)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hLR_disj : Disjoint L R) (hLR_un : L ∪ R = C)
    (hL_card : L.card = 3) (hR_card : R.card = 3)
    (hL_ind : G.IsIndepSet (L : Set V)) (hR_ind : G.IsIndepSet (R : Set V))
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_deg4 : ∀ z ∈ U0, (G.neighborFinset z).card = 4)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card)
    (hC_bounds : ∀ w ∈ C, 1 ≤ (G.neighborFinset w ∩ I).card ∧
      (G.neighborFinset w ∩ I).card ≤ 3 ∧ 1 ≤ (G.neighborFinset w ∩ C).card ∧
      (G.neighborFinset w ∩ C).card ≤ 3)
    (hC_edge_dI : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ 4)
    (hC3_le3 : (C.filter (fun w => (G.neighborFinset w ∩ I).card = 3)).card ≤ 3)
    (hI_all4 : ∀ x ∈ I, (G.neighborFinset x).card = 4)
    (hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card)
    (heCI_12 : ∑ x ∈ I, (G.neighborFinset x ∩ C).card = 12)
    (hdCx_pos : ∀ x ∈ I, 1 ≤ (G.neighborFinset x ∩ C).card)
    (hcross : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x →
      (G.neighborFinset x ∩ U0).card + (G.neighborFinset u ∩ C).card ≤ 4)
    (hL3_prop : ∀ u ∈ L, (G.neighborFinset u ∩ C).card = 3 → ∀ x ∈ G.neighborFinset u ∩ I,
      G.neighborFinset x ∩ C = L ∧ (G.neighborFinset x ∩ U0).card = 1)
    (hR3_prop : ∀ r ∈ R, (G.neighborFinset r ∩ C).card = 3 → ∀ x ∈ G.neighborFinset r ∩ I,
      G.neighborFinset x ∩ C = R ∧ (G.neighborFinset x ∩ U0).card = 1)
    (hu0_ex : ∃ u₀ ∈ L, (G.neighborFinset u₀ ∩ C).card = 3)
    (hvstar_ex : ∃ vstar ∈ L, (G.neighborFinset vstar ∩ C).card = 1) : False := by
  obtain ⟨u₀, hu0L, hu0_deg3⟩ := hu0_ex
  obtain ⟨vstar, hvL, hv_deg1⟩ := hvstar_ex
  have hu0C : u₀ ∈ C := hLR_un ▸ mem_union_left R hu0L
  have hvC : vstar ∈ C := hLR_un ▸ mem_union_left R hvL
  have hnb_in_R (a : V) (haL : a ∈ L) : G.neighborFinset a ∩ C ⊆ R := by
    intro y hy
    have hyC := (mem_inter.mp hy).2
    have hay := (G.mem_neighborFinset a y).mp (mem_inter.mp hy).1
    rcases mem_union.mp (hLR_un.symm ▸ hyC) with hyL | hyR
    · exact (hL_ind haL hyL hay.ne hay).elim
    · exact hyR
  have hnb_in_L (b : V) (hbR : b ∈ R) : G.neighborFinset b ∩ C ⊆ L := by
    intro y hy
    have hyC := (mem_inter.mp hy).2
    have hby := (G.mem_neighborFinset b y).mp (mem_inter.mp hy).1
    rcases mem_union.mp (hLR_un.symm ▸ hyC) with hyL | hyR
    · exact hyL
    · exact (hR_ind hbR hyR hby.ne hby).elim
  have hu0_allR : ∀ r ∈ R, G.Adj u₀ r := by
    have heq : G.neighborFinset u₀ ∩ C = R :=
      eq_of_subset_of_card_le (hnb_in_R u₀ hu0L) (by omega)
    intro r hr; exact (G.mem_neighborFinset u₀ r).mp (mem_inter.mp (heq.symm ▸ hr)).1
  obtain ⟨r₀, hr0⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset vstar ∩ C).card)
  have hr0R : r₀ ∈ R := hnb_in_R vstar hvL hr0
  have hr0C : r₀ ∈ C := hLR_un ▸ mem_union_right L hr0R
  have hvr0 : G.Adj vstar r₀ := (G.mem_neighborFinset vstar r₀).mp (mem_inter.mp hr0).1
  have hv_dI3 : (G.neighborFinset vstar ∩ I).card = 3 := by
    have := hdeg_lo vstar; have := hC_split vstar hvC; have := hC_bounds vstar hvC; omega
  have hr0_dI1 : (G.neighborFinset r₀ ∩ I).card = 1 := by
    have := hC_edge_dI vstar hvC r₀ hr0C hvr0; have := (hC_bounds r₀ hr0C).1; omega
  have hr0_deg3 : (G.neighborFinset r₀ ∩ C).card = 3 := by
    have := hdeg_lo r₀; have := hC_split r₀ hr0C; have := (hC_bounds r₀ hr0C).2.2.2; omega
  have hr0_allL : ∀ l ∈ L, G.Adj r₀ l := by
    have heq : G.neighborFinset r₀ ∩ C = L :=
      eq_of_subset_of_card_le (hnb_in_L r₀ hr0R) (by omega)
    intro l hl; exact (G.mem_neighborFinset r₀ l).mp (mem_inter.mp (heq.symm ▸ hl)).1
  have hu0_dI1 : (G.neighborFinset u₀ ∩ I).card = 1 := by
    by_contra hne1
    have hu0_dI2 : (G.neighborFinset u₀ ∩ I).card = 2 := by
      have := hdeg_hi u₀; have := hC_split u₀ hu0C; have := (hC_bounds u₀ hu0C).1; omega
    let XL := G.neighborFinset u₀ ∩ I
    let XR := G.neighborFinset r₀ ∩ I
    have hXLR_disj : Disjoint XL XR := by
      apply Finset.disjoint_left.mpr; intro x h1 h2
      have hu0r0 := hu0_allR r₀ hr0R
      exact isIndepSet_neighborSet_of_triangleFree G htri x
        ((G.mem_neighborFinset u₀ x).mp (mem_inter.mp h1).1).symm
        ((G.mem_neighborFinset r₀ x).mp (mem_inter.mp h2).1).symm hu0r0.ne hu0r0
    have hX_subI : XL ∪ XR ⊆ I := union_subset inter_subset_right inter_subset_right
    have hX_card : (XL ∪ XR).card = 3 := by
      rw [card_union_of_disjoint hXLR_disj]; dsimp [XL, XR]; omega
    have hrem_card : (I \ (XL ∪ XR)).card = 3 := by
      have := card_sdiff_add_card_eq_card hX_subI; omega
    have hsum_X : ∑ x ∈ XL ∪ XR, (G.neighborFinset x ∩ C).card = 9 := by
      rw [sum_union hXLR_disj]
      have sL : ∑ x ∈ XL, (G.neighborFinset x ∩ C).card = 6 := by
        calc _ = ∑ _x ∈ XL, 3 := sum_congr rfl fun x hx => by rw [(hL3_prop u₀ hu0L hu0_deg3 x hx).1, hL_card]
          _ = XL.card * 3 := by simp
          _ = 6 := by dsimp [XL]; omega
      have sR : ∑ x ∈ XR, (G.neighborFinset x ∩ C).card = 3 := by
        calc _ = ∑ _x ∈ XR, 3 := sum_congr rfl fun x hx => by rw [(hR3_prop r₀ hr0R hr0_deg3 x hx).1, hR_card]
          _ = XR.card * 3 := by simp
          _ = 3 := by dsimp [XR]; omega
      omega
    have hsp_I := sum_sdiff (f := fun x => (G.neighborFinset x ∩ C).card) hX_subI
    have hrem_all1 : ∀ x ∈ I \ (XL ∪ XR), (G.neighborFinset x ∩ C).card = 1 := by
      intro x hx
      by_contra hne1'
      have hge2 : 2 ≤ (G.neighborFinset x ∩ C).card := by
        have := hdCx_pos x (mem_sdiff.mp hx).1; omega
      have h1 := sum_erase_add (s := I \ (XL ∪ XR)) (fun y => (G.neighborFinset y ∩ C).card) hx
      have h2 : 2 ≤ ∑ y ∈ (I \ (XL ∪ XR)).erase x, (G.neighborFinset y ∩ C).card := by
        calc 2 = ((I \ (XL ∪ XR)).erase x).card := by rw [card_erase_of_mem hx, hrem_card]
          _ = ∑ _y ∈ (I \ (XL ∪ XR)).erase x, 1 := by simp
          _ ≤ _ := sum_le_sum fun y hy => hdCx_pos y (mem_sdiff.mp (mem_erase.mp hy).2).1
      omega
    have hr_all_deg3 : ∀ r ∈ R.erase r₀, (G.neighborFinset r ∩ C).card = 3 := by
      intro r hr
      have hrR := (mem_erase.mp hr).2
      have hrC : r ∈ C := hLR_un ▸ mem_union_right L hrR
      have hr_dI_le2 : (G.neighborFinset r ∩ I).card ≤ 2 := by
        have := hC_edge_dI u₀ hu0C r hrC (hu0_allR r hrR); omega
      have hr_dU_ge2 : 2 ≤ (G.neighborFinset r ∩ C).card := by
        have := hdeg_lo r; have := hC_split r hrC; omega
      have hr_sub_XR : G.neighborFinset r ∩ I ⊆ XR := by
        intro x hx
        have hxI := (mem_inter.mp hx).2
        have hrx := (G.mem_neighborFinset r x).mp (mem_inter.mp hx).1
        by_cases hxXL : x ∈ XL
        · exfalso
          have hxC := (hL3_prop u₀ hu0L hu0_deg3 x hxXL).1
          have : r ∈ L := hxC ▸ mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr hrx.symm, hrC⟩
          exact Finset.disjoint_left.mp hLR_disj this hrR
        · by_cases hxXR : x ∈ XR
          · exact hxXR
          · exfalso
            have hx_rem : x ∈ I \ (XL ∪ XR) :=
              mem_sdiff.mpr ⟨hxI, fun h => (mem_union.mp h).elim hxXL hxXR⟩
            have h1 := hrem_all1 x hx_rem
            have hcr := hcross r hrC x hxI hrx
            have hsp := hI_split x hxI
            have h4 := hI_all4 x hxI
            omega
      have hr_dI_le1 : (G.neighborFinset r ∩ I).card ≤ 1 :=
        (card_le_card hr_sub_XR).trans (by dsimp [XR]; omega)
      have := hdeg_lo r; have := hC_split r hrC; have := (hC_bounds r hrC).2.2.2
      omega
    have hR_sub : R ⊆ G.neighborFinset vstar ∩ C := by
      intro r hrR
      have hr_d3 : (G.neighborFinset r ∩ C).card = 3 := by
        by_cases hrr0 : r = r₀
        · exact hrr0 ▸ hr0_deg3
        · exact hr_all_deg3 r (mem_erase.mpr ⟨hrr0, hrR⟩)
      have hrC : r ∈ C := hLR_un ▸ mem_union_right L hrR
      have heq : G.neighborFinset r ∩ C = L :=
        eq_of_subset_of_card_le (hnb_in_L r hrR) (by omega)
      have hrv : G.Adj r vstar := (G.mem_neighborFinset r vstar).mp (mem_inter.mp (heq.symm ▸ hvL)).1
      exact mem_inter.mpr ⟨(G.mem_neighborFinset vstar r).mpr hrv.symm, hrC⟩
    have := card_le_card hR_sub
    omega
  obtain ⟨xL, hxL_eq⟩ := Finset.card_eq_one.mp hu0_dI1
  obtain ⟨xR, hxR_eq⟩ := Finset.card_eq_one.mp hr0_dI1
  have hxL_mem : xL ∈ G.neighborFinset u₀ ∩ I := hxL_eq.symm ▸ mem_singleton_self xL
  have hxR_mem : xR ∈ G.neighborFinset r₀ ∩ I := hxR_eq.symm ▸ mem_singleton_self xR
  have hxLI : xL ∈ I := (mem_inter.mp hxL_mem).2
  have hxRI : xR ∈ I := (mem_inter.mp hxR_mem).2
  have hu0xL : G.Adj u₀ xL := (G.mem_neighborFinset u₀ xL).mp (mem_inter.mp hxL_mem).1
  have hr0xR : G.Adj r₀ xR := (G.mem_neighborFinset r₀ xR).mp (mem_inter.mp hxR_mem).1
  have hxL_prop := hL3_prop u₀ hu0L hu0_deg3 xL hxL_mem
  have hxR_prop := hR3_prop r₀ hr0R hr0_deg3 xR hxR_mem
  have hxLR_ne : xL ≠ xR := by
    intro e; subst e
    exact isIndepSet_neighborSet_of_triangleFree G htri xL hu0xL.symm hr0xR.symm
      (hu0_allR r₀ hr0R).ne (hu0_allR r₀ hr0R)
  obtain ⟨z₁, hz1_eq⟩ := Finset.card_eq_one.mp hxL_prop.2
  have hz1_mem : z₁ ∈ G.neighborFinset xL ∩ U0 := hz1_eq.symm ▸ mem_singleton_self z₁
  have hz1U0 : z₁ ∈ U0 := (mem_inter.mp hz1_mem).2
  have hxLz1 : G.Adj xL z₁ := (G.mem_neighborFinset xL z₁).mp (mem_inter.mp hz1_mem).1
  have hNz1_subI : G.neighborFinset z₁ ⊆ I := hU0_subI z₁ hz1U0
  have hNz1_card : (G.neighborFinset z₁).card = 4 := hU0_deg4 z₁ hz1U0
  by_cases hxR_z1 : xR ∈ G.neighborFinset z₁
  · have hz1_eq_xR : G.neighborFinset xR ∩ U0 = {z₁} := by
      obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.mp hxR_prop.2
      have hz1' : z₁ ∈ G.neighborFinset xR ∩ U0 :=
        mem_inter.mpr ⟨(G.mem_neighborFinset xR z₁).mpr ((G.mem_neighborFinset z₁ xR).mp hxR_z1).symm, hz1U0⟩
      rw [hz'_eq] at hz1'
      rw [hz'_eq, mem_singleton.mp hz1']
    have hv_ne_u0 : vstar ≠ u₀ := fun e => by rw [e] at hv_deg1; omega
    have hl1_ex : ((L.erase u₀).erase vstar).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hv_ne_u0, hvL⟩),
        card_erase_of_mem hu0L, hL_card]; omega
    obtain ⟨l₁, hl1_mem⟩ := hl1_ex
    have hl1_v : l₁ ≠ vstar := (mem_erase.mp hl1_mem).1
    have hl1_u0 : l₁ ≠ u₀ := (mem_erase.mp (mem_erase.mp hl1_mem).2).1
    have hl1L : l₁ ∈ L := (mem_erase.mp (mem_erase.mp hl1_mem).2).2
    have hl1C : l₁ ∈ C := hLR_un ▸ mem_union_left R hl1L
    have hl1_xL : G.Adj l₁ xL :=
      ((G.mem_neighborFinset xL l₁).mp (mem_inter.mp (hxL_prop.1.symm ▸ hl1L)).1).symm
    have hl1_b := hC_bounds l₁ hl1C
    by_cases hl1_dI1 : (G.neighborFinset l₁ ∩ I).card = 1
    · have hl1_eq : G.neighborFinset l₁ ∩ I = {xL} := by
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hl1_dI1
        have hxL' : xL ∈ G.neighborFinset l₁ ∩ I :=
          mem_inter.mpr ⟨(G.mem_neighborFinset l₁ xL).mpr hl1_xL, hxLI⟩
        rw [hx_eq] at hxL'; rw [hx_eq, mem_singleton.mp hxL']
      have h7 := star_plus_two_indep_leaves_bound z₁ u₀ l₁ xL xL (G.neighborFinset z₁)
        (fun a ha b hb hne => hI_ind (hNz1_subI ha) (hNz1_subI hb) hne)
        (fun w hw => (G.mem_neighborFinset z₁ w).mp hw)
        hl1_u0.symm (hL_ind hu0L hl1L hl1_u0.symm)
        (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hu0C) hz1U0)
        (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hu0C)
        (fun h => hU0_noC z₁ hz1U0 u₀ hu0C h.symm)
        (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hl1C) hz1U0)
        (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hl1C)
        (fun h => hU0_noC z₁ hz1U0 l₁ hl1C h.symm)
        ((G.mem_neighborFinset z₁ xL).mpr hxLz1.symm) hu0xL
        (fun w hw huw => by
          have : w ∈ G.neighborFinset u₀ ∩ I :=
            mem_inter.mpr ⟨(G.mem_neighborFinset u₀ w).mpr huw, hNz1_subI hw⟩
          rw [hxL_eq] at this; exact mem_singleton.mp this)
        ((G.mem_neighborFinset z₁ xL).mpr hxLz1.symm) hl1_xL
        (fun w hw hlw => by
          have : w ∈ G.neighborFinset l₁ ∩ I :=
            mem_inter.mpr ⟨(G.mem_neighborFinset l₁ w).mpr hlw, hNz1_subI hw⟩
          rw [hl1_eq] at this; exact mem_singleton.mp this)
      omega
    · by_cases hl1_dI2 : (G.neighborFinset l₁ ∩ I).card = 2
      · obtain ⟨z₂, hz2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hz1U0, hU0_3]; omega :
          0 < (U0.erase z₁).card)
        have hz21 : z₂ ≠ z₁ := (mem_erase.mp hz2_er).1
        have hz2U0 : z₂ ∈ U0 := (mem_erase.mp hz2_er).2
        have hNz2_subI : G.neighborFinset z₂ ⊆ I := hU0_subI z₂ hz2U0
        have hNz2_card : (G.neighborFinset z₂).card = 4 := hU0_deg4 z₂ hz2U0
        have hxL_not_z2 : xL ∉ G.neighborFinset z₂ := by
          intro h
          have : z₂ ∈ G.neighborFinset xL ∩ U0 :=
            mem_inter.mpr ⟨(G.mem_neighborFinset xL z₂).mpr ((G.mem_neighborFinset z₂ xL).mp h).symm, hz2U0⟩
          rw [hz1_eq] at this; exact hz21 (mem_singleton.mp this)
        have hxR_not_z2 : xR ∉ G.neighborFinset z₂ := by
          intro h
          have : z₂ ∈ G.neighborFinset xR ∩ U0 :=
            mem_inter.mpr ⟨(G.mem_neighborFinset xR z₂).mpr ((G.mem_neighborFinset z₂ xR).mp h).symm, hz2U0⟩
          rw [hz1_eq_xR] at this; exact hz21 (mem_singleton.mp this)
        have hNz2_eq : G.neighborFinset z₂ = (I.erase xL).erase xR := by
          apply eq_of_subset_of_card_le
          · intro y hy
            exact mem_erase.mpr ⟨fun e => hxR_not_z2 (e ▸ hy),
              mem_erase.mpr ⟨fun e => hxL_not_z2 (e ▸ hy), hNz2_subI hy⟩⟩
          · rw [card_erase_of_mem (mem_erase.mpr ⟨hxLR_ne.symm, hxRI⟩),
              card_erase_of_mem hxLI, hI6, hNz2_card]
        have hl1_not_xR : xR ∉ G.neighborFinset l₁ ∩ I := by
          intro h
          exact isIndepSet_neighborSet_of_triangleFree G htri xR
            ((G.mem_neighborFinset l₁ xR).mp (mem_inter.mp h).1).symm hr0xR.symm
            (hr0_allL l₁ hl1L).ne.symm (hr0_allL l₁ hl1L).symm
        have hl1_inter_card : (G.neighborFinset l₁ ∩ G.neighborFinset z₂).card = 1 := by
          have heq : G.neighborFinset l₁ ∩ G.neighborFinset z₂ = (G.neighborFinset l₁ ∩ I).erase xL := by
            ext y; rw [hNz2_eq]; simp only [mem_inter, mem_erase]
            constructor
            · rintro ⟨h1, _, h2, h3⟩; exact ⟨h2, h1, h3⟩
            · rintro ⟨h1, h2, h3⟩
              exact ⟨h2, fun e => hl1_not_xR (mem_inter.mpr ⟨e ▸ h2, hxRI⟩), h1, h3⟩
          rw [heq, card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset l₁ xL).mpr hl1_xL, hxLI⟩),
            hl1_dI2]
        obtain ⟨x1, hx1_eq⟩ := Finset.card_eq_one.mp hl1_inter_card
        have hx1_mem : x1 ∈ G.neighborFinset l₁ ∩ G.neighborFinset z₂ :=
          hx1_eq.symm ▸ mem_singleton_self x1
        have h7 := star_plus_edge_tail_bound z₂ l₁ r₀ x1 (G.neighborFinset z₂)
          (fun a ha b hb hne => hI_ind (hNz2_subI ha) (hNz2_subI hb) hne)
          (fun w hw => (G.mem_neighborFinset z₂ w).mp hw)
          (hr0_allL l₁ hl1L).symm
          (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hl1C) hz2U0)
          (fun h => Finset.disjoint_left.mp hIC_disj (hNz2_subI h) hl1C)
          (fun h => hU0_noC z₂ hz2U0 l₁ hl1C h.symm)
          (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hr0C) hz2U0)
          (fun h => Finset.disjoint_left.mp hIC_disj (hNz2_subI h) hr0C)
          (fun h => hU0_noC z₂ hz2U0 r₀ hr0C h.symm)
          (mem_inter.mp hx1_mem).2 ((G.mem_neighborFinset l₁ x1).mp (mem_inter.mp hx1_mem).1)
          (fun w hw hlw => by
            have : w ∈ G.neighborFinset l₁ ∩ G.neighborFinset z₂ :=
              mem_inter.mpr ⟨(G.mem_neighborFinset l₁ w).mpr hlw, hw⟩
            rw [hx1_eq] at this; exact mem_singleton.mp this)
          (fun w hw hrw => by
            have : w ∈ G.neighborFinset r₀ ∩ I :=
              mem_inter.mpr ⟨(G.mem_neighborFinset r₀ w).mpr hrw, hNz2_subI hw⟩
            rw [hxR_eq] at this
            exact hxR_not_z2 ((mem_singleton.mp this) ▸ hw))
        omega
      · have hl1_dI3 : (G.neighborFinset l₁ ∩ I).card = 3 := by omega
        have hr1_ex : ∃ r₁ ∈ R.erase r₀, (G.neighborFinset r₁ ∩ I).card = 1 := by
          by_contra! hall
          have hRer_C3 : R.erase r₀ ⊆ C.filter (fun w => (G.neighborFinset w ∩ I).card = 3) := by
            intro r hr
            have hrR := (mem_erase.mp hr).2
            have hrC : r ∈ C := hLR_un ▸ mem_union_right L hrR
            have hr_sub : G.neighborFinset r ∩ C ⊆ {u₀} := by
              intro y hy
              have hyL := hnb_in_L r hrR hy
              have hry := (G.mem_neighborFinset r y).mp (mem_inter.mp hy).1
              by_contra hyu0
              have hy_neq : y ≠ u₀ := mem_singleton.not.mp hyu0
              have hL_eq : L = {u₀, vstar, l₁} := by
                symm
                apply eq_of_subset_of_card_le
                · intro a ha; simp only [mem_insert, mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl <;> assumption
                · rw [card_insert_of_notMem (by simp [hv_ne_u0.symm, hl1_u0.symm]),
                    card_insert_of_notMem (by simp [hl1_v.symm]), card_singleton, hL_card]
              rw [hL_eq] at hyL; simp only [mem_insert, mem_singleton] at hyL
              rcases hyL with hy_eq | hy_eq | hy_eq
              · exact hy_neq hy_eq
              · rw [hy_eq] at hry
                have := hC_edge_dI r hrC vstar hvC hry
                have := hall r hr; have := (hC_bounds r hrC).1; omega
              · rw [hy_eq] at hry
                have := hC_edge_dI r hrC l₁ hl1C hry
                have := hall r hr; have := (hC_bounds r hrC).1; omega
            have hr_dU1 : (G.neighborFinset r ∩ C).card ≤ 1 := by
              have := card_le_card hr_sub; simpa using this
            have hr_dI3 : (G.neighborFinset r ∩ I).card = 3 := by
              have := hdeg_lo r; have := hC_split r hrC; have := hC_bounds r hrC; omega
            exact mem_filter.mpr ⟨hrC, hr_dI3⟩
          have h4_sub : insert vstar (insert l₁ (R.erase r₀)) ⊆
              C.filter (fun w => (G.neighborFinset w ∩ I).card = 3) :=
            insert_subset (mem_filter.mpr ⟨hvC, hv_dI3⟩)
              (insert_subset (mem_filter.mpr ⟨hl1C, hl1_dI3⟩) hRer_C3)
          have h4_card : (insert vstar (insert l₁ (R.erase r₀))).card = 4 := by
            rw [card_insert_of_notMem (by
              simp only [mem_insert, mem_erase, not_or]
              exact ⟨hl1_v.symm, fun h => Finset.disjoint_left.mp hLR_disj hvL h.2⟩),
              card_insert_of_notMem (fun h => Finset.disjoint_left.mp hLR_disj hl1L (mem_erase.mp h).2),
              card_erase_of_mem hr0R, hR_card]
          have := card_le_card h4_sub
          omega
        obtain ⟨r₁, hr1_er, hr1_dI1⟩ := hr1_ex
        have hr10 : r₁ ≠ r₀ := (mem_erase.mp hr1_er).1
        have hr1R : r₁ ∈ R := (mem_erase.mp hr1_er).2
        have hr1C : r₁ ∈ C := hLR_un ▸ mem_union_right L hr1R
        have hr1_xR : G.Adj r₁ xR :=
          ((G.mem_neighborFinset xR r₁).mp (mem_inter.mp (hxR_prop.1.symm ▸ hr1R)).1).symm
        have hr1_eq : G.neighborFinset r₁ ∩ I = {xR} := by
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hr1_dI1
          have hxR' : xR ∈ G.neighborFinset r₁ ∩ I :=
            mem_inter.mpr ⟨(G.mem_neighborFinset r₁ xR).mpr hr1_xR, hxRI⟩
          rw [hx_eq] at hxR'; rw [hx_eq, mem_singleton.mp hxR']
        have h7 := star_plus_two_indep_leaves_bound z₁ r₀ r₁ xR xR (G.neighborFinset z₁)
          (fun a ha b hb hne => hI_ind (hNz1_subI ha) (hNz1_subI hb) hne)
          (fun w hw => (G.mem_neighborFinset z₁ w).mp hw)
          hr10.symm (hR_ind hr0R hr1R hr10.symm)
          (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hr0C) hz1U0)
          (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hr0C)
          (fun h => hU0_noC z₁ hz1U0 r₀ hr0C h.symm)
          (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hr1C) hz1U0)
          (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hr1C)
          (fun h => hU0_noC z₁ hz1U0 r₁ hr1C h.symm)
          hxR_z1 hr0xR
          (fun w hw hrw => by
            have : w ∈ G.neighborFinset r₀ ∩ I :=
              mem_inter.mpr ⟨(G.mem_neighborFinset r₀ w).mpr hrw, hNz1_subI hw⟩
            rw [hxR_eq] at this; exact mem_singleton.mp this)
          hxR_z1 hr1_xR
          (fun w hw hrw => by
            have : w ∈ G.neighborFinset r₁ ∩ I :=
              mem_inter.mpr ⟨(G.mem_neighborFinset r₁ w).mpr hrw, hNz1_subI hw⟩
            rw [hr1_eq] at this; exact mem_singleton.mp this)
        omega
  · have h7 := star_plus_edge_tail_bound z₁ u₀ r₀ xL (G.neighborFinset z₁)
      (fun a ha b hb hne => hI_ind (hNz1_subI ha) (hNz1_subI hb) hne)
      (fun w hw => (G.mem_neighborFinset z₁ w).mp hw)
      (hu0_allR r₀ hr0R)
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hu0C) hz1U0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hu0C)
      (fun h => hU0_noC z₁ hz1U0 u₀ hu0C h.symm)
      (fun e => Finset.disjoint_left.mp hCU0_disj (e ▸ hr0C) hz1U0)
      (fun h => Finset.disjoint_left.mp hIC_disj (hNz1_subI h) hr0C)
      (fun h => hU0_noC z₁ hz1U0 r₀ hr0C h.symm)
      ((G.mem_neighborFinset z₁ xL).mpr hxLz1.symm) hu0xL
      (fun w hw huw => by
        have : w ∈ G.neighborFinset u₀ ∩ I :=
          mem_inter.mpr ⟨(G.mem_neighborFinset u₀ w).mpr huw, hNz1_subI hw⟩
        rw [hxL_eq] at this; exact mem_singleton.mp this)
      (fun w hw hrw => by
        have : w ∈ G.neighborFinset r₀ ∩ I :=
          mem_inter.mpr ⟨(G.mem_neighborFinset r₀ w).mpr hrw, hNz1_subI hw⟩
        rw [hxR_eq] at this
        exact hxR_z1 ((mem_singleton.mp this) ▸ hw))
    omega

private theorem k4_kill_n15_c6 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v : V, (G.neighborFinset v).card ≤ 5)
    (I C U0 : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (halpha6 : I.card = 6) (hC6 : C.card = 6) (hU0_3 : U0.card = 3)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_all4 : ∀ z ∈ U0, (G.neighborFinset z).card = 4)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card)
    (hC_bounds : ∀ w ∈ C, 1 ≤ (G.neighborFinset w ∩ I).card ∧
      (G.neighborFinset w ∩ I).card ≤ 3 ∧ 1 ≤ (G.neighborFinset w ∩ C).card ∧
      (G.neighborFinset w ∩ C).card ≤ 4)
    (hC_edge_dI : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ 4)
    (hdU_le3 : ∀ u ∈ C, (G.neighborFinset u ∩ C).card ≤ 3)
    (hDC18 : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) = 18)
    (hC3_le3 : (C.filter (fun w => (G.neighborFinset w ∩ I).card = 3)).card ≤ 3)
    (hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card)
    (hcross_U0 : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x →
      (G.neighborFinset x ∩ U0).card + (G.neighborFinset u ∩ C).card ≤ 4)
    (hdouble_CI : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = ∑ x ∈ I, (G.neighborFinset x ∩ C).card)
    (hdouble_U0I : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card = ∑ x ∈ I, (G.neighborFinset x ∩ U0).card) :
    False := by
  have hdef_C : (∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card)) +
      ∑ w ∈ C, (G.neighborFinset w ∩ I).card = 5 * C.card := by
    rw [← sum_add_distrib]
    calc ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ I).card)
        = ∑ _w ∈ C, 5 := sum_congr rfl fun w hw => by have := (hC_bounds w hw).2.1; omega
      _ = 5 * C.card := by simp [mul_comm]
  have heCI_12 : ∑ x ∈ I, (G.neighborFinset x ∩ C).card = 12 := by
    rw [← hdouble_CI]; omega
  have heU0I_12 : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = 12 := by
    rw [← hdouble_U0I]
    calc _ = ∑ _z ∈ U0, 4 := sum_congr rfl fun z hz => by
          rw [inter_eq_left.mpr (hU0_subI z hz), hU0_all4 z hz]
      _ = 12 := by simp [hU0_3]
  have hsum_I_24 : ∑ x ∈ I, (G.neighborFinset x).card = 24 := by
    calc ∑ x ∈ I, (G.neighborFinset x).card
        = ∑ x ∈ I, ((G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card) :=
          sum_congr rfl fun x hx => hI_split x hx
      _ = (∑ x ∈ I, (G.neighborFinset x ∩ C).card) + ∑ x ∈ I, (G.neighborFinset x ∩ U0).card :=
          sum_add_distrib
      _ = 24 := by omega
  have hI_all4 : ∀ x ∈ I, (G.neighborFinset x).card = 4 := by
    intro x hx
    by_contra hne4
    have hge5 : 5 ≤ (G.neighborFinset x).card := by have := hdeg_lo x; omega
    have h1 := sum_erase_add (s := I) (fun y => (G.neighborFinset y).card) hx
    have h2 : 20 ≤ ∑ y ∈ I.erase x, (G.neighborFinset y).card := by
      calc 20 = 4 * (I.erase x).card := by rw [card_erase_of_mem hx, halpha6]
        _ = ∑ _y ∈ I.erase x, 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun y _ => hdeg_lo y
    omega
  have hdCx_pos : ∀ x ∈ I, 1 ≤ (G.neighborFinset x ∩ C).card := by
    intro x hx; have := hI_split x hx; have := hI_all4 x hx
    have : (G.neighborFinset x ∩ U0).card ≤ 3 := (card_le_card inter_subset_right).trans (by rw [hU0_3])
    omega
  by_cases hdeg3_ex : ∃ u₀ ∈ C, (G.neighborFinset u₀ ∩ C).card = 3
  · obtain ⟨u₀, hu0C, hu0_deg3⟩ := hdeg3_ex
    obtain ⟨x₀, hx0⟩ := card_pos.mp (hC_bounds u₀ hu0C).1
    have hx0I := (mem_inter.mp hx0).2; have hu0x0 := (G.mem_neighborFinset u₀ x₀).mp (mem_inter.mp hx0).1
    let L : Finset V := G.neighborFinset x₀ ∩ C
    let R : Finset V := G.neighborFinset u₀ ∩ C
    have hLR_disj : Disjoint L R := by
      apply Finset.disjoint_left.mpr; intro y h1 h2
      exact isIndepSet_neighborSet_of_triangleFree G htri y
        ((G.mem_neighborFinset x₀ y).mp (mem_inter.mp h1).1).symm
        ((G.mem_neighborFinset u₀ y).mp (mem_inter.mp h2).1).symm hu0x0.ne.symm hu0x0.symm
    have hR_card : R.card = 3 := hu0_deg3
    have hL_ge3 : 3 ≤ L.card := by
      dsimp [L]
      have := hcross_U0 u₀ hu0C x₀ hx0I hu0x0; have := hI_split x₀ hx0I; have := hI_all4 x₀ hx0I; omega
    have hLR_sub : L ∪ R ⊆ C := union_subset inter_subset_right inter_subset_right
    have hLR_le := card_le_card hLR_sub; rw [card_union_of_disjoint hLR_disj] at hLR_le
    have hL_card : L.card = 3 := by omega
    have hLR_un : L ∪ R = C := eq_of_subset_of_card_le hLR_sub (by
      rw [card_union_of_disjoint hLR_disj, hL_card, hR_card, hC6])
    have hL_ind : G.IsIndepSet (L : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri x₀
        ((G.mem_neighborFinset x₀ a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset x₀ b).mp (mem_inter.mp hb).1) hne
    have hR_ind : G.IsIndepSet (R : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri u₀
        ((G.mem_neighborFinset u₀ a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset u₀ b).mp (mem_inter.mp hb).1) hne
    have hL3_prop : ∀ u ∈ L, (G.neighborFinset u ∩ C).card = 3 → ∀ x ∈ G.neighborFinset u ∩ I,
        G.neighborFinset x ∩ C = L ∧ (G.neighborFinset x ∩ U0).card = 1 := by
      intro u huL hu3 x hx
      have huC : u ∈ C := hLR_un ▸ mem_union_left R huL
      have hxI := (mem_inter.mp hx).2; have hux := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
      have hcr := hcross_U0 u huC x hxI hux; have hsp := hI_split x hxI; have h4 := hI_all4 x hxI
      have hNu_eq_R : G.neighborFinset u ∩ C = R := by
        apply eq_of_subset_of_card_le _ (by omega)
        intro y hy; rcases mem_union.mp (hLR_un.symm ▸ (mem_inter.mp hy).2) with hyL | hyR
        · exact (hL_ind huL hyL ((G.mem_neighborFinset u y).mp (mem_inter.mp hy).1).ne
            ((G.mem_neighborFinset u y).mp (mem_inter.mp hy).1)).elim
        · exact hyR
      have hNx_eq_L : G.neighborFinset x ∩ C = L := by
        apply eq_of_subset_of_card_le _ (by rw [hL_card]; omega)
        intro y hy; rcases mem_union.mp (hLR_un.symm ▸ (mem_inter.mp hy).2) with hyL | hyR
        · exact hyL
        · exact (isIndepSet_neighborSet_of_triangleFree G htri y
            ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).symm
            ((G.mem_neighborFinset u y).mp (mem_inter.mp (hNu_eq_R.symm ▸ hyR)).1).symm
            hux.ne.symm hux.symm).elim
      refine ⟨hNx_eq_L, ?_⟩; rw [hNx_eq_L, hL_card] at hsp; omega
    have hR3_prop : ∀ r ∈ R, (G.neighborFinset r ∩ C).card = 3 → ∀ x ∈ G.neighborFinset r ∩ I,
        G.neighborFinset x ∩ C = R ∧ (G.neighborFinset x ∩ U0).card = 1 := by
      intro r hrR hr3 x hx
      have hrC : r ∈ C := hLR_un ▸ mem_union_right L hrR
      have hxI := (mem_inter.mp hx).2; have hrx := (G.mem_neighborFinset r x).mp (mem_inter.mp hx).1
      have hcr := hcross_U0 r hrC x hxI hrx; have hsp := hI_split x hxI; have h4 := hI_all4 x hxI
      have hNr_eq_L : G.neighborFinset r ∩ C = L := by
        apply eq_of_subset_of_card_le _ (by omega)
        intro y hy; rcases mem_union.mp (hLR_un.symm ▸ (mem_inter.mp hy).2) with hyL | hyR
        · exact hyL
        · exact (hR_ind hrR hyR ((G.mem_neighborFinset r y).mp (mem_inter.mp hy).1).ne
            ((G.mem_neighborFinset r y).mp (mem_inter.mp hy).1)).elim
      have hNx_eq_R : G.neighborFinset x ∩ C = R := by
        apply eq_of_subset_of_card_le _ (by rw [hR_card]; omega)
        intro y hy; rcases mem_union.mp (hLR_un.symm ▸ (mem_inter.mp hy).2) with hyL | hyR
        · exact (isIndepSet_neighborSet_of_triangleFree G htri y
            ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1).symm
            ((G.mem_neighborFinset r y).mp (mem_inter.mp (hNr_eq_L.symm ▸ hyL)).1).symm
            hrx.ne.symm hrx.symm).elim
        · exact hyR
      refine ⟨hNx_eq_R, ?_⟩; rw [hNx_eq_R, hR_card] at hsp; omega
    have hu0L : u₀ ∈ L := mem_inter.mpr ⟨(G.mem_neighborFinset x₀ u₀).mpr hu0x0.symm, hu0C⟩
    have hdeg1_ex : ∃ vstar ∈ C, (G.neighborFinset vstar ∩ C).card = 1 := by
      by_contra! hno1
      have hall_ge2 : ∀ x ∈ I, 2 ≤ (G.neighborFinset x ∩ C).card := by
        intro x hx
        obtain ⟨w, hw⟩ := card_pos.mp (hdCx_pos x hx)
        have hwC := (mem_inter.mp hw).2; have hxw := (G.mem_neighborFinset x w).mp (mem_inter.mp hw).1
        have hdw2 : 2 ≤ (G.neighborFinset w ∩ C).card := by
          have := (hC_bounds w hwC).2.2.1
          have := hno1 w hwC; omega
        have := hcross_U0 w hwC x hx hxw.symm; have := hI_split x hx; have := hI_all4 x hx; omega
      have h1 := sum_erase_add (s := I) (fun x => (G.neighborFinset x ∩ C).card) hx0I
      have h2 : 10 ≤ ∑ x ∈ I.erase x₀, (G.neighborFinset x ∩ C).card := by
        calc 10 = 2 * (I.erase x₀).card := by rw [card_erase_of_mem hx0I, halpha6]
          _ = ∑ _x ∈ I.erase x₀, 2 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun x hx => hall_ge2 x (mem_erase.mp hx).2
      have hx0C3 : (G.neighborFinset x₀ ∩ C).card = 3 := hL_card
      omega
    obtain ⟨vstar, hvC, hv_deg1⟩ := hdeg1_ex
    have hC_bnds : ∀ w ∈ C, 1 ≤ (G.neighborFinset w ∩ I).card ∧ (G.neighborFinset w ∩ I).card ≤ 3 ∧
        1 ≤ (G.neighborFinset w ∩ C).card ∧ (G.neighborFinset w ∩ C).card ≤ 3 := fun w hw => by
      have := hC_bounds w hw; have := hdU_le3 w hw; omega
    rcases mem_union.mp (hLR_un.symm ▸ hvC) with hvL | hvR
    · exact k4_kill_bip33 ht6 htri hdeg_lo hdeg_hi I C U0 L R hI_ind halpha6 hU0_3
        hIC_disj hIU0_disj hCU0_disj hLR_disj hLR_un hL_card hR_card hL_ind hR_ind
        hU0_subI hU0_all4 hU0_noC hC_split hC_bnds
        hC_edge_dI
        (by omega) hI_all4 hI_split heCI_12 hdCx_pos hcross_U0 hL3_prop hR3_prop
        ⟨u₀, hu0L, hu0_deg3⟩ ⟨vstar, hvL, hv_deg1⟩
    · have hr0_ex : ∃ r₀ ∈ R, (G.neighborFinset r₀ ∩ C).card = 3 := by
        by_contra! hnoR3
        have hdouble_LR : ∑ l ∈ L, (G.neighborFinset l ∩ C).card = ∑ r ∈ R, (G.neighborFinset r ∩ C).card := by
          have hL' : ∑ l ∈ L, (G.neighborFinset l ∩ C).card = ∑ l ∈ L, ∑ r ∈ R, if G.Adj l r then 1 else 0 := by
            apply sum_congr rfl; intro l hlL; rw [← Finset.card_filter]; congr 1; ext r
            simp only [mem_inter, mem_filter, G.mem_neighborFinset]
            constructor
            · rintro ⟨hlr, hrC⟩; rcases mem_union.mp (hLR_un.symm ▸ hrC) with hrL | hrR
              · exact (hL_ind hlL hrL hlr.ne hlr).elim
              · exact ⟨hrR, hlr⟩
            · rintro ⟨hrR, hlr⟩; exact ⟨hlr, hLR_un ▸ mem_union_right L hrR⟩
          have hR' : ∑ r ∈ R, (G.neighborFinset r ∩ C).card = ∑ r ∈ R, ∑ l ∈ L, if G.Adj l r then 1 else 0 := by
            apply sum_congr rfl; intro r hrR; rw [← Finset.card_filter]; congr 1; ext l
            simp only [mem_inter, mem_filter, G.mem_neighborFinset]
            constructor
            · rintro ⟨hrl, hlC⟩; rcases mem_union.mp (hLR_un.symm ▸ hlC) with hlL | hlR
              · exact ⟨hlL, hrl.symm⟩
              · exact (hR_ind hrR hlR hrl.ne hrl).elim
            · rintro ⟨hlL, hlr⟩; exact ⟨hlr.symm, hLR_un ▸ mem_union_left R hlL⟩
          rw [hL', hR', sum_comm]
        have hsumR_le5 : ∑ r ∈ R, (G.neighborFinset r ∩ C).card ≤ 5 := by
          have h1 := sum_erase_add (s := R) (fun r => (G.neighborFinset r ∩ C).card) hvR
          have h2 : ∑ r ∈ R.erase vstar, (G.neighborFinset r ∩ C).card ≤ 4 := by
            calc _ ≤ ∑ _r ∈ R.erase vstar, 2 := sum_le_sum fun r hr => by
                  have hrR := (mem_erase.mp hr).2
                  have := hdU_le3 r (hLR_un ▸ mem_union_right L hrR); have := hnoR3 r hrR; omega
              _ = 4 := by rw [sum_const, card_erase_of_mem hvR, hR_card]; simp
          omega
        have hL_er_sum : ∑ l ∈ L.erase u₀, (G.neighborFinset l ∩ C).card ≤ 2 := by
          have := sum_erase_add (s := L) (fun l => (G.neighborFinset l ∩ C).card) hu0L; omega
        obtain ⟨l1, hl1_er⟩ := card_pos.mp (by rw [card_erase_of_mem hu0L, hL_card]; omega :
          0 < (L.erase u₀).card)
        have hl1L := (mem_erase.mp hl1_er).2; have hl1C : l1 ∈ C := hLR_un ▸ mem_union_left R hl1L
        have hl1_dU1 : (G.neighborFinset l1 ∩ C).card = 1 := by
          have h1 := sum_erase_add (s := L.erase u₀) (fun l => (G.neighborFinset l ∩ C).card) hl1_er
          have h2 : 1 ≤ ∑ l ∈ (L.erase u₀).erase l1, (G.neighborFinset l ∩ C).card := by
            calc 1 = ((L.erase u₀).erase l1).card := by
                  rw [card_erase_of_mem hl1_er, card_erase_of_mem hu0L, hL_card]
              _ = ∑ _l ∈ (L.erase u₀).erase l1, 1 := by simp
              _ ≤ _ := sum_le_sum fun l hl =>
                  (hC_bnds l (hLR_un ▸ mem_union_left R (mem_erase.mp (mem_erase.mp hl).2).2)).2.2.1
          have := (hC_bnds l1 hl1C).2.2.1; omega
        obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset l1 ∩ C).card)
        have hr1C := (mem_inter.mp hr1).2; have hl1r1 := (G.mem_neighborFinset l1 r1).mp (mem_inter.mp hr1).1
        have hr1R : r1 ∈ R := by
          rcases mem_union.mp (hLR_un.symm ▸ hr1C) with hL | hR
          · exact (hL_ind hl1L hL hl1r1.ne hl1r1).elim
          · exact hR
        have hr1_dU_le2 : (G.neighborFinset r1 ∩ C).card ≤ 2 := by
          have := hdU_le3 r1 hr1C; have := hnoR3 r1 hr1R; omega
        have := hC_edge_dI l1 hl1C r1 hr1C hl1r1
        have := hdeg_lo l1; have := hdeg_lo r1; have := hC_split l1 hl1C; have := hC_split r1 hr1C
        omega
      exact k4_kill_bip33 ht6 htri hdeg_lo hdeg_hi I C U0 R L hI_ind halpha6 hU0_3
        hIC_disj hIU0_disj hCU0_disj hLR_disj.symm (by rw [union_comm]; exact hLR_un)
        hR_card hL_card hR_ind hL_ind hU0_subI hU0_all4 hU0_noC hC_split hC_bnds
        hC_edge_dI
        (by omega) hI_all4 hI_split heCI_12 hdCx_pos hcross_U0 hR3_prop hL3_prop
        hr0_ex ⟨vstar, hvR, hv_deg1⟩
  · -- C = C_6!
    push Not at hdeg3_ex
    have hC_deg2 : ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2 := by
      intro u hu
      have hdu_le : (G.neighborFinset u ∩ C).card ≤ 2 := by have := hdU_le3 u hu; have := hdeg3_ex u hu; omega
      obtain ⟨v, hv⟩ := card_pos.mp (hC_bounds u hu).2.2.1
      have hvC := (mem_inter.mp hv).2; have huv := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
      have hdv_le : (G.neighborFinset v ∩ C).card ≤ 2 := by have := hdU_le3 v hvC; have := hdeg3_ex v hvC; omega
      have := hC_edge_dI u hu v hvC huv
      have := hdeg_lo u; have := hdeg_lo v; have := hC_split u hu; have := hC_split v hvC
      omega
    have hI_allC2 : ∀ x ∈ I, (G.neighborFinset x ∩ C).card = 2 ∧ (G.neighborFinset x ∩ U0).card = 2 := by
      have hge2 : ∀ x ∈ I, 2 ≤ (G.neighborFinset x ∩ C).card := by
        intro x hx; obtain ⟨u, hu⟩ := card_pos.mp (hdCx_pos x hx)
        have huC := (mem_inter.mp hu).2; have hxu := (G.mem_neighborFinset x u).mp (mem_inter.mp hu).1
        have := hcross_U0 u huC x hx hxu.symm; have := hI_split x hx; have := hI_all4 x hx
        have := hC_deg2 u huC; omega
      intro x hx; have hsp := hI_split x hx; have h4 := hI_all4 x hx
      have heq2 : (G.neighborFinset x ∩ C).card = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ (G.neighborFinset x ∩ C).card := by have := hge2 x hx; omega
        have h1 := sum_erase_add (s := I) (fun y => (G.neighborFinset y ∩ C).card) hx
        have h2 : 10 ≤ ∑ y ∈ I.erase x, (G.neighborFinset y ∩ C).card := by
          calc 10 = 2 * (I.erase x).card := by rw [card_erase_of_mem hx, halpha6]
            _ = ∑ _y ∈ I.erase x, 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun y hy => hge2 y (mem_erase.mp hy).2
        omega
      exact ⟨heq2, by omega⟩
    obtain ⟨x, hxI⟩ := card_pos.mp (by omega : 0 < I.card)
    obtain ⟨u, hu, q, hq, huq⟩ := Finset.one_lt_card.mp (by rw [(hI_allC2 x hxI).1]; omega :
      1 < (G.neighborFinset x ∩ C).card)
    have huC := (mem_inter.mp hu).2; have hqC := (mem_inter.mp hq).2
    have hxu := (G.mem_neighborFinset x u).mp (mem_inter.mp hu).1
    have hNxC_eq : G.neighborFinset x ∩ C = {u, q} := by
      symm
      apply eq_of_subset_of_card_le
      · intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simpa using huq), card_singleton, (hI_allC2 x hxI).1]
    obtain ⟨z, hz⟩ := card_pos.mp (by rw [(hI_allC2 x hxI).2]; omega :
      0 < (G.neighborFinset x ∩ U0).card)
    have hzU0 := (mem_inter.mp hz).2; have hxz := (G.mem_neighborFinset x z).mp (mem_inter.mp hz).1
    have hT5 := c6_erase_isTree htri C hC6 hC_conn hC_deg2 q hqC
    have hx_not_Cer : x ∉ C.erase q := fun h => Finset.disjoint_left.mp hIC_disj hxI (mem_erase.mp h).2
    have hu_in_Cer : u ∈ C.erase q := mem_erase.mpr ⟨huq, huC⟩
    have hT6 : (G.induce (↑(insert x (C.erase q)) : Set V)).IsTree := by
      apply hT5.induce_insert_of_unique_adj hx_not_Cer hu_in_Cer hxu
      intro y hy hxy
      have hy' : y ∈ G.neighborFinset x ∩ C :=
        mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, (mem_erase.mp hy).2⟩
      rw [hNxC_eq] at hy'; simp only [mem_insert, mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · rfl
      · exact ((mem_erase.mp hy).1 rfl).elim
    have hz_not_T6 : z ∉ insert x (C.erase q) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hxz.ne.symm, fun h => Finset.disjoint_left.mp hCU0_disj h.2 hzU0⟩
    have hT7 : (G.induce (↑(insert z (insert x (C.erase q))) : Set V)).IsTree := by
      apply hT6.induce_insert_of_unique_adj hz_not_T6 (mem_insert_self x _) hxz.symm
      intro y hy hzy
      rcases mem_insert.mp hy with rfl | hyCer
      · rfl
      · exact (hU0_noC z hzU0 y (mem_erase.mp hyCer).2 hzy).elim
    have hcard7 := card_le_largestInducedTreeSize hT7
    rw [card_insert_of_notMem hz_not_T6, card_insert_of_notMem hx_not_Cer,
      card_erase_of_mem hqC, hC6] at hcard7
    omega

private theorem k4_kill_n15_132 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (I C C1 C2 C3 : Finset V)
    (h12_disj : Disjoint C1 C2) (h123_disj : Disjoint (C1 ∪ C2) C3) (hC_un : (C1 ∪ C2) ∪ C3 = C)
    (hC1_1 : C1.card = 1) (hC2_3 : C2.card = 3) (hC3_2 : C3.card = 2)
    (hC1_sub : C1 ⊆ C) (hC2_sub : C2 ⊆ C) (hC3_sub : C3 ⊆ C)
    (hC2_dI2 : ∀ w ∈ C2, (G.neighborFinset w ∩ I).card = 2)
    (hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card)
    (hdU_le3 : ∀ u ∈ C, (G.neighborFinset u ∩ C).card ≤ 3)
    (hC3_no_C2 : ∀ a ∈ C3, ∀ b ∈ C2, ¬ G.Adj a b)
    (hC3_nb_C1 : ∀ w ∈ C3, 1 ≤ (G.neighborFinset w ∩ C1).card) : False := by
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hC1_1
  have huC1 : u ∈ C1 := hu_eq.symm ▸ mem_singleton_self u
  have huC : u ∈ C := hC1_sub huC1
  have hC2_int_le4 : ∑ w ∈ C2, (G.neighborFinset w ∩ C2).card ≤ 4 := by
    by_contra! hgt4
    obtain ⟨a, ha, hda2⟩ : ∃ a ∈ C2, 2 ≤ (G.neighborFinset a ∩ C2).card := by
      by_contra! hall
      have hle3 : ∑ w ∈ C2, (G.neighborFinset w ∩ C2).card ≤ 3 := by
        calc _ ≤ ∑ _w ∈ C2, 1 := sum_le_sum fun w hw => by have := hall w hw; omega
          _ = 3 := by simp [hC2_3]
      omega
    have heq_a : G.neighborFinset a ∩ C2 = C2.erase a :=
      eq_of_subset_of_card_le (fun y hy => mem_erase.mpr
        ⟨((G.mem_neighborFinset a y).mp (mem_inter.mp hy).1).ne.symm, (mem_inter.mp hy).2⟩)
        (by rw [card_erase_of_mem ha, hC2_3]; omega)
    have hsum_er : ∑ w ∈ C2.erase a, (G.neighborFinset w ∩ C2).card ≤ 2 := by
      calc _ ≤ ∑ _w ∈ C2.erase a, 1 := sum_le_sum fun w hw => by
            have haw := (G.mem_neighborFinset a w).mp (mem_inter.mp (heq_a.symm ▸ hw)).1
            have hsub_w : G.neighborFinset w ∩ C2 ⊆ {a} := by
              intro y hy
              have hwy := (G.mem_neighborFinset w y).mp (mem_inter.mp hy).1
              by_contra hya
              have hay := (G.mem_neighborFinset a y).mp
                (mem_inter.mp (heq_a.symm ▸ mem_erase.mpr ⟨mem_singleton.not.mp hya, (mem_inter.mp hy).2⟩)).1
              exact isIndepSet_neighborSet_of_triangleFree G htri a haw hay hwy.ne hwy
            exact (card_le_card hsub_w).trans (by simp)
        _ = 2 := by rw [sum_const, card_erase_of_mem ha, hC2_3]; simp
    have := sum_erase_add (s := C2) (fun w => (G.neighborFinset w ∩ C2).card) ha
    have : (G.neighborFinset a ∩ C2).card = 2 := by rw [heq_a, card_erase_of_mem ha, hC2_3]
    omega
  have hC2_to_u : 2 ≤ (G.neighborFinset u ∩ C2).card := by
    have hdouble_21 : ∑ w ∈ C2, (G.neighborFinset w ∩ C1).card = (G.neighborFinset u ∩ C2).card := by
      rw [hu_eq]
      have hL : ∑ w ∈ C2, (G.neighborFinset w ∩ {u}).card = ∑ w ∈ C2, if G.Adj u w then 1 else 0 := by
        apply sum_congr rfl; intro w _
        by_cases h : G.Adj u w
        · have : G.neighborFinset w ∩ {u} = {u} := by
            ext y; simp only [mem_inter, mem_singleton, G.mem_neighborFinset]
            exact ⟨fun h' => h'.2, fun hy => ⟨hy ▸ h.symm, hy⟩⟩
          rw [this, card_singleton, if_pos h]
        · have : G.neighborFinset w ∩ {u} = ∅ := by
            ext y; simp only [mem_inter, mem_singleton, G.mem_neighborFinset, notMem_empty, iff_false]
            rintro ⟨h1, rfl⟩; exact h h1.symm
          rw [this, card_empty, if_neg h]
      rw [hL, ← Finset.card_filter]; congr 1; ext w
      simp only [mem_filter, mem_inter, G.mem_neighborFinset]; tauto
    have h6 : 6 ≤ ∑ w ∈ C2, ((G.neighborFinset w ∩ C1).card + (G.neighborFinset w ∩ C2).card) := by
      calc 6 = 2 * C2.card := by omega
        _ = ∑ _w ∈ C2, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun w hw => by
            have hwC := hC2_sub hw
            have hdu2 : 2 ≤ (G.neighborFinset w ∩ C).card := by
              have := hdeg_lo w; have := hC_split w hwC; have := hC2_dI2 w hw; omega
            have hsub : G.neighborFinset w ∩ C ⊆ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset w ∩ C2) := by
              intro y hy
              have hwy := (G.mem_neighborFinset w y).mp (mem_inter.mp hy).1
              rcases mem_union.mp (hC_un.symm ▸ (mem_inter.mp hy).2) with h12 | h3
              · rcases mem_union.mp h12 with h1' | h2'
                · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, h1'⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hy).1, h2'⟩)
              · exact (hC3_no_C2 y h3 w hw hwy.symm).elim
            have hc := card_le_card hsub
            rw [card_union_of_disjoint (h12_disj.mono inter_subset_right inter_subset_right)] at hc
            omega
    rw [sum_add_distrib, hdouble_21] at h6; omega
  have hC3_to_u : 2 ≤ (G.neighborFinset u ∩ C3).card := by
    have hsub : C3 ⊆ G.neighborFinset u ∩ C3 := by
      intro w hw
      obtain ⟨z, hz⟩ := card_pos.mp (hC3_nb_C1 w hw)
      have hz1 := (mem_inter.mp hz).2; rw [hu_eq] at hz1
      have hwu : G.Adj w u := (mem_singleton.mp hz1) ▸ (G.mem_neighborFinset w z).mp (mem_inter.mp hz).1
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hwu.symm, hw⟩
    exact (by omega : 2 ≤ C3.card).trans (card_le_card hsub)
  have hdisj23 : Disjoint (G.neighborFinset u ∩ C2) (G.neighborFinset u ∩ C3) :=
    (h123_disj.mono_left subset_union_right).mono inter_subset_right inter_subset_right
  have hsub23 : (G.neighborFinset u ∩ C2) ∪ (G.neighborFinset u ∩ C3) ⊆ G.neighborFinset u ∩ C :=
    union_subset (inter_subset_inter subset_rfl hC2_sub) (inter_subset_inter subset_rfl hC3_sub)
  have hc := card_le_card hsub23
  rw [card_union_of_disjoint hdisj23] at hc
  have := hdU_le3 u huC; omega

private theorem k4_kill_n15 [DecidableRel G.Adj]
    (ht6 : largestInducedTreeSize G ≤ 6) (htri : G.CliqueFree 3)
    (hdeg_lo : ∀ v : V, 4 ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v : V, (G.neighborFinset v).card ≤ 5)
    (I C U0 : Finset V) (hI_ind : G.IsIndepSet (I : Set V))
    (halpha6 : I.card = 6) (hC_ge4 : 4 ≤ C.card) (hCU0_9 : C.card + U0.card = 9)
    (hIC_disj : Disjoint I C) (hIU0_disj : Disjoint I U0) (hCU0_disj : Disjoint C U0)
    (hC_conn : (G.induce (C : Set V)).Connected)
    (hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I)
    (hU0_all4 : ∀ z ∈ U0, (G.neighborFinset z).card = 4)
    (hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w)
    (hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card)
    (hC_bounds : ∀ w ∈ C, 1 ≤ (G.neighborFinset w ∩ I).card ∧
      (G.neighborFinset w ∩ I).card ≤ 3 ∧ 1 ≤ (G.neighborFinset w ∩ C).card ∧
      (G.neighborFinset w ∩ C).card ≤ 4)
    (hC_edge_dI : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ 4)
    (htwo_dC_le : ∀ u ∈ C, 2 * (G.neighborFinset u ∩ C).card ≤ C.card)
    (hC_ratio12 : 12 * C.card ≤ 5 * ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card))
    (hC4_deg : C.card = 4 → ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2 ∧
      (G.neighborFinset u ∩ I).card = 2)
    (hC5_deg : C.card = 5 → ∀ u ∈ C, (G.neighborFinset u ∩ C).card = 2 ∧
      (G.neighborFinset u ∩ I).card = 2)
    (hDC_budget : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) + U0.card ≤ 21)
    (hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card)
    (hcross_U0 : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x →
      (G.neighborFinset x ∩ U0).card + (G.neighborFinset u ∩ C).card ≤ 4)
    (halphaC : ∀ J : Finset V, J ⊆ C → G.IsIndepSet (J : Set V) → J.card + U0.card ≤ 6) : False := by
  have hC_lt9 : C.card ≤ 8 := by
    by_contra! h9
    have : C.card = 9 := by omega
    omega
  let C1 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 1)
  let C2 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 2)
  let C3 := C.filter (fun w => (G.neighborFinset w ∩ I).card = 3)
  have h12_disj : Disjoint C1 C2 := by
    apply Finset.disjoint_left.mpr; intro w h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have h123_disj : Disjoint (C1 ∪ C2) C3 := by
    apply Finset.disjoint_left.mpr; intro w h1 h2
    have := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hC_un : (C1 ∪ C2) ∪ C3 = C := by
    ext w; simp only [mem_union, mem_filter, C1, C2, C3]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hw; have := hC_bounds w hw
      by_cases h1 : (G.neighborFinset w ∩ I).card = 1
      · exact Or.inl (Or.inl ⟨hw, h1⟩)
      · by_cases h2 : (G.neighborFinset w ∩ I).card = 2
        · exact Or.inl (Or.inr ⟨hw, h2⟩)
        · exact Or.inr ⟨hw, by omega⟩
  have hC_part : C1.card + C2.card + C3.card = C.card := by
    have hc := congrArg Finset.card hC_un
    rw [card_union_of_disjoint h123_disj, card_union_of_disjoint h12_disj] at hc; exact hc
  have hDC_part : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) =
      4 * C1.card + 3 * C2.card + 2 * C3.card := by
    rw [← hC_un, sum_union h123_disj, sum_union h12_disj]
    have s1 : ∑ w ∈ C1, (5 - (G.neighborFinset w ∩ I).card) = 4 * C1.card := by
      calc _ = ∑ _w ∈ C1, 4 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
        _ = 4 * C1.card := by simp [mul_comm]
    have s2 : ∑ w ∈ C2, (5 - (G.neighborFinset w ∩ I).card) = 3 * C2.card := by
      calc _ = ∑ _w ∈ C2, 3 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
        _ = 3 * C2.card := by simp [mul_comm]
    have s3 : ∑ w ∈ C3, (5 - (G.neighborFinset w ∩ I).card) = 2 * C3.card := by
      calc _ = ∑ _w ∈ C3, 2 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
        _ = 2 * C3.card := by simp [mul_comm]
    omega
  have hC3_ind : G.IsIndepSet (C3 : Set V) := fun a ha b hb _ hab => by
    have := hC_edge_dI a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
  have hC3_no_C2 : ∀ a ∈ C3, ∀ b ∈ C2, ¬ G.Adj a b := fun a ha b hb hab => by
    have := hC_edge_dI a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
  have hC3_nb_C1 : ∀ w ∈ C3, 1 ≤ (G.neighborFinset w ∩ C1).card := by
    intro w hw; have hwC := (mem_filter.mp hw).1; have hw3 := (mem_filter.mp hw).2
    obtain ⟨z, hz⟩ := card_pos.mp (hC_bounds w hwC).2.2.1
    have hzC := (mem_inter.mp hz).2; have hwz := (G.mem_neighborFinset w z).mp (mem_inter.mp hz).1
    have := hC_edge_dI w hwC z hzC hwz; have := (hC_bounds z hzC).1
    exact card_pos.mpr ⟨z, mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, mem_filter.mpr ⟨hzC, by omega⟩⟩⟩
  have hdouble_31 : ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card =
      ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := by
    have hL : ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card =
        ∑ w ∈ C3, ∑ u ∈ C1, if G.Adj w u then 1 else 0 := by
      apply sum_congr rfl; intro w _; rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card =
        ∑ u ∈ C1, ∑ w ∈ C3, if G.Adj w u then 1 else 0 := by
      apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext w
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hC3_le_4C1 : C3.card ≤ 4 * C1.card := by
    calc C3.card = ∑ _w ∈ C3, 1 := by simp
      _ ≤ ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card := sum_le_sum fun w hw => hC3_nb_C1 w hw
      _ = ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := hdouble_31
      _ ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ C).card := sum_le_sum fun u _ =>
          card_le_card (inter_subset_inter subset_rfl (filter_subset _ C))
      _ ≤ ∑ _u ∈ C1, 4 := sum_le_sum fun u hu => (hC_bounds u (mem_filter.mp hu).1).2.2.2
      _ = 4 * C1.card := by simp [mul_comm]
  have hC3_alpha : C3.card + U0.card ≤ 6 := halphaC C3 (filter_subset _ C) hC3_ind
  -- Kill |C| = 8!
  have hC_le7 : C.card ≤ 7 := by
    by_contra! h8
    have : C.card = 8 := by omega
    omega
  have hdU_le3 (u : V) (hu : u ∈ C) : (G.neighborFinset u ∩ C).card ≤ 3 := by
    have := htwo_dC_le u hu; omega
  have hC3_le_3C1 : C3.card ≤ 3 * C1.card := by
    calc C3.card = ∑ _w ∈ C3, 1 := by simp
      _ ≤ ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card := sum_le_sum fun w hw => hC3_nb_C1 w hw
      _ = ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := hdouble_31
      _ ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ C).card := sum_le_sum fun u _ =>
          card_le_card (inter_subset_inter subset_rfl (filter_subset _ C))
      _ ≤ ∑ _u ∈ C1, 3 := sum_le_sum fun u hu => hdU_le3 u (mem_filter.mp hu).1
      _ = 3 * C1.card := by simp [mul_comm]
  have hkill_13 : C1.card = 1 → C3.card = 3 → C2.Nonempty → False := by
    intro h1 h3 h2ne
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have huC1 : u ∈ C1 := hu_eq.symm ▸ mem_singleton_self u
    have huC : u ∈ C := (mem_filter.mp huC1).1
    have hC3_sub_Nu : C3 ⊆ G.neighborFinset u ∩ C := by
      intro w hw
      obtain ⟨z, hz⟩ := card_pos.mp (hC3_nb_C1 w hw)
      have hzC1 := (mem_inter.mp hz).2; rw [hu_eq] at hzC1
      have hwu : G.Adj w u := (mem_singleton.mp hzC1) ▸ (G.mem_neighborFinset w z).mp (mem_inter.mp hz).1
      exact mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hwu.symm, (mem_filter.mp hw).1⟩
    have hNu_eq : C3 = G.neighborFinset u ∩ C :=
      eq_of_subset_of_card_le hC3_sub_Nu (by have := hdU_le3 u huC; omega)
    obtain ⟨v2, hv2⟩ := h2ne
    have hv2C : v2 ∈ C := (mem_filter.mp hv2).1
    have hreach := ((G.induce (C : Set V)).reachable_iff_reflTransGen
      ⟨u, huC⟩ ⟨v2, hv2C⟩).mp (hC_conn ⟨u, huC⟩ ⟨v2, hv2C⟩)
    have hstay : ∀ z : ↥(C : Set V),
        Relation.ReflTransGen (G.induce (C : Set V)).Adj ⟨u, huC⟩ z → z.val ∈ C1 ∪ C3 := by
      intro z hz
      induction hz with
      | refl => exact mem_union_left _ huC1
      | @tail p r _ hadj ih =>
        have hpr : G.Adj p.val r.val := hadj
        rcases mem_union.mp ih with hp1 | hp3
        · rw [hu_eq] at hp1
          have hr' : r.val ∈ G.neighborFinset u ∩ C :=
            mem_inter.mpr ⟨(G.mem_neighborFinset u r.val).mpr ((mem_singleton.mp hp1) ▸ hpr), r.property⟩
          exact mem_union_right _ (hNu_eq.symm ▸ hr')
        · have := hC_bounds r.val r.property
          have := hC_edge_dI p.val p.property r.val r.property hpr
          have := (mem_filter.mp hp3).2
          exact mem_union_left _ (mem_filter.mpr ⟨r.property, by omega⟩)
    rcases mem_union.mp (hstay ⟨v2, hv2C⟩ hreach) with h | h
    · exact Finset.disjoint_left.mp h12_disj h hv2
    · exact Finset.disjoint_left.mp h123_disj (mem_union_right _ hv2) h
  have hkill_C2_one : C2.card = 1 → C3.card + 1 + U0.card ≤ 6 := by
    intro h2
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h2
    have hdisj : Disjoint C3 C2 := (h123_disj.mono_left subset_union_right).symm
    have hind : G.IsIndepSet (↑(C3 ∪ C2) : Set V) := by
      intro a ha b hb hne
      simp only [mem_coe, mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC3_ind ha hb hne
      · exact hC3_no_C2 a ha b hb
      · exact fun h => hC3_no_C2 b hb a ha h.symm
      · rw [hv_eq] at ha hb
        exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    have hle := halphaC (C3 ∪ C2) (union_subset (filter_subset _ C) (filter_subset _ C)) hind
    rw [card_union_of_disjoint hdisj, h2] at hle; exact hle
  -- Kill |C| = 7!
  have hC_le6 : C.card ≤ 6 := by
    by_contra! h7
    have hC7 : C.card = 7 := by omega
    by_cases h1 : C1.card = 1
    · exact hkill_13 h1 (by omega) (card_pos.mp (by omega))
    · have := hkill_C2_one (by omega); omega
  -- Helper: double-count e(C, I) and e(U0, I)
  have hdouble_CI : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = ∑ x ∈ I, (G.neighborFinset x ∩ C).card := by
    have hL : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = ∑ u ∈ C, ∑ x ∈ I, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ C).card = ∑ x ∈ I, ∑ u ∈ C, if G.Adj u x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext u
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have hdouble_U0I : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card = ∑ x ∈ I, (G.neighborFinset x ∩ U0).card := by
    have hL : ∑ z ∈ U0, (G.neighborFinset z ∩ I).card = ∑ z ∈ U0, ∑ x ∈ I, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro z _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
    have hR : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = ∑ x ∈ I, ∑ z ∈ U0, if G.Adj z x then 1 else 0 := by
      apply sum_congr rfl; intro x _; rw [← Finset.card_filter]; congr 1; ext z
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  -- Kill |C| = 4!
  have hC_ne4 : C.card ≠ 4 := by
    intro hC4
    have hU0_5 : U0.card = 5 := by omega
    obtain ⟨_, _, _, _, _, _, _, _, _, hC4_ind⟩ := c4_structure htri C hC4 (fun v hv => (hC4_deg hC4 v hv).1)
    let IC : Finset V := I.filter (fun x => (G.neighborFinset x ∩ C).Nonempty)
    have hsum8 : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = 8 := by
      calc _ = ∑ _u ∈ C, 2 := sum_congr rfl fun u hu => (hC4_deg hC4 u hu).2
        _ = 8 := by simp [hC4]
    have hIC_ge4 : 4 ≤ IC.card := by
      have hhi : ∑ x ∈ I, (G.neighborFinset x ∩ C).card ≤ 2 * IC.card := by
        calc ∑ x ∈ I, (G.neighborFinset x ∩ C).card = ∑ x ∈ IC, (G.neighborFinset x ∩ C).card := by
              symm; apply sum_subset (filter_subset _ I)
              intro x hxI hxIC; simp only [IC, mem_filter, not_and] at hxIC
              exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hxIC hxI))
          _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x _ => (hC4_ind _ inter_subset_right (fun a ha b hb hne =>
              isIndepSet_neighborSet_of_triangleFree G htri x
                ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
                ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne)).1
          _ = 2 * IC.card := by simp [mul_comm]
      omega
    have heU0_20 : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = 20 := by
      rw [← hdouble_U0I]
      calc _ = ∑ _z ∈ U0, 4 := sum_congr rfl fun z hz => by
            rw [inter_eq_left.mpr (hU0_subI z hz), hU0_all4 z hz]
        _ = 20 := by simp [hU0_5]
    have hsum_IC_U0 : ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card ≤ 2 * IC.card := by
      calc _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x hx => by
            obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
            have := hcross_U0 u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
              ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
            have := (hC4_deg hC4 u (mem_inter.mp hu).2).1; omega
        _ = 2 * IC.card := by simp [mul_comm]
    have hsum_rest_U0 : ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card ≤ 5 * (I \ IC).card := by
      calc _ ≤ ∑ _x ∈ I \ IC, 5 := sum_le_sum fun x _ => (card_le_card inter_subset_right).trans (by rw [hU0_5])
        _ = 5 * (I \ IC).card := by simp [mul_comm]
    have hIC_sub : IC ⊆ I := filter_subset _ I
    have := sum_sdiff (f := fun x => (G.neighborFinset x ∩ U0).card) hIC_sub
    have := card_sdiff_add_card_eq_card hIC_sub
    omega
  -- Kill |C| = 5!
  have hC_ne5 : C.card ≠ 5 := by
    intro hC5
    have hU0_4 : U0.card = 4 := by omega
    let IC : Finset V := I.filter (fun x => (G.neighborFinset x ∩ C).Nonempty)
    have hsum10 : ∑ u ∈ C, (G.neighborFinset u ∩ I).card = 10 := by
      calc _ = ∑ _u ∈ C, 2 := sum_congr rfl fun u hu => (hC5_deg hC5 u hu).2
        _ = 10 := by simp [hC5]
    have hIC_ge5 : 5 ≤ IC.card := by
      have hhi : ∑ x ∈ I, (G.neighborFinset x ∩ C).card ≤ 2 * IC.card := by
        calc ∑ x ∈ I, (G.neighborFinset x ∩ C).card = ∑ x ∈ IC, (G.neighborFinset x ∩ C).card := by
              symm; apply sum_subset (filter_subset _ I)
              intro x hxI hxIC; simp only [IC, mem_filter, not_and] at hxIC
              exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hxIC hxI))
          _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x _ =>
              indep_card_le_two_of_deg2_card5 C hC5
                (fun v hv => (hC5_deg hC5 v hv).1)
                _ inter_subset_right (fun a ha b hb hne =>
                  isIndepSet_neighborSet_of_triangleFree G htri x
                    ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
                    ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne)
          _ = 2 * IC.card := by simp [mul_comm]
      omega
    have heU0_16 : ∑ x ∈ I, (G.neighborFinset x ∩ U0).card = 16 := by
      rw [← hdouble_U0I]
      calc _ = ∑ _z ∈ U0, 4 := sum_congr rfl fun z hz => by
            rw [inter_eq_left.mpr (hU0_subI z hz), hU0_all4 z hz]
        _ = 16 := by simp [hU0_4]
    have hsum_IC_U0 : ∑ x ∈ IC, (G.neighborFinset x ∩ U0).card ≤ 2 * IC.card := by
      calc _ ≤ ∑ _x ∈ IC, 2 := sum_le_sum fun x hx => by
            obtain ⟨u, hu⟩ := (mem_filter.mp hx).2
            have := hcross_U0 u (mem_inter.mp hu).2 x (mem_filter.mp hx).1
              ((G.mem_neighborFinset x u).mp (mem_inter.mp hu).1).symm
            have := (hC5_deg hC5 u (mem_inter.mp hu).2).1; omega
        _ = 2 * IC.card := by simp [mul_comm]
    have hsum_rest_U0 : ∑ x ∈ I \ IC, (G.neighborFinset x ∩ U0).card ≤ 4 * (I \ IC).card := by
      calc _ ≤ ∑ _x ∈ I \ IC, 4 := sum_le_sum fun x _ => (card_le_card inter_subset_right).trans (by rw [hU0_4])
        _ = 4 * (I \ IC).card := by simp [mul_comm]
    have hIC_sub : IC ⊆ I := filter_subset _ I
    have := sum_sdiff (f := fun x => (G.neighborFinset x ∩ U0).card) hIC_sub
    have := card_sdiff_add_card_eq_card hIC_sub
    omega
  -- ONLY |C| = 6, |U0| = 3 REMAINS!
  have hC6 : C.card = 6 := by omega
  have hU0_3 : U0.card = 3 := by omega
  have hDC18 : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) = 18 := by
    by_contra hne18
    by_cases h1 : C1.card = 1 ∧ C3.card = 3
    · exact hkill_13 h1.1 h1.2 (card_pos.mp (by omega))
    · by_cases h2 : C1.card = 2 ∧ C3.card = 3
      · have := hkill_C2_one (by omega); omega
      · exact k4_kill_n15_132 htri hdeg_lo I C C1 C2 C3 h12_disj h123_disj hC_un
          (by omega) (by omega) (by omega)
          (filter_subset _ C) (filter_subset _ C) (filter_subset _ C)
          (fun w hw => (mem_filter.mp hw).2) hC_split hdU_le3 hC3_no_C2 hC3_nb_C1
  exact k4_kill_n15_c6 ht6 htri hdeg_lo hdeg_hi I C U0 hI_ind halpha6 hC6 hU0_3
    hIC_disj hIU0_disj hCU0_disj hC_conn hU0_subI hU0_all4 hU0_noC hC_split hC_bounds
    hC_edge_dI hdU_le3 hDC18 (by change C3.card ≤ 3; omega) hI_split hcross_U0 hdouble_CI hdouble_U0I

/-- Connectivity `κ = 4` is impossible in the compact triangle-free leaf (`|V| ≤ 5(κ - 1)`). -/
theorem five_le_connectivity_of_compact
    (hk : 4 ≤ vertexConnectivity G)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V ≤ 5 * (vertexConnectivity G - 1)) :
    5 ≤ vertexConnectivity G := by
  classical
  by_contra! hlt
  have hk4 : vertexConnectivity G = 4 := by omega
  have ht6 : largestInducedTreeSize G ≤ 6 := by omega
  have hn_hi : Fintype.card V ≤ 15 := by omega
  have hn_lo : 13 ≤ Fintype.card V := by
    have := two_mul_connectivity_add_five_le_card (by omega) halpha ht hbi htri; omega
  have hds_num := double_star_indepNum_bound (by omega) ht hbi htri
  rw [hk4] at hds_num
  have halpha_lo : 6 ≤ G.indepNum := by omega
  have halpha_hi : G.indepNum ≤ 7 := by omega
  have hdeg_lo (v : V) : 4 ≤ (G.neighborFinset v).card := by
    have := connectivity_le_neighbor_card (G := G) v; omega
  have hdeg_hi (v : V) : (G.neighborFinset v).card ≤ 5 := by
    have := neighbor_card_le_connectivity_add_one htri ht v; omega
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hI_ind : G.IsIndepSet (I : Set V) := hI.isIndepSet
  have hI_card : I.card = G.indepNum := hI.card_eq
  have hI_max (J : Finset V) (hJ : G.IsIndepSet (J : Set V)) : J.card ≤ I.card := by
    rw [hI_card]; exact hJ.card_le_indepNum
  let U : Finset V := Iᶜ
  have hIU_card : I.card + U.card = Fintype.card V := by
    dsimp [U]; rw [card_compl]; have := card_le_univ I; omega
  have hdeg_split (w : V) :
      (G.neighborFinset w).card = (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ U).card := by
    have hdisj : Disjoint (G.neighborFinset w ∩ I) (G.neighborFinset w ∩ U) := by
      apply Finset.disjoint_left.mpr; intro x h1 h2
      exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
    have hun : G.neighborFinset w = (G.neighborFinset w ∩ I) ∪ (G.neighborFinset w ∩ U) := by
      ext x; simp only [mem_union, mem_inter, U, mem_compl]; tauto
    have hc := congrArg Finset.card hun
    rwa [card_union_of_disjoint hdisj] at hc
  have hdI_pos (w : V) (hw : w ∈ U) : 1 ≤ (G.neighborFinset w ∩ I).card := by
    by_contra! h0
    have h0' : (G.neighborFinset w ∩ I).card = 0 := by omega
    have hnoI : ∀ x ∈ I, ¬ G.Adj w x := fun x hx hwx => by
      have hm : x ∈ G.neighborFinset w ∩ I := mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr hwx, hx⟩
      rw [Finset.card_eq_zero.mp h0'] at hm
      exact notMem_empty x hm
    have hins_ind : G.IsIndepSet (↑(insert w I) : Set V) := by
      intro a ha b hb hne
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hne rfl).elim
      · exact hnoI b hb
      · exact fun h => hnoI a ha h.symm
      · exact hI_ind ha hb hne
    have hle := hI_max (insert w I) hins_ind
    rw [card_insert_of_notMem (mem_compl.mp hw)] at hle
    omega
  have hedge_dI (u v : V) (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v) :
      (G.neighborFinset u ∩ I).card + (G.neighborFinset v ∩ I).card ≤ 4 := by
    have := edge_indep_neighbors_sum_le ht htri hI_ind (mem_compl.mp hu) (mem_compl.mp hv) huv
    omega
  let U0 : Finset V := U.filter (fun w => (G.neighborFinset w ∩ U).card = 0)
  let W : Finset V := U.filter (fun w => 1 ≤ (G.neighborFinset w ∩ U).card)
  have hU0W_disj : Disjoint U0 W := by
    apply Finset.disjoint_left.mpr; intro w h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hU0W_un : U0 ∪ W = U := by
    ext w; simp only [mem_union, mem_filter, U0, W]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw
      by_cases h0 : (G.neighborFinset w ∩ U).card = 0
      · exact Or.inl ⟨hw, h0⟩
      · exact Or.inr ⟨hw, by omega⟩
  have hU0_no_U (z : V) (hz : z ∈ U0) (w : V) (hw : w ∈ U) : ¬ G.Adj z w := by
    intro hzw
    have h0 : (G.neighborFinset z ∩ U).card = 0 := (mem_filter.mp hz).2
    have hm : w ∈ G.neighborFinset z ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hw⟩
    rw [Finset.card_eq_zero.mp h0] at hm
    exact notMem_empty w hm
  have hW_ne : W.Nonempty := by
    by_contra hWe
    rw [Finset.not_nonempty_iff_eq_empty] at hWe
    have hbip : G.IsBipartiteWith (I : Set V) (U : Set V) := by
      refine ⟨Set.disjoint_left.mpr (fun x hxI hxU => (mem_compl.mp hxU) hxI), ?_⟩
      intro x y hxy
      by_cases hx : x ∈ I
      · refine Or.inl ⟨hx, ?_⟩
        by_contra hy; exact hI_ind hx (by simpa [U] using hy) hxy.ne hxy
      · have hxU : x ∈ U := by simpa [U] using hx
        refine Or.inr ⟨hxU, ?_⟩
        by_contra hy
        have hyU : y ∈ U := by simpa [U] using hy
        have hx0 : x ∈ U0 := by
          have : x ∈ U0 ∪ W := hU0W_un.symm ▸ hxU
          simpa [hWe] using this
        exact hU0_no_U x hx0 y hyU hxy
    exact hbi hbip.isBipartite
  have hW_bounds (w : V) (hw : w ∈ W) :
      1 ≤ (G.neighborFinset w ∩ I).card ∧ (G.neighborFinset w ∩ I).card ≤ 3 ∧
      1 ≤ (G.neighborFinset w ∩ U).card ∧ (G.neighborFinset w ∩ U).card ≤ 4 := by
    have hwU := (mem_filter.mp hw).1
    have hdU1 : 1 ≤ (G.neighborFinset w ∩ U).card := (mem_filter.mp hw).2
    obtain ⟨v, hv⟩ := card_pos.mp hdU1
    have hvU := (mem_inter.mp hv).2
    have hwv := (G.mem_neighborFinset w v).mp (mem_inter.mp hv).1
    have h1 := hdI_pos w hwU; have h2 := hdI_pos v hvU
    have h3 := hedge_dI w v hwU hvU hwv
    have h4 := hdeg_split w; have h5 := hdeg_lo w; have h6 := hdeg_hi w
    omega
  have hdouble_IU : ∑ x ∈ I, (G.neighborFinset x).card = ∑ w ∈ U, (G.neighborFinset w ∩ I).card := by
    have hL : ∑ x ∈ I, (G.neighborFinset x).card = ∑ x ∈ I, ∑ w ∈ U, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl; intro x hx; rw [← Finset.card_filter]; congr 1; ext w
      simp only [mem_filter, G.mem_neighborFinset, U, mem_compl]
      exact ⟨fun hxw => ⟨fun hwI => hI_ind hx hwI hxw.ne hxw, hxw⟩, fun h => h.2⟩
    have hR : ∑ w ∈ U, (G.neighborFinset w ∩ I).card = ∑ w ∈ U, ∑ x ∈ I, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl; intro w _; rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    rw [hL, hR, sum_comm]
  have heIU_lo : 4 * I.card ≤ ∑ w ∈ U, (G.neighborFinset w ∩ I).card := by
    rw [← hdouble_IU]
    calc 4 * I.card = ∑ _x ∈ I, 4 := by simp [mul_comm]
      _ ≤ ∑ x ∈ I, (G.neighborFinset x).card := sum_le_sum fun x _ => hdeg_lo x
  have hdef_sum (S : Finset V) :
      (∑ w ∈ S, (5 - (G.neighborFinset w ∩ I).card)) + ∑ w ∈ S, (G.neighborFinset w ∩ I).card = 5 * S.card := by
    rw [← sum_add_distrib]
    calc ∑ w ∈ S, (5 - (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ I).card)
        = ∑ _w ∈ S, 5 := sum_congr rfl fun w _ => by have := hdeg_hi w; have := hdeg_split w; omega
      _ = 5 * S.card := by simp [mul_comm]
  have hdef_budget : ∑ w ∈ U, (5 - (G.neighborFinset w ∩ I).card) + 4 * I.card ≤ 5 * U.card := by
    have := hdef_sum U; omega
  let GU := G.induce (U : Set V)
  let Cfin (c : GU.ConnectedComponent) : Finset V :=
    univ.filter (fun v => ∃ hv : v ∈ U, GU.connectedComponentMk ⟨v, hv⟩ = c)
  have hCfin_mem (c : GU.ConnectedComponent) (v : V) :
      v ∈ Cfin c ↔ ∃ hv : v ∈ U, GU.connectedComponentMk ⟨v, hv⟩ = c := by simp [Cfin]
  have hCfin_subU (c : GU.ConnectedComponent) : Cfin c ⊆ U := fun v hv => ((hCfin_mem c v).mp hv).1
  have hCfin_closed (c : GU.ConnectedComponent) {x y : V} (hx : x ∈ Cfin c) (hy : y ∈ U)
      (hxy : G.Adj x y) : y ∈ Cfin c := by
    obtain ⟨hxU, heq⟩ := (hCfin_mem c x).mp hx
    exact (hCfin_mem c y).mpr ⟨hy, (ConnectedComponent.eq.mpr
      (show GU.Adj ⟨y, hy⟩ ⟨x, hxU⟩ from hxy.symm).reachable).trans heq⟩
  have hCfin_conn (c : GU.ConnectedComponent) : (G.induce (Cfin c : Set V)).Connected := by
    obtain ⟨x0, hx0⟩ := c.exists_rep
    have hx0C : x0.val ∈ Cfin c := (hCfin_mem c x0.val).mpr ⟨x0.property, hx0⟩
    have : Nonempty ↥(Cfin c : Set V) := ⟨⟨x0.val, hx0C⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨hxU, hex⟩ := (hCfin_mem c x.val).mp x.property
    obtain ⟨hyU, hey⟩ := (hCfin_mem c y.val).mp y.property
    have hrt := (GU.reachable_iff_reflTransGen ⟨x.val, hxU⟩ ⟨y.val, hyU⟩).mp
      (ConnectedComponent.eq.mp (hex.trans hey.symm))
    have hlift : ∀ z : ↥(U : Set V), Relation.ReflTransGen GU.Adj ⟨x.val, hxU⟩ z →
        ∃ hz : z.val ∈ Cfin c, (G.induce (Cfin c : Set V)).Reachable x ⟨z.val, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact ⟨x.property, Reachable.refl x⟩
      | @tail p r _ hadj ih =>
        obtain ⟨hpC, hxp⟩ := ih
        have hrC := hCfin_closed c hpC r.property hadj
        exact ⟨hrC, hxp.trans (show (G.induce (Cfin c : Set V)).Adj ⟨p.val, hpC⟩ ⟨r.val, hrC⟩ from hadj).reachable⟩
    exact (hlift ⟨y.val, hyU⟩ hrt).2
  have hCfin_disj (c₁ c₂ : GU.ConnectedComponent) (hne : c₁ ≠ c₂) : Disjoint (Cfin c₁) (Cfin c₂) := by
    apply Finset.disjoint_left.mpr; intro v h1 h2
    exact hne (((hCfin_mem c₁ v).mp h1).2.symm.trans ((hCfin_mem c₂ v).mp h2).2)
  have hCfin_no_cross (c : GU.ConnectedComponent) {u y : V}
      (hu : u ∈ Cfin c) (hy : y ∈ U \ Cfin c) : ¬ G.Adj u y := fun huy =>
    (mem_sdiff.mp hy).2 (hCfin_closed c hu (mem_sdiff.mp hy).1 huy)
  have hCfin_dU_eq (c : GU.ConnectedComponent) (u : V) (hu : u ∈ Cfin c) :
      G.neighborFinset u ∩ Cfin c = G.neighborFinset u ∩ U := by
    ext y; simp only [mem_inter, G.mem_neighborFinset]
    exact ⟨fun ⟨a, b⟩ => ⟨a, hCfin_subU c b⟩, fun ⟨a, b⟩ => ⟨a, hCfin_closed c hu b a⟩⟩
  have hcross (c : GU.ConnectedComponent) (u : V) (hu : u ∈ Cfin c)
      (x : V) (hxI : x ∈ I) (hux : G.Adj u x) :
      (G.neighborFinset x ∩ (U \ Cfin c)).card + (G.neighborFinset u ∩ U).card ≤ 4 := by
    let S : Finset V := G.neighborFinset x ∩ (U \ Cfin c)
    let T : Finset V := G.neighborFinset u ∩ Cfin c
    have hSi : G.IsIndepSet (S : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri x
        ((G.mem_neighborFinset x a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1) hne
    have hTi : G.IsIndepSet (T : Set V) := fun a ha b hb hne =>
      isIndepSet_neighborSet_of_triangleFree G htri u
        ((G.mem_neighborFinset u a).mp (mem_inter.mp ha).1)
        ((G.mem_neighborFinset u b).mp (mem_inter.mp hb).1) hne
    have hST : ∀ a ∈ S, ∀ b ∈ T, a ≠ b ∧ ¬ G.Adj a b := by
      intro a ha b hb
      have ha' := (mem_inter.mp ha).2; have hb' := (mem_inter.mp hb).2
      exact ⟨fun e => (mem_sdiff.mp ha').2 (e ▸ hb'), fun hab => hCfin_no_cross c hb' ha' hab.symm⟩
    have hs : ∀ a ∈ S, G.Adj x a ∧ ¬ G.Adj u a := by
      intro a ha; have hxa := (G.mem_neighborFinset x a).mp (mem_inter.mp ha).1
      exact ⟨hxa, fun hua => isIndepSet_neighborSet_of_triangleFree G htri x hux.symm hxa hua.ne hua⟩
    have ht' : ∀ b ∈ T, G.Adj u b ∧ ¬ G.Adj x b := by
      intro b hb; have hub := (G.mem_neighborFinset u b).mp (mem_inter.mp hb).1
      exact ⟨hub, fun hxb => isIndepSet_neighborSet_of_triangleFree G htri u hux hub hxb.ne hxb⟩
    have hSu : u ∉ S := fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu
    have hTx : x ∉ T := fun h => (mem_compl.mp (hCfin_subU c (mem_inter.mp h).2)) hxI
    have hds := double_star_bound x u hux.symm S T hSi hTi hST hs ht' hSu hTx
    have hTcard : T.card = (G.neighborFinset u ∩ U).card := by dsimp [T]; rw [hCfin_dU_eq c u hu]
    dsimp [S] at hds
    omega
  have hI_nb_subU (x : V) (hxI : x ∈ I) : G.neighborFinset x ⊆ U := fun y hy =>
    mem_compl.mpr fun hyI => hI_ind hxI hyI ((G.mem_neighborFinset x y).mp hy).ne ((G.mem_neighborFinset x y).mp hy)
  have hI_nb_split (c : GU.ConnectedComponent) (x : V) (hxI : x ∈ I) :
      (G.neighborFinset x).card =
        (G.neighborFinset x ∩ Cfin c).card + (G.neighborFinset x ∩ (U \ Cfin c)).card := by
    have hdisj : Disjoint (G.neighborFinset x ∩ Cfin c) (G.neighborFinset x ∩ (U \ Cfin c)) := by
      apply Finset.disjoint_left.mpr; intro y h1 h2
      exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
    have hun : G.neighborFinset x =
        (G.neighborFinset x ∩ Cfin c) ∪ (G.neighborFinset x ∩ (U \ Cfin c)) := by
      ext y; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · intro hy; have hyU := hI_nb_subU x hxI hy
        by_cases hyC : y ∈ Cfin c
        · exact Or.inl ⟨hy, hyC⟩
        · exact Or.inr ⟨hy, hyU, hyC⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hc := congrArg Finset.card hun
    rwa [card_union_of_disjoint hdisj] at hc
  have htwo_dU_le (c : GU.ConnectedComponent) (u : V) (hu : u ∈ Cfin c) :
      2 * (G.neighborFinset u ∩ U).card ≤ (Cfin c).card := by
    obtain ⟨x, hx⟩ := card_pos.mp (hdI_pos u (hCfin_subU c hu))
    have hxI := (mem_inter.mp hx).2
    have hux := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
    have hcr := hcross c u hu x hxI hux
    have hsp := hI_nb_split c x hxI
    have hdx := hdeg_lo x
    have hdisj : Disjoint (G.neighborFinset x ∩ Cfin c) (G.neighborFinset u ∩ Cfin c) := by
      apply Finset.disjoint_left.mpr; intro y h1 h2
      exact isIndepSet_neighborSet_of_triangleFree G htri y
        ((G.mem_neighborFinset x y).mp (mem_inter.mp h1).1).symm
        ((G.mem_neighborFinset u y).mp (mem_inter.mp h2).1).symm hux.ne.symm hux.symm
    have hc := card_le_card (union_subset (inter_subset_right (s₁ := G.neighborFinset x) (s₂ := Cfin c))
      (inter_subset_right (s₁ := G.neighborFinset u) (s₂ := Cfin c)))
    rw [card_union_of_disjoint hdisj, hCfin_dU_eq c u hu] at hc
    omega
  have hcomp_props (c : GU.ConnectedComponent) (hne : (Cfin c ∩ W).Nonempty) :
      Cfin c ⊆ W ∧ 4 ≤ (Cfin c).card ∧
      12 * (Cfin c).card ≤ 5 * ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card) ∧
      ((Cfin c).card ≤ 7 → 5 * (Cfin c).card ≤ 2 * ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card)) ∧
      ((Cfin c).card = 4 → ∀ u ∈ Cfin c, (G.neighborFinset u ∩ U).card = 2 ∧ (G.neighborFinset u ∩ I).card = 2) ∧
      ((Cfin c).card = 5 → ∀ u ∈ Cfin c, (G.neighborFinset u ∩ U).card = 2 ∧ (G.neighborFinset u ∩ I).card = 2) ∧
      12 ≤ ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card) := by
    obtain ⟨u0, hu0⟩ := hne
    have hu0C := (mem_inter.mp hu0).1; have hu0W := (mem_inter.mp hu0).2
    have hsubW : Cfin c ⊆ W := by
      intro w hw; refine mem_filter.mpr ⟨hCfin_subU c hw, ?_⟩
      by_cases hwu : w = u0
      · exact hwu ▸ (mem_filter.mp hu0W).2
      · have hstep : ∀ (a b : ↥(Cfin c : Set V)), a ≠ b → (G.induce (Cfin c : Set V)).Reachable a b →
            ∃ z : ↥(Cfin c : Set V), G.Adj a.val z.val := by
          intro a b hab ⟨p⟩
          cases p with
          | nil => exact (hab rfl).elim
          | @cons _ z _ haz _ => exact ⟨z, haz⟩
        obtain ⟨z, hwz⟩ := hstep ⟨w, hw⟩ ⟨u0, hu0C⟩ (fun e => hwu (congrArg Subtype.val e))
          (hCfin_conn c ⟨w, hw⟩ ⟨u0, hu0C⟩)
        exact card_pos.mpr ⟨z.val, mem_inter.mpr ⟨(G.mem_neighborFinset w z.val).mpr hwz, hCfin_subU c z.property⟩⟩
    have hge4 : 4 ≤ (Cfin c).card := by
      obtain ⟨v0, hv0⟩ := card_pos.mp (hW_bounds u0 hu0W).2.2.1
      have hv0U := (mem_inter.mp hv0).2; have huv0 := (G.mem_neighborFinset u0 v0).mp (mem_inter.mp hv0).1
      have hv0C := hCfin_closed c hu0C hv0U huv0
      have hdisj : Disjoint (G.neighborFinset u0 ∩ Cfin c) (G.neighborFinset v0 ∩ Cfin c) := by
        apply Finset.disjoint_left.mpr; intro y h1 h2
        exact isIndepSet_neighborSet_of_triangleFree G htri y
          ((G.mem_neighborFinset u0 y).mp (mem_inter.mp h1).1).symm
          ((G.mem_neighborFinset v0 y).mp (mem_inter.mp h2).1).symm huv0.ne huv0
      have hc := card_le_card (union_subset (inter_subset_right (s₁ := G.neighborFinset u0) (s₂ := Cfin c))
        (inter_subset_right (s₁ := G.neighborFinset v0) (s₂ := Cfin c)))
      rw [card_union_of_disjoint hdisj, hCfin_dU_eq c u0 hu0C, hCfin_dU_eq c v0 hv0C] at hc
      have := hedge_dI u0 v0 (hCfin_subU c hu0C) hv0U huv0
      have := hdeg_lo u0; have := hdeg_lo v0; have := hdeg_split u0; have := hdeg_split v0
      omega
    let C1 := (Cfin c).filter (fun w => (G.neighborFinset w ∩ I).card = 1)
    let C2 := (Cfin c).filter (fun w => (G.neighborFinset w ∩ I).card = 2)
    let C3 := (Cfin c).filter (fun w => (G.neighborFinset w ∩ I).card = 3)
    have h12 : Disjoint C1 C2 := by
      apply Finset.disjoint_left.mpr; intro w h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have h123 : Disjoint (C1 ∪ C2) C3 := by
      apply Finset.disjoint_left.mpr; intro w h1 h2
      have := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hun : (C1 ∪ C2) ∪ C3 = Cfin c := by
      ext w; simp only [mem_union, mem_filter, C1, C2, C3]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hw; have := hW_bounds w (hsubW hw)
        by_cases h1 : (G.neighborFinset w ∩ I).card = 1
        · exact Or.inl (Or.inl ⟨hw, h1⟩)
        · by_cases h2 : (G.neighborFinset w ∩ I).card = 2
          · exact Or.inl (Or.inr ⟨hw, h2⟩)
          · exact Or.inr ⟨hw, by omega⟩
    have hpart_card : C1.card + C2.card + C3.card = (Cfin c).card := by
      have hc := congrArg Finset.card hun
      rw [card_union_of_disjoint h123, card_union_of_disjoint h12] at hc; exact hc
    have hpart_def : ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card) =
        4 * C1.card + 3 * C2.card + 2 * C3.card := by
      rw [← hun, sum_union h123, sum_union h12]
      have s1 : ∑ w ∈ C1, (5 - (G.neighborFinset w ∩ I).card) = 4 * C1.card := by
        calc _ = ∑ _w ∈ C1, 4 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 4 * C1.card := by simp [mul_comm]
      have s2 : ∑ w ∈ C2, (5 - (G.neighborFinset w ∩ I).card) = 3 * C2.card := by
        calc _ = ∑ _w ∈ C2, 3 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 3 * C2.card := by simp [mul_comm]
      have s3 : ∑ w ∈ C3, (5 - (G.neighborFinset w ∩ I).card) = 2 * C3.card := by
        calc _ = ∑ _w ∈ C3, 2 := sum_congr rfl fun w hw => by have := (mem_filter.mp hw).2; omega
          _ = 2 * C3.card := by simp [mul_comm]
      omega
    have hC3_nb_C1 : ∀ w ∈ C3, 1 ≤ (G.neighborFinset w ∩ C1).card := by
      intro w hw
      have hwC := (mem_filter.mp hw).1; have hw3 := (mem_filter.mp hw).2
      obtain ⟨z, hz⟩ := card_pos.mp (hW_bounds w (hsubW hwC)).2.2.1
      have hzU := (mem_inter.mp hz).2; have hwz := (G.mem_neighborFinset w z).mp (mem_inter.mp hz).1
      have hzC := hCfin_closed c hwC hzU hwz
      have := hedge_dI w z (hCfin_subU c hwC) hzU hwz; have := hdI_pos z hzU
      exact card_pos.mpr ⟨z, mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, mem_filter.mpr ⟨hzC, by omega⟩⟩⟩
    have hdouble_31 : ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card =
        ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := by
      have hL : ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card =
          ∑ w ∈ C3, ∑ u ∈ C1, if G.Adj w u then 1 else 0 := by
        apply sum_congr rfl; intro w _; rw [← Finset.card_filter]; congr 1; ext u
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]; tauto
      have hR : ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card =
          ∑ u ∈ C1, ∑ w ∈ C3, if G.Adj w u then 1 else 0 := by
        apply sum_congr rfl; intro u _; rw [← Finset.card_filter]; congr 1; ext w
        simp only [mem_inter, mem_filter, G.mem_neighborFinset]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
      rw [hL, hR, sum_comm]
    have hC3_le_4C1 : C3.card ≤ 4 * C1.card := by
      calc C3.card = ∑ _w ∈ C3, 1 := by simp
        _ ≤ ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card := sum_le_sum fun w hw => hC3_nb_C1 w hw
        _ = ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := hdouble_31
        _ ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ U).card := sum_le_sum fun u _ =>
            card_le_card (inter_subset_inter subset_rfl
              (fun z hz => hCfin_subU c (mem_filter.mp hz).1))
        _ ≤ ∑ _u ∈ C1, 4 := sum_le_sum fun u hu => (hW_bounds u (hsubW (mem_filter.mp hu).1)).2.2.2
        _ = 4 * C1.card := by simp [mul_comm]
    have hC3_le_3C1 : (Cfin c).card ≤ 7 → C3.card ≤ 3 * C1.card := by
      intro hle7
      calc C3.card = ∑ _w ∈ C3, 1 := by simp
        _ ≤ ∑ w ∈ C3, (G.neighborFinset w ∩ C1).card := sum_le_sum fun w hw => hC3_nb_C1 w hw
        _ = ∑ u ∈ C1, (G.neighborFinset u ∩ C3).card := hdouble_31
        _ ≤ ∑ u ∈ C1, (G.neighborFinset u ∩ U).card := sum_le_sum fun u _ =>
            card_le_card (inter_subset_inter subset_rfl
              (fun z hz => hCfin_subU c (mem_filter.mp hz).1))
        _ ≤ ∑ _u ∈ C1, 3 := sum_le_sum fun u hu => by have := htwo_dU_le c u (mem_filter.mp hu).1; omega
        _ = 3 * C1.card := by simp [mul_comm]
    have hdeg2_of_le5 : (Cfin c).card ≤ 5 →
        ∀ u ∈ Cfin c, (G.neighborFinset u ∩ U).card = 2 ∧ (G.neighborFinset u ∩ I).card = 2 := by
      intro hle5 u hu
      have hdu_le : (G.neighborFinset u ∩ U).card ≤ 2 := by have := htwo_dU_le c u hu; omega
      obtain ⟨v, hv⟩ := card_pos.mp (hW_bounds u (hsubW hu)).2.2.1
      have hvU := (mem_inter.mp hv).2; have huv := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
      have hvC := hCfin_closed c hu hvU huv
      have hdv_le : (G.neighborFinset v ∩ U).card ≤ 2 := by have := htwo_dU_le c v hvC; omega
      have := hedge_dI u v (hCfin_subU c hu) hvU huv
      have := hdeg_lo u; have := hdeg_lo v; have := hdeg_split u; have := hdeg_split v; have := hdeg_hi u
      omega
    have hD12 : 12 ≤ ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card) := by
      by_cases h4 : (Cfin c).card = 4
      · have h2 := hdeg2_of_le5 (by omega)
        have hsum : ∑ w ∈ Cfin c, (5 - (G.neighborFinset w ∩ I).card) = 3 * (Cfin c).card := by
          calc _ = ∑ _w ∈ Cfin c, 3 := sum_congr rfl fun w hw => by have := (h2 w hw).2; omega
            _ = 3 * (Cfin c).card := by simp [mul_comm]
        omega
      · omega
    refine ⟨hsubW, hge4, by omega, fun hle7 => by have := hC3_le_3C1 hle7; omega,
      fun h4 => hdeg2_of_le5 (by omega), fun h5 => hdeg2_of_le5 (by omega), hD12⟩
  obtain ⟨w0, hw0W⟩ := hW_ne
  let c0 : GU.ConnectedComponent := GU.connectedComponentMk ⟨w0, (mem_filter.mp hw0W).1⟩
  have hC_neW : (Cfin c0 ∩ W).Nonempty := ⟨w0, mem_inter.mpr ⟨(hCfin_mem c0 w0).mpr ⟨_, rfl⟩, hw0W⟩⟩
  obtain ⟨hC_subW, hC_ge4, hC_ratio12, hC_ratio5, hC4_deg, hC5_deg, hC_D12⟩ := hcomp_props c0 hC_neW
  set C : Finset V := Cfin c0
  have hD_C_le_all : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) ≤
      ∑ w ∈ U, (5 - (G.neighborFinset w ∩ I).card) := sum_le_sum_of_subset (hCfin_subU c0)
  -- Kill n = 13!
  have hn_ge14 : 14 ≤ Fintype.card V := by omega
  -- Unique component W = C!
  have hW_eq_C : W = C := by
    apply eq_of_subset_of_card_le _ (card_le_card hC_subW)
    intro w hwW
    by_contra hwC
    let c1 : GU.ConnectedComponent := GU.connectedComponentMk ⟨w, (mem_filter.mp hwW).1⟩
    have hc10 : c1 ≠ c0 := fun h => hwC ((hCfin_mem c0 w).mpr ⟨(mem_filter.mp hwW).1, h⟩)
    have hD1 := (hcomp_props c1 ⟨w, mem_inter.mpr ⟨(hCfin_mem c1 w).mpr ⟨_, rfl⟩, hwW⟩⟩).2.2.2.2.2.2
    have hsum2 : (∑ x ∈ C, (5 - (G.neighborFinset x ∩ I).card)) +
        (∑ x ∈ Cfin c1, (5 - (G.neighborFinset x ∩ I).card)) ≤
        ∑ x ∈ U, (5 - (G.neighborFinset x ∩ I).card) := by
      rw [← sum_union (hCfin_disj c0 c1 hc10.symm)]
      exact sum_le_sum_of_subset (union_subset (hCfin_subU c0) (hCfin_subU c1))
    omega
  have hUC_eq_U0 : U \ C = U0 := by
    rw [← hW_eq_C, ← hU0W_un]
    ext w; simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hn⟩ => h.elim id (fun h2 => (hn h2).elim),
      fun h1 => ⟨Or.inl h1, fun h2 => Finset.disjoint_left.mp hU0W_disj h1 h2⟩⟩
  have hCU0_card : C.card + U0.card = U.card := by
    have := card_union_of_disjoint hU0W_disj; rw [hU0W_un, hW_eq_C] at this; omega
  have hdef_split : ∑ w ∈ U, (5 - (G.neighborFinset w ∩ I).card) =
      (∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card)) +
      ∑ z ∈ U0, (5 - (G.neighborFinset z ∩ I).card) := by
    rw [← hU0W_un, sum_union hU0W_disj, hW_eq_C]; omega
  have hIC_disj : Disjoint I C := Finset.disjoint_left.mpr fun x hxI hxC => (mem_compl.mp (hCfin_subU c0 hxC)) hxI
  have hIU0_disj : Disjoint I U0 := Finset.disjoint_left.mpr fun x hxI hxU => (mem_compl.mp (mem_filter.mp hxU).1) hxI
  have hCU0_disj : Disjoint C U0 := (hW_eq_C ▸ hU0W_disj).symm
  have hU0_subI : ∀ z ∈ U0, G.neighborFinset z ⊆ I := fun z hz x hx => by
    by_contra hxI; exact hU0_no_U z hz x (mem_compl.mpr hxI) ((G.mem_neighborFinset z x).mp hx)
  have hU0_noC : ∀ z ∈ U0, ∀ w ∈ C, ¬ G.Adj z w := fun z hz w hw => hU0_no_U z hz w (hCfin_subU c0 hw)
  have hC_split : ∀ w ∈ C, (G.neighborFinset w).card =
      (G.neighborFinset w ∩ I).card + (G.neighborFinset w ∩ C).card := fun w hw => by
    rw [hCfin_dU_eq c0 w hw]; exact hdeg_split w
  have hI_split : ∀ x ∈ I, (G.neighborFinset x).card =
      (G.neighborFinset x ∩ C).card + (G.neighborFinset x ∩ U0).card := fun x hx => by
    have := hI_nb_split c0 x hx; rwa [hUC_eq_U0] at this
  have hcross_U0 : ∀ u ∈ C, ∀ x ∈ I, G.Adj u x →
      (G.neighborFinset x ∩ U0).card + (G.neighborFinset u ∩ C).card ≤ 4 := fun u hu x hx hux => by
    have := hcross c0 u hu x hx hux; rwa [hUC_eq_U0, ← hCfin_dU_eq c0 u hu] at this
  -- Kill α = 7!
  have halpha6 : I.card = 6 := by
    by_contra hne6
    have hI7 : I.card = 7 := by omega
    have hU8 : U.card = 8 := by omega
    have hDC12 : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) = 12 := by omega
    have hU0_all5 : ∀ z ∈ U0, (G.neighborFinset z).card = 5 := by
      intro z hz
      have h0 : ∑ w ∈ U0, (5 - (G.neighborFinset w ∩ I).card) = 0 := by omega
      have hle := single_le_sum (f := fun w => 5 - (G.neighborFinset w ∩ I).card) (fun _ _ => Nat.zero_le _) hz
      rw [inter_eq_left.mpr (hU0_subI z hz)] at hle
      have := hdeg_hi z; omega
    have hC4 : C.card = 4 := by
      by_contra hne4
      by_cases h5 : C.card = 5
      · have h2 := hC5_deg h5
        have : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) = 15 := by
          calc _ = ∑ _w ∈ C, 3 := sum_congr rfl fun w hw => by have := (h2 w hw).2; omega
            _ = 15 := by simp [h5]
        omega
      · omega
    exact k4_kill_alpha7 ht6 htri I C U0 hI_ind hI7 hC4 (by omega) hIC_disj hIU0_disj hCU0_disj
      hU0_subI hU0_all5 hU0_noC
      (fun u hu => by rw [hCfin_dU_eq c0 u hu]; exact (hC4_deg hC4 u hu).1)
      (fun u hu => (hC4_deg hC4 u hu).2)
      (fun u hu x hx hux => by
        have h1 := hcross_U0 u hu x hx hux
        have h2 : (G.neighborFinset u ∩ C).card = 2 := by
          rw [hCfin_dU_eq c0 u hu]; exact (hC4_deg hC4 u hu).1
        omega)
  -- Key Lemma 2: Every z ∈ U0 has deg(z) = 4!
  have hU0_all4 : ∀ z ∈ U0, (G.neighborFinset z).card = 4 :=
    k4_U0_all_deg4 ht6 htri hdeg_lo hdeg_hi I C U0 hI_ind halpha6 hC_ge4 (by omega)
      hIC_disj hIU0_disj hCU0_disj hU0_subI hU0_noC hC_split
      (fun w hw => by
        have := hW_bounds w (hC_subW hw); rw [hCfin_dU_eq c0 w hw]; exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (fun u hu v hv huv => hedge_dI u v (hCfin_subU c0 hu) (hCfin_subU c0 hv) huv)
      (fun h4 u hu => by rw [hCfin_dU_eq c0 u hu]; exact hC4_deg h4 u hu)
      hI_split hcross_U0 (by omega)
  have hdef_U0 : ∑ z ∈ U0, (5 - (G.neighborFinset z ∩ I).card) = U0.card := by
    calc _ = ∑ _z ∈ U0, 1 := sum_congr rfl fun z hz => by
          rw [inter_eq_left.mpr (hU0_subI z hz), hU0_all4 z hz]
      _ = U0.card := by simp
  have hDC_budget : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) + U0.card + 24 ≤ 5 * U.card := by omega
  have halphaC : ∀ J : Finset V, J ⊆ C → G.IsIndepSet (J : Set V) → J.card + U0.card ≤ 6 := by
    intro J hJC hJind
    have hdisj : Disjoint J U0 := hCU0_disj.mono_left hJC
    have hun_ind : G.IsIndepSet (↑(J ∪ U0) : Set V) := by
      intro a ha b hb hne
      simp only [mem_coe, mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hJind ha hb hne
      · exact fun h => hU0_noC b hb a (hJC ha) h.symm
      · exact hU0_noC a ha b (hJC hb)
      · exact hU0_no_U a ha b (mem_filter.mp hb).1
    have hle := hI_max (J ∪ U0) hun_ind
    rw [card_union_of_disjoint hdisj, halpha6] at hle; exact hle
  -- Case n = 14 (|U| = 8) vs n = 15 (|U| = 9)!
  by_cases hU8 : U.card = 8
  · have hC4 : C.card = 4 := by
      by_contra hne4
      by_cases h5 : C.card = 5
      · have h2 := hC5_deg h5
        have : ∑ w ∈ C, (5 - (G.neighborFinset w ∩ I).card) = 15 := by
          calc _ = ∑ _w ∈ C, 3 := sum_congr rfl fun w hw => by have := (h2 w hw).2; omega
            _ = 15 := by simp [h5]
        omega
      · by_cases hle7 : C.card ≤ 7
        · have := hC_ratio5 hle7; omega
        · omega
    exact k4_kill_n14 ht6 htri hdeg_lo I C U0 hI_ind halpha6 hC4 (by omega)
      hIC_disj hIU0_disj hCU0_disj hU0_subI hU0_all4 hU0_noC
      (fun u hu => by rw [hCfin_dU_eq c0 u hu]; exact (hC4_deg hC4 u hu).1)
      (fun u hu => (hC4_deg hC4 u hu).2) hI_split
      (fun u hu x hx hux => by
        have h1 := hcross_U0 u hu x hx hux
        have h2 : (G.neighborFinset u ∩ C).card = 2 := by
          rw [hCfin_dU_eq c0 u hu]; exact (hC4_deg hC4 u hu).1
        omega)
  · have hU9 : U.card = 9 := by omega
    exact k4_kill_n15 ht6 htri hdeg_lo hdeg_hi I C U0 hI_ind halpha6 hC_ge4 (by omega)
      hIC_disj hIU0_disj hCU0_disj (hCfin_conn c0) hU0_subI hU0_all4 hU0_noC hC_split
      (fun w hw => by rw [hCfin_dU_eq c0 w hw]; exact hW_bounds w (hC_subW hw))
      (fun u hu v hv huv => hedge_dI u v (hCfin_subU c0 hu) (hCfin_subU c0 hv) huv)
      (fun u hu => by rw [hCfin_dU_eq c0 u hu]; exact htwo_dU_le c0 u hu)
      hC_ratio12
      (fun h4 u hu => by rw [hCfin_dU_eq c0 u hu]; exact hC4_deg h4 u hu)
      (fun h5 u hu => by rw [hCfin_dU_eq c0 u hu]; exact hC5_deg h5 u hu)
      (by omega) hI_split hcross_U0 halphaC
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

/-- The sparse 1-tough compact regime (`5 ≤ κ`, `3 * κ < |V| ≤ 5 * (κ - 1)`), equipped with
1-toughness and the double-star deficit bound. -/
def H2 : Prop :=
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
    3 * vertexConnectivity G < Fintype.card V →
    Fintype.card V ≤ 5 * (vertexConnectivity G - 1) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hdense hsparse V _ _ G hG hGc hk halpha ht hscatter hbi htri hdiam hcard hc5
  have hk5 := five_le_connectivity_of_compact hk halpha ht hbi htri hcard
  have hds := double_star_indepNum_bound (by omega) ht hbi htri
  have hlo := two_mul_connectivity_add_five_le_card (by omega) halpha ht hbi htri
  have htough := one_tough_of_compact hk ht hscatter hbi htri hcard
  by_cases hle : Fintype.card V ≤ 3 * vertexConnectivity G
  · have hdom := dominating_longest_path_of_card_le hG (by omega) htri (by omega)
    exact hdense G hG hGc hk5 halpha ht htough hbi htri hdiam hds hlo hle hc5 hdom
  · push Not at hle
    exact hsparse G hG hGc hk5 halpha ht htough hbi htri hdiam hds hle hcard hc5

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1
