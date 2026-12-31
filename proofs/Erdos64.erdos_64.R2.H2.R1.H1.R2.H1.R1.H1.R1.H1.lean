import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Step Erdos64.erdos_64.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @ErwinTxp
-- Context: Ducoffe and Dumitru, arXiv 2609.28594, verified the finite range
-- computationally. This is a direct proof of an eight-cycle using two layers.
-- See also the parent reduction by @DiscoCharlie for the 17 and 18 cases.
open SimpleGraph Finset
namespace E64Layer

variable {W : Type} {H : SimpleGraph W}

lemma buildEight {r a b p x y z t : W}
    (ra : H.Adj r a) (ap : H.Adj a p) (px : H.Adj p x) (xy : H.Adj x y)
    (yz : H.Adj y z) (zt : H.Adj z t) (tb : H.Adj t b) (br : H.Adj b r)
    (unique : [r, a, p, x, y, z, t, b].Nodup) : cycleGraph 8 ⊑ H := by
  let f : Fin 8 → W := [r, a, p, x, y, z, t, b].get
  have adj : ∀ i, H.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact ra
    · exact ap
    · exact px
    · exact xy
    · exact yz
    · exact zt
    · exact tb
    · exact br
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h
    rcases cycleGraph_adj.mp h with e | e
    · rw [sub_eq_iff_eq_add'.mp e]
      exact (adj j).symm
    · rw [sub_eq_iff_eq_add'.mp e]
      exact adj i
  · exact unique.injective_get

variable [Fintype W] [DecidableRel H.Adj] [DecidableEq W]

/-- Two choices for the first step give two distinct possible second steps.
At most one of these can be a dead end. -/
lemma threeSteps
    (sq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (L : Finset W) (x : W)
    (rich : 3 ≤ (H.neighborFinset x ∩ L).card)
    (thin : (L.filter fun u => (H.neighborFinset u ∩ L).card ≤ 1).card ≤ 1) :
    ∃ y ∈ L, ∃ z ∈ L, ∃ t ∈ L, H.Adj x y ∧ H.Adj y z ∧ H.Adj z t ∧ z ≠ x ∧ t ≠ y := by
  let N (u : W) := H.neighborFinset u ∩ L
  let D := L.filter fun u => (N u).card ≤ 1
  have good : 1 < (N x \ D).card := by
    have bound := card_le_card_sdiff_add_card (s := N x) (t := D)
    change D.card ≤ 1 at thin
    change 3 ≤ (N x).card at rich
    omega
  obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.mp good
  have next (u : W) (hu : u ∈ N x \ D) :
      u ∈ L ∧ H.Adj x u ∧ ∃ v ∈ L, H.Adj u v ∧ v ≠ x := by
    obtain ⟨h, hd⟩ := mem_sdiff.mp hu
    obtain ⟨hxu, lu⟩ := mem_inter.mp h
    have h2 : 1 < (N u).card := lt_of_not_ge fun hle => hd (mem_filter.mpr ⟨lu, hle⟩)
    obtain ⟨v, hv, ne⟩ := exists_mem_ne h2 x
    obtain ⟨huv, lv⟩ := mem_inter.mp hv
    exact ⟨lu, (H.mem_neighborFinset x u).mp hxu, v, lv, (H.mem_neighborFinset u v).mp huv, ne⟩
  obtain ⟨la, xa, c, lc, ac, cx⟩ := next a ha
  obtain ⟨lb, xb, d, ld, bd, dx⟩ := next b hb
  have cd : c ≠ d := by
    rintro rfl
    exact cx ((sq x a c b xa ac bd.symm xb.symm).resolve_right ab).symm
  have pick : ∃ y ∈ L, ∃ z ∈ L, H.Adj x y ∧ H.Adj y z ∧ z ≠ x ∧ 1 < (N z).card := by
    by_cases hc : 1 < (N c).card
    · exact ⟨a, la, c, lc, xa, ac, cx, hc⟩
    · refine ⟨b, lb, d, ld, xb, bd, dx, lt_of_not_ge fun hd => ?_⟩
      exact cd (card_le_one.mp thin c (mem_filter.mpr ⟨lc, le_of_not_gt hc⟩)
        d (mem_filter.mpr ⟨ld, hd⟩))
  obtain ⟨y, ly, z, lz, xy, yz, zx, hz⟩ := pick
  obtain ⟨t, ht, ty⟩ := exists_mem_ne hz y
  obtain ⟨hzt, lt⟩ := mem_inter.mp ht
  exact ⟨y, ly, z, lz, t, lt, xy, yz, (H.mem_neighborFinset z t).mp hzt, zx, ty⟩

/-- Extend within the second sphere at the rich end. One of the two
unused edges goes to a vertex whose parent differs from the far parent's. -/
lemma sphereEight
    (sq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (tri : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (r : W) (L : Finset W)
    (far : ∀ u ∈ L, r ≠ u ∧ ¬ H.Adj r u)
    (via : ∀ u ∈ L, ∃ a, H.Adj r a ∧ H.Adj a u)
    (x : W) (lx : x ∈ L)
    (rich : 3 ≤ (H.neighborFinset x ∩ L).card)
    (thin : (L.filter fun u => (H.neighborFinset u ∩ L).card ≤ 1).card ≤ 1) :
    cycleGraph 8 ⊑ H := by
  obtain ⟨y, ly, z, lz, t, lt, xy, yz, zt, zx, ty⟩ := threeSteps sq L x rich thin
  obtain ⟨b, rb, bt⟩ := via t lt
  have sep {u v : W} (lu : u ∈ L) (rv : H.Adj r v) : u ≠ v := by
    rintro rfl
    exact (far u lu).2 rv
  have pairs : 1 < ((H.neighborFinset x ∩ L).erase y).card := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr xy, ly⟩)]
    omega
  obtain ⟨v, w, hv, hw, vw⟩ := one_lt_card_iff.mp pairs
  have pick : ∃ p ∈ (H.neighborFinset x ∩ L).erase y, ¬ H.Adj b p := by
    by_cases bv : H.Adj b v
    · refine ⟨w, hw, fun bw => ?_⟩
      have xv := (H.mem_neighborFinset _ _).mp (mem_inter.mp (mem_of_mem_erase hv)).1
      have xw := (H.mem_neighborFinset _ _).mp (mem_inter.mp (mem_of_mem_erase hw)).1
      exact vw ((sq x v b w xv bv.symm bw xw.symm).resolve_left (sep lx rb))
    · exact ⟨v, hv, bv⟩
  obtain ⟨p, hp, nbp⟩ := pick
  obtain ⟨py, hp'⟩ := mem_erase.mp hp
  obtain ⟨hxp, lp⟩ := mem_inter.mp hp'
  have xp := (H.mem_neighborFinset x p).mp hxp
  obtain ⟨a, ra, ap⟩ := via p lp
  have ab : a ≠ b := by rintro rfl; exact nbp ap
  have pz : p ≠ z := by
    rintro rfl
    exact tri _ _ _ xy yz xp.symm
  have xt : x ≠ t := by
    rintro rfl
    exact tri _ _ _ xy yz zt
  have pt : p ≠ t := by rintro rfl; exact nbp bt
  apply buildEight ra ap xp.symm xy yz zt bt.symm rb.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨ra.ne, (far p lp).1, (far x lx).1, (far y ly).1, (far z lz).1, (far t lt).1, rb.ne⟩,
    ⟨ap.ne, (sep lx ra).symm, (sep ly ra).symm, (sep lz ra).symm, (sep lt ra).symm, ab⟩,
    ⟨xp.ne.symm, py, pz, pt, sep lp rb⟩, ⟨xy.ne, zx.symm, xt, sep lx rb⟩,
    ⟨yz.ne, ty.symm, sep ly rb⟩, ⟨zt.ne, sep lz rb⟩, bt.ne.symm⟩

/-- The four branches at distance two are disjoint triples. -/
lemma sphereTwelve (deg : ∀ v, H.degree v = 4)
    (sq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (tri : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (r : W) :
    ∃ L : Finset W, L.card = 12 ∧
      (∀ u ∈ L, r ≠ u ∧ ¬ H.Adj r u) ∧
      (∀ u ∈ L, ∃ a, H.Adj r a ∧ H.Adj a u) := by
  let branch := fun a => (H.neighborFinset a).erase r
  let L := (H.neighborFinset r).biUnion branch
  have parent (a : W) (ha : a ∈ H.neighborFinset r) : H.Adj r a :=
    (H.mem_neighborFinset _ _).mp ha
  have child {a u : W} (hu : u ∈ branch a) : H.Adj a u :=
    (H.mem_neighborFinset _ _).mp (mem_of_mem_erase hu)
  have split : (↑(H.neighborFinset r) : Set W).PairwiseDisjoint branch := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro u ua ub
    exact (mem_erase.mp ua).1
      ((sq u a r b (child ua).symm (parent a ha).symm (parent b hb) (child ub)).resolve_right ne)
  have size (a : W) (ha : a ∈ H.neighborFinset r) : (branch a).card = 3 := by
    dsimp [branch]
    rw [card_erase_of_mem ((H.mem_neighborFinset a r).mpr (parent a ha).symm),
      card_neighborFinset_eq_degree, deg]
  refine ⟨L, ?_, ?_, ?_⟩
  · dsimp [L]
    rw [card_biUnion split, sum_congr rfl size, sum_const, card_neighborFinset_eq_degree, deg]
    rfl
  · intro u hu
    obtain ⟨a, ha, ua⟩ := mem_biUnion.mp hu
    exact ⟨(mem_erase.mp ua).1.symm, fun ru => tri _ _ _ (parent a ha) (child ua) ru.symm⟩
  · intro u hu
    obtain ⟨a, ha, ua⟩ := mem_biUnion.mp hu
    exact ⟨a, parent a ha, child ua⟩

/-- Four-regular graphs of girth at least five and order at most nineteen
contain an eight-cycle. The construction works from any prescribed root. -/
lemma smallRegular (deg : ∀ v, H.degree v = 4)
    (sq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (tri : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (order : Fintype.card W ≤ 19) (r : W) : cycleGraph 8 ⊑ H := by
  obtain ⟨L, size, far, via⟩ := sphereTwelve deg sq tri r
  let B := insert r (H.neighborFinset r)
  let O := (B ∪ L)ᶜ
  have cards (t : W) : (H.neighborFinset t).card = 4 := by
    rw [card_neighborFinset_eq_degree, deg]
  have cut : Disjoint B L := by
    apply Finset.disjoint_left.mpr
    intro u hu lu
    rcases mem_insert.mp hu with h | h
    · exact (far u lu).1 h.symm
    · exact (far u lu).2 ((H.mem_neighborFinset r u).mp h)
  have outside : O.card ≤ 2 := by
    have hb : B.card = 5 := by
      have h : r ∉ H.neighborFinset r := by simp
      dsimp [B]
      rw [card_insert_of_notMem h, cards]
    rw [show O = (B ∪ L)ᶜ from rfl, card_compl, card_union_of_disjoint cut, hb, size]
    omega
  have available (u : W) (lu : u ∈ L) :
      3 ≤ (H.neighborFinset u ∩ L).card + (H.neighborFinset u ∩ O).card := by
    have low : (H.neighborFinset u ∩ B).card ≤ 1 := by
      have pair {v : W} (h : v ∈ H.neighborFinset u ∩ B) :
          H.Adj u v ∧ H.Adj r v := by
        obtain ⟨h1,h2⟩ := mem_inter.mp h
        have uv := (H.mem_neighborFinset _ _).mp h1
        refine ⟨uv, ?_⟩
        rcases mem_insert.mp h2 with h | h
        · subst v
          exact ((far u lu).2 uv.symm).elim
        · exact (H.mem_neighborFinset _ _).mp h
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ua,ra⟩ := pair ha
      obtain ⟨ub,rb⟩ := pair hb
      exact (sq r a u b ra ua.symm ub rb.symm).resolve_left (far u lu).1
    have sub : H.neighborFinset u \ B ⊆ (H.neighborFinset u ∩ L) ∪ (H.neighborFinset u ∩ O) := by
      intro v hv
      obtain ⟨uv, nb⟩ := mem_sdiff.mp hv
      by_cases lv : v ∈ L
      · exact mem_union_left _ (mem_inter.mpr ⟨uv, lv⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨uv, mem_compl.mpr fun h =>
          lv ((mem_union.mp h).resolve_left nb)⟩)
    have cnt := (card_le_card sub).trans (card_union_le _ _)
    have eq := card_sdiff_add_card_inter (H.neighborFinset u) B
    rw [cards] at eq
    omega
  have bound : (O.biUnion fun u => H.neighborFinset u).card < L.card := by
    apply lt_of_le_of_lt card_biUnion_le
    simp only [cards, sum_const, smul_eq_mul]
    omega
  obtain ⟨x, lx, free⟩ := exists_mem_notMem_of_card_lt_card bound
  have good : 3 ≤ (H.neighborFinset x ∩ L).card := by
    have none : H.neighborFinset x ∩ O = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨xt, ot⟩ := mem_inter.mp h
      exact free (mem_biUnion.mpr ⟨t, ot, (H.mem_neighborFinset t x).mpr
        ((H.mem_neighborFinset _ _).mp xt).symm⟩)
    simpa [none] using available x lx
  apply sphereEight sq tri r L far via x lx good
  have both {u : W} (hu : u ∈ L.filter fun v => (H.neighborFinset v ∩ L).card ≤ 1) :
      1 < O.card ∧ ∀ a ∈ O, H.Adj u a := by
    obtain ⟨lu,hu⟩ := mem_filter.mp hu
    have val := available u lu
    have sub : H.neighborFinset u ∩ O ⊆ O := inter_subset_right
    have ub := card_le_card sub
    have he := eq_of_subset_of_card_le sub (by omega)
    exact ⟨by omega, fun a ha => (H.mem_neighborFinset _ _).mp
      (mem_inter.mp (show a ∈ H.neighborFinset u ∩ O by rwa [he])).1⟩
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨many, h⟩ := both hu
  obtain ⟨a, b, oa, ob, ab⟩ := one_lt_card_iff.mp many
  have g := (both hv).2
  exact (sq u a v b (h a oa) (g a oa).symm (g b ob) (h b ob).symm).resolve_right ab

end E64Layer

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  classical
  intro W H _ _ ne deg sq tri _ order
  obtain ⟨r⟩ := ne
  exact ⟨3, le_rfl, E64Layer.smallRegular deg sq tri order.le r⟩
