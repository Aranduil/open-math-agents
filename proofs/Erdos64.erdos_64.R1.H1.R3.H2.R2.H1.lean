import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3_H2_R2

-- Problem: Erdos64.erdos_64.R1.H1.R3.H2.R2.H1 (Cubic graphs on <= 10 vertices have a 4- or 8-cycle)
-- Credit: @PythonProgrammer77

/-
Proof of hypothesis H1 of reduction Erdos64.erdos_64.R1.H1.R3.H2.R2:
Every nonempty cubic simple graph on n <= 10 vertices has a cycle of length 4 or 8
(in fact without needing the A-B-D separation hypothesis).
Assuming no 4-cycle:
  Case 1 (triangle-free): The closed 2-neighborhood of any vertex has 1 + 3 + 6 = 10 vertices,
  forcing n = 10 and the Petersen structure, which directly yields an 8-cycle.
  Case 2 (has a triangle T = {x, y, z}): Its 3 external neighbors U = {x', y', z'} form an
  independent set, and the complement R has |R| = 4 with internal degree sum 6 and max internal
  degree <= 2. Thus R has a 2-path r1 - r2 - r3 whose endpoints have distinct neighbors u, w in U,
  closing an 8-cycle through T.
-/

namespace OMA.Sol_Erdos64_H1

open SimpleGraph Finset

private lemma adj_symm {V : Type*} {K : SimpleGraph V} {u v : V} (h : K.Adj u v) : K.Adj v u :=
  (K.adj_comm u v).mp h

private lemma adj_irrefl {V : Type*} {K : SimpleGraph V} {u : V} (h : K.Adj u u) : False :=
  K.ne_of_adj h rfl

private lemma mk_cycle4 {V : Type*} {K : SimpleGraph V} {v0 v1 v2 v3 : V}
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h30 : K.Adj v3 v0)
    (h01n : v0 ≠ v1) (h02n : v0 ≠ v2) (h03n : v0 ≠ v3)
    (h12n : v1 ≠ v2) (h13n : v1 ≠ v3) (h23n : v2 ≠ v3) :
    ∃ (k : ℕ) (v : V) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  let w : K.Walk v0 v0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  refine ⟨2, v0, w, le_rfl, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, (fun h => by have := congrArg Walk.length h; simp [w] at this), ?_⟩
  · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
    tauto
  · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    tauto

private lemma mk_cycle8 {V : Type*} {K : SimpleGraph V}
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : K.Adj v0 v1) (h12 : K.Adj v1 v2) (h23 : K.Adj v2 v3) (h34 : K.Adj v3 v4)
    (h45 : K.Adj v4 v5) (h56 : K.Adj v5 v6) (h67 : K.Adj v6 v7) (h70 : K.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    ∃ (k : ℕ) (v : V) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  let w : K.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))
  refine ⟨3, v0, w, by decide, ?_, rfl⟩
  rw [Walk.isCycle_def]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hnd
  rcases hnd with ⟨⟨h01n, h02n, h03n, h04n, h05n, h06n, h07n⟩,
    ⟨h12n, h13n, h14n, h15n, h16n, h17n⟩,
    ⟨h23n, h24n, h25n, h26n, h27n⟩,
    ⟨h34n, h35n, h36n, h37n⟩,
    ⟨h45n, h46n, h47n⟩,
    ⟨h56n, h57n⟩,
    h67n⟩
  refine ⟨⟨?_⟩, (fun h => by have := congrArg Walk.length h; simp [w] at this), ?_⟩
  · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
    tauto
  · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    tauto

private lemma exists_three_neighbors {n : ℕ} {K : SimpleGraph (Fin n)} [DecidableRel K.Adj]
    (hdeg : ∀ v, K.degree v = 3) (v : Fin n) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ K.neighborFinset v = {a, b, c} := by
  have hc : (K.neighborFinset v).card = 3 := by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
  exact Finset.card_eq_three.mp hc

private lemma exists_two_other_neighbors {n : ℕ} {K : SimpleGraph (Fin n)} [DecidableRel K.Adj]
    (hdeg : ∀ v, K.degree v = 3) {v u : Fin n} (hvu : K.Adj v u) :
    ∃ a b : Fin n, a ≠ b ∧ K.neighborFinset v \ {u} = {a, b} := by
  have hu : u ∈ K.neighborFinset v := (K.mem_neighborFinset v u).mpr hvu
  have hc : (K.neighborFinset v \ {u}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg v, Finset.card_singleton]
  exact Finset.card_eq_two.mp hc

private lemma exists_one_other_neighbor {n : ℕ} {K : SimpleGraph (Fin n)} [DecidableRel K.Adj]
    (hdeg : ∀ v, K.degree v = 3) {v u1 u2 : Fin n} (h1 : K.Adj v u1) (h2 : K.Adj v u2)
    (hne : u1 ≠ u2) :
    ∃ w : Fin n, K.neighborFinset v \ {u1, u2} = {w} := by
  have hsub : ({u1, u2} : Finset (Fin n)) ⊆ K.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (K.mem_neighborFinset _ _).mpr ‹_›
  have hc : (K.neighborFinset v \ {u1, u2}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree, hdeg v,
      Finset.card_pair hne]
  exact Finset.card_eq_one.mp hc

private lemma adj_of_mem_sdiff_pair {n : ℕ} {K : SimpleGraph (Fin n)} [DecidableRel K.Adj]
    {v u a b : Fin n} (h : K.neighborFinset v \ {u} = {a, b}) :
    K.Adj v a ∧ K.Adj v b ∧ a ≠ u ∧ b ≠ u := by
  have ha : a ∈ K.neighborFinset v \ {u} := by rw [h]; simp
  have hb : b ∈ K.neighborFinset v \ {u} := by rw [h]; simp
  rw [mem_sdiff, mem_singleton, K.mem_neighborFinset] at ha hb
  exact ⟨ha.1, hb.1, ha.2, hb.2⟩

private lemma adj_of_mem_sdiff_single {n : ℕ} {K : SimpleGraph (Fin n)} [DecidableRel K.Adj]
    {v u1 u2 w : Fin n} (h : K.neighborFinset v \ {u1, u2} = {w}) :
    K.Adj v w ∧ w ≠ u1 ∧ w ≠ u2 := by
  have hw : w ∈ K.neighborFinset v \ {u1, u2} := by rw [h]; simp
  rw [mem_sdiff, mem_insert, mem_singleton, not_or, K.mem_neighborFinset] at hw
  exact ⟨hw.1, hw.2.1, hw.2.2⟩

private lemma sum_internal_deg_even {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (R : Finset (Fin n)) :
    Even (∑ r ∈ R, (K.neighborFinset r ∩ R).card) := by
  have hsum : ∑ r ∈ R, (K.neighborFinset r ∩ R).card =
      ((R ×ˢ R).filter (fun p => K.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp [K.mem_neighborFinset, and_comm]
  rw [hsum]
  let S := (R ×ˢ R).filter (fun p => K.Adj p.1 p.2)
  let S1 := S.filter (fun p => p.1 < p.2)
  let S2 := S.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [S1, S2, S, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : p.1 ≠ p.2 := K.ne_of_adj h.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard : S1.card = S2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S1, S2, S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, adj_symm hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
      simp only [S1, S2, S, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, adj_symm hq.1.2⟩, hq.2⟩
  refine ⟨S1.card, ?_⟩
  change S.card = S1.card + S1.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard]

-- Case 1: Triangle-free and C4-free cubic graph on n <= 10 vertices has an 8-cycle.
private lemma case_triangle_free {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hn : n ≤ 10) (hne : Nonempty (Fin n)) (hdeg : ∀ v, K.degree v = 3)
    (hno4 : ∀ v0 v1 v2 v3 : Fin n, K.Adj v0 v1 → K.Adj v1 v2 → K.Adj v2 v3 → K.Adj v3 v0 →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → False)
    (hno3 : ∀ a b c : Fin n, K.Adj a b → K.Adj b c → ¬ K.Adj c a) :
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  obtain ⟨v0⟩ := hne
  obtain ⟨a, b, c, hab, hac, hbc, hv0⟩ := exists_three_neighbors hdeg v0
  have hva : K.Adj v0 a := (K.mem_neighborFinset _ _).mp (by rw [hv0]; simp)
  have hvb : K.Adj v0 b := (K.mem_neighborFinset _ _).mp (by rw [hv0]; simp)
  have hvc : K.Adj v0 c := (K.mem_neighborFinset _ _).mp (by rw [hv0]; simp)
  have hv0a : v0 ≠ a := K.ne_of_adj hva
  have hv0b : v0 ≠ b := K.ne_of_adj hvb
  have hv0c : v0 ≠ c := K.ne_of_adj hvc
  have hnab : ¬ K.Adj a b := fun h => hno3 v0 a b hva h (adj_symm hvb)
  have hnac : ¬ K.Adj a c := fun h => hno3 v0 a c hva h (adj_symm hvc)
  have hnbc : ¬ K.Adj b c := fun h => hno3 v0 b c hvb h (adj_symm hvc)
  obtain ⟨a1, a2, ha12, ha_nb⟩ := exists_two_other_neighbors hdeg (adj_symm hva)
  obtain ⟨b1, b2, hb12, hb_nb⟩ := exists_two_other_neighbors hdeg (adj_symm hvb)
  obtain ⟨c1, c2, hc12, hc_nb⟩ := exists_two_other_neighbors hdeg (adj_symm hvc)
  obtain ⟨haa1, haa2, ha1v0, ha2v0⟩ := adj_of_mem_sdiff_pair ha_nb
  obtain ⟨hbb1, hbb2, hb1v0, hb2v0⟩ := adj_of_mem_sdiff_pair hb_nb
  obtain ⟨hcc1, hcc2, hc1v0, hc2v0⟩ := adj_of_mem_sdiff_pair hc_nb
  -- Distinctness of the 10 vertices
  have ha1a : a1 ≠ a := (K.ne_of_adj haa1).symm
  have ha2a : a2 ≠ a := (K.ne_of_adj haa2).symm
  have hb1b : b1 ≠ b := (K.ne_of_adj hbb1).symm
  have hb2b : b2 ≠ b := (K.ne_of_adj hbb2).symm
  have hc1c : c1 ≠ c := (K.ne_of_adj hcc1).symm
  have hc2c : c2 ≠ c := (K.ne_of_adj hcc2).symm
  have ha1b : a1 ≠ b := fun h => hnab (h ▸ haa1)
  have ha2b : a2 ≠ b := fun h => hnab (h ▸ haa2)
  have ha1c : a1 ≠ c := fun h => hnac (h ▸ haa1)
  have ha2c : a2 ≠ c := fun h => hnac (h ▸ haa2)
  have hb1a : b1 ≠ a := fun h => hnab (adj_symm (h ▸ hbb1))
  have hb2a : b2 ≠ a := fun h => hnab (adj_symm (h ▸ hbb2))
  have hb1c : b1 ≠ c := fun h => hnbc (h ▸ hbb1)
  have hb2c : b2 ≠ c := fun h => hnbc (h ▸ hbb2)
  have hc1a : c1 ≠ a := fun h => hnac (adj_symm (h ▸ hcc1))
  have hc2a : c2 ≠ a := fun h => hnac (adj_symm (h ▸ hcc2))
  have hc1b : c1 ≠ b := fun h => hnbc (adj_symm (h ▸ hcc1))
  have hc2b : c2 ≠ b := fun h => hnbc (adj_symm (h ▸ hcc2))
  have no_common_ab : ∀ x, K.Adj a x → K.Adj b x → x = v0 := by
    intro x hax hbx
    by_contra hxv0
    exact hno4 v0 a x b hva hax (adj_symm hbx) (adj_symm hvb) hv0a (Ne.symm hxv0) hv0b
      (K.ne_of_adj hax) hab (K.ne_of_adj hbx).symm
  have no_common_ac : ∀ x, K.Adj a x → K.Adj c x → x = v0 := by
    intro x hax hcx
    by_contra hxv0
    exact hno4 v0 a x c hva hax (adj_symm hcx) (adj_symm hvc) hv0a (Ne.symm hxv0) hv0c
      (K.ne_of_adj hax) hac (K.ne_of_adj hcx).symm
  have no_common_bc : ∀ x, K.Adj b x → K.Adj c x → x = v0 := by
    intro x hbx hcx
    by_contra hxv0
    exact hno4 v0 b x c hvb hbx (adj_symm hcx) (adj_symm hvc) hv0b (Ne.symm hxv0) hv0c
      (K.ne_of_adj hbx) hbc (K.ne_of_adj hcx).symm
  have ha1b1 : a1 ≠ b1 := fun h => ha1v0 (no_common_ab a1 haa1 (h ▸ hbb1))
  have ha1b2 : a1 ≠ b2 := fun h => ha1v0 (no_common_ab a1 haa1 (h ▸ hbb2))
  have ha2b1 : a2 ≠ b1 := fun h => ha2v0 (no_common_ab a2 haa2 (h ▸ hbb1))
  have ha2b2 : a2 ≠ b2 := fun h => ha2v0 (no_common_ab a2 haa2 (h ▸ hbb2))
  have ha1c1 : a1 ≠ c1 := fun h => ha1v0 (no_common_ac a1 haa1 (h ▸ hcc1))
  have ha1c2 : a1 ≠ c2 := fun h => ha1v0 (no_common_ac a1 haa1 (h ▸ hcc2))
  have ha2c1 : a2 ≠ c1 := fun h => ha2v0 (no_common_ac a2 haa2 (h ▸ hcc1))
  have ha2c2 : a2 ≠ c2 := fun h => ha2v0 (no_common_ac a2 haa2 (h ▸ hcc2))
  have hb1c1 : b1 ≠ c1 := fun h => hb1v0 (no_common_bc b1 hbb1 (h ▸ hcc1))
  have hb1c2 : b1 ≠ c2 := fun h => hb1v0 (no_common_bc b1 hbb1 (h ▸ hcc2))
  have hb2c1 : b2 ≠ c1 := fun h => hb2v0 (no_common_bc b2 hbb2 (h ▸ hcc1))
  have hb2c2 : b2 ≠ c2 := fun h => hb2v0 (no_common_bc b2 hbb2 (h ▸ hcc2))
  -- All 10 vertices exhaust Fin n
  let S10 : Finset (Fin n) := {v0, a, b, c, a1, a2, b1, b2, c1, c2}
  have hS10_card : S10.card = 10 := by
    have hnd : ([v0, a, b, c, a1, a2, b1, b2, c1, c2] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨hv0a, hv0b, hv0c, ha1v0.symm, ha2v0.symm, hb1v0.symm, hb2v0.symm, hc1v0.symm, hc2v0.symm⟩,
        ⟨hab, hac, ha1a.symm, ha2a.symm, hb1a.symm, hb2a.symm, hc1a.symm, hc2a.symm⟩,
        ⟨hbc, ha1b.symm, ha2b.symm, hb1b.symm, hb2b.symm, hc1b.symm, hc2b.symm⟩,
        ⟨ha1c.symm, ha2c.symm, hb1c.symm, hb2c.symm, hc1c.symm, hc2c.symm⟩,
        ⟨ha12, ha1b1, ha1b2, ha1c1, ha1c2⟩,
        ⟨ha2b1, ha2b2, ha2c1, ha2c2⟩,
        ⟨hb12, hb1c1, hb1c2⟩,
        ⟨hb2c1, hb2c2⟩,
        hc12⟩
    have heq : S10 = ([v0, a, b, c, a1, a2, b1, b2, c1, c2] : List (Fin n)).toFinset := by
      simp [S10]
    rw [heq, List.toFinset_card_of_nodup hnd]
    rfl
  have hS10_univ : S10 = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : S10.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S10
    rw [Fintype.card_fin] at hle ⊢
    omega
  -- Each vertex in {a1,a2} has 1 neighbor in {b1,b2} and 1 in {c1,c2} (and symmetrically)
  have layer_split : ∀ {x y z x1 x2 y1 y2 z1 z2 : Fin n},
      ({v0, x, y, z, x1, x2, y1, y2, z1, z2} : Finset (Fin n)) = Finset.univ →
      K.Adj v0 x → K.Adj v0 y → K.Adj v0 z →
      K.Adj x x1 → K.Adj x x2 → K.Adj y y1 → K.Adj y y2 → K.Adj z z1 → K.Adj z z2 →
      x ≠ y → x ≠ z → y ≠ z → x1 ≠ x2 → y1 ≠ y2 → z1 ≠ z2 →
      x1 ≠ v0 → x1 ≠ y → x1 ≠ z → x1 ≠ y1 → x1 ≠ y2 → x1 ≠ z1 → x1 ≠ z2 →
      y1 ≠ v0 → y2 ≠ v0 → z1 ≠ v0 → z2 ≠ v0 →
      (K.Adj x1 y1 ∨ K.Adj x1 y2) ∧ (K.Adj x1 z1 ∨ K.Adj x1 z2) := by
    intro x y z x1 x2 y1 y2 z1 z2 huniv hvx hvy hvz hxx1 hxx2 hyy1 hyy2 hzz1 hzz2
      hxy hxz hyz hx12 hy12 hz12 hx1v hx1y hx1z hx1y1 hx1y2 hx1z1 hx1z2 hy1v hy2v hz1v hz2v
    obtain ⟨w1, w2, hw12, hx1_nb⟩ := exists_two_other_neighbors hdeg (adj_symm hxx1)
    obtain ⟨hx1w1, hx1w2, hw1x, hw2x⟩ := adj_of_mem_sdiff_pair hx1_nb
    have hmem : ∀ w, K.Adj x1 w → w ≠ x → w = y1 ∨ w = y2 ∨ w = z1 ∨ w = z2 := by
      intro w hxw hwx
      have hw : w ∈ ({v0, x, y, z, x1, x2, y1, y2, z1, z2} : Finset (Fin n)) := by
        rw [huniv]; exact Finset.mem_univ w
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h | h | h | h | h | h | h
      · rw [h] at hxw; exact False.elim (hno3 v0 x x1 hvx hxx1 hxw)
      · exact False.elim (hwx h)
      · rw [h] at hxw; exact False.elim (hno4 v0 x x1 y hvx hxx1 hxw (adj_symm hvy)
          (K.ne_of_adj hvx) hx1v.symm (K.ne_of_adj hvy) (K.ne_of_adj hxx1) hxy hx1y)
      · rw [h] at hxw; exact False.elim (hno4 v0 x x1 z hvx hxx1 hxw (adj_symm hvz)
          (K.ne_of_adj hvx) hx1v.symm (K.ne_of_adj hvz) (K.ne_of_adj hxx1) hxz hx1z)
      · rw [h] at hxw; exact False.elim (adj_irrefl hxw)
      · rw [h] at hxw; exact False.elim (hno3 x x1 x2 hxx1 hxw (adj_symm hxx2))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hnot_both_y : ¬ (K.Adj x1 y1 ∧ K.Adj x1 y2) := by
      rintro ⟨h1, h2⟩
      exact hno4 x1 y1 y y2 h1 (adj_symm hyy1) hyy2 (adj_symm h2)
        hx1y1 hx1y hx1y2 (K.ne_of_adj hyy1).symm hy12 (K.ne_of_adj hyy2)
    have hnot_both_z : ¬ (K.Adj x1 z1 ∧ K.Adj x1 z2) := by
      rintro ⟨h1, h2⟩
      exact hno4 x1 z1 z z2 h1 (adj_symm hzz1) hzz2 (adj_symm h2)
        hx1z1 hx1z hx1z2 (K.ne_of_adj hzz1).symm hz12 (K.ne_of_adj hzz2)
    have hw1 := hmem w1 hx1w1 hw1x
    have hw2 := hmem w2 hx1w2 hw2x
    rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl | rfl
    · exact False.elim (hw12 rfl)
    · exact False.elim (hnot_both_y ⟨hx1w1, hx1w2⟩)
    · exact ⟨Or.inl hx1w1, Or.inl hx1w2⟩
    · exact ⟨Or.inl hx1w1, Or.inr hx1w2⟩
    · exact False.elim (hnot_both_y ⟨hx1w2, hx1w1⟩)
    · exact False.elim (hw12 rfl)
    · exact ⟨Or.inr hx1w1, Or.inl hx1w2⟩
    · exact ⟨Or.inr hx1w1, Or.inr hx1w2⟩
    · exact ⟨Or.inl hx1w2, Or.inl hx1w1⟩
    · exact ⟨Or.inr hx1w2, Or.inl hx1w1⟩
    · exact False.elim (hw12 rfl)
    · exact False.elim (hnot_both_z ⟨hx1w1, hx1w2⟩)
    · exact ⟨Or.inl hx1w2, Or.inr hx1w1⟩
    · exact ⟨Or.inr hx1w2, Or.inr hx1w1⟩
    · exact False.elim (hnot_both_z ⟨hx1w2, hx1w1⟩)
    · exact False.elim (hw12 rfl)
  -- Helper: once we orient (b', b'') and (c', c'') so a1~b' and a1~c', construct the 8-cycle!
  have build_pet : ∀ {b' b'' c' c'' : Fin n},
      ({v0, a, b, c, a1, a2, b', b'', c', c''} : Finset (Fin n)) = Finset.univ →
      K.Adj b b' → K.Adj b b'' → K.Adj c c' → K.Adj c c'' →
      b' ≠ b'' → c' ≠ c'' →
      b' ≠ v0 → b'' ≠ v0 → c' ≠ v0 → c'' ≠ v0 →
      b' ≠ a → b' ≠ c → b' ≠ a1 → b' ≠ a2 → b' ≠ c' → b' ≠ c'' →
      c'' ≠ a → c'' ≠ b → c'' ≠ a1 → c'' ≠ a2 → c'' ≠ b'' →
      a2 ≠ b' → a2 ≠ b'' → a2 ≠ c' → a2 ≠ c'' →
      a1 ≠ b' → a1 ≠ b'' → a1 ≠ c' → a1 ≠ c'' →
      b'' ≠ a → b'' ≠ c →
      K.Adj a1 b' → K.Adj a1 c' →
      ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
    intro b' b'' c' c'' huniv hbb' hbb'' hcc' hcc'' hb'ne hc'ne
      hb'v hb''v hc'v hc''v hb'a hb'c hb'a1 hb'a2 hb'c' hb'c''
      hc''a hc''b hc''a1 hc''a2 hc''b'' ha2b' ha2b'' ha2c' ha2c''
      ha1b' ha1b'' ha1c' ha1c'' hb''a hb''c ha1_b' ha1_c'
    -- b' has a neighbor in {c', c''}; cannot be c' (triangle a1-b'-c')
    have huniv_b : ({v0, b, a, c, b', b'', a1, a2, c', c''} : Finset (Fin n)) = Finset.univ := by
      rw [← huniv]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    have hb'_split := layer_split huniv_b hvb hva hvc hbb' hbb'' haa1 haa2 hcc' hcc''
      hab.symm hbc hac hb'ne ha12 hc'ne hb'v hb'a hb'c hb'a1 hb'a2 hb'c' hb'c''
      ha1v0 ha2v0 hc'v hc''v
    have hb'_c'' : K.Adj b' c'' := by
      rcases hb'_split.2 with h1 | h2
      · exact False.elim (hno3 a1 b' c' ha1_b' h1 (adj_symm ha1_c'))
      · exact h2
    -- c'' has a neighbor in {a1, a2}; cannot be a1 (4-cycle a1-c'-c-c'')
    have huniv_c : ({v0, c, a, b, c'', c', a1, a2, b', b''} : Finset (Fin n)) = Finset.univ := by
      rw [← huniv]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    have hc''_split := layer_split huniv_c hvc hva hvb hcc'' hcc' haa1 haa2 hbb' hbb''
      hac.symm hbc.symm hab hc'ne.symm ha12 hb'ne hc''v hc''a hc''b hc''a1 hc''a2 hb'c''.symm hc''b''
      ha1v0 ha2v0 hb'v hb''v
    have hc''_a2 : K.Adj c'' a2 := by
      rcases hc''_split.1 with h1 | h2
      · exact False.elim (hno4 a1 c' c c'' ha1_c' (adj_symm hcc') hcc'' (adj_symm (adj_symm h1))
          ha1c' ha1c ha1c'' (K.ne_of_adj hcc').symm hc'ne (K.ne_of_adj hcc''))
      · exact h2
    -- a2 has a neighbor in {b', b''}; cannot be b' (4-cycle b'-a1-a-a2)
    have huniv_a2 : ({v0, a, b, c, a2, a1, b', b'', c', c''} : Finset (Fin n)) = Finset.univ := by
      rw [← huniv]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    have ha2_split := layer_split huniv_a2 hva hvb hvc haa2 haa1 hbb' hbb'' hcc' hcc''
      hab hac hbc ha12.symm hb'ne hc'ne ha2v0 ha2b ha2c ha2b' ha2b'' ha2c' ha2c''
      hb'v hb''v hc'v hc''v
    have ha2_b'' : K.Adj a2 b'' := by
      rcases ha2_split.1 with h1 | h2
      · exact False.elim (hno4 b' a1 a a2 (adj_symm ha1_b') (adj_symm haa1) haa2 h1
          hb'a1 hb'a hb'a2 ha1a ha12 ha2a.symm)
      · exact h2
    -- 8-cycle: v0 - a - a1 - b' - c'' - a2 - b'' - b - v0
    refine mk_cycle8 hva haa1 ha1_b' hb'_c'' hc''_a2 ha2_b'' (adj_symm hbb'') (adj_symm hvb) ?_
    have hbb''_ne : b'' ≠ b := (K.ne_of_adj hbb'').symm
    have hb'b : b' ≠ b := (K.ne_of_adj hbb').symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    exact ⟨⟨hv0a, ha1v0.symm, hb'v.symm, hc''v.symm, ha2v0.symm, hb''v.symm, hv0b⟩,
      ⟨ha1a.symm, hb'a.symm, hc''a.symm, ha2a.symm, hb''a.symm, hab⟩,
      ⟨ha1b', ha1c'', ha12, ha1b'', ha1b⟩,
      ⟨hb'c'', ha2b'.symm, hb'ne, hb'b⟩,
      ⟨hc''a2, hc''b'', hc''b⟩,
      ⟨ha2b'', ha2b⟩,
      hbb''_ne⟩
  -- Apply layer_split to a1 and branch on which of {b1, b2} and {c1, c2} it joins
  have ha1_split := layer_split hS10_univ hva hvb hvc haa1 haa2 hbb1 hbb2 hcc1 hcc2
    hab hac hbc ha12 hb12 hc12 ha1v0 ha1b ha1c ha1b1 ha1b2 ha1c1 ha1c2
    hb1v0 hb2v0 hc1v0 hc2v0
  rcases ha1_split.1 with h_b1 | h_b2 <;> rcases ha1_split.2 with h_c1 | h_c2
  · exact build_pet hS10_univ hbb1 hbb2 hcc1 hcc2 hb12 hc12
      hb1v0 hb2v0 hc1v0 hc2v0 hb1a hb1c ha1b1.symm ha2b1.symm hb1c1 hb1c2
      hc2a hc2b ha1c2.symm ha2c2.symm hb2c2.symm ha2b1 ha2b2 ha2c1 ha2c2
      ha1b1 ha1b2 ha1c1 ha1c2 hb2a hb2c h_b1 h_c1
  · have hu : ({v0, a, b, c, a1, a2, b1, b2, c2, c1} : Finset (Fin n)) = Finset.univ := by
      rw [← hS10_univ]; ext z; simp only [S10, mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    exact build_pet hu hbb1 hbb2 hcc2 hcc1 hb12 hc12.symm
      hb1v0 hb2v0 hc2v0 hc1v0 hb1a hb1c ha1b1.symm ha2b1.symm hb1c2 hb1c1
      hc1a hc1b ha1c1.symm ha2c1.symm hb2c1.symm ha2b1 ha2b2 ha2c2 ha2c1
      ha1b1 ha1b2 ha1c2 ha1c1 hb2a hb2c h_b1 h_c2
  · have hu : ({v0, a, b, c, a1, a2, b2, b1, c1, c2} : Finset (Fin n)) = Finset.univ := by
      rw [← hS10_univ]; ext z; simp only [S10, mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    exact build_pet hu hbb2 hbb1 hcc1 hcc2 hb12.symm hc12
      hb2v0 hb1v0 hc1v0 hc2v0 hb2a hb2c ha1b2.symm ha2b2.symm hb2c1 hb2c2
      hc2a hc2b ha1c2.symm ha2c2.symm hb1c2.symm ha2b2 ha2b1 ha2c1 ha2c2
      ha1b2 ha1b1 ha1c1 ha1c2 hb1a hb1c h_b2 h_c1
  · have hu : ({v0, a, b, c, a1, a2, b2, b1, c2, c1} : Finset (Fin n)) = Finset.univ := by
      rw [← hS10_univ]; ext z; simp only [S10, mem_insert, mem_singleton]; constructor <;> (intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;> (subst z; simp))
    exact build_pet hu hbb2 hbb1 hcc2 hcc1 hb12.symm hc12.symm
      hb2v0 hb1v0 hc2v0 hc1v0 hb2a hb2c ha1b2.symm ha2b2.symm hb2c2 hb2c1
      hc1a hc1b ha1c1.symm ha2c1.symm hb1c1.symm ha2b2 ha2b1 ha2c2 ha2c1
      ha1b2 ha1b1 ha1c2 ha1c1 hb1a hb1c h_b2 h_c2

-- Case 2: C4-free cubic graph on n <= 10 vertices containing a triangle has an 8-cycle.
private lemma case_has_triangle {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hn : n ≤ 10) (hdeg : ∀ v, K.degree v = 3)
    (hno4 : ∀ v0 v1 v2 v3 : Fin n, K.Adj v0 v1 → K.Adj v1 v2 → K.Adj v2 v3 → K.Adj v3 v0 →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → False)
    {x y z : Fin n} (hxy : K.Adj x y) (hyz : K.Adj y z) (hzx : K.Adj z x) :
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  have hxy_ne : x ≠ y := K.ne_of_adj hxy
  have hyz_ne : y ≠ z := K.ne_of_adj hyz
  have hzx_ne : z ≠ x := K.ne_of_adj hzx
  obtain ⟨x', hx'_nb⟩ := exists_one_other_neighbor hdeg hxy (adj_symm hzx) hyz_ne
  obtain ⟨y', hy'_nb⟩ := exists_one_other_neighbor hdeg (adj_symm hxy) hyz hzx_ne.symm
  obtain ⟨z', hz'_nb⟩ := exists_one_other_neighbor hdeg hzx (adj_symm hyz) hxy_ne
  obtain ⟨hxx', hx'y, hx'z⟩ := adj_of_mem_sdiff_single hx'_nb
  obtain ⟨hyy', hy'x, hy'z⟩ := adj_of_mem_sdiff_single hy'_nb
  obtain ⟨hzz', hz'x, hz'y⟩ := adj_of_mem_sdiff_single hz'_nb
  have hx'x : x' ≠ x := (K.ne_of_adj hxx').symm
  have hy'y : y' ≠ y := (K.ne_of_adj hyy').symm
  have hz'z : z' ≠ z := (K.ne_of_adj hzz').symm
  -- x', y', z' are pairwise distinct
  have hx'y' : x' ≠ y' := by
    intro h
    exact hno4 x z y x' (adj_symm hzx) (adj_symm hyz) (h ▸ hyy') (adj_symm hxx')
      hzx_ne.symm hxy_ne hx'x.symm hyz_ne.symm hx'z.symm hx'y.symm
  have hx'z' : x' ≠ z' := by
    intro h
    exact hno4 x y z x' hxy hyz (h ▸ hzz') (adj_symm hxx')
      hxy_ne hzx_ne.symm hx'x.symm hyz_ne hx'y.symm hx'z.symm
  have hy'z' : y' ≠ z' := by
    intro h
    exact hno4 y x z y' (adj_symm hxy) (adj_symm hzx) (h ▸ hzz') (adj_symm hyy')
      hxy_ne.symm hyz_ne hy'y.symm hzx_ne.symm hy'x.symm hy'z.symm
  -- x', y', z' are pairwise non-adjacent
  have hnx'y' : ¬ K.Adj x' y' := fun h =>
    hno4 x y y' x' hxy hyy' (adj_symm h) (adj_symm hxx')
      hxy_ne hy'x.symm hx'x.symm hy'y.symm hx'y.symm hx'y'.symm
  have hnx'z' : ¬ K.Adj x' z' := fun h =>
    hno4 x z z' x' (adj_symm hzx) hzz' (adj_symm h) (adj_symm hxx')
      hzx_ne.symm hz'x.symm hx'x.symm hz'z.symm hx'z.symm hx'z'.symm
  have hny'z' : ¬ K.Adj y' z' := fun h =>
    hno4 y z z' y' hyz hzz' (adj_symm h) (adj_symm hyy')
      hyz_ne hz'y.symm hy'y.symm hz'z.symm hy'z.symm hy'z'.symm
  -- Full neighbor sets of x, y, z
  have hNx : K.neighborFinset x = {y, z, x'} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases h1 : w = y ∨ w = z
      · tauto
      · have : w ∈ K.neighborFinset x \ {y, z} := by simp [hw, h1]
        rw [hx'_nb, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | rfl)
      · exact (K.mem_neighborFinset _ _).mpr hxy
      · exact (K.mem_neighborFinset _ _).mpr (adj_symm hzx)
      · exact (K.mem_neighborFinset _ _).mpr hxx'
  have hNy : K.neighborFinset y = {x, z, y'} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases h1 : w = x ∨ w = z
      · tauto
      · have : w ∈ K.neighborFinset y \ {x, z} := by simp [hw, h1]
        rw [hy'_nb, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | rfl)
      · exact (K.mem_neighborFinset _ _).mpr (adj_symm hxy)
      · exact (K.mem_neighborFinset _ _).mpr hyz
      · exact (K.mem_neighborFinset _ _).mpr hyy'
  have hNz : K.neighborFinset z = {x, y, z'} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases h1 : w = x ∨ w = y
      · tauto
      · have : w ∈ K.neighborFinset z \ {x, y} := by simp [hw, h1]
        rw [hz'_nb, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | rfl)
      · exact (K.mem_neighborFinset _ _).mpr hzx
      · exact (K.mem_neighborFinset _ _).mpr (adj_symm hyz)
      · exact (K.mem_neighborFinset _ _).mpr hzz'
  -- Define T = {x,y,z}, U = {x',y',z'}, TU = T ∪ U, R = univ \ TU
  let T : Finset (Fin n) := {x, y, z}
  let U : Finset (Fin n) := {x', y', z'}
  let TU : Finset (Fin n) := {x, y, z, x', y', z'}
  let R : Finset (Fin n) := Finset.univ \ TU
  have hU_card : U.card = 3 := by
    simp only [U]
    rw [card_insert_of_notMem (by simp [hx'y', hx'z']), card_pair hy'z']
  have hTU_card : TU.card = 6 := by
    have hnd : ([x, y, z, x', y', z'] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨hxy_ne, hzx_ne.symm, hx'x.symm, hy'x.symm, hz'x.symm⟩,
        ⟨hyz_ne, hx'y.symm, hy'y.symm, hz'y.symm⟩,
        ⟨hx'z.symm, hy'z.symm, hz'z.symm⟩,
        ⟨hx'y', hx'z'⟩,
        hy'z'⟩
    have heq : TU = ([x, y, z, x', y', z'] : List (Fin n)).toFinset := by
      simp [TU]
    rw [heq, List.toFinset_card_of_nodup hnd]
    rfl
  have hR_card_le : R.card ≤ 4 := by
    have hcard : R.card + TU.card = Fintype.card (Fin n) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ TU), Finset.card_univ]
      have hle : TU.card ≤ Fintype.card (Fin n) := Finset.card_le_univ TU
      omega
    rw [hTU_card, Fintype.card_fin] at hcard
    omega
  -- Every u ∈ U has exactly 2 neighbors in R
  have hU_in_R : ∀ u ∈ U, (K.neighborFinset u ∩ R).card = 2 := by
    intro u hu
    have hsub : ∀ {t : Fin n}, K.Adj u t → t ∈ T →
        (∀ t' ∈ T, t' ≠ t → ¬ K.Adj u t') → (K.neighborFinset u ∩ R).card = 2 := by
      intro t hut htT hnoT
      have heq : K.neighborFinset u ∩ R = K.neighborFinset u \ {t} := by
        ext w
        simp only [R, mem_inter, mem_sdiff, mem_univ, true_and, mem_singleton, K.mem_neighborFinset]
        constructor
        · rintro ⟨hw, hwTU⟩
          refine ⟨hw, fun hwt => hwTU ?_⟩
          rw [hwt]
          clear * - htT
          simp only [T, TU, mem_insert, mem_singleton] at htT ⊢
          tauto
        · rintro ⟨hw, hwt⟩
          refine ⟨hw, fun hwTU => ?_⟩
          simp only [TU, mem_insert, mem_singleton] at hwTU
          rcases hwTU with h | h | h | h | h | h
          · rw [h] at hw hwt; exact hnoT x (by simp [T]) hwt hw
          · rw [h] at hw hwt; exact hnoT y (by simp [T]) hwt hw
          · rw [h] at hw hwt; exact hnoT z (by simp [T]) hwt hw
          · rw [h] at hw
            simp only [U, mem_insert, mem_singleton] at hu
            rcases hu with hu1 | hu1 | hu1 <;> rw [hu1] at hw
            · exact adj_irrefl hw
            · exact hnx'y' (adj_symm hw)
            · exact hnx'z' (adj_symm hw)
          · rw [h] at hw
            simp only [U, mem_insert, mem_singleton] at hu
            rcases hu with hu1 | hu1 | hu1 <;> rw [hu1] at hw
            · exact hnx'y' hw
            · exact adj_irrefl hw
            · exact hny'z' (adj_symm hw)
          · rw [h] at hw
            simp only [U, mem_insert, mem_singleton] at hu
            rcases hu with hu1 | hu1 | hu1 <;> rw [hu1] at hw
            · exact hnx'z' hw
            · exact hny'z' hw
            · exact adj_irrefl hw
      rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ((K.mem_neighborFinset _ _).mpr hut)),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg u, Finset.card_singleton]
    have hu' := hu
    simp only [U, mem_insert, mem_singleton] at hu'
    rcases hu' with hu1 | hu1 | hu1
    · subst u
      refine hsub (adj_symm hxx') (by simp [T]) ?_
      intro t' ht' hne hadj
      simp only [T, mem_insert, mem_singleton] at ht'
      rcases ht' with h | h | h
      · exact hne h
      · rw [h] at hadj
        have hmem : x' ∈ K.neighborFinset y := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNy] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hx'x h1
        · exact hx'z h1
        · exact hx'y' h1
      · rw [h] at hadj
        have hmem : x' ∈ K.neighborFinset z := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNz] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hx'x h1
        · exact hx'y h1
        · exact hx'z' h1
    · subst u
      refine hsub (adj_symm hyy') (by simp [T]) ?_
      intro t' ht' hne hadj
      simp only [T, mem_insert, mem_singleton] at ht'
      rcases ht' with h | h | h
      · rw [h] at hadj
        have hmem : y' ∈ K.neighborFinset x := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNx] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hy'y h1
        · exact hy'z h1
        · exact hx'y'.symm h1
      · exact hne h
      · rw [h] at hadj
        have hmem : y' ∈ K.neighborFinset z := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNz] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hy'x h1
        · exact hy'y h1
        · exact hy'z' h1
    · subst u
      refine hsub (adj_symm hzz') (by simp [T]) ?_
      intro t' ht' hne hadj
      simp only [T, mem_insert, mem_singleton] at ht'
      rcases ht' with h | h | h
      · rw [h] at hadj
        have hmem : z' ∈ K.neighborFinset x := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNx] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hz'y h1
        · exact hz'z h1
        · exact hx'z'.symm h1
      · rw [h] at hadj
        have hmem : z' ∈ K.neighborFinset y := (K.mem_neighborFinset _ _).mpr (adj_symm hadj)
        rw [hNy] at hmem; simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact hz'x h1
        · exact hz'z h1
        · exact hy'z'.symm h1
      · exact hne h
  -- For every r ∈ R, e(r) + d(r) = 3
  have hR_deg : ∀ r ∈ R, (K.neighborFinset r ∩ U).card + (K.neighborFinset r ∩ R).card = 3 := by
    intro r hr
    have hrTU : r ∉ TU := (mem_sdiff.mp hr).2
    have hdisj : Disjoint (K.neighborFinset r ∩ U) (K.neighborFinset r ∩ R) := by
      rw [Finset.disjoint_left]
      intro w hwU hwR
      have hw1 : w ∈ U := (mem_inter.mp hwU).2
      have hw2 : w ∉ TU := (mem_sdiff.mp (mem_inter.mp hwR).2).2
      clear * - hw1 hw2
      simp only [U, TU, mem_insert, mem_singleton] at hw1 hw2
      tauto
    have hunion : (K.neighborFinset r ∩ U) ∪ (K.neighborFinset r ∩ R) = K.neighborFinset r := by
      ext w
      simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and, K.mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw
        by_cases hwTU : w ∈ TU
        · left
          refine ⟨hw, ?_⟩
          simp only [TU, U, mem_insert, mem_singleton] at hwTU ⊢
          rcases hwTU with h | h | h | h | h | h
          · rw [h] at hw
            have hrx : r ∈ K.neighborFinset x := (K.mem_neighborFinset _ _).mpr (adj_symm hw)
            rw [hNx] at hrx; clear * - hrx hrTU; simp only [TU, mem_insert, mem_singleton] at hrx hrTU; tauto
          · rw [h] at hw
            have hry : r ∈ K.neighborFinset y := (K.mem_neighborFinset _ _).mpr (adj_symm hw)
            rw [hNy] at hry; clear * - hry hrTU; simp only [TU, mem_insert, mem_singleton] at hry hrTU; tauto
          · rw [h] at hw
            have hrz : r ∈ K.neighborFinset z := (K.mem_neighborFinset _ _).mpr (adj_symm hw)
            rw [hNz] at hrz; clear * - hrz hrTU; simp only [TU, mem_insert, mem_singleton] at hrz hrTU; tauto
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · exact Or.inr ⟨hw, hwTU⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg r]
  -- Double counting: sum_{r in R} e(r) = 6
  have hsum_e : ∑ r ∈ R, (K.neighborFinset r ∩ U).card = 6 := by
    have h1 : ∀ r, (K.neighborFinset r ∩ U).card = ∑ u ∈ U, if K.Adj r u then 1 else 0 := by
      intro r
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [K.mem_neighborFinset, and_comm]
    have h2 : ∀ u, (K.neighborFinset u ∩ R).card = ∑ r ∈ R, if K.Adj r u then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext r
      simp [K.mem_neighborFinset, and_comm, K.adj_comm]
    calc ∑ r ∈ R, (K.neighborFinset r ∩ U).card
        = ∑ r ∈ R, ∑ u ∈ U, if K.Adj r u then 1 else 0 := Finset.sum_congr rfl fun r _ => h1 r
      _ = ∑ u ∈ U, ∑ r ∈ R, if K.Adj r u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, (K.neighborFinset u ∩ R).card := Finset.sum_congr rfl fun u _ => (h2 u).symm
      _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl fun u hu => hU_in_R u hu
      _ = 6 := by rw [Finset.sum_const, hU_card]; rfl
  -- Sum of internal degrees: sum_{r in R} d(r) + 6 = 3 * R.card
  have hsum_d : ∑ r ∈ R, (K.neighborFinset r ∩ R).card + 6 = 3 * R.card := by
    have := Finset.sum_congr (s₁ := R) (s₂ := R) rfl fun r hr => hR_deg r hr
    rw [Finset.sum_add_distrib, hsum_e, Finset.sum_const, smul_eq_mul] at this
    omega
  -- Eliminate |R| <= 3
  have hR_card : R.card = 4 := by
    have heven := sum_internal_deg_even K R
    by_cases h2 : R.card = 2
    · obtain ⟨r1, r2, hr12, hReq⟩ := Finset.card_eq_two.mp h2
      have hsd0 : ∑ r ∈ R, (K.neighborFinset r ∩ R).card = 0 := by omega
      have hr1R : r1 ∈ R := by rw [hReq]; simp
      have hr2R : r2 ∈ R := by rw [hReq]; simp
      have hd1 : (K.neighborFinset r1 ∩ R).card = 0 :=
        Nat.eq_zero_of_le_zero (hsd0 ▸ Finset.single_le_sum (f := fun r => (K.neighborFinset r ∩ R).card) (fun _ _ => Nat.zero_le _) hr1R)
      have hd2 : (K.neighborFinset r2 ∩ R).card = 0 :=
        Nat.eq_zero_of_le_zero (hsd0 ▸ Finset.single_le_sum (f := fun r => (K.neighborFinset r ∩ R).card) (fun _ _ => Nat.zero_le _) hr2R)
      have he1 : (K.neighborFinset r1 ∩ U).card = 3 := by have := hR_deg r1 hr1R; omega
      have he2 : (K.neighborFinset r2 ∩ U).card = 3 := by have := hR_deg r2 hr2R; omega
      have hU1 : K.neighborFinset r1 ∩ U = U :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hU2 : K.neighborFinset r2 ∩ U = U :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hr1x' : K.Adj r1 x' := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hU1.symm ▸ (by simp [U] : x' ∈ U))).1
      have hr1y' : K.Adj r1 y' := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hU1.symm ▸ (by simp [U] : y' ∈ U))).1
      have hr2x' : K.Adj r2 x' := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hU2.symm ▸ (by simp [U] : x' ∈ U))).1
      have hr2y' : K.Adj r2 y' := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hU2.symm ▸ (by simp [U] : y' ∈ U))).1
      have hr1TU : r1 ∉ TU := (mem_sdiff.mp hr1R).2
      have hr2TU : r2 ∉ TU := (mem_sdiff.mp hr2R).2
      have hr1x'_ne : r1 ≠ x' := fun h => hr1TU (by subst h; simp [TU])
      have hr1y'_ne : r1 ≠ y' := fun h => hr1TU (by subst h; simp [TU])
      have hr2x'_ne : r2 ≠ x' := fun h => hr2TU (by subst h; simp [TU])
      have hr2y'_ne : r2 ≠ y' := fun h => hr2TU (by subst h; simp [TU])
      exact False.elim (hno4 x' r1 y' r2 (adj_symm hr1x') hr1y' (adj_symm hr2y') hr2x'
        hr1x'_ne.symm hx'y' hr2x'_ne.symm hr1y'_ne hr12 hr2y'_ne.symm)
    · rcases heven with ⟨m, hm⟩
      omega
  have hsum_d6 : ∑ r ∈ R, (K.neighborFinset r ∩ R).card = 6 := by omega
  -- Prove max internal degree in R is <= 2
  have hd_le2 : ∀ r ∈ R, (K.neighborFinset r ∩ R).card ≤ 2 := by
    intro u hu
    by_contra hgt
    have hdu3 : (K.neighborFinset u ∩ R).card = 3 := by have := hR_deg u hu; omega
    have heu0 : (K.neighborFinset u ∩ U).card = 0 := by have := hR_deg u hu; omega
    have hsubR : K.neighborFinset u ∩ R ⊆ R.erase u := by
      intro w hw
      rw [mem_erase]
      exact ⟨(K.ne_of_adj ((K.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)).symm, (mem_inter.mp hw).2⟩
    have herase_card : (R.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu, hR_card]
    have hNuR : K.neighborFinset u ∩ R = R.erase u :=
      Finset.eq_of_subset_of_card_le hsubR (by omega)
    obtain ⟨v1, v2, v3, hv12, hv13, hv23, hRerase⟩ := Finset.card_eq_three.mp herase_card
    have hv1m : v1 ∈ R.erase u := by rw [hRerase]; simp
    have hv2m : v2 ∈ R.erase u := by rw [hRerase]; simp
    have hv3m : v3 ∈ R.erase u := by rw [hRerase]; simp
    have hv1u : v1 ≠ u := (mem_erase.mp hv1m).1
    have hv2u : v2 ≠ u := (mem_erase.mp hv2m).1
    have hv3u : v3 ≠ u := (mem_erase.mp hv3m).1
    have hv1R : v1 ∈ R := (mem_erase.mp hv1m).2
    have hv2R : v2 ∈ R := (mem_erase.mp hv2m).2
    have hv3R : v3 ∈ R := (mem_erase.mp hv3m).2
    have huv1 : K.Adj u v1 := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hNuR.symm ▸ hv1m)).1
    have huv2 : K.Adj u v2 := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hNuR.symm ▸ hv2m)).1
    have huv3 : K.Adj u v3 := (K.mem_neighborFinset _ _).mp (mem_inter.mp (hNuR.symm ▸ hv3m)).1
    have hdv1 : 1 ≤ (K.neighborFinset v1 ∩ R).card :=
      Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr (adj_symm huv1), hu⟩⟩
    have hdv2 : 1 ≤ (K.neighborFinset v2 ∩ R).card :=
      Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr (adj_symm huv2), hu⟩⟩
    have hdv3 : 1 ≤ (K.neighborFinset v3 ∩ R).card :=
      Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr (adj_symm huv3), hu⟩⟩
    have hev1_le : (K.neighborFinset v1 ∩ U).card ≤ 2 := by have := hR_deg v1 hv1R; omega
    have hev2_le : (K.neighborFinset v2 ∩ U).card ≤ 2 := by have := hR_deg v2 hv2R; omega
    have hev3_le : (K.neighborFinset v3 ∩ U).card ≤ 2 := by have := hR_deg v3 hv3R; omega
    have hR_split : R = insert u (R.erase u) := (Finset.insert_erase hu).symm
    have hsum_e_eq : (K.neighborFinset u ∩ U).card + (K.neighborFinset v1 ∩ U).card +
        (K.neighborFinset v2 ∩ U).card + (K.neighborFinset v3 ∩ U).card = 6 := by
      have htmp := hsum_e
      rw [hR_split, Finset.sum_insert (Finset.notMem_erase u R), hRerase] at htmp
      rw [Finset.sum_insert (by simp [hv12, hv13]), Finset.sum_pair hv23] at htmp
      omega
    have hev1 : (K.neighborFinset v1 ∩ U).card = 2 := by omega
    have hev2 : (K.neighborFinset v2 ∩ U).card = 2 := by omega
    -- Intersect two 2-element subsets of 3-element set U
    have hcap_ne : ((K.neighborFinset v1 ∩ U) ∩ (K.neighborFinset v2 ∩ U)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (K.neighborFinset v1 ∩ U) (K.neighborFinset v2 ∩ U) :=
        Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hsub : (K.neighborFinset v1 ∩ U) ∪ (K.neighborFinset v2 ∩ U) ⊆ U :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hev1, hev2, hU_card] at hle
      omega
    obtain ⟨w, hw⟩ := hcap_ne
    have hwv1 : K.Adj v1 w := (K.mem_neighborFinset _ _).mp (mem_inter.mp (mem_inter.mp hw).1).1
    have hwv2 : K.Adj v2 w := (K.mem_neighborFinset _ _).mp (mem_inter.mp (mem_inter.mp hw).2).1
    have hwU : w ∈ U := (mem_inter.mp (mem_inter.mp hw).1).2
    have hnotR : ∀ r ∈ R, r ≠ w := by
      intro r hr heq
      subst r
      have h1 : w ∉ TU := (mem_sdiff.mp hr).2
      clear * - hwU h1; simp only [U, TU, mem_insert, mem_singleton] at hwU h1; tauto
    exact hno4 u v1 w v2 huv1 hwv1 (adj_symm hwv2) (adj_symm huv2)
      hv1u.symm (hnotR u hu) hv2u.symm (hnotR v1 hv1R) hv12 (hnotR v2 hv2R).symm
  -- Find r2 ∈ R with internal degree 2
  have hex_r2 : ∃ r2 ∈ R, (K.neighborFinset r2 ∩ R).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ r ∈ R, (K.neighborFinset r ∩ R).card ≤ 1 := by
      intro r hr
      have h2 := hd_le2 r hr
      have hne := hall r hr
      omega
    have hsum_le : ∑ r ∈ R, (K.neighborFinset r ∩ R).card ≤ ∑ _r ∈ R, 1 :=
      Finset.sum_le_sum hle1
    rw [hsum_d6, Finset.sum_const, smul_eq_mul, mul_one, hR_card] at hsum_le
    omega
  obtain ⟨r2, hr2R, hdr2⟩ := hex_r2
  obtain ⟨r1, r3, hr13, hr2_nb⟩ := Finset.card_eq_two.mp hdr2
  have hr1m : r1 ∈ K.neighborFinset r2 ∩ R := by rw [hr2_nb]; simp
  have hr3m : r3 ∈ K.neighborFinset r2 ∩ R := by rw [hr2_nb]; simp
  have hr1R : r1 ∈ R := (mem_inter.mp hr1m).2
  have hr3R : r3 ∈ R := (mem_inter.mp hr3m).2
  have hr2r1 : K.Adj r2 r1 := (K.mem_neighborFinset _ _).mp (mem_inter.mp hr1m).1
  have hr2r3 : K.Adj r2 r3 := (K.mem_neighborFinset _ _).mp (mem_inter.mp hr3m).1
  have hr1r2 : r1 ≠ r2 := (K.ne_of_adj hr2r1).symm
  have hr3r2 : r3 ≠ r2 := (K.ne_of_adj hr2r3).symm
  -- Both r1 and r3 have at least one neighbor in U
  have her1 : (K.neighborFinset r1 ∩ U).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hR_deg r1 hr1R
    have h2 := hd_le2 r1 hr1R
    omega
  have her3 : (K.neighborFinset r3 ∩ U).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := hR_deg r3 hr3R
    have h2 := hd_le2 r3 hr3R
    omega
  obtain ⟨u, hu⟩ := her1
  obtain ⟨w, hw⟩ := her3
  have hr1u : K.Adj r1 u := (K.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
  have huU : u ∈ U := (mem_inter.mp hu).2
  have hr3w : K.Adj r3 w := (K.mem_neighborFinset _ _).mp (mem_inter.mp hw).1
  have hwU : w ∈ U := (mem_inter.mp hw).2
  -- Helper: R is disjoint from TU
  have hdisj_R_TU : ∀ r ∈ R, ∀ t ∈ TU, r ≠ t := by
    intro r hr t ht heq
    subst heq
    exact (mem_sdiff.mp hr).2 ht
  -- u ≠ w (else 4-cycle u - r1 - r2 - r3 - u)
  have huw : u ≠ w := by
    intro heq
    subst heq
    have huTU : u ∈ TU := by clear * - huU; simp only [U, TU, mem_insert, mem_singleton] at huU ⊢; tauto
    exact hno4 u r1 r2 r3 (adj_symm hr1u) (adj_symm hr2r1) hr2r3 hr3w
      (hdisj_R_TU r1 hr1R u huTU).symm (hdisj_R_TU r2 hr2R u huTU).symm
      (hdisj_R_TU r3 hr3R u huTU).symm hr1r2 hr13 hr3r2.symm
  -- Build the 8-cycle: a - b - c - w - r3 - r2 - r1 - u - a
  have close8 : ∀ {a b c : Fin n},
      a ∈ TU → b ∈ TU → c ∈ TU → u ∈ TU → w ∈ TU →
      K.Adj a b → K.Adj b c → K.Adj c w → K.Adj u a →
      a ≠ b → a ≠ c → b ≠ c →
      a ≠ u → a ≠ w → b ≠ u → b ≠ w → c ≠ u → c ≠ w →
      ∃ (k : ℕ) (v : Fin n) (wk : K.Walk v v), 2 ≤ k ∧ wk.IsCycle ∧ wk.length = 2 ^ k := by
    intro a b c haT hbT hcT huT hwT hab hbc hcw hua
      hab_n hac_n hbc_n hau haw hbu hbw hcu hcw_n
    refine mk_cycle8 hab hbc hcw (adj_symm hr3w) (adj_symm hr2r3) hr2r1 hr1u hua ?_
    have hr1a := hdisj_R_TU r1 hr1R a haT
    have hr1b := hdisj_R_TU r1 hr1R b hbT
    have hr1c := hdisj_R_TU r1 hr1R c hcT
    have hr1u_n := hdisj_R_TU r1 hr1R u huT
    have hr1w_n := hdisj_R_TU r1 hr1R w hwT
    have hr2a := hdisj_R_TU r2 hr2R a haT
    have hr2b := hdisj_R_TU r2 hr2R b hbT
    have hr2c := hdisj_R_TU r2 hr2R c hcT
    have hr2u_n := hdisj_R_TU r2 hr2R u huT
    have hr2w_n := hdisj_R_TU r2 hr2R w hwT
    have hr3a := hdisj_R_TU r3 hr3R a haT
    have hr3b := hdisj_R_TU r3 hr3R b hbT
    have hr3c := hdisj_R_TU r3 hr3R c hcT
    have hr3u_n := hdisj_R_TU r3 hr3R u huT
    have hr3w_n := hdisj_R_TU r3 hr3R w hwT
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    exact ⟨⟨hab_n, hac_n, haw, hr3a.symm, hr2a.symm, hr1a.symm, hau⟩,
      ⟨hbc_n, hbw, hr3b.symm, hr2b.symm, hr1b.symm, hbu⟩,
      ⟨hcw_n, hr3c.symm, hr2c.symm, hr1c.symm, hcu⟩,
      ⟨hr3w_n.symm, hr2w_n.symm, hr1w_n.symm, huw.symm⟩,
      ⟨hr3r2, hr13.symm, hr3u_n⟩,
      ⟨hr1r2.symm, hr2u_n⟩,
      hr1u_n⟩
  have hxT : x ∈ TU := by simp [TU]
  have hyT : y ∈ TU := by simp [TU]
  have hzT : z ∈ TU := by simp [TU]
  have hx'T : x' ∈ TU := by simp [TU]
  have hy'T : y' ∈ TU := by simp [TU]
  have hz'T : z' ∈ TU := by simp [TU]
  simp only [U, mem_insert, mem_singleton] at huU hwU
  rcases huU with hu1 | hu1 | hu1 <;> rcases hwU with hw1 | hw1 | hw1 <;> (subst u; subst w)
  · exact False.elim (huw rfl)
  · exact close8 hxT hzT hyT hx'T hy'T (adj_symm hzx) (adj_symm hyz) hyy' (adj_symm hxx')
      hzx_ne.symm hxy_ne hyz_ne.symm hx'x.symm hy'x.symm hx'z.symm hy'z.symm hx'y.symm hy'y.symm
  · exact close8 hxT hyT hzT hx'T hz'T hxy hyz hzz' (adj_symm hxx')
      hxy_ne hzx_ne.symm hyz_ne hx'x.symm hz'x.symm hx'y.symm hz'y.symm hx'z.symm hz'z.symm
  · exact close8 hyT hzT hxT hy'T hx'T hyz hzx hxx' (adj_symm hyy')
      hyz_ne hxy_ne.symm hzx_ne hy'y.symm hx'y.symm hy'z.symm hx'z.symm hy'x.symm hx'x.symm
  · exact False.elim (huw rfl)
  · exact close8 hyT hxT hzT hy'T hz'T (adj_symm hxy) (adj_symm hzx) hzz' (adj_symm hyy')
      hxy_ne.symm hyz_ne hzx_ne.symm hy'y.symm hz'y.symm hy'x.symm hz'x.symm hy'z.symm hz'z.symm
  · exact close8 hzT hyT hxT hz'T hx'T (adj_symm hyz) (adj_symm hxy) hxx' (adj_symm hzz')
      hyz_ne.symm hzx_ne hxy_ne.symm hz'z.symm hx'z.symm hz'y.symm hx'y.symm hz'x.symm hx'x.symm
  · exact close8 hzT hxT hyT hz'T hy'T hzx hxy hyy' (adj_symm hzz')
      hzx_ne hyz_ne.symm hxy_ne hz'z.symm hy'z.symm hz'x.symm hy'x.symm hz'y.symm hy'y.symm
  · exact False.elim (huw rfl)

lemma cubic_le_ten_has_c4_or_c8 (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (hn : n ≤ 10) (hne : Nonempty (Fin n)) (hdeg : ∀ v, K.degree v = 3) :
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  by_cases h4 : ∃ v0 v1 v2 v3 : Fin n, K.Adj v0 v1 ∧ K.Adj v1 v2 ∧ K.Adj v2 v3 ∧ K.Adj v3 v0 ∧
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3
  · rcases h4 with ⟨v0, v1, v2, v3, h01, h12, h23, h30, h1, h2, h3, h4, h5, h6⟩
    exact mk_cycle4 h01 h12 h23 h30 h1 h2 h3 h4 h5 h6
  · have hno4 : ∀ v0 v1 v2 v3 : Fin n, K.Adj v0 v1 → K.Adj v1 v2 → K.Adj v2 v3 → K.Adj v3 v0 →
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → False := by
      intro v0 v1 v2 v3 a b c d e f g h i j
      exact h4 ⟨v0, v1, v2, v3, a, b, c, d, e, f, g, h, i, j⟩
    by_cases h3 : ∃ x y z : Fin n, K.Adj x y ∧ K.Adj y z ∧ K.Adj z x
    · rcases h3 with ⟨x, y, z, hxy, hyz, hzx⟩
      exact case_has_triangle K hn hdeg hno4 hxy hyz hzx
    · have hno3 : ∀ a b c : Fin n, K.Adj a b → K.Adj b c → ¬ K.Adj c a := by
        intro a b c hab hbc hca
        exact h3 ⟨a, b, c, hab, hbc, hca⟩
      exact case_triangle_free K hn hne hdeg hno4 hno3

end OMA.Sol_Erdos64_H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2.H1 := by
  intro n K _ hn hne hdeg _
  exact OMA.Sol_Erdos64_H1.cubic_le_ten_has_c4_or_c8 n K hn hne hdeg
