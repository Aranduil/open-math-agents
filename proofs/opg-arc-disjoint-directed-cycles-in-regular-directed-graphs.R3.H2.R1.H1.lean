import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H2_R1

-- Step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R3.H2.R1.H1:
-- hypothesis H1 of reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R3.H2.R1
-- Credit: @PythonProgrammer77
-- Uses Hall vertex splitting (as in R3 by @Deldor14) and reverse-complement splicing
-- (as in R2.H2.R3.H2.R1 by @kumagi), together with a local no-bare-vertex theorem for
-- k <= 4 under the Hall obstruction and sink/source short-cycle bounds for Eulerian
-- oriented digraphs on 9 and 10 vertices.

namespace SmallReciprocal

open Finset Function OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical
noncomputable section

/-! ## Section 1: Packing, degrees, and Eulerian cycle peeling -/

private def Pack {V : Type} (G : Digraph V) (t : ℕ) : Prop :=
  ∃ (len : Fin t → ℕ) (cyc : ∀ j, Fin (len j) → V),
    (∀ j, IsDirectedCycle G (cyc j)) ∧
    ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

private def outDeg {V : Type} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (univ.filter fun w => G.Adj v w).card

private def inDeg {V : Type} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (univ.filter fun w => G.Adj w v).card

private def arcCount {V : Type} [Fintype V] (G : Digraph V) : ℕ :=
  (univ.filter fun p : V × V => G.Adj p.1 p.2).card

private def Eulerian {V : Type} [Fintype V] (G : Digraph V) : Prop :=
  ∀ v : V, outDeg G v = inDeg G v

private def Oriented {V : Type} (G : Digraph V) : Prop :=
  ∀ x y : V, G.Adj x y → ¬ G.Adj y x

private def HasRect {V : Type} (G : Digraph V) (k : ℕ) (v : V) : Prop :=
  ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
    k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b

private lemma pack_zero {V : Type} (G : Digraph V) : Pack G 0 :=
  ⟨fun _ => 0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

private lemma pack_mono {V : Type} {G H : Digraph V} {t : ℕ}
    (hsub : ∀ x y, G.Adj x y → H.Adj x y) (hp : Pack G t) : Pack H t := by
  obtain ⟨len, cyc, hc, hd⟩ := hp
  exact ⟨len, cyc, fun j => ⟨(hc j).1, (hc j).2.1, fun i => hsub _ _ ((hc j).2.2 i)⟩, hd⟩

private lemma pack_le {V : Type} {G : Digraph V} {s t : ℕ} (hst : s ≤ t) (hp : Pack G t) :
    Pack G s := by
  obtain ⟨len, cyc, hc, hd⟩ := hp
  refine ⟨fun j => len (Fin.castLE hst j), fun j => cyc (Fin.castLE hst j),
    fun j => hc (Fin.castLE hst j), fun i j hij => hd _ _ ?_⟩
  intro heq
  exact hij (Fin.ext (by simpa using congrArg Fin.val heq))

private lemma pack_add {V : Type} {G₁ G₂ G : Digraph V} {s t : ℕ}
    (h1 : ∀ x y, G₁.Adj x y → G.Adj x y)
    (h2 : ∀ x y, G₂.Adj x y → G.Adj x y)
    (hdisj : ∀ x y, G₁.Adj x y → ¬ G₂.Adj x y)
    (p1 : Pack G₁ s) (p2 : Pack G₂ t) : Pack G (s + t) := by
  obtain ⟨l1, c1, hc1, hd1⟩ := p1
  obtain ⟨l2, c2, hc2, hd2⟩ := p2
  let e : Fin s ⊕ Fin t ≃ Fin (s + t) := finSumFinEquiv
  let comb : Fin (s + t) → Σ m : ℕ, Fin m → V := fun k =>
    match e.symm k with
    | Sum.inl i => ⟨l1 i, c1 i⟩
    | Sum.inr j => ⟨l2 j, c2 j⟩
  refine ⟨fun k => (comb k).1, fun k => (comb k).2, ?_, ?_⟩
  · intro k
    dsimp only [comb]
    cases e.symm k with
    | inl i => exact ⟨(hc1 i).1, (hc1 i).2.1, fun r => h1 _ _ ((hc1 i).2.2 r)⟩
    | inr j => exact ⟨(hc2 j).1, (hc2 j).2.1, fun r => h2 _ _ ((hc2 j).2.2 r)⟩
  · intro a b hab
    dsimp only [comb]
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    cases ha : e.symm a with
    | inl i =>
      cases hb : e.symm b with
      | inl i' =>
        exact hd1 i i' (fun h => hne (by rw [ha, hb, h]))
      | inr j =>
        apply Set.disjoint_left.mpr
        rintro p ⟨r, rfl⟩ ⟨r', hr'⟩
        have h1' : G₁.Adj (c1 i r) (c1 i (finRotate (l1 i) r)) := (hc1 i).2.2 r
        have h2' : G₂.Adj (c1 i r) (c1 i (finRotate (l1 i) r)) := by
          have h1eq : c2 j r' = c1 i r := congrArg Prod.fst hr'
          have h2eq : c2 j (finRotate (l2 j) r') = c1 i (finRotate (l1 i) r) := congrArg Prod.snd hr'
          have := (hc2 j).2.2 r'
          rwa [h1eq, h2eq] at this
        exact hdisj _ _ h1' h2'
    | inr j =>
      cases hb : e.symm b with
      | inl i =>
        apply Set.disjoint_left.mpr
        rintro p ⟨r', rfl⟩ ⟨r, hr⟩
        have h2' : G₂.Adj (c2 j r') (c2 j (finRotate (l2 j) r')) := (hc2 j).2.2 r'
        have h1' : G₁.Adj (c2 j r') (c2 j (finRotate (l2 j) r')) := by
          have h1eq : c1 i r = c2 j r' := congrArg Prod.fst hr
          have h2eq : c1 i (finRotate (l1 i) r) = c2 j (finRotate (l2 j) r') := congrArg Prod.snd hr
          have := (hc1 i).2.2 r
          rwa [h1eq, h2eq] at this
        exact hdisj _ _ h1' h2'
      | inr j' =>
        exact hd2 j j' (fun h => hne (by rw [ha, hb, h]))

private lemma pack_one_of_cycle {V : Type} {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : Pack G 1 :=
  ⟨fun _ => m, fun _ => c, fun _ => hc, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

private lemma arcCount_eq_sum_outDeg {V : Type} [Fintype V] (G : Digraph V) :
    arcCount G = ∑ v : V, outDeg G v := by
  unfold arcCount outDeg
  rw [← card_sigma]
  refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    exact hp
  · intro p _ q _ h
    cases p; cases q
    simp only [Sigma.mk.injEq] at h
    exact Prod.ext h.1 (eq_of_heq h.2)
  · intro s hs
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hs
    exact ⟨(s.1, s.2), by simp [hs], rfl⟩

private lemma arcCount_eq_sum_inDeg {V : Type} [Fintype V] (G : Digraph V) :
    arcCount G = ∑ v : V, inDeg G v := by
  unfold arcCount inDeg
  rw [← card_sigma]
  refine card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    exact hp
  · intro p _ q _ h
    cases p; cases q
    simp only [Sigma.mk.injEq] at h
    exact Prod.ext (eq_of_heq h.2) h.1
  · intro s hs
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hs
    exact ⟨(s.2, s.1), by simp [hs], rfl⟩

private lemma extractCycle {V : Type} [Fintype V] {G : Digraph V}
    (loop : ∀ x, ¬ G.Adj x x) (R : V → V → Prop)
    (sub : ∀ x y, R x y → G.Adj x y)
    (start : ∃ x y, R x y) (step : ∀ x y, R x y → ∃ z, R y z) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R p.1 p.2 := by
  let S := {x : V // ∃ y, R x y}
  have next : ∀ x : S, ∃ y : S, R x.val y.val := by
    intro x
    obtain ⟨y, h⟩ := x.property
    exact ⟨⟨y, step _ _ h⟩, h⟩
  choose f hf using next
  obtain ⟨x, hx⟩ := start
  let a : S := ⟨x, hx⟩
  have rep : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases h.lt_or_gt with l | l
    · exact ⟨i, j, l, e⟩
    · exact ⟨j, i, l, e.symm⟩
  obtain ⟨i, j, l, e⟩ := rep
  let b := f^[i] a
  have per : IsPeriodicPt f (j - i) b := by
    change f^[j - i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply, Nat.sub_add_cancel l.le, e]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra h
    have fix : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have z := hf b
    rw [fix] at z
    exact loop _ (sub _ _ z)
  let c : Fin m → V := fun t => (f^[t.val] b).val
  have edges : ∀ t, R (c t) (c (finRotate m t)) := by
    intro t
    have : NeZero m := ⟨by omega⟩
    have rot : (finRotate m t).val = (t.val + 1) % m := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one']
      exact Nat.add_mod_mod _ _ _
    change R (f^[t.val] b).val (f^[(finRotate m t).val] b).val
    rw [rot, show f^[(t.val + 1) % m] b = f^[t.val + 1] b from iterate_mod_minimalPeriod_eq,
      iterate_succ_apply']
    exact hf _
  refine ⟨m, c, ⟨two, ?_, fun t => sub _ _ (edges t)⟩, ?_⟩
  · intro s t eq
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp (Subtype.ext eq))
  · rintro p ⟨t, rfl⟩
    exact edges t

private lemma cycle_len_le_card {V : Type} [Fintype V] {G : Digraph V} {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : m ≤ Fintype.card V := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc.2.1

private lemma eulerian_cycle {V : Type} [Fintype V] (G : Digraph V)
    (loop : ∀ v, ¬ G.Adj v v) (heul : Eulerian G) (hpos : 0 < arcCount G) :
    ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c := by
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
  have hxy' : G.Adj x y := (mem_filter.mp hxy).2
  obtain ⟨m, c, hc, _⟩ := extractCycle loop G.Adj (fun _ _ h => h) ⟨x, y, hxy'⟩ (by
    intro u v huv
    have hin : 0 < inDeg G v := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv⟩⟩
    have hout : 0 < outDeg G v := by rwa [heul v]
    obtain ⟨z, hz⟩ := card_pos.mp hout
    exact ⟨z, (mem_filter.mp hz).2⟩)
  exact ⟨m, c, hc⟩

private def delCycle {V : Type} (G : Digraph V) {m : ℕ} (c : Fin m → V) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ (x, y) ∉ arcSet c⟩

private lemma delCycle_outDeg {V : Type} [Fintype V] (G : Digraph V) {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) (v : V) :
    outDeg (delCycle G c) v + (if v ∈ Set.range c then 1 else 0) = outDeg G v := by
  unfold outDeg
  by_cases hv : v ∈ Set.range c
  · rw [if_pos hv]
    obtain ⟨i, rfl⟩ := hv
    have hmem : c (finRotate m i) ∈ univ.filter (fun w => G.Adj (c i) w) :=
      mem_filter.mpr ⟨mem_univ _, hc.2.2 i⟩
    have hset : (univ.filter fun w => (delCycle G c).Adj (c i) w) =
        (univ.filter fun w => G.Adj (c i) w).erase (c (finRotate m i)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      dsimp only [delCycle]
      constructor
      · rintro ⟨hw, hnot⟩
        refine ⟨?_, hw⟩
        intro heq
        exact hnot ⟨i, by simp [heq]⟩
      · rintro ⟨hne, hw⟩
        refine ⟨hw, ?_⟩
        rintro ⟨j, hj⟩
        have hci : c j = c i := congrArg Prod.fst hj
        have hji : j = i := hc.2.1 hci
        subst hji
        exact hne (congrArg Prod.snd hj).symm
    rw [hset, card_erase_add_one hmem]
  · rw [if_neg hv, add_zero]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [delCycle]
    simp only [and_iff_left_iff_imp]
    intro _ ⟨i, hi⟩
    exact hv ⟨i, congrArg Prod.fst hi⟩

private lemma delCycle_inDeg {V : Type} [Fintype V] (G : Digraph V) {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) (v : V) :
    inDeg (delCycle G c) v + (if v ∈ Set.range c then 1 else 0) = inDeg G v := by
  unfold inDeg
  by_cases hv : v ∈ Set.range c
  · rw [if_pos hv]
    obtain ⟨i, rfl⟩ := hv
    let prev := (finRotate m).symm i
    have hrot : finRotate m prev = i := (finRotate m).apply_symm_apply i
    have hmem : c prev ∈ univ.filter (fun w => G.Adj w (c i)) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [hrot] using hc.2.2 prev
    have hset : (univ.filter fun w => (delCycle G c).Adj w (c i)) =
        (univ.filter fun w => G.Adj w (c i)).erase (c prev) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      dsimp only [delCycle]
      constructor
      · rintro ⟨hw, hnot⟩
        refine ⟨?_, hw⟩
        intro heq
        exact hnot ⟨prev, by simp [heq, hrot]⟩
      · rintro ⟨hne, hw⟩
        refine ⟨hw, ?_⟩
        rintro ⟨j, hj⟩
        have hci : c (finRotate m j) = c i := congrArg Prod.snd hj
        have hji : finRotate m j = i := hc.2.1 hci
        have hjp : j = prev := by
          apply (finRotate m).injective
          rw [hji, hrot]
        subst hjp
        exact hne (congrArg Prod.fst hj).symm
    rw [hset, card_erase_add_one hmem]
  · rw [if_neg hv, add_zero]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [delCycle]
    simp only [and_iff_left_iff_imp]
    intro _ ⟨i, hi⟩
    exact hv ⟨finRotate m i, congrArg Prod.snd hi⟩

private lemma delCycle_eulerian {V : Type} [Fintype V] (G : Digraph V) {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) (heul : Eulerian G) : Eulerian (delCycle G c) := by
  intro v
  have ho := delCycle_outDeg G hc v
  have hi := delCycle_inDeg G hc v
  have he := heul v
  omega

private lemma delCycle_arcCount {V : Type} [Fintype V] (G : Digraph V) {m : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) : arcCount (delCycle G c) + m = arcCount G := by
  rw [arcCount_eq_sum_outDeg, arcCount_eq_sum_outDeg]
  have hsum : ∑ v : V, (if v ∈ Set.range c then (1 : ℕ) else 0) = m := by
    rw [sum_boole, Nat.cast_id]
    have hset : (univ.filter fun v : V => v ∈ Set.range c) = univ.image c := by
      ext v
      simp [Set.mem_range]
    rw [hset, card_image_of_injective _ hc.2.1, card_univ, Fintype.card_fin]
  calc ∑ v : V, outDeg (delCycle G c) v + m
      = ∑ v : V, outDeg (delCycle G c) v + ∑ v : V, (if v ∈ Set.range c then 1 else 0) := by rw [hsum]
    _ = ∑ v : V, (outDeg (delCycle G c) v + (if v ∈ Set.range c then 1 else 0)) := (sum_add_distrib).symm
    _ = ∑ v : V, outDeg G v := sum_congr rfl fun v _ => delCycle_outDeg G hc v

private lemma pack_of_delCycle {V : Type} {G : Digraph V} {m t : ℕ} {c : Fin m → V}
    (hc : IsDirectedCycle G c) (hp : Pack (delCycle G c) t) : Pack G (t + 1) := by
  let C : Digraph V := ⟨fun x y => (x, y) ∈ arcSet c⟩
  have hcC : IsDirectedCycle C c := ⟨hc.1, hc.2.1, fun i => ⟨i, rfl⟩⟩
  refine pack_add (G₁ := delCycle G c) (G₂ := C) (fun _ _ h => h.1) ?_ (fun _ _ h => h.2) hp
    (pack_one_of_cycle hcC)
  rintro x y ⟨i, hi⟩
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  dsimp only at h1 h2
  rw [← h1, ← h2]
  exact hc.2.2 i

private lemma eulerian_pack_by_arcs {V : Type} [Fintype V] :
    ∀ (q : ℕ) (G : Digraph V), (∀ v, ¬ G.Adj v v) → Eulerian G →
      q * Fintype.card V < arcCount G + Fintype.card V → Pack G q
  | 0, G, _, _, _ => pack_zero G
  | q + 1, G, loop, heul, hbound => by
    have hpos : 0 < arcCount G := by
      have : (q + 1) * Fintype.card V = q * Fintype.card V + Fintype.card V := by ring
      omega
    obtain ⟨m, c, hc⟩ := eulerian_cycle G loop heul hpos
    have hm : m ≤ Fintype.card V := cycle_len_le_card hc
    have harc := delCycle_arcCount G hc
    have hq : q * Fintype.card V < arcCount (delCycle G c) + Fintype.card V := by
      have : (q + 1) * Fintype.card V = q * Fintype.card V + Fintype.card V := by ring
      omega
    exact pack_of_delCycle hc
      (eulerian_pack_by_arcs q (delCycle G c) (fun v h => loop v h.1)
        (delCycle_eulerian G hc heul) hq)

/-! ## Section 2: Symmetric 2-cycles and reverse-complement splicing -/

private def symDigraph {V : Type} (G : Digraph V) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ G.Adj y x⟩

private def oriDigraph {V : Type} (G : Digraph V) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ ¬ G.Adj y x⟩

private def symDeg {V : Type} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  outDeg (symDigraph G) v

private lemma symDigraph_eulerian {V : Type} [Fintype V] (G : Digraph V) :
    Eulerian (symDigraph G) := by
  intro v
  unfold outDeg inDeg
  congr 1; ext w
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

private lemma oriDigraph_oriented {V : Type} (G : Digraph V) : Oriented (oriDigraph G) :=
  fun _ _ h1 h2 => h1.2 h2.1

private lemma outDeg_split {V : Type} [Fintype V] (G : Digraph V) (v : V) :
    symDeg G v + outDeg (oriDigraph G) v = outDeg G v := by
  let S1 := univ.filter fun w => (symDigraph G).Adj v w
  let S2 := univ.filter fun w => (oriDigraph G).Adj v w
  have hd : Disjoint S1 S2 := by
    rw [disjoint_filter]; intro w _ h1 h2; exact h2.2 h1.2
  have hu : S1 ∪ S2 = univ.filter fun w => G.Adj v w := by
    ext w
    simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and]
    dsimp only [symDigraph, oriDigraph]
    tauto
  change S1.card + S2.card = (univ.filter fun w => G.Adj v w).card
  rw [← card_union_of_disjoint hd, hu]

private lemma inDeg_split {V : Type} [Fintype V] (G : Digraph V) (v : V) :
    inDeg (symDigraph G) v + inDeg (oriDigraph G) v = inDeg G v := by
  let S1 := univ.filter fun w => (symDigraph G).Adj w v
  let S2 := univ.filter fun w => (oriDigraph G).Adj w v
  have hd : Disjoint S1 S2 := by
    rw [disjoint_filter]; intro w _ h1 h2; exact h2.2 h1.2
  have hu : S1 ∪ S2 = univ.filter fun w => G.Adj w v := by
    ext w
    simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and]
    dsimp only [symDigraph, oriDigraph]
    tauto
  change S1.card + S2.card = (univ.filter fun w => G.Adj w v).card
  rw [← card_union_of_disjoint hd, hu]

private lemma oriDigraph_eulerian {V : Type} [Fintype V] (G : Digraph V) (heul : Eulerian G) :
    Eulerian (oriDigraph G) := by
  intro v
  have h1 := outDeg_split G v
  have h2 := inDeg_split G v
  have h3 := symDigraph_eulerian G v
  have h4 := heul v
  unfold symDeg at h1
  omega

private lemma arcCount_split {V : Type} [Fintype V] (G : Digraph V) :
    arcCount (symDigraph G) + arcCount (oriDigraph G) = arcCount G := by
  rw [arcCount_eq_sum_outDeg, arcCount_eq_sum_outDeg, arcCount_eq_sum_outDeg, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => outDeg_split G v

private noncomputable def symPairs {V : Type} [Fintype V] (G : Digraph V) : Finset (V × V) :=
  let e := Fintype.equivFin V
  univ.filter fun p : V × V => e p.1 < e p.2 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1

private lemma two_mul_symPairs_eq_symArcs {V : Type} [Fintype V] (G : Digraph V)
    (loop : ∀ v, ¬ G.Adj v v) :
    2 * (symPairs G).card = arcCount (symDigraph G) := by
  let e := Fintype.equivFin V
  let A := univ.filter fun p : V × V => e p.1 < e p.2 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
  let B := univ.filter fun p : V × V => e p.2 < e p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 p.1
  have hAB : Disjoint A B := by
    rw [disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1.1 h2.1
  have hcard : A.card = B.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.2, hp.2.1⟩
    · intro p _ q _ h
      cases p; cases q
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      simp only [A, B, mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), ⟨hp.1, hp.2.2, hp.2.1⟩, rfl⟩
  have hunion : A ∪ B = univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ G.Adj p.2 p.1 := by
    ext ⟨x, y⟩
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : x ≠ y := fun heq => loop x (heq ▸ h.1)
      have hne' : e x ≠ e y := fun heq => hne (e.injective heq)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have htot : (A ∪ B).card = arcCount (symDigraph G) := by
    rw [hunion]; unfold arcCount; congr 1; ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and]; rfl
  rw [card_union_of_disjoint hAB, ← hcard] at htot
  change 2 * A.card = arcCount (symDigraph G)
  omega

private lemma pack_symDigraph {V : Type} [Fintype V] (G : Digraph V) :
    Pack (symDigraph G) (symPairs G).card := by
  let e := Fintype.equivFin V
  let S := symPairs G
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun _ => 2, fun j => fun i => if i.val = 0 then (eqv j).val.1 else (eqv j).val.2, ?_, ?_⟩
  · intro j
    have hj := mem_filter.mp (eqv j).property
    have hlt : e (eqv j).val.1 < e (eqv j).val.2 := hj.2.1
    have hne : (eqv j).val.1 ≠ (eqv j).val.2 := fun h => ne_of_lt hlt (congrArg e h)
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · exact (hne hab).elim
      · exact (hne hab.symm).elim
    · intro i
      fin_cases i
      · exact ⟨hj.2.2.1, hj.2.2.2⟩
      · exact ⟨hj.2.2.2, hj.2.2.1⟩
  · intro j1 j2 hj
    apply Set.disjoint_left.mpr
    rintro p ⟨i1, rfl⟩ ⟨i2, hi2⟩
    have h1 := mem_filter.mp (eqv j1).property
    have h2 := mem_filter.mp (eqv j2).property
    have hneq : (eqv j1).val ≠ (eqv j2).val := fun h => hj (eqv.injective (Subtype.ext h))
    have hr0 : finRotate 2 0 = 1 := by decide
    have hr1 : finRotate 2 1 = 0 := by decide
    fin_cases i1 <;> fin_cases i2 <;> simp [hr0, hr1] at hi2
    · exact hj hi2.symm
    · have hl1 := h1.2.1
      have hl2 := h2.2.1
      have hfst : (eqv j2).val.2 = (eqv j1).val.1 := congrArg Prod.fst hi2
      have hsnd : (eqv j2).val.1 = (eqv j1).val.2 := congrArg Prod.snd hi2
      rw [← hfst, ← hsnd] at hl1
      exact lt_asymm hl1 hl2
    · have hl1 := h1.2.1
      have hl2 := h2.2.1
      have hfst : (eqv j2).val.1 = (eqv j1).val.2 := congrArg Prod.fst hi2
      have hsnd : (eqv j2).val.2 = (eqv j1).val.1 := congrArg Prod.snd hi2
      rw [hfst, hsnd] at hl2
      exact lt_asymm hl1 hl2
    · exact hneq (Prod.ext hi2.2.symm hi2.1.symm)

private def delPair {V : Type} (D : Digraph V) (u v : V) : Digraph V :=
  ⟨fun x y => D.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)⟩

private lemma splice_remove_pair {V : Type} [Fintype V] (D : Digraph V)
    (loop : ∀ x, ¬ D.Adj x x) (u v : V) (huv : u ≠ v) {q : ℕ}
    (hp : Pack D (q + 1)) : Pack (delPair D u v) q := by
  obtain ⟨len, cyc, hc, hdisj⟩ := hp
  let usesUV (j : Fin (q + 1)) : Prop := (u, v) ∈ arcSet (cyc j)
  let usesVU (j : Fin (q + 1)) : Prop := (v, u) ∈ arcSet (cyc j)
  by_cases hboth : ∃ j1 j2 : Fin (q + 1), j1 ≠ j2 ∧ usesUV j1 ∧ usesVU j2
  · obtain ⟨j1, j2, hj12, h1, h2⟩ := hboth
    have h1_no_vu : ¬ usesVU j1 := fun h =>
      Set.disjoint_left.mp (hdisj j1 j2 hj12) h h2
    have h2_no_uv : ¬ usesUV j2 := fun h =>
      Set.disjoint_left.mp (hdisj j1 j2 hj12) h1 h
    have uniq_uv : ∀ j, usesUV j → j = j1 := by
      intro j hj
      by_contra hne
      exact Set.disjoint_left.mp (hdisj j j1 hne) hj h1
    have uniq_vu : ∀ j, usesVU j → j = j2 := by
      intro j hj
      by_contra hne
      exact Set.disjoint_left.mp (hdisj j j2 hne) hj h2
    let R (x y : V) : Prop :=
      ((x, y) ∈ arcSet (cyc j1) ∨ (x, y) ∈ arcSet (cyc j2)) ∧
        ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)
    have hsubR : ∀ x y, R x y → (delPair D u v).Adj x y := by
      rintro x y ⟨hmem, hnuv, hnvu⟩
      refine ⟨?_, hnuv, hnvu⟩
      rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h1eq : cyc j1 i = x := congrArg Prod.fst hi
        have h2eq : cyc j1 (finRotate (len j1) i) = y := congrArg Prod.snd hi
        rw [← h1eq, ← h2eq]
        exact (hc j1).2.2 i
      · have h1eq : cyc j2 i = x := congrArg Prod.fst hi
        have h2eq : cyc j2 (finRotate (len j2) i) = y := congrArg Prod.snd hi
        rw [← h1eq, ← h2eq]
        exact (hc j2).2.2 i
    have hfrom_v : ∃ w, R v w := by
      obtain ⟨i, hi⟩ := h1
      have hvi : cyc j1 (finRotate (len j1) i) = v := congrArg Prod.snd hi
      let i' := finRotate (len j1) i
      refine ⟨cyc j1 (finRotate (len j1) i'), Or.inl ⟨i', Prod.ext hvi rfl⟩, ?_, ?_⟩
      · intro h; exact huv h.1.symm
      · rintro ⟨_, hwu⟩
        exact h1_no_vu ⟨i', Prod.ext hvi hwu⟩
    have hfrom_u : ∃ w, R u w := by
      obtain ⟨i, hi⟩ := h2
      have hui : cyc j2 (finRotate (len j2) i) = u := congrArg Prod.snd hi
      let i' := finRotate (len j2) i
      refine ⟨cyc j2 (finRotate (len j2) i'), Or.inr ⟨i', Prod.ext hui rfl⟩, ?_, ?_⟩
      · rintro ⟨_, hwv⟩
        exact h2_no_uv ⟨i', Prod.ext hui hwv⟩
      · intro h; exact huv h.1
    have hstepR : ∀ x y, R x y → ∃ z, R y z := by
      rintro x y ⟨hmem, _, _⟩
      by_cases hyu : y = u
      · subst hyu; exact hfrom_u
      by_cases hyv : y = v
      · subst hyv; exact hfrom_v
      rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
      · have hyi : cyc j1 (finRotate (len j1) i) = y := congrArg Prod.snd hi
        let i' := finRotate (len j1) i
        exact ⟨cyc j1 (finRotate (len j1) i'), Or.inl ⟨i', Prod.ext hyi rfl⟩,
          fun h => hyu h.1, fun h => hyv h.1⟩
      · have hyi : cyc j2 (finRotate (len j2) i) = y := congrArg Prod.snd hi
        let i' := finRotate (len j2) i
        exact ⟨cyc j2 (finRotate (len j2) i'), Or.inr ⟨i', Prod.ext hyi rfl⟩,
          fun h => hyu h.1, fun h => hyv h.1⟩
    obtain ⟨m_new, c_new, hc_new, hR_new⟩ :=
      extractCycle (G := delPair D u v) (fun x h => loop x h.1) R hsubR ⟨v, hfrom_v⟩ hstepR
    let rest : Finset (Fin (q + 1)) := (univ.erase j1).erase j2
    have hrest_card : rest.card = q - 1 := by
      have hj2_mem : j2 ∈ univ.erase j1 := mem_erase.mpr ⟨hj12.symm, mem_univ _⟩
      rw [card_erase_of_mem hj2_mem, card_erase_of_mem (mem_univ j1), card_univ, Fintype.card_fin]
      omega
    have hq_pos : 1 ≤ q := by
      have hcard : 2 ≤ Fintype.card (Fin (q + 1)) := by
        have hpair : ({j1, j2} : Finset (Fin (q + 1))).card ≤ Fintype.card (Fin (q + 1)) :=
          card_le_univ _
        rw [card_pair hj12] at hpair
        exact hpair
      rw [Fintype.card_fin] at hcard
      omega
    let eqv : Fin (q - 1) ≃ rest :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
    have hpack_rest : Pack (delPair D u v) (q - 1) := by
      refine ⟨fun k => len (eqv k).val, fun k => cyc (eqv k).val, ?_, ?_⟩
      · intro k
        have hk := (eqv k).property
        have hne1 : (eqv k).val ≠ j1 := (mem_erase.mp (mem_erase.mp hk).2).1
        have hne2 : (eqv k).val ≠ j2 := (mem_erase.mp hk).1
        refine ⟨(hc _).1, (hc _).2.1, fun i => ⟨(hc _).2.2 i, ?_, ?_⟩⟩
        · intro heq
          have : usesUV (eqv k).val := ⟨i, Prod.ext heq.1 heq.2⟩
          exact hne1 (uniq_uv _ this)
        · intro heq
          have : usesVU (eqv k).val := ⟨i, Prod.ext heq.1 heq.2⟩
          exact hne2 (uniq_vu _ this)
      · intro a b hab
        exact hdisj _ _ (fun h => hab (eqv.injective (Subtype.ext h)))
    -- Combine rest (q - 1 cycles) with c_new (1 cycle) into q cycles
    let Drest : Digraph V := ⟨fun x y => (delPair D u v).Adj x y ∧ (x, y) ∉ arcSet c_new⟩
    have hrest_in : Pack Drest (q - 1) := by
      refine ⟨fun k => len (eqv k).val, fun k => cyc (eqv k).val, ?_, ?_⟩
      · intro k
        have hk := (eqv k).property
        have hne1 : (eqv k).val ≠ j1 := (mem_erase.mp (mem_erase.mp hk).2).1
        have hne2 : (eqv k).val ≠ j2 := (mem_erase.mp hk).1
        refine ⟨(hc _).1, (hc _).2.1, fun i => ⟨⟨(hc _).2.2 i, ?_, ?_⟩, ?_⟩⟩
        · intro heq; exact hne1 (uniq_uv _ ⟨i, Prod.ext heq.1 heq.2⟩)
        · intro heq; exact hne2 (uniq_vu _ ⟨i, Prod.ext heq.1 heq.2⟩)
        · intro hmem
          rcases (hR_new _ hmem).1 with h1' | h2'
          · exact Set.disjoint_left.mp (hdisj _ j1 hne1) ⟨i, rfl⟩ h1'
          · exact Set.disjoint_left.mp (hdisj _ j2 hne2) ⟨i, rfl⟩ h2'
      · intro a b hab
        exact hdisj _ _ (fun h => hab (eqv.injective (Subtype.ext h)))
    have hqeq : q - 1 + 1 = q := by omega
    rw [← hqeq]
    exact pack_of_delCycle hc_new hrest_in
  · -- At most one cycle uses either (u, v) or (v, u)
    have hex_drop : ∃ j0 : Fin (q + 1), ∀ j, j ≠ j0 → ¬ usesUV j ∧ ¬ usesVU j := by
      by_cases h1 : ∃ j1, usesUV j1
      · obtain ⟨j1, hj1⟩ := h1
        refine ⟨j1, fun j hne => ⟨?_, ?_⟩⟩
        · intro hj; exact Set.disjoint_left.mp (hdisj j j1 hne) hj hj1
        · intro hj; exact hboth ⟨j1, j, hne.symm, hj1, hj⟩
      · by_cases h2 : ∃ j2, usesVU j2
        · obtain ⟨j2, hj2⟩ := h2
          refine ⟨j2, fun j hne => ⟨?_, ?_⟩⟩
          · intro hj; exact h1 ⟨j, hj⟩
          · intro hj; exact Set.disjoint_left.mp (hdisj j j2 hne) hj hj2
        · exact ⟨0, fun j _ => ⟨fun hj => h1 ⟨j, hj⟩, fun hj => h2 ⟨j, hj⟩⟩⟩
    obtain ⟨j0, hj0⟩ := hex_drop
    refine ⟨fun i => len (j0.succAbove i), fun i => cyc (j0.succAbove i), ?_, ?_⟩
    · intro i
      have hne : j0.succAbove i ≠ j0 := Fin.succAbove_ne j0 i
      have hno := hj0 _ hne
      refine ⟨(hc _).1, (hc _).2.1, fun r => ⟨(hc _).2.2 r, ?_, ?_⟩⟩
      · intro heq; exact hno.1 ⟨r, Prod.ext heq.1 heq.2⟩
      · intro heq; exact hno.2 ⟨r, Prod.ext heq.1 heq.2⟩
    · intro a b hab
      exact hdisj _ _ (fun h => hab (Fin.succAbove_right_injective h))

private lemma splice_to_ori {V : Type} [Fintype V] :
    ∀ (r : ℕ) (D : Digraph V), (∀ x, ¬ D.Adj x x) → (symPairs D).card = r →
      ∀ q : ℕ, Pack D q → Pack (oriDigraph D) (q - r)
  | 0, D, loop, hr, q, hp => by
    rw [Nat.sub_zero]
    refine pack_mono (fun x y hxy => ⟨hxy, ?_⟩) hp
    intro hyx
    have h0 := two_mul_symPairs_eq_symArcs D loop
    rw [hr, mul_zero] at h0
    have hpos : 0 < arcCount (symDigraph D) :=
      card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy, hyx⟩⟩
    omega
  | r + 1, D, loop, hr, q, hp => by
    by_cases hq : q = 0
    · subst hq; simpa using pack_zero (oriDigraph D)
    obtain ⟨⟨u, v⟩, huv_mem⟩ := card_pos.mp (show 0 < (symPairs D).card by omega)
    have huv_prop := (mem_filter.mp huv_mem).2
    have huv_ne : u ≠ v := fun h => ne_of_lt huv_prop.1 (congrArg _ h)
    let D' := delPair D u v
    have hloop' : ∀ x, ¬ D'.Adj x x := fun x h => loop x h.1
    have hsym' : symPairs D' = (symPairs D).erase (u, v) := by
      ext ⟨x, y⟩
      simp only [symPairs, D', delPair, mem_erase, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hlt, ⟨h1, hnuv, _⟩, ⟨h2, _, _⟩⟩
        exact ⟨fun heq => hnuv ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩, hlt, h1, h2⟩
      · rintro ⟨hne, hlt, h1, h2⟩
        refine ⟨hlt, ⟨h1, ?_, ?_⟩, ⟨h2, ?_, ?_⟩⟩
        · rintro ⟨rfl, rfl⟩; exact hne rfl
        · rintro ⟨rfl, rfl⟩; exact lt_asymm hlt huv_prop.1
        · rintro ⟨rfl, rfl⟩; exact lt_asymm hlt huv_prop.1
        · rintro ⟨rfl, rfl⟩; exact hne rfl
    have hr' : (symPairs D').card = r := by
      rw [hsym', card_erase_of_mem huv_mem, hr]; omega
    have hori' : ∀ x y, (oriDigraph D').Adj x y → (oriDigraph D).Adj x y := by
      rintro x y ⟨⟨hxy, hnuv, hnvu⟩, hnot⟩
      refine ⟨hxy, fun hyx => hnot ⟨hyx, ?_, ?_⟩⟩
      · rintro ⟨rfl, rfl⟩; exact hnvu ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact hnuv ⟨rfl, rfl⟩
    have hp' : Pack D' (q - 1) := by
      have hq1 : q - 1 + 1 = q := by omega
      exact splice_remove_pair D loop u v huv_ne (hq1.symm ▸ hp)
    have ih := splice_to_ori r D' hloop' hr' (q - 1) hp'
    have hsub : q - (r + 1) = q - 1 - r := by omega
    rw [hsub]
    exact pack_mono hori' ih

private lemma pack_of_dense {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = k) (hi : ∀ v, inDeg G v = k)
    (hk : k < Fintype.card V) (hdense : Fintype.card V ≤ 2 * k)
    (hrec : ∀ (D : Digraph V), (∀ v, ¬ D.Adj v v) →
      (∀ v, outDeg D v = Fintype.card V - 1 - k) →
      (∀ v, inDeg D v = Fintype.card V - 1 - k) →
      Pack D ((Fintype.card V - 1 - k + 1).choose 2)) :
    Pack G ((k + 1).choose 2) := by
  let n := Fintype.card V
  let d := n - 1 - k
  let D : Digraph V := ⟨fun x y => x ≠ y ∧ ¬ G.Adj y x⟩
  have hD_loop : ∀ v, ¬ D.Adj v v := fun v h => h.1 rfl
  have hD_out : ∀ v, outDeg D v = d := by
    intro v
    have h1 : (univ.filter fun w => D.Adj v w) ∪ (univ.filter fun w => G.Adj w v) = univ.erase v := by
      ext w
      simp only [D, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro (⟨hvw, _⟩ | hgw)
        · exact hvw.symm
        · intro heq; rw [heq] at hgw; exact loop v hgw
      · intro hne
        by_cases h : G.Adj w v
        · exact Or.inr h
        · exact Or.inl ⟨hne.symm, h⟩
    have hdisj : Disjoint (univ.filter fun w => D.Adj v w) (univ.filter fun w => G.Adj w v) := by
      rw [disjoint_filter]; intro w _ h1 h2; exact h1.2 h2
    have hcard := congrArg Finset.card h1
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ v), card_univ] at hcard
    have hiv : (univ.filter fun w => G.Adj w v).card = k := hi v
    have hnv : Fintype.card V = n := rfl
    have hdv : d = n - 1 - k := rfl
    have hDcard : outDeg D v = (univ.filter fun w => D.Adj v w).card := by
      unfold outDeg; congr 1; ext w; simp
    omega
  have hD_in : ∀ v, inDeg D v = d := by
    intro v
    have h1 : (univ.filter fun w => D.Adj w v) ∪ (univ.filter fun w => G.Adj v w) = univ.erase v := by
      ext w
      simp only [D, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro (⟨hwv, _⟩ | hgw)
        · exact hwv
        · intro heq; rw [heq] at hgw; exact loop v hgw
      · intro hne
        by_cases h : G.Adj v w
        · exact Or.inr h
        · exact Or.inl ⟨hne, h⟩
    have hdisj : Disjoint (univ.filter fun w => D.Adj w v) (univ.filter fun w => G.Adj v w) := by
      rw [disjoint_filter]; intro w _ h1 h2; exact h1.2 h2
    have hcard := congrArg Finset.card h1
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ v), card_univ] at hcard
    have hov : (univ.filter fun w => G.Adj v w).card = k := ho v
    have hnv : Fintype.card V = n := rfl
    have hdv : d = n - 1 - k := rfl
    have hDcard : inDeg D v = (univ.filter fun w => D.Adj w v).card := by
      unfold inDeg; congr 1; ext w; simp
    omega
  have hori_eq : ∀ x y, (oriDigraph D).Adj x y ↔ (oriDigraph G).Adj x y := by
    intro x y
    simp only [oriDigraph, D]
    constructor
    · rintro ⟨⟨hxy, hng⟩, hnot⟩
      by_cases h : G.Adj x y
      · exact ⟨h, hng⟩
      · exact (hnot ⟨hxy.symm, h⟩).elim
    · rintro ⟨hxy, hnyx⟩
      have hne : x ≠ y := fun h => loop x (h ▸ hxy)
      exact ⟨⟨hne, hnyx⟩, fun h => h.2 hxy⟩
  have hG_arcs : arcCount G = n * k := by
    rw [arcCount_eq_sum_outDeg]; simp [ho, n]
  have hD_arcs : arcCount D = n * d := by
    rw [arcCount_eq_sum_outDeg]; simp [hD_out, n]
  have hori_arcs : arcCount (oriDigraph D) = arcCount (oriDigraph G) := by
    unfold arcCount; congr 1; ext ⟨x, y⟩; simp [hori_eq]
  have hG_sp := arcCount_split G
  have hD_sp := arcCount_split D
  have ht := two_mul_symPairs_eq_symArcs G loop
  have hr := two_mul_symPairs_eq_symArcs D hD_loop
  let t := (symPairs G).card
  let r := (symPairs D).card
  have hpack_D : Pack D ((d + 1).choose 2) := hrec D hD_loop hD_out hD_in
  have hpack_oriD : Pack (oriDigraph D) ((d + 1).choose 2 - r) :=
    splice_to_ori r D hD_loop rfl ((d + 1).choose 2) hpack_D
  have hpack_oriG : Pack (oriDigraph G) ((d + 1).choose 2 - r) :=
    pack_mono (fun x y h => (hori_eq x y).mp h) hpack_oriD
  have hpack_symG : Pack (symDigraph G) t := pack_symDigraph G
  have hpack_tot : Pack G (t + ((d + 1).choose 2 - r)) :=
    pack_add (G₁ := symDigraph G) (G₂ := oriDigraph G)
      (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
      hpack_symG hpack_oriG
  have hchoose_k : 2 * (k + 1).choose 2 = k * (k + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hchoose_d : 2 * (d + 1).choose 2 = d * (d + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (d + 1) d]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have hdiff : 2 * t + n * d = 2 * r + n * k := by omega
  have hkd : n = k + d + 1 := by omega
  have hident : t + (d + 1).choose 2 = r + (k + 1).choose 2 := by
    have hmul : 2 * t + d * (d + 1) = 2 * r + k * (k + 1) := by
      have : n * k - n * d = k * (k + 1) - d * (d + 1) := by
        have hdk : d ≤ k := by omega
        zify [hdk, Nat.mul_le_mul_left n hdk, show d * (d + 1) ≤ k * (k + 1) by nlinarith]
        have : (n : ℤ) = k + d + 1 := by exact_mod_cast hkd
        nlinarith
      have hle1 : n * d ≤ n * k := Nat.mul_le_mul_left n (by omega)
      have hle2 : d * (d + 1) ≤ k * (k + 1) := by nlinarith
      omega
    omega
  exact pack_le (by omega) hpack_tot

/-! ## Section 3: Hall vertex splitting (as in R3) -/

private lemma liftPacking {V : Type} [Fintype V] {G : Digraph V} (v : V) (M : V → V → Prop)
    (loop : ∀ x, ¬ G.Adj x x)
    (legs : ∀ x y, M x y → G.Adj x v ∧ G.Adj v y)
    (row : ∀ x y z, M x y → M x z → y = z)
    (col : ∀ x y z, M x z → M y z → x = y)
    (D : Digraph {x : V // x ≠ v})
    (expand : ∀ a b, D.Adj a b → G.Adj a.val b.val ∨ M a.val b.val)
    {t : ℕ} (hp : Pack D t) : Pack G t := by
  obtain ⟨len, cyc, ok, dis⟩ := hp
  let W := {x : V // x ≠ v}
  let E := fun (a b : W) (x y : V) =>
    (x = a.val ∧ y = b.val ∧ G.Adj x y) ∨
    (M a.val b.val ∧ ((x = a.val ∧ y = v) ∨ (x = v ∧ y = b.val)))
  have unique : ∀ (a b c d : W) x y, E a b x y → E c d x y → a = c ∧ b = d := by
    intro a b c d x y h g
    by_cases xv : x = v
    · subst x
      simp only [E, Ne.symm a.property, Ne.symm c.property, false_and,
        false_or, true_and] at h g
      obtain ⟨ma, rfl⟩ := h
      obtain ⟨mc, eq⟩ := g
      have e : b = d := Subtype.ext eq
      subst d
      exact ⟨Subtype.ext (col _ _ _ ma mc), rfl⟩
    by_cases yv : y = v
    · subst y
      simp only [E, Ne.symm b.property, Ne.symm d.property, false_and, and_false,
        false_or, and_true, xv, or_false] at h g
      obtain ⟨ma, rfl⟩ := h
      obtain ⟨mc, eq⟩ := g
      have e : a = c := Subtype.ext eq
      subst c
      exact ⟨rfl, Subtype.ext (row _ _ _ ma mc)⟩
    simp only [E, xv, yv, false_and, and_false, or_false] at h g
    exact ⟨Subtype.ext (h.1.symm.trans g.1), Subtype.ext (h.2.1.symm.trans g.2.1)⟩
  let R := fun (j : Fin t) (x y : V) =>
    ∃ a b : W, (a, b) ∈ arcSet (cyc j) ∧ E a b x y
  have one : ∀ j, ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c ∧
      ∀ p ∈ arcSet c, R j p.1 p.2 := by
    intro j
    have beginAt : ∀ i : Fin (len j), ∃ z, R j (cyc j i).val z := by
      intro i
      let k := finRotate (len j) i
      rcases expand _ _ ((ok j).2.2 i) with e | e
      · exact ⟨_, _, _, ⟨i, rfl⟩, Or.inl ⟨rfl, rfl, e⟩⟩
      · exact ⟨v, cyc j i, cyc j k, ⟨i, rfl⟩, Or.inr ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩
    apply extractCycle loop (R j)
    · rintro x y ⟨a, b, _, h⟩
      rcases h with h | ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h.2.2
      · exact (legs _ _ m).1
      · exact (legs _ _ m).2
    · have h := (ok j).1
      exact ⟨_, beginAt ⟨0, by omega⟩⟩
    · rintro x y ⟨a, b, ab, h⟩
      have endAt : ∃ z, R j b.val z := by
        obtain ⟨i, hi⟩ := ab
        have eq : cyc j (finRotate (len j) i) = b := congrArg Prod.snd hi
        rw [← eq]
        exact beginAt _
      rcases h with h | ⟨m, l | l⟩
      · exact h.2.1.symm ▸ endAt
      · rw [l.2]
        exact ⟨b.val, a, b, ab, Or.inr ⟨m, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact l.2.symm ▸ endAt
  choose l c hc using one
  refine ⟨l, c, fun j => (hc j).1, ?_⟩
  intro i j ij
  apply Set.disjoint_left.mpr
  intro p pi pj
  obtain ⟨a, b, ab, h⟩ := (hc i).2 p pi
  obtain ⟨d, e, de, g⟩ := (hc j).2 p pj
  obtain ⟨rfl, rfl⟩ := unique _ _ _ _ _ _ h g
  exact Set.disjoint_left.mp (dis i j ij) ab de

private lemma replaceDegree {V : Type} [Fintype V] (v : V) (P Q : V → Prop)
    (legal : ∀ y, Q y → y ≠ v ∧ ¬ P y)
    (existsQ : P v ↔ ∃ y, Q y) (uniq : ∀ y z, Q y → Q z → y = z) :
    (univ.filter fun y : {x : V // x ≠ v} => P y.val ∨ Q y.val).card =
      (univ.filter P).card := by
  refine card_bij (fun y _ => if Q y.val then v else y.val) ?_ ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    split
    · exact existsQ.mpr ⟨_, by assumption⟩
    · exact ((mem_filter.mp hy).2).resolve_right (by assumption)
  · intro y _ z _ eq
    apply Subtype.ext
    split at eq <;> split at eq
    · exact uniq _ _ (by assumption) (by assumption)
    · exact (z.property eq.symm).elim
    · exact (y.property eq).elim
    · exact eq
  · intro y hy
    have py := (mem_filter.mp hy).2
    by_cases h : y = v
    · subst y
      obtain ⟨z, hz⟩ := existsQ.mp py
      exact ⟨⟨z, (legal _ hz).1⟩, mem_filter.mpr ⟨mem_univ _, Or.inr hz⟩, if_pos hz⟩
    · have hq : ¬ Q y := fun q => (legal y q).2 py
      exact ⟨⟨y, h⟩, mem_filter.mpr ⟨mem_univ _, Or.inl py⟩, if_neg hq⟩

private lemma pairing {V : Type} [Fintype V] {G : Digraph V} (v : V) (k : ℕ)
    (ho : outDeg G v = k) (hi : inDeg G v = k) (noRect : ¬ HasRect G k v) :
    ∃ M : V → V → Prop,
      (∀ a b, M a b → G.Adj a v ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b) ∧
      (∀ a, G.Adj a v → ∃ b, M a b) ∧ (∀ b, G.Adj v b → ∃ a, M a b) ∧
      (∀ x y z, M x y → M x z → y = z) ∧ (∀ x y z, M x z → M y z → x = y) := by
  let I := univ.filter fun w => G.Adj w v
  let O := univ.filter fun w => G.Adj v w
  let T := fun a : I => O.filter fun b => a.val ≠ b ∧ ¬ G.Adj a.val b
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion T).card := by
    intro S
    by_contra bad
    have sub : S.biUnion T ⊆ O := by
      intro b hb
      obtain ⟨a, _, t⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp t).1
    apply noRect
    refine ⟨S.image Subtype.val, O \ S.biUnion T, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp x.property).2
    · intro b hb
      exact (mem_filter.mp (mem_sdiff.mp hb).1).2
    · rw [card_image_of_injective _ Subtype.val_injective, card_sdiff_of_subset sub]
      have h : O.card = k := ho
      omega
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨ob, nb⟩ := mem_sdiff.mp hb
      by_contra! h
      exact nb (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨ob, h⟩⟩)
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have onto : univ.image f = O := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp (hf x)).1
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      exact le_of_eq (ho.trans hi.symm)
  refine ⟨fun a b => ∃ x : I, x.val = a ∧ f x = b, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨x, rfl, rfl⟩
    obtain ⟨o, other⟩ := mem_filter.mp (hf x)
    exact ⟨(mem_filter.mp x.property).2, (mem_filter.mp o).2, other⟩
  · intro a ha
    let x : I := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    exact ⟨f x, x, rfl, rfl⟩
  · intro b hb
    have mem : b ∈ O := mem_filter.mpr ⟨mem_univ _, hb⟩
    rw [← onto] at mem
    obtain ⟨a, _, rfl⟩ := mem_image.mp mem
    exact ⟨a.val, a, rfl, rfl⟩
  · rintro x y z ⟨a, rfl, rfl⟩ ⟨b, e, rfl⟩
    exact congrArg f (Subtype.ext e.symm)
  · rintro x y z ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    exact congrArg Subtype.val (inj e.symm)

private lemma vertex_split {V : Type} [Fintype V] (G : Digraph V) (k : ℕ) (_hk : 0 < k)
    (loop : ∀ x, ¬ G.Adj x x) (ho : ∀ x, outDeg G x = k) (hi : ∀ x, inDeg G x = k)
    (v : V) (hno : ¬ HasRect G k v) {t : ℕ}
    (hsub : ∀ (D : Digraph {x : V // x ≠ v}),
      (∀ a, ¬ D.Adj a a) → (∀ a, outDeg D a = k) → (∀ a, inDeg D a = k) → Pack D t) :
    Pack G t := by
  obtain ⟨M, legal, fromIn, toOut, row, col⟩ := pairing v k (ho v) (hi v) hno
  let W := {x : V // x ≠ v}
  let D : Digraph W := ⟨fun a b => G.Adj a.val b.val ∨ M a.val b.val⟩
  have dl : ∀ a, ¬ D.Adj a a := fun a h =>
    Or.elim h (loop _) (fun m => (legal _ _ m).2.2.1 rfl)
  have outD : ∀ a, outDeg D a = k := by
    intro a
    unfold outDeg; dsimp only [D]
    convert (replaceDegree v (G.Adj a.val) (M a.val)
      (fun y m => ⟨fun e => loop v (e ▸ (legal _ _ m).2.1), (legal _ _ m).2.2.2⟩)
      ⟨fromIn _, fun ⟨_, m⟩ => (legal _ _ m).1⟩ (row _)).trans (ho a.val)
  have inD : ∀ b, inDeg D b = k := by
    intro b
    unfold inDeg; dsimp only [D]
    convert (replaceDegree v (fun a => G.Adj a b.val) (fun a => M a b.val)
      (fun x m => ⟨fun e => loop v (e ▸ (legal _ _ m).1), (legal _ _ m).2.2.2⟩)
      ⟨toOut _, fun ⟨_, m⟩ => (legal _ _ m).2.1⟩ (fun x y => col x y b.val)).trans (hi b.val)
  exact liftPacking v M loop (fun x y m => ⟨(legal x y m).1, (legal x y m).2.1⟩)
    row col D (fun _ _ h => h) (hsub D dl outD inD)

/-! ## Section 4: Base cases k = 1 and k = 2 -/

private lemma pack_one {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = 1) (hi : ∀ v, inDeg G v = 1) :
    Pack G 1 := by
  have heul : Eulerian G := fun v => (ho v).trans (hi v).symm
  have hpos : 0 < arcCount G := by
    rw [arcCount_eq_sum_outDeg]
    simp only [ho, sum_const, card_univ, smul_eq_mul, mul_one]
    exact Fintype.card_pos
  obtain ⟨m, c, hc⟩ := eulerian_cycle G loop heul hpos
  exact pack_one_of_cycle hc

private lemma pack_two {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = 2) (hi : ∀ v, inDeg G v = 2) :
    Pack G 3 := by
  let n := Fintype.card V
  have heul : Eulerian G := fun v => (ho v).trans (hi v).symm
  have harcs : arcCount G = 2 * n := by
    rw [arcCount_eq_sum_outDeg]; simp [ho, n, mul_comm]
  have hn : 0 < n := Fintype.card_pos
  have hshort : ∃ (m : ℕ) (c : Fin m → V), m < n ∧ IsDirectedCycle G c := by
    obtain ⟨m, c, hc⟩ := eulerian_cycle G loop heul (by omega)
    have hle : m ≤ n := cycle_len_le_card hc
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ⟨m, c, hlt, hc⟩
    · have hbij : Bijective c := (Fintype.bijective_iff_injective_and_card c).mpr
        ⟨hc.2.1, by simp [heq, n]⟩
      have hm2 : 2 ≤ m := hc.1
      let v0 := c ⟨0, by omega⟩
      let v1 := c (finRotate m ⟨0, by omega⟩)
      have hcard2 : (univ.filter fun w => G.Adj v0 w).card = 2 := ho v0
      have hv1_mem : v1 ∈ univ.filter fun w => G.Adj v0 w :=
        mem_filter.mpr ⟨mem_univ _, hc.2.2 ⟨0, by omega⟩⟩
      have hcard_er : ((univ.filter fun w => G.Adj v0 w).erase v1).card = 1 := by
        rw [card_erase_of_mem hv1_mem, hcard2]
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((univ.filter fun w => G.Adj v0 w).erase v1).card by omega)
      have hw_ne : w ≠ v1 := (mem_erase.mp hw).1
      have hw_adj : G.Adj v0 w := (mem_filter.mp (mem_erase.mp hw).2).2
      obtain ⟨j, hj⟩ := hbij.2 w
      have hj0 : j.val ≠ 0 := by
        intro h0
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq] at hj
        rw [← hj] at hw_adj
        exact loop v0 hw_adj
      have hj1 : j.val ≠ 1 := by
        intro h1
        have hrot0 : (finRotate m ⟨0, by omega⟩).val = 1 := by
          have : NeZero m := ⟨by omega⟩
          rw [finRotate_apply, Fin.val_add, Fin.val_one']
          simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
        have hjeq : j = finRotate m ⟨0, by omega⟩ := Fin.ext (h1.trans hrot0.symm)
        rw [hjeq] at hj
        exact hw_ne hj.symm
      have hj2 : 2 ≤ j.val := by omega
      let m' := m - j.val + 1
      have hm'_ge2 : 2 ≤ m' := by omega
      have hm'_lt : m' < n := by omega
      let c' : Fin m' → V := fun t =>
        if ht : t.val = 0 then v0 else c ⟨j.val + t.val - 1, by omega⟩
      refine ⟨m', c', hm'_lt, hm'_ge2, ?_, ?_⟩
      · intro a b hab
        dsimp only [c'] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (ha.trans hb.symm)
        · have := hc.2.1 hab
          have : (0 : ℕ) = j.val + b.val - 1 := congrArg Fin.val this
          omega
        · have := hc.2.1 hab
          have : j.val + a.val - 1 = 0 := congrArg Fin.val this
          omega
        · have := hc.2.1 hab
          have : j.val + a.val - 1 = j.val + b.val - 1 := congrArg Fin.val this
          exact Fin.ext (by omega)
      · intro t
        have : NeZero m' := ⟨by omega⟩
        have hrot : (finRotate m' t).val = (t.val + 1) % m' := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one']
          exact Nat.add_mod_mod _ _ _
        dsimp only [c']
        by_cases ht0 : t.val = 0
        · rw [dif_pos ht0]
          have hr1 : (finRotate m' t).val = 1 := by
            rw [hrot, ht0]; exact Nat.mod_eq_of_lt (by omega)
          rw [dif_neg (by omega)]
          have hidx : (⟨j.val + (finRotate m' t).val - 1, by omega⟩ : Fin m) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hj]
          exact hw_adj
        · rw [dif_neg ht0]
          by_cases hlast : t.val + 1 = m'
          · have hr0 : (finRotate m' t).val = 0 := by rw [hrot, hlast, Nat.mod_self]
            rw [dif_pos hr0]
            have hrot_last : finRotate m ⟨j.val + t.val - 1, by omega⟩ = ⟨0, by omega⟩ := by
              have : NeZero m := ⟨by omega⟩
              apply Fin.ext
              rw [finRotate_apply, Fin.val_add, Fin.val_one']
              have hval : j.val + t.val - 1 + 1 = m := by omega
              simp [Nat.add_mod_mod, hval]
            simpa only [v0, hrot_last] using hc.2.2 ⟨j.val + t.val - 1, by omega⟩
          · have hr_lt : t.val + 1 < m' := by omega
            have hr_val : (finRotate m' t).val = t.val + 1 := by
              rw [hrot, Nat.mod_eq_of_lt hr_lt]
            rw [dif_neg (by omega)]
            have hrot_step : finRotate m ⟨j.val + t.val - 1, by omega⟩ =
                ⟨j.val + (finRotate m' t).val - 1, by omega⟩ := by
              have : NeZero m := ⟨by omega⟩
              apply Fin.ext
              rw [finRotate_apply, Fin.val_add, Fin.val_one']
              have hlt : j.val + t.val - 1 + 1 < m := by omega
              have hmod : (j.val + t.val - 1 + 1) % m = j.val + t.val - 1 + 1 := Nat.mod_eq_of_lt hlt
              simp only [Nat.add_mod_mod, hmod, hr_val]
              omega
            simpa only [hrot_step] using hc.2.2 ⟨j.val + t.val - 1, by omega⟩
  obtain ⟨m, c, hm_lt, hc⟩ := hshort
  have harc' := delCycle_arcCount G hc
  have h2 : 2 * n < arcCount (delCycle G c) + n := by omega
  exact pack_of_delCycle hc
    (eulerian_pack_by_arcs 2 (delCycle G c) (fun v h => loop v h.1)
      (delCycle_eulerian G hc heul) h2)

/-! ## Section 5: No bare vertices for 1 ≤ k ≤ 4 under HasRect -/

private lemma no_bare_side {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (loop : ∀ x, ¬ G.Adj x x) (ho : ∀ x, outDeg G x = k) (hi : ∀ x, inDeg G x = k)
    (hrect : ∀ x, HasRect G k x) (v : V) (hbare : ∀ w, ¬ (G.Adj v w ∧ G.Adj w v))
    {A B : Finset V} (ha : ∀ a ∈ A, G.Adj a v) (hb : ∀ b ∈ B, G.Adj v b)
    (hbig : k < A.card + B.card) (hcross : ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b)
    (hBcard : B.card + 1 = k) : False := by
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]
    intro x hxA hxB
    exact hbare x ⟨hb x hxB, ha x hxA⟩
  have hfull : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha' b hb' =>
    (hcross a ha' b hb').resolve_left (fun h => Finset.disjoint_left.mp hAB_disj ha' (h ▸ hb'))
  have hv_notB : v ∉ B := fun h => loop v (hb v h)
  have hv_notA : v ∉ A := fun h => loop v (ha v h)
  have hA_ge2 : 2 ≤ A.card := by omega
  have hNout_eq : ∀ a ∈ A, (univ.filter fun w => G.Adj a w) = insert v B := by
    intro a ha'
    apply eq_of_subset_of_card_le
    · intro w hw
      by_contra hnot
      -- Actually prove the reverse inclusion and use card!
      exact hnot (by
        exfalso
        have hsub : insert v B ⊆ univ.filter fun w => G.Adj a w := by
          intro y hy
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases mem_insert.mp hy with rfl | hyB
          · exact ha a ha'
          · exact hfull a ha' y hyB
        have heq := eq_of_subset_of_card_le hsub (by
          rw [card_insert_of_notMem hv_notB, show (univ.filter fun w => G.Adj a w).card = k from ho a,
            hBcard])
        exact hnot (heq ▸ hw))
    · rw [card_insert_of_notMem hv_notB, show (univ.filter fun w => G.Adj a w).card = k from ho a,
        hBcard]
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨A1, B1, hA1, hB1, hbig1, hcross1⟩ := hrect a0
  have hB1_sub : B1 ⊆ insert v B := by
    intro y hy
    rw [← hNout_eq a0 ha0]
    exact mem_filter.mpr ⟨mem_univ _, hB1 y hy⟩
  have hA1_disj_vA : Disjoint A1 (insert v A) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rcases mem_insert.mp hx2 with hxv | hxA
    · rw [hxv] at hx1
      exact hbare a0 ⟨hA1 v hx1, ha a0 ha0⟩
    · have hadj : G.Adj x a0 := hA1 x hx1
      have hmem : a0 ∈ insert v B := by
        rw [← hNout_eq x hxA]
        exact mem_filter.mpr ⟨mem_univ _, hadj⟩
      rcases mem_insert.mp hmem with rfl | ha0B
      · exact hv_notA ha0
      · exact Finset.disjoint_left.mp hAB_disj ha0 ha0B
  have hclaim2 : ∀ b ∈ B1 ∩ B, (A1.erase b).card + 1 + A.card ≤ k := by
    intro b hb_mem
    have hb1 : b ∈ B1 := (mem_inter.mp hb_mem).1
    have hbB : b ∈ B := (mem_inter.mp hb_mem).2
    have hsub : insert v A ∪ A1.erase b ⊆ univ.filter fun x => G.Adj x b := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hx1 | hx2
      · rcases mem_insert.mp hx1 with rfl | hxA
        · exact hb b hbB
        · exact hfull x hxA b hbB
      · have hne : x ≠ b := (mem_erase.mp hx2).1
        have hxA1 : x ∈ A1 := (mem_erase.mp hx2).2
        exact (hcross1 x hxA1 b hb1).resolve_left hne
    have hdisj : Disjoint (insert v A) (A1.erase b) :=
      (hA1_disj_vA.symm).mono_right (erase_subset b A1)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hv_notA] at hcard
    have hib : (univ.filter fun x => G.Adj x b).card = k := hi b
    omega
  by_cases hB1B : (B1 ∩ B).Nonempty
  · obtain ⟨b, hb_mem⟩ := hB1B
    have hb1 : b ∈ B1 := (mem_inter.mp hb_mem).1
    have hbB : b ∈ B := (mem_inter.mp hb_mem).2
    have her := hclaim2 b hb_mem
    have hB1_card : B1.card ≤ k := by
      calc B1.card ≤ (insert v B).card := card_le_card hB1_sub
        _ = k := by rw [card_insert_of_notMem hv_notB, hBcard]
    by_cases hbA1 : b ∈ A1
    · have hA1_le : A1.card ≤ k - A.card := by
        have := card_erase_add_one hbA1
        omega
      by_cases hvB1 : v ∈ B1
      · have hbv_ne : b ≠ v := fun h => hv_notB (h ▸ hbB)
        have hbv : G.Adj b v := (hcross1 b hbA1 v hvB1).resolve_left hbv_ne
        exact hbare b ⟨hb b hbB, hbv⟩
      · have hB1_subB : B1 ⊆ B := by
          intro y hy
          rcases mem_insert.mp (hB1_sub hy) with rfl | hyB
          · exact (hvB1 hy).elim
          · exact hyB
        have hB1_leB : B1.card ≤ B.card := card_le_card hB1_subB
        -- Then k < A1.card + B1.card <= (k - A.card) + (k - 1), forcing k = 4, A.card = 2, A1.card = 2, B1 = B (size 3)
        have hk_eq4 : k = 4 := by omega
        have hA_eq2 : A.card = 2 := by omega
        have hA1_eq2 : A1.card = 2 := by omega
        have hB1_eq3 : B1.card = 3 := by omega
        have hB1_eqB : B1 = B := eq_of_subset_of_card_le hB1_subB (by omega)
        have hB_not_sub : ¬ B ⊆ A1 := fun hsub => by
          have := card_le_card hsub; omega
        rw [Finset.not_subset] at hB_not_sub
        obtain ⟨b', hb'B, hb'A1⟩ := hB_not_sub
        have hb'mem : b' ∈ B1 ∩ B := mem_inter.mpr ⟨hB1_eqB.symm ▸ hb'B, hb'B⟩
        have her' := hclaim2 b' hb'mem
        rw [erase_eq_of_notMem hb'A1] at her'
        omega
    · rw [erase_eq_of_notMem hbA1] at her
      have hA1_eq1 : A1.card = 1 := by omega
      have hB1_eqk : B1.card = k := by omega
      have hB1_eq : B1 = insert v B :=
        eq_of_subset_of_card_le hB1_sub (by rw [card_insert_of_notMem hv_notB, hBcard, hB1_eqk])
      obtain ⟨x, hxA1⟩ := card_pos.mp (by omega : 0 < A1.card)
      have hv_in_B1 : v ∈ B1 := hB1_eq ▸ mem_insert_self v B
      have hxv_ne : x ≠ v := fun h => Finset.disjoint_left.mp hA1_disj_vA hxA1 (h ▸ mem_insert_self v A)
      have hxv : G.Adj x v := (hcross1 x hxA1 v hv_in_B1).resolve_left hxv_ne
      have hx_not_B1 : x ∉ B1 := by
        rw [hB1_eq]
        intro hmem
        rcases mem_insert.mp hmem with rfl | hxB
        · exact hxv_ne rfl
        · exact hbare x ⟨hb x hxB, hxv⟩
      have ha0_not_B1 : a0 ∉ B1 := by
        rw [hB1_eq]
        intro hmem
        rcases mem_insert.mp hmem with rfl | ha0B
        · exact hv_notA ha0
        · exact Finset.disjoint_left.mp hAB_disj ha0 ha0B
      have hsub_x : insert a0 B1 ⊆ univ.filter fun y => G.Adj x y := by
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp hy with rfl | hyB1
        · exact hA1 x hxA1
        · exact (hcross1 x hxA1 y hyB1).resolve_left (fun h => hx_not_B1 (h ▸ hyB1))
      have hcard := card_le_card hsub_x
      rw [card_insert_of_notMem ha0_not_B1, hB1_eqk] at hcard
      have hox : (univ.filter fun y => G.Adj x y).card = k := ho x
      omega
  · -- B1 ∩ B = ∅, so B1 ⊆ {v}
    have hB1_sub_v : B1 ⊆ {v} := by
      intro y hy
      rcases mem_insert.mp (hB1_sub hy) with hyv | hyB
      · rw [hyv]; exact mem_singleton_self v
      · exact (hB1B ⟨y, mem_inter.mpr ⟨hy, hyB⟩⟩).elim
    have hB1_le1 : B1.card ≤ 1 := (card_le_card hB1_sub_v).trans_eq (card_singleton v)
    have hA1_ge : k ≤ A1.card := by omega
    have hv_in_B1 : v ∈ B1 := by
      have hpos : 0 < B1.card := by
        have hA1_le : A1.card ≤ k := (card_le_card (show A1 ⊆ univ.filter fun x => G.Adj x a0 from
          fun x hx => mem_filter.mpr ⟨mem_univ _, hA1 x hx⟩)).trans_eq (hi a0)
        omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      have hy_eq : y = v := mem_singleton.mp (hB1_sub_v hy)
      exact hy_eq ▸ hy
    have hsub : A ∪ A1 ⊆ univ.filter fun x => G.Adj x v := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hx with hxA | hxA1
      · exact ha x hxA
      · have hne : x ≠ v := fun h =>
          Finset.disjoint_left.mp hA1_disj_vA hxA1 (h ▸ mem_insert_self v A)
        exact (hcross1 x hxA1 v hv_in_B1).resolve_left hne
    have hdisj : Disjoint A A1 := (hA1_disj_vA.symm).mono_left (subset_insert v A)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hcard
    have hiv : (univ.filter fun x => G.Adj x v).card = k := hi v
    omega

private lemma no_bare_of_k_le_4 {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (loop : ∀ x, ¬ G.Adj x x) (ho : ∀ x, outDeg G x = k) (hi : ∀ x, inDeg G x = k)
    (hrect : ∀ x, HasRect G k x) (v : V) : 1 ≤ symDeg G v := by
  by_contra hzero
  have hbare : ∀ w, ¬ (G.Adj v w ∧ G.Adj w v) := by
    intro w hw
    have hpos : 0 < symDeg G v := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    omega
  obtain ⟨A, B, ha, hb, hbig, hcross⟩ := hrect v
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro x hxA hxB; exact hbare x ⟨hb x hxB, ha x hxA⟩
  have hfull : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha' b hb' =>
    (hcross a ha' b hb').resolve_left (fun h => Finset.disjoint_left.mp hAB_disj ha' (h ▸ hb'))
  have hA_le : A.card ≤ k :=
    (card_le_card (fun a h => mem_filter.mpr ⟨mem_univ _, ha a h⟩)).trans_eq (hi v)
  have hB_le : B.card ≤ k :=
    (card_le_card (fun b h => mem_filter.mpr ⟨mem_univ _, hb b h⟩)).trans_eq (ho v)
  have hA_pos : 0 < A.card := by omega
  have hB_pos : 0 < B.card := by omega
  have hv_notB : v ∉ B := fun h => loop v (hb v h)
  have hv_notA : v ∉ A := fun h => loop v (ha v h)
  have hB_lt : B.card + 1 ≤ k := by
    obtain ⟨a, ha'⟩ := card_pos.mp hA_pos
    have hsub : insert v B ⊆ univ.filter fun w => G.Adj a w := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hy with rfl | hyB
      · exact ha a ha'
      · exact hfull a ha' y hyB
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hv_notB] at hc
    have hoa : (univ.filter fun w => G.Adj a w).card = k := ho a
    omega
  have hA_lt : A.card + 1 ≤ k := by
    obtain ⟨b, hb'⟩ := card_pos.mp hB_pos
    have hsub : insert v A ⊆ univ.filter fun w => G.Adj w b := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hy with rfl | hyA
      · exact hb b hb'
      · exact hfull y hyA b hb'
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hv_notA] at hc
    have hib : (univ.filter fun w => G.Adj w b).card = k := hi b
    omega
  have hsat : B.card + 1 = k ∨ A.card + 1 = k := by omega
  rcases hsat with hBsat | hAsat
  · exact no_bare_side G k hk1 hk4 loop ho hi hrect v hbare ha hb hbig hcross hBsat
  · let Grev : Digraph V := ⟨fun x y => G.Adj y x⟩
    have hrect_rev : ∀ x, HasRect Grev k x := by
      intro x
      obtain ⟨A', B', ha', hb', hbig', hcross'⟩ := hrect x
      exact ⟨B', A', hb', ha', by omega, fun b hb' a ha' =>
        (hcross' a ha' b hb').imp Eq.symm id⟩
    exact no_bare_side Grev k hk1 hk4 loop hi ho hrect_rev v (fun w hw => hbare w ⟨hw.2, hw.1⟩)
      hb ha (by omega) (fun b hb' a ha' => (hcross a ha' b hb').imp Eq.symm id) hAsat

private lemma symPairs_ge_half {V : Type} [Fintype V] (G : Digraph V)
    (loop : ∀ v, ¬ G.Adj v v) (hmin : ∀ v, 1 ≤ symDeg G v) :
    Fintype.card V ≤ 2 * (symPairs G).card := by
  rw [two_mul_symPairs_eq_symArcs G loop, arcCount_eq_sum_outDeg]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, symDeg G v := sum_le_sum fun v _ => hmin v

/-! ## Section 6: Short-cycle lemmas for Eulerian oriented digraphs on 9 and 10 vertices -/

private lemma exists_sink_of_no_cycle_le_4 {V : Type} [Fintype V] (H : Digraph V)
    (loop : ∀ x, ¬ H.Adj x x)
    (hno4 : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle H c)
    (S : Finset V) (hSne : S.Nonempty) (hScard : S.card ≤ 4) :
    ∃ a ∈ S, ∀ x ∈ S, ¬ H.Adj a x := by
  by_contra h
  push Not at h
  let R (x y : V) : Prop := x ∈ S ∧ y ∈ S ∧ H.Adj x y
  obtain ⟨a0, ha0⟩ := hSne
  obtain ⟨b0, hb0S, hb0⟩ := h a0 ha0
  obtain ⟨m, c, hc, hR⟩ := extractCycle loop R (fun _ _ hr => hr.2.2) ⟨a0, b0, ha0, hb0S, hb0⟩
    (fun _ y hr => by
      obtain ⟨z, hzS, hz⟩ := h y hr.2.1
      exact ⟨z, hr.2.1, hzS, hz⟩)
  have hm_le : m ≤ S.card := by
    have hsub : univ.image c ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (hR (c i, c (finRotate m i)) ⟨i, rfl⟩).1
    have hc_img := card_le_card hsub
    rwa [card_image_of_injective _ hc.2.1, card_univ, Fintype.card_fin] at hc_img
  exact hno4 m c (hm_le.trans hScard) hc

private lemma exists_source_of_no_cycle_le_4 {V : Type} [Fintype V] (H : Digraph V)
    (loop : ∀ x, ¬ H.Adj x x)
    (hno4 : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle H c)
    (S : Finset V) (hSne : S.Nonempty) (hScard : S.card ≤ 4) :
    ∃ b ∈ S, ∀ x ∈ S, ¬ H.Adj x b := by
  let Hrev : Digraph V := ⟨fun x y => H.Adj y x⟩
  have hno4_rev : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle Hrev c := by
    intro m c hm hc
    let c' : Fin m → V := fun i => c ⟨m - 1 - i.val, by omega⟩
    have hc' : IsDirectedCycle H c' := by
      refine ⟨hc.1, ?_, ?_⟩
      · intro i j hij
        have h := hc.2.1 hij
        have hv : m - 1 - i.val = m - 1 - j.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i
        have hm2 : 2 ≤ m := hc.1
        have : NeZero m := ⟨by omega⟩
        have hrot_i : (finRotate m i).val = (i.val + 1) % m := by
          rw [finRotate_apply, Fin.val_add, Fin.val_one']
          exact Nat.add_mod_mod _ _ _
        let k : Fin m := ⟨m - 1 - (finRotate m i).val, by omega⟩
        have hrot_k : finRotate m k = ⟨m - 1 - i.val, by omega⟩ := by
          apply Fin.ext
          rw [finRotate_apply, Fin.val_add, Fin.val_one']
          by_cases hi : i.val + 1 < m
          · have hri : (finRotate m i).val = i.val + 1 := by rw [hrot_i, Nat.mod_eq_of_lt hi]
            simp only [k, hri, Nat.add_mod_mod]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · have hri : (finRotate m i).val = 0 := by
              rw [hrot_i, show i.val + 1 = m by omega, Nat.mod_self]
            simp only [k, hri, Nat.sub_zero, Nat.add_mod_mod]
            rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            omega
        have hadj := hc.2.2 k
        rw [hrot_k] at hadj
        exact hadj
    exact hno4 m c' hm hc'
  exact exists_sink_of_no_cycle_le_4 Hrev loop hno4_rev S hSne hScard

private lemma no_three_cycle_of_no_le_4 {V : Type} (H : Digraph V)
    (hno4 : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle H c)
    {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (e1 : H.Adj x y) (e2 : H.Adj y z) (e3 : H.Adj z x) : False := by
  let c : Fin 3 → V := ![x, y, z]
  refine hno4 3 c (by omega) ⟨by omega, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
    · exact (hxy hij).elim
    · exact (hzx hij.symm).elim
    · exact (hxy hij.symm).elim
    · exact (hyz hij).elim
    · exact (hzx hij).elim
    · exact (hyz hij.symm).elim
  · intro i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3

private lemma no_four_cycle_of_no_le_4 {V : Type} (H : Digraph V)
    (hno4 : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle H c)
    {w x y z : V} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e1 : H.Adj w x) (e2 : H.Adj x y) (e3 : H.Adj y z) (e4 : H.Adj z w) : False := by
  let c : Fin 4 → V := ![w, x, y, z]
  refine hno4 4 c le_rfl ⟨by omega, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
    · exact (hwx hij).elim
    · exact (hwy hij).elim
    · exact (hwz hij).elim
    · exact (hwx hij.symm).elim
    · exact (hxy hij).elim
    · exact (hxz hij).elim
    · exact (hwy hij.symm).elim
    · exact (hxy hij.symm).elim
    · exact (hyz hij).elim
    · exact (hwz hij.symm).elim
    · exact (hxz hij.symm).elim
    · exact (hyz hij.symm).elim
  · intro i
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact e4

private lemma girth5_sink_source_bound {V : Type} [Fintype V] (H : Digraph V)
    (hn : Fintype.card V ≤ 10)
    (loop : ∀ x, ¬ H.Adj x x) (hori : Oriented H) (heul : Eulerian H)
    (hno4 : ∀ (m : ℕ) (c : Fin m → V), m ≤ 4 → ¬ IsDirectedCycle H c)
    (v : V) (hv : 1 ≤ outDeg H v) :
    ∃ a b : V, H.Adj v a ∧ H.Adj b v ∧ 1 ≤ outDeg H a ∧ 1 ≤ outDeg H b ∧
      2 * outDeg H v + outDeg H a + outDeg H b ≤ Fintype.card V - 1 := by
  let A := univ.filter fun w => H.Adj v w
  let B := univ.filter fun w => H.Adj w v
  have hAB : Disjoint A B := by
    rw [disjoint_filter]; intro w _ h1 h2; exact hori v w h1 h2
  have hv_notAB : v ∉ A ∪ B := by
    intro h; rcases mem_union.mp h with h | h <;> exact loop v (mem_filter.mp h).2
  have hA_card : A.card = outDeg H v := rfl
  have hB_card : B.card = outDeg H v := (heul v).symm
  have h2d : 2 * outDeg H v + 1 ≤ Fintype.card V := by
    have hc := card_le_univ (insert v (A ∪ B))
    rw [card_insert_of_notMem hv_notAB, card_union_of_disjoint hAB, hA_card, hB_card] at hc
    omega
  have hd_le4 : outDeg H v ≤ 4 := by omega
  obtain ⟨a, haA, ha_sink⟩ := exists_sink_of_no_cycle_le_4 H loop hno4 A
    (card_pos.mp (by omega)) (by omega)
  obtain ⟨b, hbB, hb_src⟩ := exists_source_of_no_cycle_le_4 H loop hno4 B
    (card_pos.mp (by omega)) (by omega)
  have hva : H.Adj v a := (mem_filter.mp haA).2
  have hbv : H.Adj b v := (mem_filter.mp hbB).2
  have ha_pos : 1 ≤ outDeg H a := by
    rw [heul a]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hva⟩⟩
  have hb_pos : 1 ≤ outDeg H b := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hbv⟩⟩
  let R := univ \ insert v (A ∪ B)
  let X := univ.filter fun r => H.Adj a r
  let Y := univ.filter fun r => H.Adj r b
  have hX_sub : X ⊆ R := by
    intro r hr
    have har : H.Adj a r := (mem_filter.mp hr).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
    rcases mem_insert.mp hmem with hrv | hABr
    · rw [hrv] at har; exact hori v a hva har
    · rcases mem_union.mp hABr with hrA | hrB
      · exact ha_sink r hrA har
      · have hrv : H.Adj r v := (mem_filter.mp hrB).2
        have hva_ne : v ≠ a := fun h => loop v (h ▸ hva)
        have har_ne : a ≠ r := fun h => loop a (h ▸ har)
        have hrv_ne : r ≠ v := fun h => loop v (h ▸ hrv)
        exact no_three_cycle_of_no_le_4 H hno4 hva_ne har_ne hrv_ne hva har hrv
  have hY_sub : Y ⊆ R := by
    intro r hr
    have hrb : H.Adj r b := (mem_filter.mp hr).2
    refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
    rcases mem_insert.mp hmem with hrv | hABr
    · rw [hrv] at hrb; exact hori b v hbv hrb
    · rcases mem_union.mp hABr with hrA | hrB
      · have hvr : H.Adj v r := (mem_filter.mp hrA).2
        have hvr_ne : v ≠ r := fun h => loop v (h ▸ hvr)
        have hrb_ne : r ≠ b := fun h => loop r (h ▸ hrb)
        have hbv_ne : b ≠ v := fun h => loop v (h ▸ hbv)
        exact no_three_cycle_of_no_le_4 H hno4 hvr_ne hrb_ne hbv_ne hvr hrb hbv
      · exact hb_src r hrB hrb
  have hXY_disj : Disjoint X Y := by
    rw [disjoint_left]
    intro r hrX hrY
    have har : H.Adj a r := (mem_filter.mp hrX).2
    have hrb : H.Adj r b := (mem_filter.mp hrY).2
    have hrR := hX_sub hrX
    have hr_not : r ∉ insert v (A ∪ B) := (mem_sdiff.mp hrR).2
    have hva_ne : v ≠ a := fun h => loop v (h ▸ hva)
    have hvr_ne : v ≠ r := fun h => hr_not (h ▸ mem_insert_self v _)
    have hvb_ne : v ≠ b := fun h => loop v (h ▸ hbv)
    have har_ne : a ≠ r := fun h => hr_not (h ▸ mem_insert_of_mem (mem_union_left B haA))
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
    have hrb_ne : r ≠ b := fun h => hr_not (h ▸ mem_insert_of_mem (mem_union_right A hbB))
    exact no_four_cycle_of_no_le_4 H hno4 hva_ne hvr_ne hvb_ne har_ne hab_ne hrb_ne hva har hrb hbv
  have hXY_card : X.card + Y.card ≤ R.card := by
    rw [← card_union_of_disjoint hXY_disj]
    exact card_le_card (union_subset hX_sub hY_sub)
  have hR_card : R.card + (1 + 2 * outDeg H v) = Fintype.card V := by
    have hsub : insert v (A ∪ B) ⊆ univ := subset_univ _
    have h := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem hv_notAB, card_union_of_disjoint hAB, hA_card, hB_card, card_univ] at h
    change R.card + (outDeg H v + outDeg H v + 1) = Fintype.card V at h
    omega
  have hX_eq : X.card = outDeg H a := rfl
  have hY_eq : Y.card = outDeg H b := (heul b).symm
  exact ⟨a, b, hva, hbv, ha_pos, hb_pos, by omega⟩

private lemma has_cycle_le_four_of_n9 {V : Type} [Fintype V] (H : Digraph V)
    (hn : Fintype.card V = 9) (loop : ∀ x, ¬ H.Adj x x) (hori : Oriented H) (heul : Eulerian H)
    (hm : 18 < arcCount H) :
    ∃ (m : ℕ) (c : Fin m → V), m ≤ 4 ∧ IsDirectedCycle H c := by
  by_contra hno4
  push Not at hno4
  have hmax : ∀ v, outDeg H v ≤ 3 := by
    intro v
    by_cases hv : 1 ≤ outDeg H v
    · obtain ⟨a, b, _, _, ha, hb, hbd⟩ := girth5_sink_source_bound H (by omega) loop hori heul hno4 v hv
      omega
    · omega
  let S3 := univ.filter fun v : V => outDeg H v = 3
  let S1 := univ.filter fun v : V => outDeg H v = 1
  have hf_ex : ∀ v ∈ S3, ∃ a ∈ S1, H.Adj v a := by
    intro v hv
    have hv3 : outDeg H v = 3 := (mem_filter.mp hv).2
    obtain ⟨a, b, hva, _, ha, hb, hbd⟩ :=
      girth5_sink_source_bound H (by omega) loop hori heul hno4 v (by omega)
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, by omega⟩, hva⟩
  have hS3_le : S3.card ≤ S1.card := by
    choose f hf using hf_ex
    refine card_le_card_of_injOn (fun v => if h : v ∈ S3 then f v h else v) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      simp [hv, (hf v hv).1]
    · intro v hv w hw heq
      simp only [Finset.mem_coe] at hv hw
      simp only [dif_pos hv, dif_pos hw] at heq
      have h1 : H.Adj v (f v hv) := (hf v hv).2
      have h2 : H.Adj w (f v hv) := by rw [heq]; exact (hf w hw).2
      have hdeg1 : inDeg H (f v hv) = 1 := by
        rw [← heul]; exact (mem_filter.mp (hf v hv).1).2
      have hsub : ({v, w} : Finset V) ⊆ univ.filter fun x => H.Adj x (f v hv) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, h1⟩
        · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, h2⟩
      by_contra hne
      have hc := card_le_card hsub
      rw [card_pair hne] at hc
      unfold inDeg at hdeg1
      omega
  have hsum : arcCount H + S1.card ≤ 2 * Fintype.card V + S3.card := by
    rw [arcCount_eq_sum_outDeg]
    have h1 : S1.card = ∑ v : V, if outDeg H v = 1 then 1 else 0 := by simp [S1]
    have h3 : S3.card = ∑ v : V, if outDeg H v = 3 then 1 else 0 := by simp [S3]
    have h2 : 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
    rw [h1, h3, h2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have hv := hmax v
    split_ifs <;> omega
  omega

private lemma has_cycle_le_four_of_n10 {V : Type} [Fintype V] (H : Digraph V)
    (hn : Fintype.card V = 10) (loop : ∀ x, ¬ H.Adj x x) (hori : Oriented H) (heul : Eulerian H)
    (hm : 23 < arcCount H) :
    ∃ (m : ℕ) (c : Fin m → V), m ≤ 4 ∧ IsDirectedCycle H c := by
  by_contra hno4
  push Not at hno4
  have hmax : ∀ v, outDeg H v ≤ 3 := by
    intro v
    by_cases hv : 1 ≤ outDeg H v
    · obtain ⟨a, b, _, _, ha, hb, hbd⟩ := girth5_sink_source_bound H (by omega) loop hori heul hno4 v hv
      omega
    · omega
  let S3 := univ.filter fun v : V => outDeg H v = 3
  let S1 := univ.filter fun v : V => outDeg H v = 1
  let S3p := S3.filter fun v => ∃ a ∈ S1, H.Adj v a
  let S3m := S3.filter fun v => ∃ b ∈ S1, H.Adj b v
  have hcov : S3 ⊆ S3p ∪ S3m := by
    intro v hv
    have hv3 : outDeg H v = 3 := (mem_filter.mp hv).2
    obtain ⟨a, b, hva, hbv, ha, hb, hbd⟩ :=
      girth5_sink_source_bound H (by omega) loop hori heul hno4 v (by omega)
    have hor : outDeg H a = 1 ∨ outDeg H b = 1 := by omega
    rcases hor with ha1 | hb1
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, a, mem_filter.mpr ⟨mem_univ _, ha1⟩, hva⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, b, mem_filter.mpr ⟨mem_univ _, hb1⟩, hbv⟩)
  have hS3p_le : S3p.card ≤ S1.card := by
    have hex : ∀ v ∈ S3p, ∃ a ∈ S1, H.Adj v a := fun v hv => (mem_filter.mp hv).2
    choose f hf using hex
    refine card_le_card_of_injOn (fun v => if h : v ∈ S3p then f v h else v) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      simp [hv, (hf v hv).1]
    · intro v hv w hw heq
      simp only [Finset.mem_coe] at hv hw
      simp only [dif_pos hv, dif_pos hw] at heq
      have h1 : H.Adj v (f v hv) := (hf v hv).2
      have h2 : H.Adj w (f v hv) := by rw [heq]; exact (hf w hw).2
      have hdeg1 : inDeg H (f v hv) = 1 := by
        rw [← heul]; exact (mem_filter.mp (hf v hv).1).2
      have hsub : ({v, w} : Finset V) ⊆ univ.filter fun x => H.Adj x (f v hv) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, h1⟩
        · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, h2⟩
      by_contra hne
      have hc := card_le_card hsub
      rw [card_pair hne] at hc
      unfold inDeg at hdeg1
      omega
  have hS3m_le : S3m.card ≤ S1.card := by
    have hex : ∀ v ∈ S3m, ∃ b ∈ S1, H.Adj b v := fun v hv => (mem_filter.mp hv).2
    choose f hf using hex
    refine card_le_card_of_injOn (fun v => if h : v ∈ S3m then f v h else v) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      simp [hv, (hf v hv).1]
    · intro v hv w hw heq
      simp only [Finset.mem_coe] at hv hw
      simp only [dif_pos hv, dif_pos hw] at heq
      have h1 : H.Adj (f v hv) v := (hf v hv).2
      have h2 : H.Adj (f v hv) w := by rw [heq]; exact (hf w hw).2
      have hdeg1 : outDeg H (f v hv) = 1 := (mem_filter.mp (hf v hv).1).2
      have hsub : ({v, w} : Finset V) ⊆ univ.filter fun x => H.Adj (f v hv) x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, h1⟩
        · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, h2⟩
      by_contra hne
      have hc := card_le_card hsub
      rw [card_pair hne] at hc
      unfold outDeg at hdeg1
      omega
  have hS3_le : S3.card ≤ 2 * S1.card := by
    have hc := (card_le_card hcov).trans (card_union_le S3p S3m)
    omega
  have hS31_disj : Disjoint S3 S1 := by
    rw [disjoint_filter]; intro v _ h3 h1; omega
  have hS31_sum : S3.card + S1.card ≤ 10 := by
    rw [← card_union_of_disjoint hS31_disj]
    exact (card_le_univ _).trans_eq hn
  have hsum : arcCount H + S1.card ≤ 2 * Fintype.card V + S3.card := by
    rw [arcCount_eq_sum_outDeg]
    have h1 : S1.card = ∑ v : V, if outDeg H v = 1 then 1 else 0 := by simp [S1]
    have h3 : S3.card = ∑ v : V, if outDeg H v = 3 then 1 else 0 := by simp [S3]
    have h2 : 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
    rw [h1, h3, h2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have hv := hmax v
    split_ifs <;> omega
  omega

private lemma has_three_cycle_of_n9_m26 {V : Type} [Fintype V] (H : Digraph V)
    (hn : Fintype.card V = 9) (loop : ∀ x, ¬ H.Adj x x) (hori : Oriented H) (heul : Eulerian H)
    (hmax : ∀ v, outDeg H v ≤ 3) (hm : 26 ≤ arcCount H) :
    ∃ (c : Fin 3 → V), IsDirectedCycle H c := by
  by_contra hno3
  have hno3' : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle H c := by
    intro m c hm' hc
    have hm2 : 2 ≤ m := hc.1
    have hcases : m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hori (c 0) (c 1) (hc.2.2 0) (hc.2.2 1)
    · exact hno3 ⟨c, hc⟩
  have hex3 : ∃ v : V, outDeg H v = 3 := by
    by_contra hall
    push Not at hall
    have hle2 : ∀ v : V, outDeg H v ≤ 2 := fun v => by have := hmax v; have := hall v; omega
    have hsum : arcCount H ≤ 18 := by
      rw [arcCount_eq_sum_outDeg]
      calc ∑ v : V, outDeg H v ≤ ∑ _v : V, 2 := sum_le_sum fun v _ => hle2 v
        _ = 18 := by simp [hn]
    omega
  obtain ⟨v, hv3⟩ := hex3
  let A := univ.filter fun w => H.Adj v w
  let B := univ.filter fun w => H.Adj w v
  have hAB : Disjoint A B := by
    rw [disjoint_filter]; intro w _ h1 h2; exact hori v w h1 h2
  have hv_notAB : v ∉ A ∪ B := by
    intro h; rcases mem_union.mp h with h | h <;> exact loop v (mem_filter.mp h).2
  have hA_card : A.card = 3 := hv3
  have hB_card : B.card = 3 := (heul v).symm.trans hv3
  -- A has a sink (else extractCycle inside A gives a cycle of length <= 3)
  have hsinkA : ∃ a ∈ A, ∀ x ∈ A, ¬ H.Adj a x := by
    by_contra h
    push Not at h
    let R (x y : V) : Prop := x ∈ A ∧ y ∈ A ∧ H.Adj x y
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b0, hb0A, hb0⟩ := h a0 ha0
    obtain ⟨m, c, hc, hR⟩ := extractCycle loop R (fun _ _ hr => hr.2.2) ⟨a0, b0, ha0, hb0A, hb0⟩
      (fun _ y hr => by obtain ⟨z, hzA, hz⟩ := h y hr.2.1; exact ⟨z, hr.2.1, hzA, hz⟩)
    have hm_le : m ≤ 3 := by
      have hsub : univ.image c ⊆ A := by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact (hR (c i, c (finRotate m i)) ⟨i, rfl⟩).1
      have hc_img := card_le_card hsub
      rw [card_image_of_injective _ hc.2.1, card_univ, Fintype.card_fin, hA_card] at hc_img
      exact hc_img
    exact hno3' m c hm_le hc
  have hsrcB : ∃ b ∈ B, ∀ x ∈ B, ¬ H.Adj x b := by
    by_contra h
    push Not at h
    let Hrev : Digraph V := ⟨fun x y => H.Adj y x⟩
    let R (x y : V) : Prop := x ∈ B ∧ y ∈ B ∧ H.Adj y x
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨b0, hb0B, hb0⟩ := h a0 ha0
    obtain ⟨m, c, hc, hR⟩ := extractCycle (G := Hrev) loop R (fun _ _ hr => hr.2.2)
      ⟨a0, b0, ha0, hb0B, hb0⟩
      (fun _ y hr => by obtain ⟨z, hzB, hz⟩ := h y hr.2.1; exact ⟨z, hr.2.1, hzB, hz⟩)
    have hm_le : m ≤ 3 := by
      have hsub : univ.image c ⊆ B := by
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact (hR (c i, c (finRotate m i)) ⟨i, rfl⟩).1
      have hc_img := card_le_card hsub
      rw [card_image_of_injective _ hc.2.1, card_univ, Fintype.card_fin, hB_card] at hc_img
      exact hc_img
    have hm2 : 2 ≤ m := hc.1
    have hcases : m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hori (c 1) (c 0) (hc.2.2 0) (hc.2.2 1)
    · refine hno3 ⟨![c 2, c 1, c 0], by omega, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · exact absurd (hc.2.1 hij) (by decide)
        · exact absurd (hc.2.1 hij) (by decide)
        · exact absurd (hc.2.1 hij) (by decide)
        · exact absurd (hc.2.1 hij) (by decide)
        · exact absurd (hc.2.1 hij) (by decide)
        · exact absurd (hc.2.1 hij) (by decide)
      · intro i
        fin_cases i
        · exact hc.2.2 1
        · exact hc.2.2 0
        · exact hc.2.2 2
  obtain ⟨a, haA, ha_sink⟩ := hsinkA
  obtain ⟨b, hbB, hb_src⟩ := hsrcB
  let R := univ \ insert v (A ∪ B)
  have hR_card : R.card = 2 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (insert v (A ∪ B)))
    rw [card_insert_of_notMem hv_notAB, card_union_of_disjoint hAB, hA_card, hB_card, card_univ, hn] at h
    change R.card + (3 + 3 + 1) = 9 at h
    omega
  have hva : H.Adj v a := (mem_filter.mp haA).2
  have hbv : H.Adj b v := (mem_filter.mp hbB).2
  have ha_deg : outDeg H a ≤ 2 := by
    have hsub : univ.filter (fun r => H.Adj a r) ⊆ R := by
      intro r hr
      have har : H.Adj a r := (mem_filter.mp hr).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      rcases mem_insert.mp hmem with hrv | hABr
      · rw [hrv] at har; exact hori v a hva har
      · rcases mem_union.mp hABr with hrA | hrB
        · exact ha_sink r hrA har
        · have hrv : H.Adj r v := (mem_filter.mp hrB).2
          have c3 : IsDirectedCycle H ![v, a, r] := by
            refine ⟨by omega, ?_, ?_⟩
            · intro i j hij
              have h1 : v ≠ a := fun h => loop v (h ▸ hva)
              have h2 : a ≠ r := fun h => loop a (h ▸ har)
              have h3 : r ≠ v := fun h => loop v (h ▸ hrv)
              fin_cases i <;> fin_cases j <;> simp at hij ⊢
              · exact (h1 hij).elim
              · exact (h3 hij.symm).elim
              · exact (h1 hij.symm).elim
              · exact (h2 hij).elim
              · exact (h3 hij).elim
              · exact (h2 hij.symm).elim
            · intro i; fin_cases i
              · exact hva
              · exact har
              · exact hrv
          exact hno3 ⟨![v, a, r], c3⟩
    exact (card_le_card hsub).trans_eq hR_card
  have hb_deg : outDeg H b ≤ 2 := by
    rw [heul b]
    have hsub : univ.filter (fun r => H.Adj r b) ⊆ R := by
      intro r hr
      have hrb : H.Adj r b := (mem_filter.mp hr).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
      rcases mem_insert.mp hmem with hrv | hABr
      · rw [hrv] at hrb; exact hori b v hbv hrb
      · rcases mem_union.mp hABr with hrA | hrB
        · have hvr : H.Adj v r := (mem_filter.mp hrA).2
          have c3 : IsDirectedCycle H ![v, r, b] := by
            refine ⟨by omega, ?_, ?_⟩
            · intro i j hij
              have h1 : v ≠ r := fun h => loop v (h ▸ hvr)
              have h2 : r ≠ b := fun h => loop r (h ▸ hrb)
              have h3 : b ≠ v := fun h => loop v (h ▸ hbv)
              fin_cases i <;> fin_cases j <;> simp at hij ⊢
              · exact (h1 hij).elim
              · exact (h3 hij.symm).elim
              · exact (h1 hij.symm).elim
              · exact (h2 hij).elim
              · exact (h3 hij).elim
              · exact (h2 hij.symm).elim
            · intro i; fin_cases i
              · exact hvr
              · exact hrb
              · exact hbv
          exact hno3 ⟨![v, r, b], c3⟩
        · exact hb_src r hrB hrb
    exact (card_le_card hsub).trans_eq hR_card
  have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
  have hsum_le : arcCount H ≤ 25 := by
    rw [arcCount_eq_sum_outDeg]
    have hsplit : ∑ w : V, outDeg H w =
        outDeg H a + outDeg H b + ∑ w ∈ (univ.erase a).erase b, outDeg H w := by
      have hb_in : b ∈ univ.erase a := mem_erase.mpr ⟨hab_ne.symm, mem_univ _⟩
      rw [← add_sum_erase univ (fun w => outDeg H w) (mem_univ a),
          ← add_sum_erase (univ.erase a) (fun w => outDeg H w) hb_in, add_assoc]
    have hrest : ∑ w ∈ (univ.erase a).erase b, outDeg H w ≤ 21 := by
      have hcard_rest : ((univ.erase a).erase b).card = 7 := by
        have hb_in : b ∈ univ.erase a := mem_erase.mpr ⟨hab_ne.symm, mem_univ _⟩
        rw [card_erase_of_mem hb_in, card_erase_of_mem (mem_univ a), card_univ, hn]
      calc ∑ w ∈ (univ.erase a).erase b, outDeg H w
          ≤ ∑ _w ∈ (univ.erase a).erase b, 3 := sum_le_sum fun w _ => hmax w
        _ = 21 := by simp [hcard_rest]
    omega
  omega

/-! ## Section 7: Master induction for all |V| ≤ 10 and final solution -/

private lemma pack_k3_rect {V : Type} [Fintype V] (G : Digraph V)
    (hn7 : 7 ≤ Fintype.card V)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = 3) (hi : ∀ v, inDeg G v = 3)
    (hrect : ∀ v, HasRect G 3 v) : Pack G 6 := by
  have hmin : ∀ v, 1 ≤ symDeg G v := no_bare_of_k_le_4 G 3 (by omega) (by omega) loop ho hi hrect
  have hhalf : Fintype.card V ≤ 2 * (symPairs G).card := symPairs_ge_half G loop hmin
  let t := (symPairs G).card
  have ht4 : 4 ≤ t := by omega
  have heul : Eulerian G := fun v => (ho v).trans (hi v).symm
  have harcs : arcCount G = Fintype.card V * 3 := by
    rw [arcCount_eq_sum_outDeg]; simp [ho]
  have hsp := arcCount_split G
  have h2t := two_mul_symPairs_eq_symArcs G loop
  let H := oriDigraph G
  have hH_loop : ∀ v, ¬ H.Adj v v := fun v h => loop v h.1
  have hH_eul : Eulerian H := oriDigraph_eulerian G heul
  have hH_arcs : arcCount H = Fintype.card V * 3 - 2 * t := by
    change arcCount (symDigraph G) + arcCount H = arcCount G at hsp
    change 2 * t = arcCount (symDigraph G) at h2t
    omega
  have hpack_H : Pack H (6 - t) := by
    apply eulerian_pack_by_arcs (6 - t) H hH_loop hH_eul
    rcases (show t = 4 ∨ t = 5 ∨ 6 ≤ t by omega) with ht | ht | ht
    · rw [ht]; omega
    · rw [ht]; omega
    · rw [Nat.sub_eq_zero_of_le ht]; omega
  have htot : Pack G (t + (6 - t)) :=
    pack_add (G₁ := symDigraph G) (G₂ := H)
      (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
      (pack_symDigraph G) hpack_H
  exact pack_le (by omega) htot

private lemma pack_k4_n9_rect {V : Type} [Fintype V] (G : Digraph V)
    (hn9 : Fintype.card V = 9)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = 4) (hi : ∀ v, inDeg G v = 4)
    (hrect : ∀ v, HasRect G 4 v) : Pack G 10 := by
  have hmin : ∀ v, 1 ≤ symDeg G v := no_bare_of_k_le_4 G 4 (by omega) le_rfl loop ho hi hrect
  have hhalf : Fintype.card V ≤ 2 * (symPairs G).card := symPairs_ge_half G loop hmin
  let t := (symPairs G).card
  have ht5 : 5 ≤ t := by omega
  have heul : Eulerian G := fun v => (ho v).trans (hi v).symm
  have harcs : arcCount G = 36 := by
    rw [arcCount_eq_sum_outDeg]; simp [ho, hn9]
  have hsp := arcCount_split G
  have h2t := two_mul_symPairs_eq_symArcs G loop
  let H := oriDigraph G
  have hH_loop : ∀ v, ¬ H.Adj v v := fun v h => loop v h.1
  have hH_ori : Oriented H := oriDigraph_oriented G
  have hH_eul : Eulerian H := oriDigraph_eulerian G heul
  have hH_max : ∀ v, outDeg H v ≤ 3 := fun v => by
    have h1 : symDeg G v + outDeg H v = outDeg G v := outDeg_split G v
    have h2 := hmin v; have h3 := ho v; omega
  have hH_arcs : arcCount H = 36 - 2 * t := by
    change arcCount (symDigraph G) + arcCount H = arcCount G at hsp
    change 2 * t = arcCount (symDigraph G) at h2t
    omega
  have hpack_H : Pack H (10 - t) := by
    rcases (show t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t by omega) with
      ht | ht | ht | ht | ht | ht
    · -- t = 5, m = 26, need 5 cycles: 3-cycle + <=4-cycle + <=4-cycle + 2 cycles
      rw [ht]
      obtain ⟨c1, hc1⟩ := has_three_cycle_of_n9_m26 H hn9 hH_loop hH_ori hH_eul hH_max (by omega)
      let H1 := delCycle H c1
      have h1_loop : ∀ v, ¬ H1.Adj v v := fun v h => hH_loop v h.1
      have h1_ori : Oriented H1 := fun x y h1 h2 => hH_ori x y h1.1 h2.1
      have h1_eul : Eulerian H1 := delCycle_eulerian H hc1 hH_eul
      have h1_arc : arcCount H1 + 3 = arcCount H := delCycle_arcCount H hc1
      obtain ⟨m2, c2, hm2, hc2⟩ := has_cycle_le_four_of_n9 H1 hn9 h1_loop h1_ori h1_eul (by omega)
      let H2 := delCycle H1 c2
      have h2_loop : ∀ v, ¬ H2.Adj v v := fun v h => h1_loop v h.1
      have h2_ori : Oriented H2 := fun x y h1 h2 => h1_ori x y h1.1 h2.1
      have h2_eul : Eulerian H2 := delCycle_eulerian H1 hc2 h1_eul
      have h2_arc : arcCount H2 + m2 = arcCount H1 := delCycle_arcCount H1 hc2
      obtain ⟨m3, c3, hm3, hc3⟩ := has_cycle_le_four_of_n9 H2 hn9 h2_loop h2_ori h2_eul (by omega)
      let H3 := delCycle H2 c3
      have h3_loop : ∀ v, ¬ H3.Adj v v := fun v h => h2_loop v h.1
      have h3_eul : Eulerian H3 := delCycle_eulerian H2 hc3 h2_eul
      have h3_arc : arcCount H3 + m3 = arcCount H2 := delCycle_arcCount H2 hc3
      have hp3 : Pack H3 2 := eulerian_pack_by_arcs 2 H3 h3_loop h3_eul (by rw [hn9]; omega)
      exact pack_of_delCycle hc1 (pack_of_delCycle hc2 (pack_of_delCycle hc3 hp3))
    · -- t = 6, m = 24, need 4 cycles: <=4-cycle + <=4-cycle + 2 cycles
      rw [ht]
      obtain ⟨m1, c1, hm1, hc1⟩ := has_cycle_le_four_of_n9 H hn9 hH_loop hH_ori hH_eul (by omega)
      let H1 := delCycle H c1
      have h1_loop : ∀ v, ¬ H1.Adj v v := fun v h => hH_loop v h.1
      have h1_ori : Oriented H1 := fun x y h1 h2 => hH_ori x y h1.1 h2.1
      have h1_eul : Eulerian H1 := delCycle_eulerian H hc1 hH_eul
      have h1_arc : arcCount H1 + m1 = arcCount H := delCycle_arcCount H hc1
      obtain ⟨m2, c2, hm2, hc2⟩ := has_cycle_le_four_of_n9 H1 hn9 h1_loop h1_ori h1_eul (by omega)
      let H2 := delCycle H1 c2
      have h2_loop : ∀ v, ¬ H2.Adj v v := fun v h => h1_loop v h.1
      have h2_eul : Eulerian H2 := delCycle_eulerian H1 hc2 h1_eul
      have h2_arc : arcCount H2 + m2 = arcCount H1 := delCycle_arcCount H1 hc2
      have hp2 : Pack H2 2 := eulerian_pack_by_arcs 2 H2 h2_loop h2_eul (by rw [hn9]; omega)
      exact pack_of_delCycle hc1 (pack_of_delCycle hc2 hp2)
    · rw [ht]; exact eulerian_pack_by_arcs 3 H hH_loop hH_eul (by rw [hn9]; omega)
    · rw [ht]; exact eulerian_pack_by_arcs 2 H hH_loop hH_eul (by rw [hn9]; omega)
    · rw [ht]; exact eulerian_pack_by_arcs 1 H hH_loop hH_eul (by rw [hn9]; omega)
    · rw [Nat.sub_eq_zero_of_le ht]; exact pack_zero H
  have htot : Pack G (t + (10 - t)) :=
    pack_add (G₁ := symDigraph G) (G₂ := H)
      (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
      (pack_symDigraph G) hpack_H
  exact pack_le (by omega) htot

private lemma pack_k4_n10_rect {V : Type} [Fintype V] (G : Digraph V)
    (hn10 : Fintype.card V = 10)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = 4) (hi : ∀ v, inDeg G v = 4)
    (hrect : ∀ v, HasRect G 4 v) : Pack G 10 := by
  have hmin : ∀ v, 1 ≤ symDeg G v := no_bare_of_k_le_4 G 4 (by omega) le_rfl loop ho hi hrect
  have hhalf : Fintype.card V ≤ 2 * (symPairs G).card := symPairs_ge_half G loop hmin
  let t := (symPairs G).card
  have ht5 : 5 ≤ t := by omega
  have heul : Eulerian G := fun v => (ho v).trans (hi v).symm
  have harcs : arcCount G = 40 := by
    rw [arcCount_eq_sum_outDeg]; simp [ho, hn10]
  have hsp := arcCount_split G
  have h2t := two_mul_symPairs_eq_symArcs G loop
  let H := oriDigraph G
  have hH_loop : ∀ v, ¬ H.Adj v v := fun v h => loop v h.1
  have hH_ori : Oriented H := oriDigraph_oriented G
  have hH_eul : Eulerian H := oriDigraph_eulerian G heul
  have hH_arcs : arcCount H = 40 - 2 * t := by
    change arcCount (symDigraph G) + arcCount H = arcCount G at hsp
    change 2 * t = arcCount (symDigraph G) at h2t
    omega
  have hpack_H : Pack H (10 - t) := by
    rcases (show t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ 10 ≤ t by omega) with
      ht | ht | ht | ht | ht | ht
    · -- t = 5, m = 30, need 5 cycles: <=4-cycle + <=4-cycle + 3 cycles
      rw [ht]
      obtain ⟨m1, c1, hm1, hc1⟩ := has_cycle_le_four_of_n10 H hn10 hH_loop hH_ori hH_eul (by omega)
      let H1 := delCycle H c1
      have h1_loop : ∀ v, ¬ H1.Adj v v := fun v h => hH_loop v h.1
      have h1_ori : Oriented H1 := fun x y h1 h2 => hH_ori x y h1.1 h2.1
      have h1_eul : Eulerian H1 := delCycle_eulerian H hc1 hH_eul
      have h1_arc : arcCount H1 + m1 = arcCount H := delCycle_arcCount H hc1
      obtain ⟨m2, c2, hm2, hc2⟩ := has_cycle_le_four_of_n10 H1 hn10 h1_loop h1_ori h1_eul (by omega)
      let H2 := delCycle H1 c2
      have h2_loop : ∀ v, ¬ H2.Adj v v := fun v h => h1_loop v h.1
      have h2_eul : Eulerian H2 := delCycle_eulerian H1 hc2 h1_eul
      have h2_arc : arcCount H2 + m2 = arcCount H1 := delCycle_arcCount H1 hc2
      have hp2 : Pack H2 3 := eulerian_pack_by_arcs 3 H2 h2_loop h2_eul (by rw [hn10]; omega)
      exact pack_of_delCycle hc1 (pack_of_delCycle hc2 hp2)
    · -- t = 6, m = 28, need 4 cycles: <=4-cycle + 3 cycles
      rw [ht]
      obtain ⟨m1, c1, hm1, hc1⟩ := has_cycle_le_four_of_n10 H hn10 hH_loop hH_ori hH_eul (by omega)
      let H1 := delCycle H c1
      have h1_loop : ∀ v, ¬ H1.Adj v v := fun v h => hH_loop v h.1
      have h1_eul : Eulerian H1 := delCycle_eulerian H hc1 hH_eul
      have h1_arc : arcCount H1 + m1 = arcCount H := delCycle_arcCount H hc1
      have hp1 : Pack H1 3 := eulerian_pack_by_arcs 3 H1 h1_loop h1_eul (by rw [hn10]; omega)
      exact pack_of_delCycle hc1 hp1
    · rw [ht]; exact eulerian_pack_by_arcs 3 H hH_loop hH_eul (by rw [hn10]; omega)
    · rw [ht]; exact eulerian_pack_by_arcs 2 H hH_loop hH_eul (by rw [hn10]; omega)
    · rw [ht]; exact eulerian_pack_by_arcs 1 H hH_loop hH_eul (by rw [hn10]; omega)
    · rw [Nat.sub_eq_zero_of_le ht]; exact pack_zero H
  have htot : Pack G (t + (10 - t)) :=
    pack_add (G₁ := symDigraph G) (G₂ := H)
      (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ h1 h2 => h2.2 h1.2)
      (pack_symDigraph G) hpack_H
  exact pack_le (by omega) htot

private lemma deg_lt_card {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (loop : ∀ v, ¬ G.Adj v v) (ho : ∀ v, outDeg G v = k) : k < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsub : univ.filter (fun w => G.Adj v w) ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨fun h => loop v (h ▸ (mem_filter.mp hw).2), mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_univ] at hc
  have hov : (univ.filter fun w => G.Adj v w).card = k := ho v
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

private theorem all_le_10 : ∀ k : ℕ, ∀ n : ℕ, n ≤ 10 →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
      Fintype.card V ≤ n → (∀ v, ¬ G.Adj v v) →
      (∀ v, outDeg G v = k) → (∀ v, inDeg G v = k) →
      Pack G ((k + 1).choose 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro n
    induction n with
    | zero =>
      intro _ V _ _ _ hle
      have := Fintype.card_pos (α := V)
      omega
    | succ n ihn =>
      intro hn10 V _ _ G hcard loop ho hi
      have hk_lt : k < Fintype.card V := deg_lt_card G k loop ho
      by_cases hk0 : k = 0
      · subst hk0; exact pack_zero G
      by_cases hk1 : k = 1
      · subst hk1; exact pack_one G loop ho hi
      by_cases hk2 : k = 2
      · subst hk2; exact pack_two G loop ho hi
      by_cases hdense : Fintype.card V ≤ 2 * k
      · exact pack_of_dense G k loop ho hi hk_lt hdense fun D hDl hDo hDi =>
          ihk (Fintype.card V - 1 - k) (by omega) (n + 1) hn10 V D hcard hDl hDo hDi
      · -- 3 ≤ k and 2*k < Fintype.card V ≤ 10, so k ∈ {3, 4}
        by_cases hrect : ∀ v : V, HasRect G k v
        · have hk_cases : k = 3 ∨ k = 4 := by omega
          rcases hk_cases with rfl | rfl
          · exact pack_k3_rect G (by omega) loop ho hi hrect
          · have hn_cases : Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
            rcases hn_cases with hn9 | hn10'
            · exact pack_k4_n9_rect G hn9 loop ho hi hrect
            · exact pack_k4_n10_rect G hn10' loop ho hi hrect
        · push Not at hrect
          obtain ⟨v, hno⟩ := hrect
          refine vertex_split G k (by omega) loop ho hi v hno fun D hDl hDo hDi => ?_
          let W := {x : V // x ≠ v}
          have hW_ne : Nonempty W := by
            obtain ⟨b, hb⟩ := card_pos.mp (show 0 < outDeg G v by rw [ho]; omega)
            exact ⟨⟨b, fun e => loop v (e ▸ (mem_filter.mp hb).2)⟩⟩
          have hW_card : Fintype.card W ≤ n := by
            have hlt : Fintype.card W < Fintype.card V :=
              Fintype.card_subtype_lt (p := fun x => x ≠ v) (x := v) (by simp)
            omega
          exact ihn (by omega) W D hW_card hDl hDo hDi

end
end SmallReciprocal

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H2_R1.H1 := by
  intro V _ _ _ G _ k hn loop ho hi _ _ _
  exact SmallReciprocal.all_le_10 k 10 le_rfl V G hn loop
    (fun v => by unfold SmallReciprocal.outDeg; convert ho v)
    (fun v => by unfold SmallReciprocal.inDeg; convert hi v)
