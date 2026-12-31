import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H2_R1

section PrismLeTenProof

open SimpleGraph Finset
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

/-! ### Part 1: Cycle maps, walk builder, and Hamilton decomposition transport -/

private def IsCycleMap {V : Type} (G : SimpleGraph V) (k : ℕ) [NeZero k] (c : Fin k → V) : Prop :=
  Function.Injective c ∧ ∀ i : Fin k, G.Adj (c i) (c (i + 1))

private lemma isCycleMap_shift {V : Type} {G : SimpleGraph V} {k : ℕ} [NeZero k] {c : Fin k → V}
    (hc : IsCycleMap G k c) (s : Fin k) : IsCycleMap G k (fun i => c (i + s)) := by
  refine ⟨fun i j h => add_right_cancel (hc.1 h), fun i => ?_⟩
  have := hc.2 (i + s)
  rwa [add_right_comm] at this

private lemma isCycleMap_rev {V : Type} {G : SimpleGraph V} {k : ℕ} [NeZero k] {c : Fin k → V}
    (hc : IsCycleMap G k c) : IsCycleMap G k (fun i => c (-i)) := by
  refine ⟨fun i j h => neg_inj.mp (hc.1 h), fun i => ?_⟩
  have h := hc.2 (-(i + 1))
  have h1 : -(i + 1) + 1 = -i := by abel
  rw [h1] at h
  exact h.symm

private lemma fin_add_one_val {m : ℕ} [NeZero m] (i : Fin m) :
    (i + 1).val = (i.val + 1) % m := by
  change (i.val + (1 : Fin m).val) % m = (i.val + 1) % m
  simp

private def walkDown {W : Type} {H : SimpleGraph W} {m : ℕ} [NeZero m]
    (f : Fin m → W) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    ∀ (d : ℕ), d ≤ m → H.Walk (f ⟨(m - d) % m, Nat.mod_lt _ (NeZero.pos m)⟩) (f ⟨0, NeZero.pos m⟩)
  | 0, _ => Walk.copy .nil (congrArg f (Fin.ext (by simp))) rfl
  | d + 1, hd =>
      let i : Fin m := ⟨m - (d + 1), by omega⟩
      have hi1 : (m - (d + 1)) % m = m - (d + 1) := Nat.mod_eq_of_lt (by omega)
      have hstep : i + 1 = ⟨(m - d) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
        ext
        rw [fin_add_one_val]
        show (m - (d + 1) + 1) % m = (m - d) % m
        congr 1; omega
      have ha : H.Adj (f ⟨(m - (d + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩)
          (f ⟨(m - d) % m, Nat.mod_lt _ (NeZero.pos m)⟩) := by
        have h := hadj i
        rw [hstep] at h
        have hi_eq : i = ⟨(m - (d + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
          ext; exact hi1.symm
        rwa [hi_eq] at h
      .cons ha (walkDown f hadj d (by omega))

private lemma walkDown_length {W : Type} {H : SimpleGraph W} {m : ℕ} [NeZero m]
    (f : Fin m → W) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    ∀ (d : ℕ) (hd : d ≤ m), (walkDown f hadj d hd).length = d
  | 0, _ => by simp only [walkDown, Walk.length_copy, Walk.length_nil]
  | d + 1, hd => by
      simp only [walkDown, Walk.length_cons, walkDown_length f hadj d (by omega)]

private lemma walkDown_edges {W : Type} {H : SimpleGraph W} {m : ℕ} [NeZero m]
    (f : Fin m → W) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    ∀ (d : ℕ) (hd : d ≤ m),
      (walkDown f hadj d hd).edges =
        (List.range d).map (fun t =>
          let i : Fin m := ⟨(m - d + t) % m, Nat.mod_lt _ (NeZero.pos m)⟩
          s(f i, f (i + 1)))
  | 0, _ => by simp only [walkDown, Walk.edges_copy, Walk.edges_nil, List.range_zero, List.map_nil]
  | d + 1, hd => by
      simp only [walkDown, Walk.edges_cons, walkDown_edges f hadj d (by omega),
        List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · have h1 : (⟨(m - (d + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
            ⟨(m - (d + 1) + 0) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
          ext; simp
        have h2 : (⟨(m - d) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
            (⟨(m - (d + 1) + 0) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) + 1 := by
          ext; rw [fin_add_one_val]; dsimp
          rw [Nat.mod_eq_of_lt (show m - (d + 1) < m by omega)]
          congr 1; omega
        rw [h1, h2]
      · apply List.map_congr_left
        intro t ht
        have ht' : t < d := List.mem_range.mp ht
        have heq : (⟨(m - d + t) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
            ⟨(m - (d + 1) + (t + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
          ext; dsimp; congr 1; omega
        simp only [Function.comp_apply, heq]

private lemma walkDown_support {W : Type} {H : SimpleGraph W} {m : ℕ} [NeZero m]
    (f : Fin m → W) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    ∀ (d : ℕ) (hd : d ≤ m),
      (walkDown f hadj d hd).support =
        (List.range d).map (fun t => f ⟨(m - d + t) % m, Nat.mod_lt _ (NeZero.pos m)⟩) ++ [f ⟨0, NeZero.pos m⟩]
  | 0, _ => by
      simp only [walkDown, Walk.support_copy, Walk.support_nil, List.range_zero, List.map_nil,
        List.nil_append]
  | d + 1, hd => by
      simp only [walkDown, Walk.support_cons, walkDown_support f hadj d (by omega),
        List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      rw [List.cons.injEq]
      refine ⟨by simp, ?_⟩
      congr 1
      apply List.map_congr_left
      intro t ht
      have ht' : t < d := List.mem_range.mp ht
      have heq : (⟨(m - d + t) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) =
          ⟨(m - (d + 1) + (t + 1)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
        ext; dsimp; congr 1; omega
      simp only [Function.comp_apply, heq]

private lemma mkCycleWalk {W : Type} {H : SimpleGraph W} {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (f : Fin m → W) (hinj : Function.Injective f) (hadj : ∀ i : Fin m, H.Adj (f i) (f (i + 1))) :
    ∃ p : H.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩),
      p.IsCycle ∧ p.length = m ∧
      p.edges = (List.finRange m).map (fun i => s(f i, f (i + 1))) := by
  have h0 : (⟨(m - m) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ⟨0, by omega⟩ := by
    ext; simp
  let p0 := walkDown f hadj m le_rfl
  let p : H.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) := p0.copy (congrArg f h0) rfl
  have hlen : p.length = m := by
    rw [show p.length = p0.length from Walk.length_copy _ _ _]
    exact walkDown_length f hadj m le_rfl
  have hedges : p.edges = (List.finRange m).map (fun i => s(f i, f (i + 1))) := by
    have he := walkDown_edges f hadj m le_rfl
    have he' : p.edges = p0.edges := Walk.edges_copy _ _ _
    rw [he', he]
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hidx : idx < m := by simpa using h2
      simp [Nat.mod_eq_of_lt hidx]
  have hsup : p.support = (List.finRange m).map f ++ [f ⟨0, by omega⟩] := by
    have hs := walkDown_support f hadj m le_rfl
    have hs' : p.support = p0.support := Walk.support_copy _ _ _
    rw [hs', hs]
    congr 1
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hidx : idx < m := by simpa using h2
      simp [Nat.mod_eq_of_lt hidx]
  have hcyc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hedges]
      refine List.Nodup.map_on ?_ (List.nodup_finRange m)
      intro a _ b _ hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj h1
      · have e1 : a = b + 1 := hinj h1
        have e2 : a + 1 = b := hinj h2
        have h2zero : (1 : Fin m) + 1 = 0 := by
          have h : b + ((1 : Fin m) + 1) = b + 0 := by rw [← add_assoc, ← e1, e2, add_zero]
          exact add_left_cancel h
        have hv : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val h2zero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at hv
        omega
    · intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    · rw [hsup]
      have hfr : List.finRange m = ⟨0, by omega⟩ :: (List.finRange m).tail := by
        cases h : List.finRange m with
        | nil =>
          have := congrArg List.length h
          simp at this; omega
        | cons x xs =>
          have hx : x = ⟨0, by omega⟩ := by
            have h0get : (List.finRange m)[0]'(by simp; omega) = ⟨0, by omega⟩ := by simp
            simpa [h] using h0get
          subst hx; rfl
      rw [hfr, List.map_cons, List.cons_append, List.tail_cons]
      have hnd_fr : (⟨0, by omega⟩ :: (List.finRange m).tail).Nodup := hfr ▸ List.nodup_finRange m
      rw [List.nodup_cons] at hnd_fr
      rw [List.nodup_append]
      refine ⟨hnd_fr.2.map hinj, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨i, hi, hfi⟩
      exact hnd_fr.1 (hinj hfi ▸ hi)
  exact ⟨p, hcyc, hlen, hedges⟩

private lemma isHamiltonian_of_cycleMap {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hcard : Fintype.card V = m)
    (c : Fin m → V) (hc : IsCycleMap G m c) : G.IsHamiltonian := by
  intro _
  obtain ⟨p, hp_cyc, hp_len, _⟩ := mkCycleWalk hm c hc.1 hc.2
  refine ⟨c ⟨0, by omega⟩, p, ?_⟩
  exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp_cyc, by omega⟩

private lemma hasHamiltonDecomposition_of_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (h : HasHamiltonDecomposition H₁) : HasHamiltonDecomposition H₂ := by
  obtain ⟨x, y, a, b, ha, hb, hpart⟩ := h
  refine ⟨e x, e y, a.map e.toHom, b.map e.toHom, ha.map e.bijective, hb.map e.bijective, ?_⟩
  intro edge hedge
  have hmem_map : ∀ {u v : W₁} (p : H₁.Walk u v) (ed : Sym2 W₁),
      Sym2.map e ed ∈ (p.map e.toHom).edges ↔ ed ∈ p.edges := by
    intro u v p ed
    rw [Walk.edges_map]
    exact List.mem_map_of_injective (Sym2.map.injective e.injective)
  let ed₁ : Sym2 W₁ := Sym2.map e.symm edge
  have hedge_eq : Sym2.map e ed₁ = edge := by
    simp [ed₁, Sym2.map_map]
  have hed₁ : ed₁ ∈ H₁.edgeSet := by
    induction edge using Sym2.ind with
    | _ u v =>
      change H₁.Adj (e.symm u) (e.symm v)
      exact e.symm.map_rel_iff.mpr hedge
  rw [← hedge_eq, hmem_map a ed₁, hmem_map b ed₁]
  exact hpart ed₁ hed₁

/-! ### Part 2: Concrete Petersen graph (in C9 + x labeling) and prism Hamilton decomposition -/

private def petersenAdj (i j : Fin 10) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 0 && b == 8) ||
  (a == 0 && b == 9) || (a == 3 && b == 9) || (a == 6 && b == 9) ||
  (a == 1 && b == 5) || (a == 2 && b == 7) || (a == 4 && b == 8)

private def petersenGraph : SimpleGraph (Fin 10) where
  Adj i j := petersenAdj i j = true
  symm := ⟨fun i j h => by simpa [petersenAdj, min_comm, max_comm] using h⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

private instance : DecidableRel petersenGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (petersenAdj i j = true))

private def petersenPrism : SimpleGraph (Fin 10 × Fin 2) :=
  petersenGraph □ (⊤ : SimpleGraph (Fin 2))

private def petersenPrismAdj (u v : Fin 10 × Fin 2) : Bool :=
  (petersenAdj u.1 v.1 && u.2 == v.2) || (u.2 != v.2 && u.1 == v.1)

private lemma petersenPrism_adj_iff (u v : Fin 10 × Fin 2) :
    petersenPrism.Adj u v ↔ petersenPrismAdj u v = true := by
  simp [petersenPrism, petersenGraph, petersenPrismAdj, SimpleGraph.boxProd_adj,
    SimpleGraph.top_adj]

private def prismCyc1 : Fin 20 → Fin 10 × Fin 2 :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (8, 1),
    (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (7, 1), (6, 1), (9, 1), (9, 0)]

private def prismCyc2 : Fin 20 → Fin 10 × Fin 2 :=
  ![(0, 0), (8, 0), (4, 0), (4, 1), (8, 1), (7, 1), (7, 0), (2, 0), (2, 1), (1, 1),
    (1, 0), (5, 0), (5, 1), (6, 1), (6, 0), (9, 0), (3, 0), (3, 1), (9, 1), (0, 1)]

private lemma petersenPrism_hasHamiltonDecomposition :
    HasHamiltonDecomposition petersenPrism := by
  have hinj1 : Function.Injective prismCyc1 := by decide
  have hadj1 : ∀ i : Fin 20, petersenPrism.Adj (prismCyc1 i) (prismCyc1 (i + 1)) := by
    intro i; rw [petersenPrism_adj_iff]; revert i; decide
  have hinj2 : Function.Injective prismCyc2 := by decide
  have hadj2 : ∀ i : Fin 20, petersenPrism.Adj (prismCyc2 i) (prismCyc2 (i + 1)) := by
    intro i; rw [petersenPrism_adj_iff]; revert i; decide
  obtain ⟨a, ha_cyc, ha_len, ha_edges⟩ := mkCycleWalk (by omega : 3 ≤ 20) prismCyc1 hinj1 hadj1
  obtain ⟨b, hb_cyc, hb_len, hb_edges⟩ := mkCycleWalk (by omega : 3 ≤ 20) prismCyc2 hinj2 hadj2
  have hcard : Fintype.card (Fin 10 × Fin 2) = 20 := by decide
  refine ⟨prismCyc1 0, prismCyc2 0, a, b,
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨ha_cyc, by omega⟩,
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hb_cyc, by omega⟩, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [ha_edges, hb_edges]
    have huv : petersenPrismAdj u v = true := (petersenPrism_adj_iff u v).mp he
    have hcheck : ∀ x y : Fin 10 × Fin 2, petersenPrismAdj x y = true →
        (s(x, y) ∈ (List.finRange 20).map (fun i => s(prismCyc1 i, prismCyc1 (i + 1))) ↔
         s(x, y) ∉ (List.finRange 20).map (fun i => s(prismCyc2 i, prismCyc2 (i + 1)))) := by
      decide
    exact hcheck u v huv

private lemma petersenGraph_deg (i : Fin 10) :
    (univ.filter (petersenGraph.Adj i)).card = 3 := by
  revert i; decide

/-! ### Part 3: Existence of a longest cycle of length ≥ 4 -/

private def IsPathMap {V : Type} (G : SimpleGraph V) (m : ℕ) (p : Fin m → V) : Prop :=
  Function.Injective p ∧ ∀ (i : ℕ) (hi : i + 1 < m), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

private lemma exists_cycle_ge_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hpos : 0 < Fintype.card V) :
    ∃ (k : ℕ) (_ : NeZero k), 4 ≤ k ∧ k ≤ Fintype.card V ∧ ∃ c : Fin k → V, IsCycleMap G k c := by
  classical
  let P : ℕ → Prop := fun m => ∃ p : Fin m → V, IsPathMap G m p
  have hP1 : P 1 := by
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hpos
    refine ⟨fun _ => v0, fun i j _ => Subsingleton.elim i j, fun i hi => by omega⟩
  let m := Nat.findGreatest P (Fintype.card V)
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (by omega) hP1
  have hm_le : m ≤ Fintype.card V := Nat.findGreatest_le (Fintype.card V)
  have hPm : P m := Nat.findGreatest_spec (m := 1) (by omega) hP1
  obtain ⟨p, hp_inj, hp_adj⟩ := hPm
  let v0 : V := p ⟨0, by omega⟩
  have hnbr_in : ∀ w : V, G.Adj v0 w → ∃ i : Fin m, p i = w := by
    intro w hw
    by_contra hnot
    push Not at hnot
    have hm1_le : m + 1 ≤ Fintype.card V := by
      have hsub : univ.image p ⊆ univ.erase w := by
        intro z hz
        rcases mem_image.mp hz with ⟨i, _, rfl⟩
        exact mem_erase.mpr ⟨hnot i, mem_univ _⟩
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ hp_inj, card_univ, Fintype.card_fin,
        card_erase_of_mem (mem_univ w), card_univ] at hcard
      omega
    have hPm1 : P (m + 1) := by
      let p' : Fin (m + 1) → V := fun i =>
        if h : i.val = 0 then w else p ⟨i.val - 1, by omega⟩
      refine ⟨p', ?_, ?_⟩
      · intro i j hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · ext; omega
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          exact (hnot ⟨j.val - 1, by omega⟩ hij.symm).elim
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          exact (hnot ⟨i.val - 1, by omega⟩ hij).elim
        · simp only [p', hi, hj, ↓reduceDIte] at hij
          have hfin := hp_inj hij
          ext; have := congrArg Fin.val hfin; dsimp at this; omega
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simpa [p', v0] using hw.symm
        · have h1 : ¬ (i = 0) := hi0
          have h2 : ¬ (i + 1 = 0) := by omega
          simp only [p', h1, h2, ↓reduceDIte]
          have hstep := hp_adj (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using hstep
    have hle := Nat.le_findGreatest hm1_le hPm1
    omega
  let S : Finset (Fin m) := univ.filter (fun i => G.Adj v0 (p i))
  have hScard : S.card = 3 := by
    have himg : S.image p = univ.filter (G.Adj v0) := by
      ext w
      simp only [S, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw; obtain ⟨i, rfl⟩ := hnbr_in w hw; exact ⟨i, hw, rfl⟩
    have hdeg : (univ.filter (G.Adj v0)).card = 3 := by
      have h := hreg v0
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
      convert h using 2
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [← hdeg, ← himg, card_image_of_injective _ hp_inj]
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image (fun i : Fin m => i.val) hS_ne
  have hj_ge3 : 3 ≤ j.val := by
    have hsub : S.image (fun i : Fin m => i.val) ⊆ Finset.Ico 1 (j.val + 1) := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hiS, rfl⟩
      have hi_adj : G.Adj v0 (p i) := (mem_filter.mp hiS).2
      have hi_ne0 : i.val ≠ 0 := by
        intro h0
        have hi0 : i = ⟨0, by omega⟩ := by ext; exact h0
        rw [hi0] at hi_adj
        exact G.loopless.irrefl v0 hi_adj
      have hle : i.val ≤ j.val := hjmax i hiS
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective, hScard, Nat.card_Ico] at hle
    omega
  have hj_adj : G.Adj v0 (p j) := (mem_filter.mp hjS).2
  have : NeZero (j.val + 1) := ⟨by omega⟩
  refine ⟨j.val + 1, inferInstance, by omega, by omega, fun i => p ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro a b hab
    have hv := congrArg Fin.val (hp_inj hab)
    exact Fin.ext hv
  · intro i
    rw [show (i + 1) = ⟨(i.val + 1) % (j.val + 1), Nat.mod_lt _ (by omega)⟩ from by
      ext; exact fin_add_one_val i]
    by_cases hlast : i.val + 1 < j.val + 1
    · have hmod : (i.val + 1) % (j.val + 1) = i.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact hp_adj i.val (by omega)
    · have hi_eq : i.val = j.val := by omega
      have hmod : (i.val + 1) % (j.val + 1) = 0 := by
        rw [hi_eq, Nat.mod_self]
      simp only [hmod]
      have hpi : (⟨i.val, by omega⟩ : Fin m) = j := by ext; exact hi_eq
      rw [hpi]
      exact hj_adj.symm

/-! ### Part 4: Basic degree-3 helpers around a cycle -/

private lemma card_filter_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (v : V) :
    (univ.filter (G.Adj v)).card = 3 := by
  have h := hreg v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  convert h using 2
  ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma card_even_of_cubic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    2 ∣ Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hreg v)
      _ = Fintype.card V * 3 := by simp
      _ = 3 * Fintype.card V := Nat.mul_comm _ _
  rw [hsum] at h
  omega

private lemma cycle_at_most_one_outside {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : Fin k → V} (hc : IsCycleMap G k c)
    (i : Fin k) {u w : V} (huC : u ∉ univ.image c) (hwC : w ∉ univ.image c)
    (hu : G.Adj (c i) u) (hw : G.Adj (c i) w) : u = w := by
  have h1 : G.Adj (c i) (c (i + 1)) := hc.2 i
  have h2 : G.Adj (c i) (c (i - 1)) := by
    have := hc.2 (i - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have hne12 : c (i + 1) ≠ c (i - 1) := by
    intro heq
    have hfin := hc.1 heq
    have h2z : (1 : Fin k) + 1 = 0 := by
      have h : (i - 1) + ((1 : Fin k) + 1) = (i - 1) + 0 := by
        calc (i - 1) + ((1 : Fin k) + 1) = i + 1 := by abel
          _ = i - 1 := hfin
          _ = (i - 1) + 0 := by abel
      exact add_left_cancel h
    have hv : ((1 : Fin k) + 1).val = 0 := congrArg Fin.val h2z
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at hv
    omega
  have hne_u1 : u ≠ c (i + 1) := fun h => huC (h ▸ mem_image_of_mem c (mem_univ _))
  have hne_u2 : u ≠ c (i - 1) := fun h => huC (h ▸ mem_image_of_mem c (mem_univ _))
  have hne_w1 : w ≠ c (i + 1) := fun h => hwC (h ▸ mem_image_of_mem c (mem_univ _))
  have hne_w2 : w ≠ c (i - 1) := fun h => hwC (h ▸ mem_image_of_mem c (mem_univ _))
  by_contra huw
  let T : Finset V := {c (i + 1), c (i - 1), u, w}
  have hTsub : T ⊆ univ.filter (G.Adj (c i)) := by
    intro z hz
    simp only [T, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, h1⟩
    · exact mem_filter.mpr ⟨mem_univ _, h2⟩
    · exact mem_filter.mpr ⟨mem_univ _, hu⟩
    · exact mem_filter.mpr ⟨mem_univ _, hw⟩
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [huw]
    · simp [hne_u2.symm, hne_w2.symm]
    · simp [hne12, hne_u1.symm, hne_w1.symm]
  have hle := card_le_card hTsub
  rw [hTcard, card_filter_adj hreg (c i)] at hle
  omega

/-! ### Part 5: Longest cycle detour lemmas & independence of G - C -/

private lemma no_consecutive_same_outside {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : Fin k → V} (hc : IsCycleMap G k c)
    (hmax : ∀ (m : ℕ) [NeZero m], k < m → ¬ ∃ c' : Fin m → V, IsCycleMap G m c')
    {h : V} (hhC : h ∉ univ.image c) {i : Fin k}
    (ha : G.Adj (c i) h) (hb : G.Adj (c (i + 1)) h) : False := by
  have : NeZero (k + 1) := ⟨by omega⟩
  let c' : Fin (k + 1) → V := fun t =>
    if ht : t.val < k then c (i + 1 + ⟨t.val, ht⟩) else h
  apply hmax (k + 1) (by omega)
  refine ⟨c', ?_, ?_⟩
  · intro a b hab
    by_cases ha' : a.val < k <;> by_cases hb' : b.val < k
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      have hv := congrArg Fin.val (add_left_cancel (hc.1 hab))
      exact Fin.ext hv
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      exact (hhC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      exact (hhC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
    · ext; omega
  · intro t
    have ht1 : (t + 1).val = (t.val + 1) % (k + 1) := fin_add_one_val t
    by_cases h1 : t.val + 1 < k
    · have ht_lt : t.val < k := by omega
      have hmod : (t + 1).val = t.val + 1 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
      have ht1_lt : (t + 1).val < k := by omega
      simp only [c', ht_lt, ht1_lt, ↓reduceDIte]
      have hstep : i + 1 + ⟨(t + 1).val, ht1_lt⟩ = (i + 1 + ⟨t.val, ht_lt⟩) + 1 := by
        rw [add_assoc (i + 1)]
        congr 1
        apply Fin.ext
        rw [fin_add_one_val ⟨t.val, ht_lt⟩]
        exact hmod.trans (Nat.mod_eq_of_lt (by omega)).symm
      rw [hstep]
      exact hc.2 _
    · by_cases h2 : t.val + 1 = k
      · have ht_lt : t.val < k := by omega
        have hmod : (t + 1).val = k := by rw [ht1, h2]; exact Nat.mod_eq_of_lt (by omega)
        have ht1_nlt : ¬ (t + 1).val < k := by omega
        simp only [c', ht_lt, ht1_nlt, ↓reduceDIte]
        have hi_eq : i + 1 + ⟨t.val, ht_lt⟩ = i := by
          have hk1 : (1 : Fin k) + ⟨t.val, ht_lt⟩ = 0 := by
            ext
            rw [Fin.val_add, Fin.val_one', Fin.val_zero,
              Nat.mod_eq_of_lt (show 1 < k by omega), show 1 + t.val = k by omega, Nat.mod_self]
          rw [add_assoc, hk1, add_zero]
        rw [hi_eq]
        exact ha
      · have ht_eq : t.val = k := by omega
        have ht_nlt : ¬ t.val < k := by omega
        have hmod : (t + 1).val = 0 := by rw [ht1, ht_eq, Nat.mod_self]
        have ht1_lt : (t + 1).val < k := by omega
        simp only [c', ht_nlt, ht1_lt, ↓reduceDIte]
        have h0 : (⟨(t + 1).val, ht1_lt⟩ : Fin k) = 0 := by ext; exact hmod
        rw [h0, add_zero]
        exact hb.symm

private lemma no_close_path_outside {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : Fin k → V} (hc : IsCycleMap G k c)
    (hmax : ∀ (m : ℕ) [NeZero m], k < m → ¬ ∃ c' : Fin m → V, IsCycleMap G m c')
    {L : ℕ} (hL : 2 ≤ L) (q : Fin L → V) (hq_inj : Function.Injective q)
    (hq_out : ∀ s : Fin L, q s ∉ univ.image c)
    (hq_adj : ∀ (s : ℕ) (hs : s + 1 < L), G.Adj (q ⟨s, by omega⟩) (q ⟨s + 1, hs⟩))
    {i j : Fin k} (ha : G.Adj (c i) (q ⟨0, by omega⟩))
    (hb : G.Adj (c j) (q ⟨L - 1, by omega⟩))
    (hd_pos : 1 ≤ (j - i).val) (hd_le : (j - i).val ≤ 2) : False := by
  let d : ℕ := (j - i).val
  let lenC : ℕ := k - d + 1
  let m : ℕ := lenC + L
  have hm_gt : k < m := by omega
  have : NeZero m := ⟨by omega⟩
  let c' : Fin m → V := fun t =>
    if ht : t.val < lenC then c (j + ⟨t.val, by omega⟩)
    else q ⟨t.val - lenC, by omega⟩
  apply hmax m hm_gt
  refine ⟨c', ?_, ?_⟩
  · intro a b hab
    by_cases ha' : a.val < lenC <;> by_cases hb' : b.val < lenC
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      have hv := congrArg Fin.val (add_left_cancel (hc.1 hab))
      exact Fin.ext hv
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      exact (hq_out _ (hab ▸ mem_image_of_mem c (mem_univ _))).elim
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      exact (hq_out _ (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
    · simp only [c', ha', hb', ↓reduceDIte] at hab
      have hfin := hq_inj hab
      have hv := congrArg Fin.val hfin
      dsimp at hv
      ext; omega
  · intro t
    have ht1 : (t + 1).val = (t.val + 1) % m := fin_add_one_val t
    by_cases h1 : t.val + 1 < lenC
    · have ht_lt : t.val < lenC := by omega
      have hmod : (t + 1).val = t.val + 1 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
      have ht1_lt : (t + 1).val < lenC := by omega
      simp only [c', ht_lt, ht1_lt, ↓reduceDIte]
      have hstep : j + ⟨(t + 1).val, by omega⟩ = (j + ⟨t.val, by omega⟩) + 1 := by
        rw [add_assoc j]
        congr 1
        apply Fin.ext
        have h1' : ((⟨t.val, by omega⟩ : Fin k) + 1).val = (t.val + 1) % k :=
          fin_add_one_val (⟨t.val, by omega⟩ : Fin k)
        change (t + 1).val = ((⟨t.val, by omega⟩ : Fin k) + 1).val
        rw [h1', hmod, Nat.mod_eq_of_lt (show t.val + 1 < k by omega)]
      rw [hstep]
      exact hc.2 _
    · by_cases h2 : t.val + 1 = lenC
      · have ht_lt : t.val < lenC := by omega
        have hmod : (t + 1).val = lenC := by rw [ht1, h2]; exact Nat.mod_eq_of_lt (by omega)
        have ht1_nlt : ¬ (t + 1).val < lenC := by omega
        simp only [c', ht_lt, ht1_nlt, ↓reduceDIte]
        have hj_end : j + ⟨t.val, by omega⟩ = i := by
          have hsub : j - i = ⟨d, by omega⟩ := by ext; rfl
          have hadd : (⟨d, by omega⟩ : Fin k) + ⟨t.val, by omega⟩ = 0 := by
            ext; change (d + t.val) % k = 0
            rw [show d + t.val = k by omega, Nat.mod_self]
          calc j + ⟨t.val, by omega⟩ = i + (j - i) + ⟨t.val, by omega⟩ := by abel
            _ = i + ((⟨d, by omega⟩ : Fin k) + ⟨t.val, by omega⟩) := by rw [hsub, add_assoc]
            _ = i := by rw [hadd, add_zero]
        have hq0 : (⟨(t + 1).val - lenC, by omega⟩ : Fin L) = ⟨0, by omega⟩ := by
          ext; dsimp; omega
        rw [hj_end, hq0]
        exact ha
      · by_cases h3 : t.val + 1 < m
        · have ht_nlt : ¬ t.val < lenC := by omega
          have hmod : (t + 1).val = t.val + 1 := by rw [ht1]; exact Nat.mod_eq_of_lt h3
          have ht1_nlt : ¬ (t + 1).val < lenC := by omega
          simp only [c', ht_nlt, ht1_nlt, ↓reduceDIte]
          have hstep := hq_adj (t.val - lenC) (by omega)
          have heq : (⟨(t + 1).val - lenC, by omega⟩ : Fin L) = ⟨t.val - lenC + 1, by omega⟩ := by
            ext; dsimp; omega
          rw [heq]
          exact hstep
        · have ht_eq : t.val = m - 1 := by omega
          have ht_nlt : ¬ t.val < lenC := by omega
          have hmod : (t + 1).val = 0 := by
            rw [ht1, show t.val + 1 = m by omega, Nat.mod_self]
          have ht1_lt : (t + 1).val < lenC := by omega
          simp only [c', ht_nlt, ht1_lt, ↓reduceDIte]
          have hqL : (⟨t.val - lenC, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := by
            ext; dsimp; omega
          have hj0 : j + ⟨(t + 1).val, by omega⟩ = j := by
            have : (⟨(t + 1).val, by omega⟩ : Fin k) = 0 := by ext; exact hmod
            rw [this, add_zero]
          rw [hqL, hj0]
          exact hb.symm

private lemma exists_induce_path_map {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {u v : {x : V // x ∈ S}} (hne : u ≠ v)
    (hr : (G.induce S).Reachable u v) :
    ∃ (L : ℕ) (hL : 2 ≤ L) (q : Fin L → V),
      Function.Injective q ∧ (∀ s, q s ∈ S) ∧
      q ⟨0, by omega⟩ = u.1 ∧ q ⟨L - 1, by omega⟩ = v.1 ∧
      ∀ (s : ℕ) (hs : s + 1 < L), G.Adj (q ⟨s, by omega⟩) (q ⟨s + 1, hs⟩) := by
  obtain ⟨w0⟩ := hr
  let p := w0.toPath
  have hp : p.1.IsPath := p.2
  have hlen_pos : 1 ≤ p.1.length := by
    cases p.1 with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  let L := p.1.support.length
  have hL_eq : L = p.1.length + 1 := Walk.length_support p.1
  have hL : 2 ≤ L := by omega
  let q : Fin L → V := fun s => (p.1.getVert s.val).1
  refine ⟨L, hL, q, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hsub : p.1.getVert a.val = p.1.getVert b.val := Subtype.ext hab
    rw [p.1.getVert_eq_support_getElem (by omega), p.1.getVert_eq_support_getElem (by omega)] at hsub
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hsub)
  · intro s; exact (p.1.getVert s.val).2
  · simp [q]
  · simp only [q, show L - 1 = p.1.length by omega, Walk.getVert_length]
  · intro s hs
    have hs' : s < p.1.length := by rw [hL_eq] at hs; omega
    exact p.1.adj_getVert_succ hs'

private lemma sort3_fin {k : ℕ} (a b d : Fin k) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ p0 p1 p2 : Fin k, p0.val < p1.val ∧ p1.val < p2.val ∧
      ({p0, p1, p2} : Finset (Fin k)) = {a, b, d} := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ d.val := fun h => had (Fin.ext h)
  have h3 : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  rcases lt_or_gt_of_ne h1 with h_ab | h_ba
  · rcases lt_or_gt_of_ne h3 with h_bd | h_db
    · exact ⟨a, b, d, h_ab, h_bd, rfl⟩
    · rcases lt_or_gt_of_ne h2 with h_ad | h_da
      · exact ⟨a, d, b, h_ad, h_db, by ext x; simp; tauto⟩
      · exact ⟨d, a, b, h_da, h_ab, by ext x; simp; tauto⟩
  · rcases lt_or_gt_of_ne h2 with h_ad | h_da
    · exact ⟨b, a, d, h_ba, h_ad, by ext x; simp; tauto⟩
    · rcases lt_or_gt_of_ne h3 with h_bd | h_db
      · exact ⟨b, d, a, h_bd, h_da, by ext x; simp; tauto⟩
      · exact ⟨d, b, a, h_db, h_ba, by ext x; simp; tauto⟩

private lemma fin_sub_val_of_lt {k : ℕ} [NeZero k] {a b : Fin k} (h : a.val < b.val) :
    (b - a).val = b.val - a.val := by
  have h0 : a + (b - a) = b := by abel
  have h1 : (a.val + (b - a).val) % k = b.val := by
    rw [← Fin.val_add, h0]
  have hlt := (b - a).isLt
  by_cases hsum : a.val + (b - a).val < k
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma fin_sub_val_of_gt {k : ℕ} [NeZero k] {a b : Fin k} (h : b.val < a.val) :
    (b - a).val = k + b.val - a.val := by
  have h0 : a + (b - a) = b := by abel
  have h1 : (a.val + (b - a).val) % k = b.val := by
    rw [← Fin.val_add, h0]
  have hlt := (b - a).isLt
  by_cases hsum : a.val + (b - a).val < k
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma outside_cycle_independent {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle10 : Fintype.card V ≤ 10) (hconn : IsKVertexConnected G 3) (hreg : G.IsRegularOfDegree 3)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : Fin k → V} (hc : IsCycleMap G k c)
    (hmax : ∀ (m : ℕ) [NeZero m], k < m → ¬ ∃ c' : Fin m → V, IsCycleMap G m c') :
    ∀ x y : V, x ∉ univ.image c → y ∉ univ.image c → ¬ G.Adj x y := by
  classical
  intro x y hxC hyC hxy
  let C : Finset V := univ.image c
  have hCcard : C.card = k := by
    rw [card_image_of_injective _ hc.1, card_univ, Fintype.card_fin]
  let S : Set V := (C : Set V)ᶜ
  have hxS : x ∈ S := hxC
  have hyS : y ∈ S := hyC
  let H : Finset V := (univ \ C).filter (fun z =>
    if hz : z ∈ S then (G.induce S).Reachable ⟨x, hxS⟩ ⟨z, hz⟩ else False)
  have hHS : ∀ z ∈ H, z ∈ S := fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).2
  have hHreach : ∀ z (hz : z ∈ H), (G.induce S).Reachable ⟨x, hxS⟩ ⟨z, hHS z hz⟩ := by
    intro z hz
    have h := (mem_filter.mp hz).2
    simpa [hHS z hz] using h
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxC⟩, by simp [hxS]⟩
  have hyH : y ∈ H := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hyC⟩, by
    simp only [hyS, ↓reduceDIte]
    exact SimpleGraph.Adj.reachable hxy⟩
  have hHclosed : ∀ u ∈ H, ∀ z : V, z ∉ C → G.Adj u z → z ∈ H := by
    intro u hu z hzC huz
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hzC⟩, ?_⟩
    simp only [show z ∈ S from hzC, ↓reduceDIte]
    exact (hHreach u hu).trans (SimpleGraph.Adj.reachable huz)
  have hH_ge2 : 2 ≤ H.card := by
    have hsub : ({x, y} : Finset V) ⊆ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl; exact hxH; exact hyH
    have hle := card_le_card hsub
    rw [card_pair (G.ne_of_adj hxy)] at hle
    exact hle
  have hHdisj : Disjoint H C := disjoint_left.mpr (fun z hz => hHS z hz)
  have hHk_le : k + H.card ≤ 10 := by
    have hle : (C ∪ H).card ≤ Fintype.card V := card_le_univ _
    rw [card_union_of_disjoint hHdisj.symm, hCcard] at hle
    omega
  let A : Finset (Fin k) := univ.filter (fun i => ∃ h ∈ H, G.Adj (c i) h)
  have hA_ge3 : 3 ≤ A.card := by
    by_contra hlt
    push Not at hlt
    let X : Finset V := A.image c
    have hXcard : X.card < 3 := by
      rw [card_image_of_injective _ hc.1]; exact hlt
    have hAi_ex : (univ \ A).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
      omega
    obtain ⟨i0, hi0⟩ := hAi_ex
    have hi0A : i0 ∉ A := (mem_sdiff.mp hi0).2
    have hci0X : c i0 ∉ X := by
      intro hm; rcases mem_image.mp hm with ⟨i, hiA, heq⟩
      exact hi0A (hc.1 heq ▸ hiA)
    have hxX : x ∉ X := by
      intro hm; rcases mem_image.mp hm with ⟨i, _, heq⟩
      exact hxC (heq ▸ mem_image_of_mem c (mem_univ i))
    have hconnX := hconn.2 X hXcard
    obtain ⟨w⟩ := hconnX ⟨x, hxX⟩ ⟨c i0, hci0X⟩
    have hstay : ∀ {u v : {z : V // z ∈ (X : Set V)ᶜ}} (p : (G.induce (X : Set V)ᶜ).Walk u v),
        u.1 ∈ H → v.1 ∈ H := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons u v w huv p ih =>
        intro huH
        apply ih
        by_cases hvC : v.1 ∈ C
        · rcases mem_image.mp hvC with ⟨i, _, hi⟩
          have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _, u.1, huH, hi ▸ huv.symm⟩
          exact (v.2 (hi ▸ mem_image_of_mem c hiA)).elim
        · exact hHclosed u.1 huH v.1 hvC huv
    have hci0H : c i0 ∈ H := hstay w hxH
    exact hHS (c i0) hci0H (mem_image_of_mem c (mem_univ i0))
  have hgap_ge2 : ∀ i j : Fin k, i ≠ j → ∀ h ∈ H, G.Adj (c i) h → G.Adj (c j) h →
      2 ≤ (j - i).val := by
    intro i j hij h hh ha hb
    have hpos : 0 < (j - i).val := by
      by_contra h0
      have hz : j - i = 0 := by ext; simp only [Fin.val_zero]; omega
      exact hij (sub_eq_zero.mp hz).symm
    by_contra hlt
    have h1 : (j - i).val = 1 := by omega
    have hj_eq : j = i + 1 := by
      have : j - i = 1 := by ext; rw [h1]; change 1 = 1 % k; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [← sub_add_cancel j i, this, add_comm]
    exact no_consecutive_same_outside hk hc hmax (hHS h hh) ha (hj_eq ▸ hb)
  have hgap_ge3 : ∀ i j : Fin k, i ≠ j → ∀ h1 ∈ H, ∀ h2 ∈ H, h1 ≠ h2 →
      G.Adj (c i) h1 → G.Adj (c j) h2 → 3 ≤ (j - i).val := by
    intro i j hij h1 hh1 h2 hh2 hne ha hb
    have hpos : 0 < (j - i).val := by
      by_contra h0
      have hz : j - i = 0 := by ext; simp only [Fin.val_zero]; omega
      exact hij (sub_eq_zero.mp hz).symm
    by_contra hlt
    have hle2 : (j - i).val ≤ 2 := by omega
    have hreach : (G.induce S).Reachable ⟨h1, hHS h1 hh1⟩ ⟨h2, hHS h2 hh2⟩ :=
      (hHreach h1 hh1).symm.trans (hHreach h2 hh2)
    obtain ⟨L, hL, q, hq_inj, hq_S, hq0, hqL, hq_adj⟩ :=
      exists_induce_path_map (fun heq => hne (congrArg Subtype.val heq)) hreach
    exact no_close_path_outside hk hc hmax hL q hq_inj hq_S hq_adj (hq0.symm ▸ ha) (hqL.symm ▸ hb)
      (by omega) hle2
  by_cases hH3 : 3 ≤ H.card
  · -- Pick 3 distinct vertices in A, sorted p0 < p1 < p2
    obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq hA_ge3
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp hBcard
    obtain ⟨p0, p1, p2, hp01, hp12, hBeq⟩ := sort3_fin a b d hab had hbd
    have hp0A : p0 ∈ A := hBA (hBeq ▸ by simp)
    have hp1A : p1 ∈ A := hBA (hBeq ▸ by simp)
    have hp2A : p2 ∈ A := hBA (hBeq ▸ by simp)
    obtain ⟨h0, hh0, ha0⟩ := (mem_filter.mp hp0A).2
    obtain ⟨h1, hh1, ha1⟩ := (mem_filter.mp hp1A).2
    obtain ⟨h2, hh2, ha2⟩ := (mem_filter.mp hp2A).2
    have hnot_all_eq : ¬ (h0 = h1 ∧ h1 = h2) := by
      rintro ⟨rfl, rfl⟩
      have hne01 : p0 ≠ p1 := fun h => by rw [h] at hp01; omega
      have hne02 : p0 ≠ p2 := fun h => by rw [h] at hp01; omega
      have hne12 : p1 ≠ p2 := fun h => by rw [h] at hp12; omega
      -- h0 has 3 neighbors c p0, c p1, c p2 in C, so no neighbor in H; contradicts H connected & |H|>=2
      obtain ⟨w, hwH, hwh0⟩ : ∃ w ∈ H, w ≠ h0 := by
        by_cases hxh : x = h0
        · exact ⟨y, hyH, hxh ▸ (G.ne_of_adj hxy).symm⟩
        · exact ⟨x, hxH, hxh⟩
      have hr : (G.induce S).Reachable ⟨h0, hHS h0 hh0⟩ ⟨w, hHS w hwH⟩ :=
        (hHreach h0 hh0).symm.trans (hHreach w hwH)
      obtain ⟨L, hL, q, hq_inj, hq_S, hq0, _, hq_adj⟩ :=
        exists_induce_path_map (fun heq => hwh0 (congrArg Subtype.val heq).symm) hr
      have hq1_adj : G.Adj h0 (q ⟨1, by omega⟩) := by
        have hstep := hq_adj 0 (by omega)
        simpa [hq0] using hstep
      have hq1C : q ⟨1, by omega⟩ ∉ C := hq_S ⟨1, by omega⟩
      let T : Finset V := {c p0, c p1, c p2, q ⟨1, by omega⟩}
      have hTsub : T ⊆ univ.filter (G.Adj h0) := by
        intro z hz; simp only [T, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, ha0.symm⟩
        · exact mem_filter.mpr ⟨mem_univ _, ha1.symm⟩
        · exact mem_filter.mpr ⟨mem_univ _, ha2.symm⟩
        · exact mem_filter.mpr ⟨mem_univ _, hq1_adj⟩
      have hTcard : T.card = 4 := by
        have hq0ne : q ⟨1, by omega⟩ ≠ c p0 := fun h => hq1C (h ▸ mem_image_of_mem c (mem_univ _))
        have hq1ne : q ⟨1, by omega⟩ ≠ c p1 := fun h => hq1C (h ▸ mem_image_of_mem c (mem_univ _))
        have hq2ne : q ⟨1, by omega⟩ ≠ c p2 := fun h => hq1C (h ▸ mem_image_of_mem c (mem_univ _))
        simp only [T]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hq2ne.symm]
        · simp [hc.1.eq_iff, hne12, hq1ne.symm]
        · simp [hc.1.eq_iff, hne01, hne02, hq0ne.symm]
      have hle := card_le_card hTsub
      rw [hTcard, card_filter_adj hreg h0] at hle
      omega
    have g01 : (p1 - p0).val = p1.val - p0.val := fin_sub_val_of_lt hp01
    have g12 : (p2 - p1).val = p2.val - p1.val := fin_sub_val_of_lt hp12
    have g20 : (p0 - p2).val = k + p0.val - p2.val := fin_sub_val_of_gt (by omega)
    have hp01_ne : p0 ≠ p1 := fun h => by rw [h] at hp01; omega
    have hp12_ne : p1 ≠ p2 := fun h => by rw [h] at hp12; omega
    have hp20_ne : p2 ≠ p0 := fun h => by rw [h] at hp12; omega
    have h01_2 : 2 ≤ (p1 - p0).val := by
      by_cases e : h0 = h1
      · exact hgap_ge2 p0 p1 hp01_ne h0 hh0 ha0 (e ▸ ha1)
      · exact le_trans (by omega) (hgap_ge3 p0 p1 hp01_ne h0 hh0 h1 hh1 e ha0 ha1)
    have h12_2 : 2 ≤ (p2 - p1).val := by
      by_cases e : h1 = h2
      · exact hgap_ge2 p1 p2 hp12_ne h1 hh1 ha1 (e ▸ ha2)
      · exact le_trans (by omega) (hgap_ge3 p1 p2 hp12_ne h1 hh1 h2 hh2 e ha1 ha2)
    have h20_2 : 2 ≤ (p0 - p2).val := by
      by_cases e : h2 = h0
      · exact hgap_ge2 p2 p0 hp20_ne h2 hh2 ha2 (e ▸ ha0)
      · exact le_trans (by omega) (hgap_ge3 p2 p0 hp20_ne h2 hh2 h0 hh0 e ha2 ha0)
    by_cases e01 : h0 = h1
    · have e12 : h1 ≠ h2 := fun h => hnot_all_eq ⟨e01, h⟩
      have e20 : h2 ≠ h0 := fun h => e12 (e01 ▸ h.symm)
      have h12_3 := hgap_ge3 p1 p2 hp12_ne h1 hh1 h2 hh2 e12 ha1 ha2
      have h20_3 := hgap_ge3 p2 p0 hp20_ne h2 hh2 h0 hh0 e20 ha2 ha0
      omega
    · have h01_3 := hgap_ge3 p0 p1 hp01_ne h0 hh0 h1 hh1 e01 ha0 ha1
      by_cases e12 : h1 = h2
      · have e20 : h2 ≠ h0 := fun h => e01 (h ▸ e12).symm
        have h20_3 := hgap_ge3 p2 p0 hp20_ne h2 hh2 h0 hh0 e20 ha2 ha0
        omega
      · have h12_3 := hgap_ge3 p1 p2 hp12_ne h1 hh1 h2 hh2 e12 ha1 ha2
        omega
  · -- |H| = 2, so H = {x, y}, each of x, y has 2 neighbors on C -> 4 distinct indices!
    have hH2 : H.card = 2 := by omega
    have hHeq : H = {x, y} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxH; exact hyH
      · rw [hH2, card_pair (G.ne_of_adj hxy)]
    have hnbr_in_C : ∀ u ∈ H, ∀ w : V, w ∉ H → G.Adj u w → w ∈ C := by
      intro u hu w hwH huw
      by_contra hwC
      exact hwH (hHclosed u hu w hwC huw)
    let Nx : Finset (Fin k) := univ.filter (fun i => G.Adj (c i) x)
    let Ny : Finset (Fin k) := univ.filter (fun i => G.Adj (c i) y)
    have hNx_card : Nx.card = 2 := by
      have himg : Nx.image c = (univ.filter (G.Adj x)).erase y := by
        ext w; simp only [Nx, mem_image, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨fun h => hyC (h ▸ mem_image_of_mem c (mem_univ i)), hi.symm⟩
        · rintro ⟨hwy, hxw⟩
          have hwH : w ∉ H := by
            rw [hHeq]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨G.ne_of_adj hxw.symm, hwy⟩
          rcases mem_image.mp (hnbr_in_C x hxH w hwH hxw) with ⟨i, _, rfl⟩
          exact ⟨i, hxw.symm, rfl⟩
      rw [← card_image_of_injective _ hc.1, himg,
        card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hxy⟩), card_filter_adj hreg x]
    have hNy_card : Ny.card = 2 := by
      have himg : Ny.image c = (univ.filter (G.Adj y)).erase x := by
        ext w; simp only [Ny, mem_image, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨fun h => hxC (h ▸ mem_image_of_mem c (mem_univ i)), hi.symm⟩
        · rintro ⟨hwx, hyw⟩
          have hwH : w ∉ H := by
            rw [hHeq]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hwx, G.ne_of_adj hyw.symm⟩
          rcases mem_image.mp (hnbr_in_C y hyH w hwH hyw) with ⟨i, _, rfl⟩
          exact ⟨i, hyw.symm, rfl⟩
      rw [← card_image_of_injective _ hc.1, himg,
        card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩), card_filter_adj hreg y]
    have hdisj : Disjoint Nx Ny := by
      refine disjoint_left.mpr (fun i hix hiy => ?_)
      have heq := cycle_at_most_one_outside hreg hk hc i hxC hyC
        (mem_filter.mp hix).2 (mem_filter.mp hiy).2
      exact G.ne_of_adj hxy heq
    let U : Finset (Fin k) := Nx ∪ Ny
    have hUcard : U.card = 4 := by
      rw [card_union_of_disjoint hdisj, hNx_card, hNy_card]
    let emb : Fin 4 ↪o Fin k := U.orderEmbOfFin hUcard
    have hmemU : ∀ t : Fin 4, emb t ∈ U := fun t => orderEmbOfFin_mem U hUcard t
    let lbl : Fin 4 → Bool := fun t => decide (emb t ∈ Nx)
    have hlbl_cnt : (univ.filter (fun t : Fin 4 => lbl t = true)).card = 2 := by
      have himg : (univ.filter (fun t : Fin 4 => lbl t = true)).image emb = Nx := by
        ext i
        simp only [lbl, mem_image, mem_filter, mem_univ, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hi
          have hiU : i ∈ U := mem_union_left _ hi
          have hrange : i ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin U hUcard]; exact hiU
          rcases hrange with ⟨t, rfl⟩
          exact ⟨t, hi, rfl⟩
      rw [← hNx_card, ← himg, card_image_of_injective _ emb.injective]
    have htransitions : 2 ≤ (univ.filter (fun t : Fin 4 => lbl t ≠ lbl (t + 1))).card := by
      have hbool : ∀ f : Fin 4 → Bool, (univ.filter (fun t : Fin 4 => f t = true)).card = 2 →
          2 ≤ (univ.filter (fun t : Fin 4 => f t ≠ f (t + 1))).card := by
        decide
      exact hbool lbl hlbl_cnt
    have hgap_all : ∀ t : Fin 4,
        (if lbl t ≠ lbl (t + 1) then 3 else 2) ≤ (emb (t + 1) - emb t).val := by
      intro t
      have hne_t : emb t ≠ emb (t + 1) := fun h =>
        (by decide : ∀ u : Fin 4, u ≠ u + 1) t (emb.injective h)
      have htU := hmemU t
      have ht1U := hmemU (t + 1)
      have ht_case : (lbl t = true ∧ G.Adj (c (emb t)) x) ∨ (lbl t = false ∧ G.Adj (c (emb t)) y) := by
        by_cases h : emb t ∈ Nx
        · left; exact ⟨by simp [lbl, h], (mem_filter.mp h).2⟩
        · right
          have hy' : emb t ∈ Ny := (mem_union.mp htU).resolve_left h
          exact ⟨by simp [lbl, h], (mem_filter.mp hy').2⟩
      have ht1_case : (lbl (t + 1) = true ∧ G.Adj (c (emb (t + 1))) x) ∨
          (lbl (t + 1) = false ∧ G.Adj (c (emb (t + 1))) y) := by
        by_cases h : emb (t + 1) ∈ Nx
        · left; exact ⟨by simp [lbl, h], (mem_filter.mp h).2⟩
        · right
          have hy' : emb (t + 1) ∈ Ny := (mem_union.mp ht1U).resolve_left h
          exact ⟨by simp [lbl, h], (mem_filter.mp hy').2⟩
      rcases ht_case with ⟨hl1, ha1⟩ | ⟨hl1, ha1⟩ <;> rcases ht1_case with ⟨hl2, ha2⟩ | ⟨hl2, ha2⟩
      · simp only [hl1, hl2, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hgap_ge2 _ _ hne_t x hxH ha1 ha2
      · simp only [hl1, hl2, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
        exact hgap_ge3 _ _ hne_t x hxH y hyH (G.ne_of_adj hxy) ha1 ha2
      · simp only [hl1, hl2, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
        exact hgap_ge3 _ _ hne_t y hyH x hxH (G.ne_of_adj hxy).symm ha1 ha2
      · simp only [hl1, hl2, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hgap_ge2 _ _ hne_t y hyH ha1 ha2
    have h01 : (emb 0).val < (emb 1).val := emb.strictMono (by decide)
    have h12 : (emb 1).val < (emb 2).val := emb.strictMono (by decide)
    have h23 : (emb 2).val < (emb 3).val := emb.strictMono (by decide)
    have hsum_k : ∑ t : Fin 4, (emb (t + 1) - emb t).val = k := by
      rw [Fin.sum_univ_four]
      have g0 : (emb (0 + 1) - emb 0).val = (emb 1).val - (emb 0).val := fin_sub_val_of_lt h01
      have g1 : (emb (1 + 1) - emb 1).val = (emb 2).val - (emb 1).val := fin_sub_val_of_lt h12
      have g2 : (emb (2 + 1) - emb 2).val = (emb 3).val - (emb 2).val := fin_sub_val_of_lt h23
      have g3 : (emb (3 + 1) - emb 3).val = k + (emb 0).val - (emb 3).val := by
        have h31 : (3 : Fin 4) + 1 = 0 := by decide
        rw [h31]; exact fin_sub_val_of_gt (by omega)
      omega
    have hsum_lb : 10 ≤ ∑ t : Fin 4, (if lbl t ≠ lbl (t + 1) then 3 else 2) := by
      have hsplit : ∑ t : Fin 4, (if lbl t ≠ lbl (t + 1) then 3 else 2) =
          8 + (univ.filter (fun t : Fin 4 => lbl t ≠ lbl (t + 1))).card := by
        rw [Finset.card_filter]
        have h1 : ∀ t : Fin 4, (if lbl t ≠ lbl (t + 1) then 3 else 2) =
            2 + (if lbl t ≠ lbl (t + 1) then 1 else 0) := by
          intro t; split_ifs <;> omega
        simp_rw [h1]
        rw [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
        rfl
      omega
    have hsum_le : ∑ t : Fin 4, (if lbl t ≠ lbl (t + 1) then 3 else 2) ≤ k := by
      rw [← hsum_k]
      exact Finset.sum_le_sum (fun t _ => hgap_all t)
    omega

/-! ### Part 6: Ruling out |V \ C| = 2 via shift pigeonhole -/

private lemma ham_of_two_xy_pairs {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 4 ≤ k) (hcard : Fintype.card V = k + 2)
    {c : Fin k → V} (hc : IsCycleMap G k c)
    {x y : V} (hxy : x ≠ y) (hxC : x ∉ univ.image c) (hyC : y ∉ univ.image c)
    {i j : Fin k} (hij : i ≠ j) (hji1 : j ≠ i + 1) (hij1 : i ≠ j + 1)
    (hxi : G.Adj x (c i)) (hyi1 : G.Adj y (c (i + 1)))
    (hxj : G.Adj x (c j)) (hyj1 : G.Adj y (c (j + 1))) : G.IsHamiltonian := by
  have : NeZero (k + 2) := ⟨by omega⟩
  let d : ℕ := (j - i).val
  have hd_eq : d = (j - i).val := rfl
  have hd_ge2 : 2 ≤ d := by
    have hpos : 0 < d := by
      by_contra h0
      have hz : j - i = 0 := by ext; change (j - i).val = 0; omega
      exact hij (sub_eq_zero.mp hz).symm
    by_contra hlt
    have h1 : (j - i).val = 1 := by omega
    have hji1' : j - i = 1 := by
      ext; rw [h1]; change 1 = 1 % k; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact hji1 (by rw [← sub_add_cancel j i, hji1', add_comm])
  have hd_le : d ≤ k - 2 := by
    have hlt_k : d < k := (j - i).isLt
    by_contra hgt
    have h1 : (j - i).val = k - 1 := by omega
    have hji_add : (j - i) + 1 = 0 := by
      ext; rw [fin_add_one_val, h1, show k - 1 + 1 = k by omega, Nat.mod_self]; rfl
    have : i = j + 1 := by
      have h := congrArg (· + i) hji_add
      have hl : (j - i) + 1 + i = j + 1 := by abel
      rw [hl, zero_add] at h
      exact h.symm
    exact hij1 this
  let len1 : ℕ := k - d
  let f : Fin (k + 2) → V := fun t =>
    if h0 : t.val = 0 then x
    else if h1 : t.val ≤ len1 then c (i - ⟨t.val - 1, by omega⟩)
    else if h2 : t.val = len1 + 1 then y
    else c (i + 1 + ⟨t.val - (len1 + 2), by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · ext; omega
    · simp only [f, ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab
      · exact (hxC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
      · exact (hxy hab).elim
      · exact (hxC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
    · simp only [f, ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab
      · exact (hxC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
      · exact (hxy hab.symm).elim
      · exact (hxC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
    · simp only [f, ha0, hb0, ↓reduceDIte] at hab
      by_cases ha1 : a.val ≤ len1 <;> by_cases hb1 : b.val ≤ len1
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have hfin := hc.1 hab
        have hsub : (⟨a.val - 1, by omega⟩ : Fin k) = ⟨b.val - 1, by omega⟩ := by
          have h := congrArg (fun z => i - z) hfin
          simpa [sub_sub_cancel] using h
        have hv := congrArg Fin.val hsub; dsimp at hv; ext; omega
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases hb2 : b.val = len1 + 1
        · simp only [hb2, ↓reduceDIte] at hab
          exact (hyC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
        · simp only [hb2, ↓reduceDIte] at hab
          have hfin := hc.1 hab
          -- i - (a - 1) = i + 1 + (b - (len1 + 2)) => (a - 1) + 1 + (b - len1 - 2) = 0 mod k
          have hsum0 : (⟨a.val - 1, by omega⟩ : Fin k) + 1 + ⟨b.val - (len1 + 2), by omega⟩ = 0 := by
            have h1 := congrArg (fun z => z - i + ⟨a.val - 1, by omega⟩) hfin
            have hl : i - ⟨a.val - 1, by omega⟩ - i + ⟨a.val - 1, by omega⟩ = 0 := by abel
            have hr : i + 1 + ⟨b.val - (len1 + 2), by omega⟩ - i + ⟨a.val - 1, by omega⟩ =
                ⟨a.val - 1, by omega⟩ + 1 + ⟨b.val - (len1 + 2), by omega⟩ := by abel
            rw [hl, hr] at h1
            exact h1.symm
          have hv : ((⟨a.val - 1, by omega⟩ : Fin k) + 1 + ⟨b.val - (len1 + 2), by omega⟩).val = 0 :=
            congrArg Fin.val hsum0
          have hv' : ((a.val - 1) + 1 + (b.val - (len1 + 2))) % k = 0 := by
            simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega)] using hv
          have hpos : 0 < (a.val - 1) + 1 + (b.val - (len1 + 2)) := by omega
          have hlt : (a.val - 1) + 1 + (b.val - (len1 + 2)) < k := by omega
          rw [Nat.mod_eq_of_lt hlt] at hv'
          omega
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = len1 + 1
        · simp only [ha2, ↓reduceDIte] at hab
          exact (hyC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
        · simp only [ha2, ↓reduceDIte] at hab
          have hfin := hc.1 hab.symm
          have hsum0 : (⟨b.val - 1, by omega⟩ : Fin k) + 1 + ⟨a.val - (len1 + 2), by omega⟩ = 0 := by
            have h1 := congrArg (fun z => z - i + ⟨b.val - 1, by omega⟩) hfin
            have hl : i - ⟨b.val - 1, by omega⟩ - i + ⟨b.val - 1, by omega⟩ = 0 := by abel
            have hr : i + 1 + ⟨a.val - (len1 + 2), by omega⟩ - i + ⟨b.val - 1, by omega⟩ =
                ⟨b.val - 1, by omega⟩ + 1 + ⟨a.val - (len1 + 2), by omega⟩ := by abel
            rw [hl, hr] at h1
            exact h1.symm
          have hv : ((⟨b.val - 1, by omega⟩ : Fin k) + 1 + ⟨a.val - (len1 + 2), by omega⟩).val = 0 :=
            congrArg Fin.val hsum0
          have hv' : ((b.val - 1) + 1 + (a.val - (len1 + 2))) % k = 0 := by
            simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega)] using hv
          have hpos : 0 < (b.val - 1) + 1 + (a.val - (len1 + 2)) := by omega
          have hlt : (b.val - 1) + 1 + (a.val - (len1 + 2)) < k := by omega
          rw [Nat.mod_eq_of_lt hlt] at hv'
          omega
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a.val = len1 + 1 <;> by_cases hb2 : b.val = len1 + 1
        · ext; omega
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact (hyC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact (hyC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          have hfin := add_left_cancel (hc.1 hab)
          have hv := congrArg Fin.val hfin; dsimp at hv; ext; omega
  have hf_adj : ∀ t : Fin (k + 2), G.Adj (f t) (f (t + 1)) := by
    intro t
    have ht1 : (t + 1).val = (t.val + 1) % (k + 2) := fin_add_one_val t
    by_cases h0 : t.val = 0
    · have hmod : (t + 1).val = 1 := by rw [ht1, h0]; exact Nat.mod_eq_of_lt (by omega)
      have hn0 : ¬ (t + 1).val = 0 := by omega
      have hle1 : (t + 1).val ≤ len1 := by omega
      simp only [f, h0, hn0, hle1, ↓reduceDIte]
      have hz : (⟨(t + 1).val - 1, by omega⟩ : Fin k) = 0 := by ext; dsimp; omega
      rw [hz, sub_zero]
      exact hxi
    · by_cases h1 : t.val < len1
      · have hle1 : t.val ≤ len1 := by omega
        have hmod : (t + 1).val = t.val + 1 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
        have hn0 : ¬ (t + 1).val = 0 := by omega
        have h1le1 : (t + 1).val ≤ len1 := by omega
        simp only [f, h0, hle1, hn0, h1le1, ↓reduceDIte]
        have hstep : i - ⟨t.val - 1, by omega⟩ = (i - ⟨(t + 1).val - 1, by omega⟩) + 1 := by
          have hs : (⟨(t + 1).val - 1, by omega⟩ : Fin k) = ⟨t.val - 1, by omega⟩ + 1 := by
            ext; rw [fin_add_one_val ⟨t.val - 1, by omega⟩]
            show (t + 1).val - 1 = (t.val - 1 + 1) % k
            rw [hmod, show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hs]; abel
        rw [hstep]
        exact (hc.2 _).symm
      · by_cases h1eq : t.val = len1
        · have hle1 : t.val ≤ len1 := by omega
          have hmod : (t + 1).val = len1 + 1 := by rw [ht1, h1eq]; exact Nat.mod_eq_of_lt (by omega)
          have hn0 : ¬ (t + 1).val = 0 := by omega
          have hnle1 : ¬ (t + 1).val ≤ len1 := by omega
          have hft : f t = c (i - ⟨t.val - 1, by omega⟩) := by
            unfold f; rw [dif_neg h0, dif_pos hle1]
          have hft1 : f (t + 1) = y := by
            unfold f; rw [dif_neg hn0, dif_neg hnle1, dif_pos hmod]
          have hj1 : i - ⟨t.val - 1, by omega⟩ = j + 1 := by
            have hsub : j - i = ⟨d, by omega⟩ := by ext; rfl
            have hsum : (⟨d, by omega⟩ : Fin k) + 1 + ⟨t.val - 1, by omega⟩ = 0 := by
              ext
              rw [Fin.val_add, Fin.val_add, Fin.val_one', Fin.val_zero,
                Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_add_mod,
                show d + 1 + (t.val - 1) = k by omega, Nat.mod_self]
            have h2' := congrArg (fun z => i + z) hsum
            have h1' : i + (⟨d, by omega⟩ + 1 + ⟨t.val - 1, by omega⟩) =
                j + 1 + ⟨t.val - 1, by omega⟩ := by
              rw [← hsub]; abel
            rw [h1', add_zero] at h2'
            exact (eq_sub_of_add_eq h2').symm
          rw [hft, hft1, hj1]
          exact hyj1.symm
        · by_cases h2 : t.val = len1 + 1
          · have hnle1 : ¬ t.val ≤ len1 := by omega
            have hmod : (t + 1).val = len1 + 2 := by rw [ht1, h2]; exact Nat.mod_eq_of_lt (by omega)
            have hn0 : ¬ (t + 1).val = 0 := by omega
            have h1nle1 : ¬ (t + 1).val ≤ len1 := by omega
            have h1n2 : ¬ (t + 1).val = len1 + 1 := by omega
            have hft : f t = y := by
              unfold f; rw [dif_neg h0, dif_neg hnle1, dif_pos h2]
            have hft1 : f (t + 1) = c (i + 1 + ⟨(t + 1).val - (len1 + 2), by omega⟩) := by
              unfold f; rw [dif_neg hn0, dif_neg h1nle1, dif_neg h1n2]
            have hz : (⟨(t + 1).val - (len1 + 2), by omega⟩ : Fin k) = 0 := by ext; dsimp; omega
            rw [hft, hft1, hz, add_zero]
            exact hyi1
          · by_cases h3 : t.val + 1 < k + 2
            · have hnle1 : ¬ t.val ≤ len1 := by omega
              have hmod : (t + 1).val = t.val + 1 := by rw [ht1]; exact Nat.mod_eq_of_lt h3
              have hn0 : ¬ (t + 1).val = 0 := by omega
              have h1nle1 : ¬ (t + 1).val ≤ len1 := by omega
              have h1n2 : ¬ (t + 1).val = len1 + 1 := by omega
              simp only [f, h0, hnle1, h2, hn0, h1nle1, h1n2, ↓reduceDIte]
              have hstep : i + 1 + ⟨(t + 1).val - (len1 + 2), by omega⟩ =
                  (i + 1 + ⟨t.val - (len1 + 2), by omega⟩) + 1 := by
                rw [add_assoc (i + 1)]
                congr 1
                apply Fin.ext
                rw [fin_add_one_val ⟨t.val - (len1 + 2), by omega⟩]
                show (t + 1).val - (len1 + 2) = (t.val - (len1 + 2) + 1) % k
                rw [hmod, show t.val + 1 - (len1 + 2) = t.val - (len1 + 2) + 1 by omega,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hstep]
              exact hc.2 _
            · have hlast : t.val = k + 1 := by omega
              have hnle1 : ¬ t.val ≤ len1 := by omega
              have hmod : (t + 1).val = 0 := by
                rw [ht1, hlast, show k + 1 + 1 = k + 2 by omega, Nat.mod_self]
              simp only [f, h0, hnle1, h2, hmod, ↓reduceDIte]
              have hj_eq : i + 1 + ⟨t.val - (len1 + 2), by omega⟩ = j := by
                have hsub : j - i = ⟨d, by omega⟩ := by ext; rfl
                have hd_eq : (1 : Fin k) + ⟨t.val - (len1 + 2), by omega⟩ = ⟨d, by omega⟩ := by
                  ext
                  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
                    show 1 + (t.val - (len1 + 2)) = d by omega, Nat.mod_eq_of_lt (by omega)]
                rw [add_assoc, hd_eq, ← hsub]; abel
              rw [hj_eq]
              exact hxj.symm
  exact isHamiltonian_of_cycleMap (by omega) hcard f ⟨hf_inj, hf_adj⟩

private lemma outside_card_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle10 : Fintype.card V ≤ 10) (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) (hk_lt : k < Fintype.card V) {c : Fin k → V} (hc : IsCycleMap G k c)
    (hmax : ∀ (m : ℕ) [NeZero m], k < m → ¬ ∃ c' : Fin m → V, IsCycleMap G m c')
    (hind : ∀ x y : V, x ∉ univ.image c → y ∉ univ.image c → ¬ G.Adj x y) :
    Fintype.card V = k + 1 := by
  let C : Finset V := univ.image c
  have hCcard : C.card = k := by
    rw [card_image_of_injective _ hc.1, card_univ, Fintype.card_fin]
  let I : Finset V := univ \ C
  have hIcard : I.card = Fintype.card V - k := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, hCcard]
  have hnbr_in_C : ∀ x ∈ I, univ.filter (G.Adj x) ⊆ C := by
    intro x hx w hw
    by_contra hwC
    exact hind x w (mem_sdiff.mp hx).2 hwC (mem_filter.mp hw).2
  have hdisj_nbr : Set.PairwiseDisjoint (I : Set V) (fun x => univ.filter (G.Adj x)) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr (fun w hwx hwy => ?_)
    have hwC : w ∈ C := hnbr_in_C x hx hwx
    rcases mem_image.mp hwC with ⟨i, _, rfl⟩
    exact hxy (cycle_at_most_one_outside hreg hk hc i (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2
      (mem_filter.mp hwx).2.symm (mem_filter.mp hwy).2.symm)
  have h3I_le_k : 3 * I.card ≤ k := by
    have hsub : I.biUnion (fun x => univ.filter (G.Adj x)) ⊆ C :=
      biUnion_subset.mpr (fun x hx => hnbr_in_C x hx)
    have hle := card_le_card hsub
    rw [card_biUnion hdisj_nbr, hCcard] at hle
    have hsum : ∑ x ∈ I, (univ.filter (G.Adj x)).card = 3 * I.card := by
      calc ∑ x ∈ I, (univ.filter (G.Adj x)).card
          = ∑ _x ∈ I, 3 := Finset.sum_congr rfl (fun x _ => card_filter_adj hreg x)
        _ = I.card * 3 := by simp
        _ = 3 * I.card := Nat.mul_comm _ _
    omega
  have hI_le2 : I.card ≤ 2 := by omega
  by_contra hne1
  have hI2 : I.card = 2 := by omega
  obtain ⟨x, y, hxy, hIeq⟩ := card_eq_two.mp hI2
  have hxI : x ∈ I := hIeq ▸ by simp
  have hyI : y ∈ I := hIeq ▸ by simp
  have hxC : x ∉ C := (mem_sdiff.mp hxI).2
  have hyC : y ∉ C := (mem_sdiff.mp hyI).2
  let Nx : Finset (Fin k) := univ.filter (fun i => G.Adj x (c i))
  let Ny : Finset (Fin k) := univ.filter (fun i => G.Adj y (c i))
  have hNx3 : Nx.card = 3 := by
    have himg : Nx.image c = univ.filter (G.Adj x) := by
      ext w; simp only [Nx, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw
        rcases mem_image.mp (hnbr_in_C x hxI (mem_filter.mpr ⟨mem_univ _, hw⟩)) with ⟨i, _, rfl⟩
        exact ⟨i, hw, rfl⟩
    rw [← card_image_of_injective _ hc.1, himg, card_filter_adj hreg x]
  have hNy3 : Ny.card = 3 := by
    have himg : Ny.image c = univ.filter (G.Adj y) := by
      ext w; simp only [Ny, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw
        rcases mem_image.mp (hnbr_in_C y hyI (mem_filter.mpr ⟨mem_univ _, hw⟩)) with ⟨i, _, rfl⟩
        exact ⟨i, hw, rfl⟩
    rw [← card_image_of_injective _ hc.1, himg, card_filter_adj hreg y]
  have hdisj : Disjoint Nx Ny := by
    refine disjoint_left.mpr (fun i hix hiy => ?_)
    exact hxy (cycle_at_most_one_outside hreg hk hc i hxC hyC
      (mem_filter.mp hix).2.symm (mem_filter.mp hiy).2.symm)
  have hNx_ind : ∀ i ∈ Nx, i + 1 ∉ Nx := fun i hi hi1 =>
    no_consecutive_same_outside hk hc hmax hxC (mem_filter.mp hi).2.symm (mem_filter.mp hi1).2.symm
  have hNy_ind : ∀ i ∈ Ny, i + 1 ∉ Ny := fun i hi hi1 =>
    no_consecutive_same_outside hk hc hmax hyC (mem_filter.mp hi).2.symm (mem_filter.mp hi1).2.symm
  let s : Fin k → Fin k := fun i => i + 1
  have hs_inj : Function.Injective s := fun a b h => add_right_cancel h
  let E : Finset (Fin k) := univ \ (Nx ∪ Ny)
  have hE_le2 : E.card ≤ 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint hdisj, hNx3, hNy3]
    omega
  have hsx_sub : Nx.image s ⊆ Ny ∪ E := by
    intro j hj
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩
    by_cases h : s i ∈ Ny
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hm =>
        (mem_union.mp hm).elim (hNx_ind i hi) h⟩)
  have hsy_sub : Ny.image s ⊆ Nx ∪ E := by
    intro j hj
    rcases mem_image.mp hj with ⟨i, hi, rfl⟩
    by_cases h : s i ∈ Nx
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hm =>
        (mem_union.mp hm).elim h (hNy_ind i hi)⟩)
  have hdisj_s : Disjoint (Nx.image s) (Ny.image s) := by
    refine disjoint_left.mpr (fun j hjx hjy => ?_)
    rcases mem_image.mp hjx with ⟨i1, hi1, rfl⟩
    rcases mem_image.mp hjy with ⟨i2, hi2, heq⟩
    exact disjoint_left.mp hdisj hi1 (hs_inj heq ▸ hi2)
  have hE_sum : ((Nx.image s) ∩ E).card + ((Ny.image s) ∩ E).card ≤ E.card := by
    rw [← card_union_of_disjoint (hdisj_s.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hsx_split : ((Nx.image s) ∩ Ny).card + ((Nx.image s) ∩ E).card = 3 := by
    have hu : (Nx.image s) ∩ Ny ∪ (Nx.image s) ∩ E = Nx.image s := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsx_sub]
    have hd : Disjoint ((Nx.image s) ∩ Ny) ((Nx.image s) ∩ E) :=
      (disjoint_sdiff_self_right.mono_left subset_union_right).mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd, hu, card_image_of_injective _ hs_inj, hNx3]
  have hsy_split : ((Ny.image s) ∩ Nx).card + ((Ny.image s) ∩ E).card = 3 := by
    have hu : (Ny.image s) ∩ Nx ∪ (Ny.image s) ∩ E = Ny.image s := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsy_sub]
    have hd : Disjoint ((Ny.image s) ∩ Nx) ((Ny.image s) ∩ E) :=
      (disjoint_sdiff_self_right.mono_left subset_union_left).mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd, hu, card_image_of_injective _ hs_inj, hNy3]
  have hcard_eq : Fintype.card V = k + 2 := by omega
  by_cases hxy2 : 2 ≤ ((Nx.image s) ∩ Ny).card
  · obtain ⟨a', ha', b', hb', hab'⟩ := one_lt_card.mp (by omega : 1 < ((Nx.image s) ∩ Ny).card)
    rcases mem_image.mp (mem_inter.mp ha').1 with ⟨i, hi, rfl⟩
    rcases mem_image.mp (mem_inter.mp hb').1 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hab' (h ▸ rfl)
    have hi1Ny : i + 1 ∈ Ny := (mem_inter.mp ha').2
    have hj1Ny : j + 1 ∈ Ny := (mem_inter.mp hb').2
    have hji1 : j ≠ i + 1 := fun h => disjoint_left.mp hdisj hj (h ▸ hi1Ny)
    have hij1 : i ≠ j + 1 := fun h => disjoint_left.mp hdisj hi (h ▸ hj1Ny)
    exact hnotHam (ham_of_two_xy_pairs hk hcard_eq hc hxy hxC hyC hij hji1 hij1
      (mem_filter.mp hi).2 (mem_filter.mp hi1Ny).2 (mem_filter.mp hj).2 (mem_filter.mp hj1Ny).2)
  · have hyx2 : 2 ≤ ((Ny.image s) ∩ Nx).card := by omega
    obtain ⟨a', ha', b', hb', hab'⟩ := one_lt_card.mp (by omega : 1 < ((Ny.image s) ∩ Nx).card)
    rcases mem_image.mp (mem_inter.mp ha').1 with ⟨i, hi, rfl⟩
    rcases mem_image.mp (mem_inter.mp hb').1 with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hab' (h ▸ rfl)
    have hi1Nx : i + 1 ∈ Nx := (mem_inter.mp ha').2
    have hj1Nx : j + 1 ∈ Nx := (mem_inter.mp hb').2
    have hji1 : j ≠ i + 1 := fun h => disjoint_left.mp hdisj (h ▸ hi1Nx) hj
    have hij1 : i ≠ j + 1 := fun h => disjoint_left.mp hdisj (h ▸ hj1Nx) hi
    exact hnotHam (ham_of_two_xy_pairs hk hcard_eq hc hxy.symm hyC hxC hij hji1 hij1
      (mem_filter.mp hi).2 (mem_filter.mp hi1Nx).2 (mem_filter.mp hj).2 (mem_filter.mp hj1Nx).2)

/-! ### Part 7: Classification of k = n - 1 cases (n ∈ {6, 8, 10}) -> Petersen graph -/

private lemma third_neighbor_on_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) (hcard : Fintype.card V = k + 1)
    {c : Fin k → V} (hc : IsCycleMap G k c) {x : V} (hxC : x ∉ univ.image c)
    {i : Fin k} (hix : ¬ G.Adj x (c i)) :
    ∃ j : Fin k, j ≠ i ∧ j ≠ i - 1 ∧ j ≠ i + 1 ∧ ¬ G.Adj x (c j) ∧ G.Adj (c i) (c j) := by
  have h1 : G.Adj (c i) (c (i + 1)) := hc.2 i
  have h2 : G.Adj (c i) (c (i - 1)) := by
    have := hc.2 (i - 1); rw [sub_add_cancel] at this; exact this.symm
  have hne12 : c (i + 1) ≠ c (i - 1) := by
    intro heq
    have hfin := hc.1 heq
    have h2z : (1 : Fin k) + 1 = 0 := by
      have h : (i - 1) + ((1 : Fin k) + 1) = (i - 1) + 0 := by
        calc (i - 1) + ((1 : Fin k) + 1) = i + 1 := by abel
          _ = i - 1 := hfin
          _ = (i - 1) + 0 := by abel
      exact add_left_cancel h
    have hv : ((1 : Fin k) + 1).val = 0 := congrArg Fin.val h2z
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at hv
    omega
  let S : Finset V := (univ.filter (G.Adj (c i))) \ {c (i + 1), c (i - 1)}
  have hsub : ({c (i + 1), c (i - 1)} : Finset V) ⊆ univ.filter (G.Adj (c i)) := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, h1⟩
    · exact mem_filter.mpr ⟨mem_univ _, h2⟩
  have hScard : S.card = 1 := by
    rw [card_sdiff_of_subset hsub, card_filter_adj hreg (c i), card_pair hne12]
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S.card)
  have hwa : G.Adj (c i) w := (mem_filter.mp (mem_sdiff.mp hw).1).2
  have hwne : w ≠ c (i + 1) ∧ w ≠ c (i - 1) := by
    simpa [mem_insert, mem_singleton, not_or] using (mem_sdiff.mp hw).2
  have hwx : w ≠ x := fun h => hix (h ▸ hwa.symm)
  have hwC : w ∈ univ.image c := by
    have hall : univ.image c ∪ {x} = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_union_of_disjoint (disjoint_singleton_right.mpr hxC),
        card_image_of_injective _ hc.1, card_univ, card_univ, Fintype.card_fin, card_singleton]
      omega
    have hm : w ∈ univ.image c ∪ {x} := hall ▸ mem_univ w
    exact (mem_union.mp hm).resolve_right (by simpa using hwx)
  rcases mem_image.mp hwC with ⟨j, _, rfl⟩
  have hji : j ≠ i := fun h => G.loopless.irrefl (c i) (h ▸ hwa)
  have hj1 : j ≠ i + 1 := fun h => hwne.1 (h ▸ rfl)
  have hj2 : j ≠ i - 1 := fun h => hwne.2 (h ▸ rfl)
  have hjx : ¬ G.Adj x (c j) := by
    intro hxj
    -- c j would have 4 neighbors: c(j+1), c(j-1), x, c i
    have hja1 : G.Adj (c j) (c (j + 1)) := hc.2 j
    have hja2 : G.Adj (c j) (c (j - 1)) := by
      have := hc.2 (j - 1); rw [sub_add_cancel] at this; exact this.symm
    have hjne12 : c (j + 1) ≠ c (j - 1) := by
      intro heq
      have hfin := hc.1 heq
      have h2z : (1 : Fin k) + 1 = 0 := by
        have h : (j - 1) + ((1 : Fin k) + 1) = (j - 1) + 0 := by
          calc (j - 1) + ((1 : Fin k) + 1) = j + 1 := by abel
            _ = j - 1 := hfin
            _ = (j - 1) + 0 := by abel
        exact add_left_cancel h
      have hv : ((1 : Fin k) + 1).val = 0 := congrArg Fin.val h2z
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
        Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at hv
      omega
    have hne_i1 : c i ≠ c (j + 1) := fun h => hj2 (eq_sub_of_add_eq (hc.1 h).symm)
    have hne_i2 : c i ≠ c (j - 1) := fun h => hj1 (eq_add_of_sub_eq (hc.1 h).symm)
    have hne_x1 : x ≠ c (j + 1) := fun h => hxC (h ▸ mem_image_of_mem c (mem_univ _))
    have hne_x2 : x ≠ c (j - 1) := fun h => hxC (h ▸ mem_image_of_mem c (mem_univ _))
    have hne_xi : x ≠ c i := fun h => hxC (h ▸ mem_image_of_mem c (mem_univ _))
    let T : Finset V := {c (j + 1), c (j - 1), x, c i}
    have hTsub : T ⊆ univ.filter (G.Adj (c j)) := by
      intro z hz; simp only [T, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hja1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hja2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hxj.symm⟩
      · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
    have hTcard : T.card = 4 := by
      simp only [T]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne_xi]
      · simp [hne_x2.symm, hne_i2.symm]
      · simp [hjne12, hne_x1.symm, hne_i1.symm]
    have hle := card_le_card hTsub
    rw [hTcard, card_filter_adj hreg (c j)] at hle
    omega
  exact ⟨j, hji, hj2, hj1, hjx, hwa⟩

private lemma chord_unique {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : Fin k → V} (hc : IsCycleMap G k c)
    {i j1 j2 : Fin k} (hj1a : j1 ≠ i - 1) (hj1b : j1 ≠ i + 1)
    (hj2a : j2 ≠ i - 1) (hj2b : j2 ≠ i + 1)
    (h1 : G.Adj (c i) (c j1)) (h2 : G.Adj (c i) (c j2)) : j1 = j2 := by
  by_contra hne
  have ha1 : G.Adj (c i) (c (i + 1)) := hc.2 i
  have ha2 : G.Adj (c i) (c (i - 1)) := by
    have := hc.2 (i - 1); rw [sub_add_cancel] at this; exact this.symm
  have hne12 : c (i + 1) ≠ c (i - 1) := by
    intro heq
    have hfin := hc.1 heq
    have h2z : (1 : Fin k) + 1 = 0 := by
      have h : (i - 1) + ((1 : Fin k) + 1) = (i - 1) + 0 := by
        calc (i - 1) + ((1 : Fin k) + 1) = i + 1 := by abel
          _ = i - 1 := hfin
          _ = (i - 1) + 0 := by abel
      exact add_left_cancel h
    have hv : ((1 : Fin k) + 1).val = 0 := congrArg Fin.val h2z
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega),
      Nat.mod_eq_of_lt (show 1 + 1 < k by omega)] at hv
    omega
  let T : Finset V := {c (i + 1), c (i - 1), c j1, c j2}
  have hTsub : T ⊆ univ.filter (G.Adj (c i)) := by
    intro z hz; simp only [T, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, ha1⟩
    · exact mem_filter.mpr ⟨mem_univ _, ha2⟩
    · exact mem_filter.mpr ⟨mem_univ _, h1⟩
    · exact mem_filter.mpr ⟨mem_univ _, h2⟩
  have hTcard : T.card = 4 := by
    simp only [T]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hc.1.eq_iff, hne]
    · simp [hc.1.eq_iff, hj1a.symm, hj2a.symm]
    · simp [hne12, hc.1.eq_iff, hj1b.symm, hj2b.symm]
  have hle := card_le_card hTsub
  rw [hTcard, card_filter_adj hreg (c i)] at hle
  omega

private def augMap {V : Type} {k : ℕ} (c : Fin k → V) (x : V) : Fin (k + 1) → V :=
  fun i => if h : i.val < k then c ⟨i.val, h⟩ else x

private lemma augMap_injective {V : Type} [DecidableEq V] {k : ℕ} {c : Fin k → V}
    (hc : Function.Injective c)
    {x : V} (hxC : x ∉ univ.image c) : Function.Injective (augMap c x) := by
  intro a b hab
  by_cases ha : a.val < k <;> by_cases hb : b.val < k
  · simp only [augMap, ha, hb, ↓reduceDIte] at hab
    have hv := congrArg Fin.val (hc hab)
    exact Fin.ext hv
  · simp only [augMap, ha, hb, ↓reduceDIte] at hab
    exact (hxC (hab ▸ mem_image_of_mem c (mem_univ _))).elim
  · simp only [augMap, ha, hb, ↓reduceDIte] at hab
    exact (hxC (hab.symm ▸ mem_image_of_mem c (mem_univ _))).elim
  · ext; omega

private lemma augMap_adj_cycle {V : Type} {G : SimpleGraph V} {k : ℕ} [NeZero k] {c : Fin k → V}
    (hc : IsCycleMap G k c) {x : V} (a b : Fin k)
    (h : a + 1 = b ∨ b + 1 = a) :
    G.Adj (augMap c x ⟨a.val, by omega⟩) (augMap c x ⟨b.val, by omega⟩) := by
  simp only [augMap, a.isLt, b.isLt, ↓reduceDIte]
  rcases h with rfl | rfl
  · exact hc.2 a
  · exact (hc.2 b).symm

private lemma case_k7_false {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    (hcard : Fintype.card V = 8) {c : Fin 7 → V} (hc : IsCycleMap G 7 c)
    {x : V} (hxC : x ∉ univ.image c)
    (hx0 : G.Adj x (c 0)) (hx2 : G.Adj x (c 2)) (hx4 : G.Adj x (c 4)) : False := by
  have hx_only : ∀ i : Fin 7, G.Adj x (c i) → i = 0 ∨ i = 2 ∨ i = 4 := by
    intro i hi
    have hsub : ({c 0, c 2, c 4} : Finset V) ⊆ univ.filter (G.Adj x) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx0⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx4⟩
    have hcard3 : ({c 0, c 2, c 4} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hc.1.eq_iff]
      · simp [hc.1.eq_iff]
    have heq : ({c 0, c 2, c 4} : Finset V) = univ.filter (G.Adj x) :=
      eq_of_subset_of_card_le hsub (by rw [hcard3, card_filter_adj hreg x])
    have hm : c i ∈ ({c 0, c 2, c 4} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (hc.1 h)
    · exact Or.inr (Or.inl (hc.1 h))
    · exact Or.inr (Or.inr (hc.1 h))
  have hnx1 : ¬ G.Adj x (c 1) := fun h => by
    rcases hx_only 1 h with h' | h' | h' <;> revert h' <;> decide
  obtain ⟨j, hj1, hj0, hj2, hjx, h1j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx1
  have hj_cases : j = 3 ∨ j = 5 ∨ j = 6 := by
    fin_cases j
    · exact (hj0 rfl).elim
    · exact (hj1 rfl).elim
    · exact (hj2 rfl).elim
    · left; rfl
    · exact (hjx hx4).elim
    · right; left; rfl
    · right; right; rfl
  let vM := augMap c x
  have hvM : Function.Injective vM := augMap_injective hc.1 hxC
  have mkHam : ∀ (seq : Fin 8 → Fin 8), Function.Injective seq →
      (∀ t : Fin 8, G.Adj (vM (seq t)) (vM (seq (t + 1)))) → False := fun seq hsi hsa =>
    hnotHam (isHamiltonian_of_cycleMap (by omega) hcard (vM ∘ seq) ⟨hvM.comp hsi, hsa⟩)
  rcases hj_cases with rfl | rfl | rfl
  · refine mkHam ![7, 2, 1, 3, 4, 5, 6, 0] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx2
    · exact (hc.2 1).symm
    · exact h1j
    · exact hc.2 3
    · exact hc.2 4
    · exact hc.2 5
    · exact hc.2 6
    · exact hx0.symm
  · refine mkHam ![7, 4, 3, 2, 1, 5, 6, 0] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx4
    · exact (hc.2 3).symm
    · exact (hc.2 2).symm
    · exact (hc.2 1).symm
    · exact h1j
    · exact hc.2 5
    · exact hc.2 6
    · exact hx0.symm
  · refine mkHam ![7, 0, 1, 6, 5, 4, 3, 2] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx0
    · exact hc.2 0
    · exact h1j
    · exact (hc.2 5).symm
    · exact (hc.2 4).symm
    · exact (hc.2 3).symm
    · exact (hc.2 2).symm
    · exact hx2.symm

private lemma case_k9_225_false {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    (hcard : Fintype.card V = 10) {c : Fin 9 → V} (hc : IsCycleMap G 9 c)
    {x : V} (hxC : x ∉ univ.image c)
    (hx0 : G.Adj x (c 0)) (hx2 : G.Adj x (c 2)) (hx4 : G.Adj x (c 4)) : False := by
  have hx_only : ∀ i : Fin 9, G.Adj x (c i) → i = 0 ∨ i = 2 ∨ i = 4 := by
    intro i hi
    have hsub : ({c 0, c 2, c 4} : Finset V) ⊆ univ.filter (G.Adj x) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx0⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx4⟩
    have hcard3 : ({c 0, c 2, c 4} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hc.1.eq_iff]
      · simp [hc.1.eq_iff]
    have heq : ({c 0, c 2, c 4} : Finset V) = univ.filter (G.Adj x) :=
      eq_of_subset_of_card_le hsub (by rw [hcard3, card_filter_adj hreg x])
    have hm : c i ∈ ({c 0, c 2, c 4} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (hc.1 h)
    · exact Or.inr (Or.inl (hc.1 h))
    · exact Or.inr (Or.inr (hc.1 h))
  let vM := augMap c x
  have hvM : Function.Injective vM := augMap_injective hc.1 hxC
  have mkHam : ∀ (seq : Fin 10 → Fin 10), Function.Injective seq →
      (∀ t : Fin 10, G.Adj (vM (seq t)) (vM (seq (t + 1)))) → False := fun seq hsi hsa =>
    hnotHam (isHamiltonian_of_cycleMap (by omega) hcard (vM ∘ seq) ⟨hvM.comp hsi, hsa⟩)
  have hnx1 : ¬ G.Adj x (c 1) := fun h => by rcases hx_only 1 h with h' | h' | h' <;> revert h' <;> decide
  have hnx3 : ¬ G.Adj x (c 3) := fun h => by rcases hx_only 3 h with h' | h' | h' <;> revert h' <;> decide
  obtain ⟨j1, hj1_1, hj1_0, hj1_2, hj1x, h1j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx1
  obtain ⟨j3, hj3_3, hj3_2, hj3_4, hj3x, h3j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx3
  have hj1_67 : j1 = 6 ∨ j1 = 7 := by
    fin_cases j1
    · exact (hj1_0 rfl).elim
    · exact (hj1_1 rfl).elim
    · exact (hj1_2 rfl).elim
    · refine (mkHam ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx2
      · exact (hc.2 1).symm
      · exact h1j
      · exact hc.2 3
      · exact hc.2 4
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm
    · exact (hj1x hx4).elim
    · refine (mkHam ![9, 4, 3, 2, 1, 5, 6, 7, 8, 0] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx4
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact (hc.2 1).symm
      · exact h1j
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm
    · left; rfl
    · right; rfl
    · refine (mkHam ![9, 0, 1, 8, 7, 6, 5, 4, 3, 2] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact hc.2 0
      · exact h1j
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact hx2.symm
  have hj3_67 : j3 = 6 ∨ j3 = 7 := by
    fin_cases j3
    · exact (hj3x hx0).elim
    · refine (mkHam ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx2
      · exact (hc.2 1).symm
      · exact h3j.symm
      · exact hc.2 3
      · exact hc.2 4
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm
    · exact (hj3_2 rfl).elim
    · exact (hj3_3 rfl).elim
    · exact (hj3_4 rfl).elim
    · refine (mkHam ![9, 4, 3, 5, 6, 7, 8, 0, 1, 2] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx4
      · exact (hc.2 3).symm
      · exact h3j
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hc.2 0
      · exact hc.2 1
      · exact hx2.symm
    · left; rfl
    · right; rfl
    · refine (mkHam ![9, 0, 1, 2, 3, 8, 7, 6, 5, 4] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact hc.2 0
      · exact hc.2 1
      · exact hc.2 2
      · exact h3j
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact hx4.symm
  rcases hj1_67 with rfl | rfl <;> rcases hj3_67 with rfl | rfl
  · have h13 := chord_unique hreg (by omega) hc (i := 6) (by decide) (by decide)
      (by decide) (by decide) h1j.symm h3j.symm
    revert h13; decide
  · refine mkHam ![9, 0, 8, 7, 3, 4, 5, 6, 1, 2] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx0
    · exact (hc.2 8).symm
    · exact (hc.2 7).symm
    · exact h3j.symm
    · exact hc.2 3
    · exact hc.2 4
    · exact hc.2 5
    · exact h1j.symm
    · exact hc.2 1
    · exact hx2.symm
  · refine mkHam ![9, 0, 8, 7, 1, 2, 3, 6, 5, 4] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx0
    · exact (hc.2 8).symm
    · exact (hc.2 7).symm
    · exact h1j.symm
    · exact hc.2 1
    · exact hc.2 2
    · exact h3j
    · exact (hc.2 5).symm
    · exact (hc.2 4).symm
    · exact hx4.symm
  · have h13 := chord_unique hreg (by omega) hc (i := 7) (by decide) (by decide)
      (by decide) (by decide) h1j.symm h3j.symm
    revert h13; decide

private lemma case_k9_234_false {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    (hcard : Fintype.card V = 10) {c : Fin 9 → V} (hc : IsCycleMap G 9 c)
    {x : V} (hxC : x ∉ univ.image c)
    (hx0 : G.Adj x (c 0)) (hx2 : G.Adj x (c 2)) (hx5 : G.Adj x (c 5)) : False := by
  have hx_only : ∀ i : Fin 9, G.Adj x (c i) → i = 0 ∨ i = 2 ∨ i = 5 := by
    intro i hi
    have hsub : ({c 0, c 2, c 5} : Finset V) ⊆ univ.filter (G.Adj x) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx0⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx5⟩
    have hcard3 : ({c 0, c 2, c 5} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hc.1.eq_iff]
      · simp [hc.1.eq_iff]
    have heq : ({c 0, c 2, c 5} : Finset V) = univ.filter (G.Adj x) :=
      eq_of_subset_of_card_le hsub (by rw [hcard3, card_filter_adj hreg x])
    have hm : c i ∈ ({c 0, c 2, c 5} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (hc.1 h)
    · exact Or.inr (Or.inl (hc.1 h))
    · exact Or.inr (Or.inr (hc.1 h))
  let vM := augMap c x
  have hvM : Function.Injective vM := augMap_injective hc.1 hxC
  have mkHam : ∀ (seq : Fin 10 → Fin 10), Function.Injective seq →
      (∀ t : Fin 10, G.Adj (vM (seq t)) (vM (seq (t + 1)))) → False := fun seq hsi hsa =>
    hnotHam (isHamiltonian_of_cycleMap (by omega) hcard (vM ∘ seq) ⟨hvM.comp hsi, hsa⟩)
  have hnx1 : ¬ G.Adj x (c 1) := fun h => by rcases hx_only 1 h with h' | h' | h' <;> revert h' <;> decide
  have hnx3 : ¬ G.Adj x (c 3) := fun h => by rcases hx_only 3 h with h' | h' | h' <;> revert h' <;> decide
  have hnx4 : ¬ G.Adj x (c 4) := fun h => by rcases hx_only 4 h with h' | h' | h' <;> revert h' <;> decide
  obtain ⟨j1, hj1_1, hj1_0, hj1_2, hj1x, h1j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx1
  have hj1_7 : j1 = 7 := by
    fin_cases j1
    · exact (hj1_0 rfl).elim
    · exact (hj1_1 rfl).elim
    · exact (hj1_2 rfl).elim
    · refine (mkHam ![9, 2, 1, 3, 4, 5, 6, 7, 8, 0] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx2
      · exact (hc.2 1).symm
      · exact h1j
      · exact hc.2 3
      · exact hc.2 4
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm
    · refine (mkHam ![9, 5, 6, 7, 8, 0, 1, 4, 3, 2] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx5
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hc.2 0
      · exact h1j
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact hx2.symm
    · exact (hj1x hx5).elim
    · refine (mkHam ![9, 5, 4, 3, 2, 1, 6, 7, 8, 0] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx5
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact (hc.2 1).symm
      · exact h1j
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm
    · rfl
    · refine (mkHam ![9, 0, 1, 8, 7, 6, 5, 4, 3, 2] (by decide) (fun t => ?_)).elim
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact hc.2 0
      · exact h1j
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact hx2.symm
  subst hj1_7
  obtain ⟨j3, hj3_3, hj3_2, hj3_4, hj3x, h3j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx3
  obtain ⟨j4, hj4_4, hj4_3, hj4_5, hj4x, h4j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx4
  have hj3_68 : j3 = 6 ∨ j3 = 8 := by
    fin_cases j3
    · exact (hj3x hx0).elim
    · have h := chord_unique hreg (by omega) hc (i := 1) (by decide) (by decide)
        (by decide) (by decide) h1j h3j.symm
      revert h; decide
    · exact (hj3_2 rfl).elim
    · exact (hj3_3 rfl).elim
    · exact (hj3_4 rfl).elim
    · exact (hj3x hx5).elim
    · left; rfl
    · have h := chord_unique hreg (by omega) hc (i := 7) (by decide) (by decide)
        (by decide) (by decide) h1j.symm h3j.symm
      revert h; decide
    · right; rfl
  have hj4_68 : j4 = 6 ∨ j4 = 8 := by
    fin_cases j4
    · exact (hj4x hx0).elim
    · have h := chord_unique hreg (by omega) hc (i := 1) (by decide) (by decide)
        (by decide) (by decide) h1j h4j.symm
      revert h; decide
    · exact (hj4x hx2).elim
    · exact (hj4_3 rfl).elim
    · exact (hj4_4 rfl).elim
    · exact (hj4_5 rfl).elim
    · left; rfl
    · have h := chord_unique hreg (by omega) hc (i := 7) (by decide) (by decide)
        (by decide) (by decide) h1j.symm h4j.symm
      revert h; decide
    · right; rfl
  rcases hj3_68 with rfl | rfl <;> rcases hj4_68 with rfl | rfl
  · have h := chord_unique hreg (by omega) hc (i := 6) (by decide) (by decide)
      (by decide) (by decide) h3j.symm h4j.symm
    revert h; decide
  · refine mkHam ![9, 0, 1, 2, 3, 6, 7, 8, 4, 5] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx0
    · exact hc.2 0
    · exact hc.2 1
    · exact hc.2 2
    · exact h3j
    · exact hc.2 6
    · exact hc.2 7
    · exact h4j.symm
    · exact hc.2 4
    · exact hx5.symm
  · refine mkHam ![9, 0, 8, 3, 2, 1, 7, 6, 4, 5] (by decide) (fun t => ?_)
    fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
    · exact hx0
    · exact (hc.2 8).symm
    · exact h3j.symm
    · exact (hc.2 2).symm
    · exact (hc.2 1).symm
    · exact h1j
    · exact (hc.2 6).symm
    · exact h4j.symm
    · exact hc.2 4
    · exact hx5.symm
  · have h := chord_unique hreg (by omega) hc (i := 8) (by decide) (by decide)
      (by decide) (by decide) h3j.symm h4j.symm
    revert h; decide

private lemma case_k9_333_petersen {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    (hcard : Fintype.card V = 10) {c : Fin 9 → V} (hc : IsCycleMap G 9 c)
    {x : V} (hxC : x ∉ univ.image c)
    (hx0 : G.Adj x (c 0)) (hx3 : G.Adj x (c 3)) (hx6 : G.Adj x (c 6)) :
    Nonempty (petersenGraph ≃g G) := by
  have hx_only : ∀ i : Fin 9, G.Adj x (c i) → i = 0 ∨ i = 3 ∨ i = 6 := by
    intro i hi
    have hsub : ({c 0, c 3, c 6} : Finset V) ⊆ univ.filter (G.Adj x) := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hx0⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx3⟩
      · exact mem_filter.mpr ⟨mem_univ _, hx6⟩
    have hcard3 : ({c 0, c 3, c 6} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hc.1.eq_iff]
      · simp [hc.1.eq_iff]
    have heq : ({c 0, c 3, c 6} : Finset V) = univ.filter (G.Adj x) :=
      eq_of_subset_of_card_le hsub (by rw [hcard3, card_filter_adj hreg x])
    have hm : c i ∈ ({c 0, c 3, c 6} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hi⟩
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact Or.inl (hc.1 h)
    · exact Or.inr (Or.inl (hc.1 h))
    · exact Or.inr (Or.inr (hc.1 h))
  let vM := augMap c x
  have hvM : Function.Injective vM := augMap_injective hc.1 hxC
  have mkHam : ∀ (seq : Fin 10 → Fin 10), Function.Injective seq →
      (∀ t : Fin 10, G.Adj (vM (seq t)) (vM (seq (t + 1)))) → False := fun seq hsi hsa =>
    hnotHam (isHamiltonian_of_cycleMap (by omega) hcard (vM ∘ seq) ⟨hvM.comp hsi, hsa⟩)
  have hno14 : ¬ G.Adj (c 1) (c 4) := fun h =>
    mkHam ![9, 0, 8, 7, 6, 5, 4, 1, 2, 3] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact (hc.2 8).symm
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact h.symm
      · exact hc.2 1
      · exact hc.2 2
      · exact hx3.symm)
  have hno17 : ¬ G.Adj (c 1) (c 7) := fun h =>
    mkHam ![9, 6, 5, 4, 3, 2, 1, 7, 8, 0] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx6
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact (hc.2 2).symm
      · exact (hc.2 1).symm
      · exact h
      · exact hc.2 7
      · exact hc.2 8
      · exact hx0.symm)
  have hno25 : ¬ G.Adj (c 2) (c 5) := fun h =>
    mkHam ![9, 6, 7, 8, 0, 1, 2, 5, 4, 3] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx6
      · exact hc.2 6
      · exact hc.2 7
      · exact hc.2 8
      · exact hc.2 0
      · exact hc.2 1
      · exact h
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact hx3.symm)
  have hno28 : ¬ G.Adj (c 2) (c 8) := fun h =>
    mkHam ![9, 0, 1, 2, 8, 7, 6, 5, 4, 3] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact hc.2 0
      · exact hc.2 1
      · exact h
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact (hc.2 5).symm
      · exact (hc.2 4).symm
      · exact (hc.2 3).symm
      · exact hx3.symm)
  have hno47 : ¬ G.Adj (c 4) (c 7) := fun h =>
    mkHam ![9, 3, 2, 1, 0, 8, 7, 4, 5, 6] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx3
      · exact (hc.2 2).symm
      · exact (hc.2 1).symm
      · exact (hc.2 0).symm
      · exact (hc.2 8).symm
      · exact (hc.2 7).symm
      · exact h.symm
      · exact hc.2 4
      · exact hc.2 5
      · exact hx6.symm)
  have hno58 : ¬ G.Adj (c 5) (c 8) := fun h =>
    mkHam ![9, 0, 1, 2, 3, 4, 5, 8, 7, 6] (by decide) (fun t => by
      fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
      · exact hx0
      · exact hc.2 0
      · exact hc.2 1
      · exact hc.2 2
      · exact hc.2 3
      · exact hc.2 4
      · exact h
      · exact (hc.2 7).symm
      · exact (hc.2 6).symm
      · exact hx6.symm)
  have hnx1 : ¬ G.Adj x (c 1) := fun h => by rcases hx_only 1 h with h' | h' | h' <;> revert h' <;> decide
  have hnx4 : ¬ G.Adj x (c 4) := fun h => by rcases hx_only 4 h with h' | h' | h' <;> revert h' <;> decide
  have hnx7 : ¬ G.Adj x (c 7) := fun h => by rcases hx_only 7 h with h' | h' | h' <;> revert h' <;> decide
  obtain ⟨j1, hj1_1, hj1_0, hj1_2, hj1x, h1j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx1
  obtain ⟨j4, hj4_4, hj4_3, hj4_5, hj4x, h4j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx4
  obtain ⟨j7, hj7_7, hj7_6, hj7_8, hj7x, h7j⟩ :=
    third_neighbor_on_cycle hreg (by omega) hcard hc hxC hnx7
  have hj1_58 : j1 = 5 ∨ j1 = 8 := by
    fin_cases j1
    · exact (hj1_0 rfl).elim
    · exact (hj1_1 rfl).elim
    · exact (hj1_2 rfl).elim
    · exact (hj1x hx3).elim
    · exact (hno14 h1j).elim
    · left; rfl
    · exact (hj1x hx6).elim
    · exact (hno17 h1j).elim
    · right; rfl
  have hj4_28 : j4 = 2 ∨ j4 = 8 := by
    fin_cases j4
    · exact (hj4x hx0).elim
    · exact (hno14 h4j.symm).elim
    · left; rfl
    · exact (hj4_3 rfl).elim
    · exact (hj4_4 rfl).elim
    · exact (hj4_5 rfl).elim
    · exact (hj4x hx6).elim
    · exact (hno47 h4j).elim
    · right; rfl
  have hj7_25 : j7 = 2 ∨ j7 = 5 := by
    fin_cases j7
    · exact (hj7x hx0).elim
    · exact (hno17 h7j.symm).elim
    · left; rfl
    · exact (hj7x hx3).elim
    · exact (hno47 h7j.symm).elim
    · right; rfl
    · exact (hj7_6 rfl).elim
    · exact (hj7_7 rfl).elim
    · exact (hj7_8 rfl).elim
  have h15 : G.Adj (c 1) (c 5) := by
    rcases hj1_58 with rfl | rfl
    · exact h1j
    · exfalso
      rcases hj4_28 with rfl | rfl
      · exact mkHam ![9, 0, 1, 8, 7, 6, 5, 4, 2, 3] (by decide) (fun t => by
          fin_cases t <;> dsimp only [vM, augMap, Fin.isValue]
          · exact hx0
          · exact hc.2 0
          · exact h1j
          · exact (hc.2 7).symm
          · exact (hc.2 6).symm
          · exact (hc.2 5).symm
          · exact (hc.2 4).symm
          · exact h4j
          · exact hc.2 2
          · exact hx3.symm)
      · have h := chord_unique hreg (by omega) hc (i := 8) (by decide) (by decide)
          (by decide) (by decide) h1j.symm h4j.symm
        revert h; decide
  have h27 : G.Adj (c 2) (c 7) := by
    rcases hj7_25 with rfl | rfl
    · exact h7j.symm
    · exfalso
      have h := chord_unique hreg (by omega) hc (i := 5) (by decide) (by decide)
        (by decide) (by decide) h15.symm h7j.symm
      revert h; decide
  have h48 : G.Adj (c 4) (c 8) := by
    rcases hj4_28 with rfl | rfl
    · exfalso
      have h := chord_unique hreg (by omega) hc (i := 2) (by decide) (by decide)
        (by decide) (by decide) h27 h4j.symm
      revert h; decide
    · exact h4j
  -- Now construct the isomorphism petersenGraph ≃g G via vM!
  have hvM_bij : Function.Bijective vM :=
    (Fintype.bijective_iff_injective_and_card vM).mpr ⟨hvM, by rw [Fintype.card_fin, hcard]⟩
  have hfwd : ∀ i j : Fin 10, petersenGraph.Adj i j → G.Adj (vM i) (vM j) := by
    intro i j hij
    have h1 : ∀ a b : Fin 10, a.val < b.val → petersenGraph.Adj a b → G.Adj (vM a) (vM b) := by
      intro a b hab hadj
      have hcases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
          (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨
          (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 8) ∨ (a = 0 ∧ b = 8) ∨
          (a = 0 ∧ b = 9) ∨ (a = 3 ∧ b = 9) ∨ (a = 6 ∧ b = 9) ∨
          (a = 1 ∧ b = 5) ∨ (a = 2 ∧ b = 7) ∨ (a = 4 ∧ b = 8) := by
        revert a b hab hadj; decide
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc.2 0
      · exact hc.2 1
      · exact hc.2 2
      · exact hc.2 3
      · exact hc.2 4
      · exact hc.2 5
      · exact hc.2 6
      · exact hc.2 7
      · exact (hc.2 8).symm
      · exact hx0.symm
      · exact hx3.symm
      · exact hx6.symm
      · exact h15
      · exact h27
      · exact h48
    rcases lt_or_gt_of_ne (petersenGraph.ne_of_adj hij) with hlt | hgt
    · exact h1 i j hlt hij
    · exact (h1 j i hgt hij.symm).symm
  have hiff : ∀ i j : Fin 10, G.Adj (vM i) (vM j) ↔ petersenGraph.Adj i j := by
    intro i j
    refine ⟨?_, hfwd i j⟩
    intro hij
    have hsub : (univ.filter (petersenGraph.Adj i)).image vM ⊆ univ.filter (G.Adj (vM i)) := by
      intro w hw
      rcases mem_image.mp hw with ⟨t, ht, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hfwd i t (mem_filter.mp ht).2⟩
    have heq : (univ.filter (petersenGraph.Adj i)).image vM = univ.filter (G.Adj (vM i)) :=
      eq_of_subset_of_card_le hsub (by
        rw [card_image_of_injective _ hvM, petersenGraph_deg i, card_filter_adj hreg (vM i)])
    have hm : vM j ∈ (univ.filter (petersenGraph.Adj i)).image vM :=
      heq ▸ mem_filter.mpr ⟨mem_univ _, hij⟩
    rcases mem_image.mp hm with ⟨t, ht, htv⟩
    exact (hvM htv) ▸ (mem_filter.mp ht).2
  exact ⟨{ toEquiv := Equiv.ofBijective vM hvM_bij, map_rel_iff' := fun {i j} => hiff i j }⟩

/-! ### Part 8: Assembly for all 3-connected cubic non-Hamiltonian graphs on ≤ 10 vertices -/

private lemma partition_nine (d0 d1 d2 : ℕ) (h0 : 2 ≤ d0) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2)
    (hs : d0 + d1 + d2 = 9) :
    (d0 = 3 ∧ d1 = 3 ∧ d2 = 3) ∨
    (d0 = 2 ∧ d1 = 2 ∧ d2 = 5) ∨ (d0 = 2 ∧ d1 = 5 ∧ d2 = 2) ∨ (d0 = 5 ∧ d1 = 2 ∧ d2 = 2) ∨
    (d0 = 2 ∧ d1 = 3 ∧ d2 = 4) ∨ (d0 = 3 ∧ d1 = 4 ∧ d2 = 2) ∨ (d0 = 4 ∧ d1 = 2 ∧ d2 = 3) ∨
    (d0 = 2 ∧ d1 = 4 ∧ d2 = 3) ∨ (d0 = 4 ∧ d1 = 3 ∧ d2 = 2) ∨ (d0 = 3 ∧ d1 = 2 ∧ d2 = 4) := by
  have hd0 : d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5 := by omega
  have hd1 : d1 = 2 ∨ d1 = 3 ∨ d1 = 4 ∨ d1 = 5 := by omega
  have hd2 : d2 = 2 ∨ d2 = 3 ∨ d2 = 4 ∨ d2 = 5 := by omega
  rcases hd0 with rfl | rfl | rfl | rfl <;> rcases hd1 with rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl <;> omega

private lemma classify_k_cases {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian)
    (k' : ℕ) [NeZero k'] (hk'_cases : k' = 5 ∨ k' = 7 ∨ k' = 9)
    (hcard' : Fintype.card V = k' + 1) (c' : Fin k' → V) (hc' : IsCycleMap G k' c')
    (x : V) (hxC' : x ∉ univ.image c') (q0 q1 q2 : Fin k')
    (hq01 : q0.val < q1.val) (hq12 : q1.val < q2.val)
    (ha0 : G.Adj x (c' q0)) (ha1 : G.Adj x (c' q1)) (ha2 : G.Adj x (c' q2))
    (hd01 : 2 ≤ q1.val - q0.val) (hd12 : 2 ≤ q2.val - q1.val) (hd20 : 2 ≤ k' + q0.val - q2.val) :
    Nonempty (petersenGraph ≃g G) := by
  rcases hk'_cases with rfl | rfl | rfl
  · omega
  · have hshift : ∀ s : Fin 7, x ∉ univ.image (fun i => c' (i + s)) := by
      intro s hm; rcases mem_image.mp hm with ⟨i, _, hi⟩
      exact hxC' (hi ▸ mem_image_of_mem c' (mem_univ _))
    by_cases h1 : q1.val - q0.val = 2 ∧ q2.val - q1.val = 2
    · have e1 : (2 : Fin 7) + q0 = q1 := by ext; change (2 + q0.val) % 7 = q1.val; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (4 : Fin 7) + q0 = q2 := by ext; change (4 + q0.val) % 7 = q2.val; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact (case_k7_false hreg hnotHam hcard' (isCycleMap_shift hc' q0) (hshift q0)
        (by simpa using ha0) (by simpa [e1] using ha1) (by simpa [e2] using ha2)).elim
    · by_cases h2 : q2.val - q1.val = 2 ∧ 7 + q0.val - q2.val = 2
      · have e1 : (2 : Fin 7) + q1 = q2 := by ext; change (2 + q1.val) % 7 = q2.val; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have e2 : (4 : Fin 7) + q1 = q0 := by
          ext; change (4 + q1.val) % 7 = q0.val
          rw [show 4 + q1.val = q0.val + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (case_k7_false hreg hnotHam hcard' (isCycleMap_shift hc' q1) (hshift q1)
          (by simpa using ha1) (by simpa [e1] using ha2) (by simpa [e2] using ha0)).elim
      · have h3 : 7 + q0.val - q2.val = 2 ∧ q1.val - q0.val = 2 := by omega
        have e1 : (2 : Fin 7) + q2 = q0 := by
          ext; change (2 + q2.val) % 7 = q0.val
          rw [show 2 + q2.val = q0.val + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (4 : Fin 7) + q2 = q1 := by
          ext; change (4 + q2.val) % 7 = q1.val
          rw [show 4 + q2.val = q1.val + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (case_k7_false hreg hnotHam hcard' (isCycleMap_shift hc' q2) (hshift q2)
          (by simpa using ha2) (by simpa [e1] using ha0) (by simpa [e2] using ha1)).elim
  · have hshift : ∀ s : Fin 9, x ∉ univ.image (fun i => c' (i + s)) := by
      intro s hm; rcases mem_image.mp hm with ⟨i, _, hi⟩
      exact hxC' (hi ▸ mem_image_of_mem c' (mem_univ _))
    have hrev_shift : ∀ s : Fin 9, x ∉ univ.image (fun i => c' (-(i + s))) := by
      intro s hm; rcases mem_image.mp hm with ⟨i, _, hi⟩
      exact hxC' (hi ▸ mem_image_of_mem c' (mem_univ _))
    have h225 : ∀ (r0 r1 r2 : Fin 9), G.Adj x (c' r0) → G.Adj x (c' r1) → G.Adj x (c' r2) →
        r1 = (2 : Fin 9) + r0 → r2 = (4 : Fin 9) + r0 → False := by
      intro r0 r1 r2 hr0 hr1 hr2 e1 e2
      exact case_k9_225_false hreg hnotHam hcard' (isCycleMap_shift hc' r0) (hshift r0)
        (by simpa using hr0) (by simpa [← e1] using hr1) (by simpa [← e2] using hr2)
    have h234 : ∀ (r0 r1 r2 : Fin 9), G.Adj x (c' r0) → G.Adj x (c' r1) → G.Adj x (c' r2) →
        r1 = (2 : Fin 9) + r0 → r2 = (5 : Fin 9) + r0 → False := by
      intro r0 r1 r2 hr0 hr1 hr2 e1 e2
      exact case_k9_234_false hreg hnotHam hcard' (isCycleMap_shift hc' r0) (hshift r0)
        (by simpa using hr0) (by simpa [← e1] using hr1) (by simpa [← e2] using hr2)
    have h234_rev : ∀ (r0 r1 r2 : Fin 9), G.Adj x (c' r0) → G.Adj x (c' r1) → G.Adj x (c' r2) →
        r0 = (2 : Fin 9) + r1 → r1 = (3 : Fin 9) + r2 → False := by
      intro r0 r1 r2 hr0 hr1 hr2 e1 e2
      let cr := fun i : Fin 9 => c' (-(i + (-r0)))
      have hcr : IsCycleMap G 9 cr := isCycleMap_shift (isCycleMap_rev hc') (-r0)
      have hcr0 : cr 0 = c' r0 := by simp [cr]
      have hcr2 : cr 2 = c' r1 := by
        simp only [cr]; congr 1
        rw [e1]; abel
      have hcr5 : cr 5 = c' r2 := by
        simp only [cr]; congr 1
        have h23 : (2 : Fin 9) + 3 = 5 := by ext; simp
        rw [e1, e2, ← h23]; abel
      exact case_k9_234_false hreg hnotHam hcard' hcr (hrev_shift (-r0))
        (hcr0 ▸ hr0) (hcr2 ▸ hr1) (hcr5 ▸ hr2)
    have hparts := partition_nine (q1.val - q0.val) (q2.val - q1.val) (9 + q0.val - q2.val)
      hd01 hd12 hd20 (by omega)
    rcases hparts with ⟨hd0, hd1, _⟩ | ⟨hd0, hd1, _⟩ | ⟨hd0, _, hd2⟩ | ⟨_, hd1, hd2⟩ |
      ⟨hd0, hd1, _⟩ | ⟨hd0, _, hd2⟩ | ⟨_, hd1, hd2⟩ |
      ⟨hd0, _, hd2⟩ | ⟨_, hd1, hd2⟩ | ⟨hd0, hd1, _⟩
    · have e1 : (3 : Fin 9) + q0 = q1 := by ext; change (3 + q0.val) % 9 = q1.val; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (6 : Fin 9) + q0 = q2 := by ext; change (6 + q0.val) % 9 = q2.val; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact case_k9_333_petersen hreg hnotHam hcard' (isCycleMap_shift hc' q0) (hshift q0)
        (by simpa using ha0) (by simpa [e1] using ha1) (by simpa [e2] using ha2)
    · exact (h225 q0 q1 q2 ha0 ha1 ha2
        (by ext; change q1.val = (2 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q2.val = (4 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)).elim
    · exact (h225 q2 q0 q1 ha2 ha0 ha1
        (by ext; change q0.val = (2 + q2.val) % 9; rw [show 2 + q2.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        (by ext; change q1.val = (4 + q2.val) % 9; rw [show 4 + q2.val = q1.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])).elim
    · exact (h225 q1 q2 q0 ha1 ha2 ha0
        (by ext; change q2.val = (2 + q1.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q0.val = (4 + q1.val) % 9; rw [show 4 + q1.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])).elim
    · exact (h234 q0 q1 q2 ha0 ha1 ha2
        (by ext; change q1.val = (2 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q2.val = (5 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)).elim
    · exact (h234 q2 q0 q1 ha2 ha0 ha1
        (by ext; change q0.val = (2 + q2.val) % 9; rw [show 2 + q2.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        (by ext; change q1.val = (5 + q2.val) % 9; rw [show 5 + q2.val = q1.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])).elim
    · exact (h234 q1 q2 q0 ha1 ha2 ha0
        (by ext; change q2.val = (2 + q1.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q0.val = (5 + q1.val) % 9; rw [show 5 + q1.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])).elim
    · exact (h234_rev q1 q0 q2 ha1 ha0 ha2
        (by ext; change q1.val = (2 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q0.val = (3 + q2.val) % 9; rw [show 3 + q2.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])).elim
    · exact (h234_rev q0 q2 q1 ha0 ha2 ha1
        (by ext; change q0.val = (2 + q2.val) % 9; rw [show 2 + q2.val = q0.val + 9 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        (by ext; change q2.val = (3 + q1.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)).elim
    · exact (h234_rev q2 q1 q0 ha2 ha1 ha0
        (by ext; change q2.val = (2 + q1.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by ext; change q1.val = (3 + q0.val) % 9; rw [Nat.mod_eq_of_lt (by omega)]; omega)).elim

private lemma exists_petersen_iso_of_le_ten {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle10 : Fintype.card V ≤ 10) (hconn : IsKVertexConnected G 3)
    (hreg : G.IsRegularOfDegree 3) (hnotHam : ¬ G.IsHamiltonian) :
    Nonempty (petersenGraph ≃g G) := by
  classical
  have hgt3 : 3 < Fintype.card V := hconn.1
  have heven : 2 ∣ Fintype.card V := card_even_of_cubic hreg
  obtain ⟨k0, hk0_nz, hk0_ge4, hk0_le, c0, hc0⟩ := exists_cycle_ge_four hreg (by omega)
  let Q : ℕ → Prop := fun m => ∃ (_ : NeZero m) (c : Fin m → V), IsCycleMap G m c
  let k := Nat.findGreatest Q (Fintype.card V)
  have hk_ge4 : 4 ≤ k := le_trans hk0_ge4 (Nat.le_findGreatest hk0_le ⟨hk0_nz, c0, hc0⟩)
  have hk_le : k ≤ Fintype.card V := Nat.findGreatest_le (Fintype.card V)
  have hQk : Q k := Nat.findGreatest_spec (P := Q) (m := k0) hk0_le ⟨hk0_nz, c0, hc0⟩
  obtain ⟨hk_nz, c, hc⟩ := hQk
  have hmax : ∀ (m : ℕ) [NeZero m], k < m → ¬ ∃ cm : Fin m → V, IsCycleMap G m cm := by
    intro m _ hm hcm
    have hQm : Q m := ⟨inferInstance, hcm⟩
    by_cases hle : m ≤ Fintype.card V
    · have := Nat.le_findGreatest hle hQm; omega
    · rcases hcm with ⟨cm, hcm'⟩
      have hcard := Fintype.card_le_of_injective cm hcm'.1
      rw [Fintype.card_fin] at hcard
      omega
  have hk_lt : k < Fintype.card V := by
    by_contra hge
    have heq : Fintype.card V = k := by omega
    exact hnotHam (isHamiltonian_of_cycleMap (by omega) heq c hc)
  have hind := outside_cycle_independent hle10 hconn hreg hk_ge4 hc hmax
  have hcard_eq : Fintype.card V = k + 1 :=
    outside_card_eq_one hle10 hreg hnotHam hk_ge4 hk_lt hc hmax hind
  have hk_cases : k = 5 ∨ k = 7 ∨ k = 9 := by omega
  let C : Finset V := univ.image c
  have hCcard : C.card = k := by
    rw [card_image_of_injective _ hc.1, card_univ, Fintype.card_fin]
  have hI1 : (univ \ C).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, hCcard]; omega
  obtain ⟨x, hxIeq⟩ := card_eq_one.mp hI1
  have hxC : x ∉ C := (mem_sdiff.mp (hxIeq ▸ mem_singleton_self x)).2
  let Nx : Finset (Fin k) := univ.filter (fun i => G.Adj x (c i))
  have hNx3 : Nx.card = 3 := by
    have himg : Nx.image c = univ.filter (G.Adj x) := by
      ext w; simp only [Nx, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw
        have hwC : w ∈ C := by
          by_contra hnwC
          exact hind x w hxC hnwC hw
        rcases mem_image.mp hwC with ⟨i, _, rfl⟩
        exact ⟨i, hw, rfl⟩
    rw [← card_image_of_injective _ hc.1, himg, card_filter_adj hreg x]
  obtain ⟨a, b, d, hab, had, hbd, hNxeq⟩ := card_eq_three.mp hNx3
  obtain ⟨p0, p1, p2, hp01, hp12, hpeq⟩ := sort3_fin a b d hab had hbd
  have hp0N : p0 ∈ Nx := hNxeq ▸ hpeq ▸ by simp
  have hp1N : p1 ∈ Nx := hNxeq ▸ hpeq ▸ by simp
  have hp2N : p2 ∈ Nx := hNxeq ▸ hpeq ▸ by simp
  have hxa0 : G.Adj x (c p0) := (mem_filter.mp hp0N).2
  have hxa1 : G.Adj x (c p1) := (mem_filter.mp hp1N).2
  have hxa2 : G.Adj x (c p2) := (mem_filter.mp hp2N).2
  have hgap_ge2 : ∀ u w : Fin k, u ≠ w → G.Adj x (c u) → G.Adj x (c w) → 2 ≤ (w - u).val := by
    intro u w huw hu hw
    have hpos : 0 < (w - u).val := by
      by_contra h0
      have hz : w - u = 0 := by ext; simp only [Fin.val_zero]; omega
      exact huw (sub_eq_zero.mp hz).symm
    by_contra hlt
    have h1 : (w - u).val = 1 := by omega
    have hw_eq : w = u + 1 := by
      have : w - u = 1 := by ext; rw [h1]; change 1 = 1 % k; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [← sub_add_cancel w u, this, add_comm]
    exact no_consecutive_same_outside hk_ge4 hc hmax hxC hu.symm (hw_eq ▸ hw).symm
  have g01 : (p1 - p0).val = p1.val - p0.val := fin_sub_val_of_lt hp01
  have g12 : (p2 - p1).val = p2.val - p1.val := fin_sub_val_of_lt hp12
  have g20 : (p0 - p2).val = k + p0.val - p2.val := fin_sub_val_of_gt (by omega)
  have hg01 : 2 ≤ p1.val - p0.val := g01 ▸ hgap_ge2 p0 p1 (fun h => by rw [h] at hp01; omega) hxa0 hxa1
  have hg12 : 2 ≤ p2.val - p1.val := g12 ▸ hgap_ge2 p1 p2 (fun h => by rw [h] at hp12; omega) hxa1 hxa2
  have hg20 : 2 ≤ k + p0.val - p2.val := g20 ▸ hgap_ge2 p2 p0 (fun h => by rw [h] at hp12; omega) hxa2 hxa0
  exact classify_k_cases hreg hnotHam k hk_cases hcard_eq c hc x hxC p0 p1 p2 hp01 hp12 hxa0 hxa1 hxa2 hg01 hg12 hg20

end PrismLeTenProof

theorem OMA.solution :
    OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H2_R1.H1 := by
  intro V _ _ G _ hle10 hconn hreg _hplanar hnotHam
  obtain ⟨e⟩ := exists_petersen_iso_of_le_ten hle10 hconn hreg hnotHam
  let ePrism : petersenPrism ≃g (G □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin 2))
      map_rel_iff' := by
        intro ⟨u1, b1⟩ ⟨u2, b2⟩
        simp [petersenPrism, SimpleGraph.boxProd_adj, e.map_rel_iff] }
  exact hasHamiltonDecomposition_of_iso ePrism petersenPrism_hasHamiltonDecomposition
