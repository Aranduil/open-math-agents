import OMAReductions.R_smith_longest_cycles_conjecture_R1

namespace SmithProof

open OMA.R_smith_longest_cycles_conjecture_R1
open OMA.S_smith_longest_cycles_conjecture

-- ============================================================================
-- Section 1: Longest cycle length > minimum degree k (so k < L)
-- ============================================================================

lemma exists_longest_path {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    ∃ (x y : Fin n) (p : G.Walk x y), p.IsPath ∧
      ∀ (a b : Fin n) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun m => ∃ (a b : Fin n) (q : G.Walk a b), q.IsPath ∧ q.length = m
  have hP0 : P 0 := ⟨⟨0, hn⟩, ⟨0, hn⟩, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  have hPbd : ∀ m, P m → m ≤ n := by
    rintro m ⟨a, b, q, hq, rfl⟩
    have h1 := List.toFinset_card_of_nodup hq.support_nodup
    have h2 : q.support.toFinset.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ q.support.toFinset
    have h3 := q.length_support
    omega
  let S : Finset ℕ := (Finset.range (n + 1)).filter P
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  let m₀ := S.max' hSne
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S hSne
  obtain ⟨x, y, p, hp, hplen⟩ := (Finset.mem_filter.mp hm₀_mem).2
  refine ⟨x, y, p, hp, ?_⟩
  intro a b q hq
  have hqS : q.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hPbd q.length ⟨a, b, q, hq, rfl⟩; omega),
      ⟨a, b, q, hq, rfl⟩⟩
  rw [hplen]
  exact Finset.le_max' S q.length hqS

lemma takeUntil_length_eq_idxOf {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {z : V} (hz : z ∈ p.support) :
    (p.takeUntil z hz).length = p.support.idxOf z := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    simp
  | @cons u v w huv q ih =>
    have hnd : (u :: q.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    rcases List.nodup_cons.mp hnd with ⟨_, hq_nd⟩
    have hq_path : q.IsPath := (SimpleGraph.Walk.isPath_def q).mpr hq_nd
    by_cases hzu : z = u
    · subst hzu
      simp [SimpleGraph.Walk.takeUntil]
    · have huz : u ≠ z := Ne.symm hzu
      have hz' : z ∈ q.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.resolve_left hzu
      have hne_beq : (u == z) = false := beq_false_of_ne huz
      simp only [SimpleGraph.Walk.support_cons, List.idxOf_cons, hne_beq, cond_false]
      have htu : ((SimpleGraph.Walk.cons huv q).takeUntil z hz).length =
          (q.takeUntil z hz').length + 1 := by
        simp [SimpleGraph.Walk.takeUntil, huz]
      rw [htu, ih hq_path hz']

lemma path_concat_isCycle_of_two_le {V : Type} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hadj : G.Adj b a) (h2 : 2 ≤ p.length) :
    (p.concat hadj).IsCycle := by
  classical
  rw [SimpleGraph.Walk.isCycle_def]
  have hne_nil : p.concat hadj ≠ SimpleGraph.Walk.nil := by
    intro h
    have := congr_arg SimpleGraph.Walk.length h
    simp at this
  have hnot_mem_edges : s(b, a) ∉ p.edges := by
    intro hmem
    cases p with
    | nil => simp at h2
    | @cons _ v _ huv q =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmemq
      · have hvb : v = b := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (G.ne_of_adj hadj h1)
          · exact h1.symm
        subst hvb
        cases q with
        | nil => simp at h2
        | @cons _ x _ _ r =>
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (SimpleGraph.Walk.end_mem_support r)
      · have ha_in : a ∈ q.support := q.snd_mem_support_of_mem_edges hmemq
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ha_in
  have htrail : (p.concat hadj).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.concat_eq_append]
    refine List.nodup_append.mpr ⟨(SimpleGraph.Walk.isTrail_def p).mp hp.isTrail,
      List.nodup_singleton _, ?_⟩
    intro e1 he1 e2 he2 heq
    rw [List.mem_singleton] at he2
    subst he2; subst heq
    exact hnot_mem_edges he1
  refine ⟨htrail, hne_nil, ?_⟩
  have hsup : (p.concat hadj).support.tail = p.support.tail ++ [a] := by
    have h1 : (p.concat hadj).support = a :: (p.support.tail ++ [a]) := by
      rw [SimpleGraph.Walk.support_concat]
      conv_lhs => rw [walk_support_cons_tail p]
      rfl
    rw [walk_support_cons_tail (p.concat hadj)] at h1
    exact (List.cons.inj h1).2
  rw [hsup]
  have hnd : (a :: p.support.tail).Nodup := by
    rw [← walk_support_cons_tail p]; exact hp.support_nodup
  rcases List.nodup_cons.mp hnd with ⟨ha_not, htail_nd⟩
  refine List.nodup_append.mpr ⟨htail_nd, List.nodup_singleton a, ?_⟩
  intro w hw w' hw' heq
  rw [List.mem_singleton] at hw'
  subst hw'; subst heq
  exact ha_not hw

open Classical in
lemma longest_cycle_gt_min_deg {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hk3 : 3 ≤ k) (hdeg : ∀ w : Fin n, k ≤ G.degree w)
    {u : Fin n} {c : G.Walk u u} (hc : IsLongestCycle G c) :
    k < c.length := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 u
  obtain ⟨x, y, p, hp, hpmax⟩ := exists_longest_path G hn
  have hnb_sub : G.neighborFinset x ⊆ p.support.toFinset.erase x := by
    intro z hz
    rw [G.mem_neighborFinset] at hz
    refine Finset.mem_erase.mpr ⟨G.ne_of_adj hz.symm, List.mem_toFinset.mpr ?_⟩
    by_contra hnot
    let q : G.Walk z y := SimpleGraph.Walk.cons hz.symm p
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      exact ⟨hnot, hp.support_nodup⟩
    have hle := hpmax z y q hq_path
    simp only [q, SimpleGraph.Walk.length_cons] at hle
    omega
  have hcard_nb : k ≤ (G.neighborFinset x).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x
  have hnb_ne : (G.neighborFinset x).Nonempty := Finset.card_pos.mp (by omega)
  let f : Fin n → ℕ := fun z => p.support.idxOf z
  have hf_inj : Set.InjOn f (G.neighborFinset x : Set (Fin n)) := by
    intro z1 hz1 z2 hz2 heq
    have hz1p : z1 ∈ p.support := List.mem_toFinset.mp (Finset.mem_erase.mp (hnb_sub hz1)).2
    have hz2p : z2 ∈ p.support := List.mem_toFinset.mp (Finset.mem_erase.mp (hnb_sub hz2)).2
    have hlt1 : p.support.idxOf z1 < p.support.length := List.idxOf_lt_length_of_mem hz1p
    have hlt2 : p.support.idxOf z2 < p.support.length := List.idxOf_lt_length_of_mem hz2p
    have hget1 : p.support[p.support.idxOf z1]'hlt1 = z1 := List.getElem_idxOf hlt1
    have hget2 : p.support[p.support.idxOf z2]'hlt2 = z2 := List.getElem_idxOf hlt2
    dsimp [f] at heq
    rw [← hget1, ← hget2]
    congr 1
  have hpos_f : ∀ z ∈ G.neighborFinset x, 1 ≤ f z := by
    intro z hz
    have hne : z ≠ x := (Finset.mem_erase.mp (hnb_sub hz)).1
    have hzp : z ∈ p.support := List.mem_toFinset.mp (Finset.mem_erase.mp (hnb_sub hz)).2
    have h0 : p.support.idxOf z ≠ 0 := by
      intro h0
      have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzp)
      have h1 : (x :: p.support.tail)[p.support.idxOf z]'(by
          rw [← walk_support_cons_tail p]; exact List.idxOf_lt_length_of_mem hzp) = z := by
        simp [← walk_support_cons_tail p, hget]
      simp only [h0, List.getElem_cons_zero] at h1
      exact hne h1.symm
    dsimp [f]; omega
  obtain ⟨z0, hz0_mem, hz0_max⟩ := Finset.exists_max_image (G.neighborFinset x) f hnb_ne
  have hfz0_ge : k ≤ f z0 := by
    have himg_sub : (G.neighborFinset x).image f ⊆ Finset.Icc 1 (f z0) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hpos_f z hz, hz0_max z hz⟩
    have hc1 := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn hf_inj, Nat.card_Icc] at hc1
    omega
  have hz0_p : z0 ∈ p.support := List.mem_toFinset.mp (Finset.mem_erase.mp (hnb_sub hz0_mem)).2
  have hz0_adj : G.Adj z0 x := ((G.mem_neighborFinset x z0).mp hz0_mem).symm
  let q : G.Walk x z0 := p.takeUntil z0 hz0_p
  have hq_path : q.IsPath := hp.takeUntil hz0_p
  have hq_len : q.length = f z0 := takeUntil_length_eq_idxOf p hp hz0_p
  let γ : G.Walk x x := q.concat hz0_adj
  have hγ_cyc : γ.IsCycle := path_concat_isCycle_of_two_le hq_path hz0_adj (by omega)
  have hγ_le : γ.length ≤ c.length := hc.2 x γ hγ_cyc
  have hγ_len : γ.length = q.length + 1 := SimpleGraph.Walk.length_concat q hz0_adj
  omega

-- ============================================================================
-- Section 2: Splitting a cycle at W into t segments + SegConfig
-- ============================================================================

lemma exists_first_in_tail {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (W : Finset V) (h : ∃ w ∈ p.support.tail, w ∈ W) :
    ∃ x, ∃ hx : x ∈ p.support, x ∈ W ∧ x ≠ a ∧
      ∀ w ∈ (p.takeUntil x hx).support, w ∈ W → w = a ∨ w = x := by
  induction p with
  | nil =>
    rcases h with ⟨w, hw, _⟩
    simp at hw
  | @cons u v w huv q ih =>
    have hnd : (u :: q.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hq_nd⟩
    have hq_path : q.IsPath := (SimpleGraph.Walk.isPath_def q).mpr hq_nd
    by_cases hvW : v ∈ W
    · have hv_mem : v ∈ (SimpleGraph.Walk.cons huv q).support := by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem u q.start_mem_support
      have huv_ne : u ≠ v := G.ne_of_adj huv
      refine ⟨v, hv_mem, hvW, huv_ne.symm, ?_⟩
      intro z hz _
      have htu : (SimpleGraph.Walk.cons huv q).takeUntil v hv_mem =
          SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil := by
        simp [SimpleGraph.Walk.takeUntil, huv_ne]
      rw [htu] at hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      exact hz
    · have hq : ∃ z ∈ q.support.tail, z ∈ W := by
        rcases h with ⟨z, hz, hzW⟩
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, walk_support_cons_tail q,
          List.mem_cons] at hz
        rcases hz with rfl | hzt
        · exact False.elim (hvW hzW)
        · exact ⟨z, hzt, hzW⟩
      obtain ⟨x, hxq, hxW, _, hfirst⟩ := ih hq_path hq
      have hx_mem : x ∈ (SimpleGraph.Walk.cons huv q).support :=
        List.mem_cons_of_mem u hxq
      have hux : u ≠ x := fun h => hu_not (h.symm ▸ hxq)
      refine ⟨x, hx_mem, hxW, hux.symm, ?_⟩
      intro z hz hzW
      have htu : (SimpleGraph.Walk.cons huv q).takeUntil x hx_mem =
          SimpleGraph.Walk.cons huv (q.takeUntil x hxq) := by
        simp [SimpleGraph.Walk.takeUntil, hux]
      rw [htu, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · exact Or.inl rfl
      · rcases hfirst z hzq hzW with rfl | rfl
        · exact False.elim (hvW hzW)
        · exact Or.inr rfl

structure PathSplit {V : Type} (G : SimpleGraph V) (a b : V) (W : Finset V) (p : G.Walk a b) where
  m : ℕ
  verts : Fin (m + 1) → V
  hverts_inj : Function.Injective verts
  hverts_W : ∀ i, verts i ∈ W
  hverts_iff : ∀ v, (v ∈ p.support ∧ v ∈ W) ↔ ∃ i, verts i = v
  hstart : verts ⟨0, Nat.succ_pos m⟩ = a
  segs : ∀ i : Fin m, G.Walk (verts i.castSucc) (verts i.succ)
  tailWalk : G.Walk (verts (Fin.last m)) b
  hsegs_path : ∀ i, (segs i).IsPath
  hsegs_pos : ∀ i, 1 ≤ (segs i).length
  htail_path : tailWalk.IsPath
  hsegs_W : ∀ i w, w ∈ (segs i).support → w ∈ W → w = verts i.castSucc ∨ w = verts i.succ
  htail_W : ∀ w, w ∈ tailWalk.support → w ∈ W → w = verts (Fin.last m)
  hsegs_sub : ∀ i w, w ∈ (segs i).support → w ∈ p.support
  htail_sub : ∀ w, w ∈ tailWalk.support → w ∈ p.support
  hsegs_disj : ∀ i j, i ≠ j → ∀ w, w ∈ (segs i).support → w ∈ (segs j).support → w ∈ W
  hseg_tail_disj : ∀ i w, w ∈ (segs i).support → w ∈ tailWalk.support → w ∈ W
  hlen : (∑ i : Fin m, (segs i).length) + tailWalk.length = p.length

lemma split_path_at {V : Type} [DecidableEq V] {G : SimpleGraph V} (W : Finset V) :
    ∀ (len : ℕ) {a b : V} (p : G.Walk a b), p.length = len → p.IsPath → a ∈ W →
      Nonempty (PathSplit G a b W p) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
  intro a b p hlen hp haW
  by_cases htail : ∃ w ∈ p.support.tail, w ∈ W
  · obtain ⟨x, hxp, hxW, hxa, hfirst⟩ := exists_first_in_tail p hp W htail
    let p1 : G.Walk a x := p.takeUntil x hxp
    let p2 : G.Walk x b := p.dropUntil x hxp
    have hspec : p1.append p2 = p := p.take_spec hxp
    have hp1_path : p1.IsPath := hp.takeUntil hxp
    have hp2_path : p2.IsPath := hp.dropUntil hxp
    have hp1_pos : 1 ≤ p1.length := walk_pos_of_ne p1 hxa.symm
    have hlen_split : p1.length + p2.length = p.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hp2_lt : p2.length < len := by omega
    obtain ⟨sp⟩ := ih p2.length hp2_lt p2 rfl hp2_path hxW
    have hp1_sub : ∀ w, w ∈ p1.support → w ∈ p.support :=
      SimpleGraph.Walk.support_takeUntil_subset_support p hxp
    have hp2_sub : ∀ w, w ∈ p2.support → w ∈ p.support :=
      SimpleGraph.Walk.support_dropUntil_subset_support p hxp
    have hp12_inter : ∀ w, w ∈ p1.support → w ∈ p2.support → w = x := by
      intro w hw1 hw2
      have hsup : p.support = p1.support ++ p2.support.tail := by
        rw [← hspec, SimpleGraph.Walk.support_append]
      have hnd := hp.support_nodup
      rw [hsup] at hnd
      rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
      rw [walk_support_cons_tail p2, List.mem_cons] at hw2
      rcases hw2 with rfl | hwt
      · rfl
      · exact False.elim (hdisj w hw1 w hwt rfl)
    have ha_not_p2 : a ∉ p2.support := fun ha2 =>
      hxa (hp12_inter a p1.start_mem_support ha2).symm
    let verts : Fin (sp.m + 1 + 1) → V := fun i =>
      if h : i.1 = 0 then a else sp.verts ⟨i.1 - 1, by omega⟩
    have hv0 : verts ⟨0, Nat.succ_pos _⟩ = a := by simp [verts]
    have hv_zero : ∀ (i : Fin (sp.m + 1 + 1)), i.1 = 0 → verts i = a := by
      intro i hi; dsimp only [verts]; rw [dif_pos hi]
    have hv_nz : ∀ (i : Fin (sp.m + 1 + 1)) (hi : i.1 ≠ 0),
        verts i = sp.verts ⟨i.1 - 1, by omega⟩ := by
      intro i hi; dsimp only [verts]; rw [dif_neg hi]
    have hv_succ : ∀ j : Fin (sp.m + 1), verts j.succ = sp.verts j := by
      intro j; simp [verts]
    have hv_last : verts (Fin.last (sp.m + 1)) = sp.verts (Fin.last sp.m) := by
      simp [verts, Fin.last]
    let segs : ∀ i : Fin (sp.m + 1), G.Walk (verts i.castSucc) (verts i.succ) := fun i =>
      if h : i.1 = 0 then
        p1.copy (hv_zero i.castSucc (by simpa using h)).symm (by
          have h1 : i = ⟨0, Nat.succ_pos sp.m⟩ := Fin.ext h
          rw [h1, hv_succ, sp.hstart])
      else
        (sp.segs ⟨i.1 - 1, by omega⟩).copy
          (by rw [hv_nz i.castSucc (by simpa using h)]; rfl)
          (by
            rw [hv_succ ⟨i.1, by omega⟩]
            congr 1; apply Fin.ext; dsimp; omega)
    let tailWalk : G.Walk (verts (Fin.last (sp.m + 1))) b := sp.tailWalk.copy hv_last.symm rfl
    have hseg0_sup : ∀ (i : Fin (sp.m + 1)) (h : i.1 = 0), (segs i).support = p1.support := by
      intro i h; dsimp only [segs]; rw [dif_pos h, SimpleGraph.Walk.support_copy]
    have hseg_gt_sup : ∀ (i : Fin (sp.m + 1)) (h : i.1 ≠ 0),
        (segs i).support = (sp.segs ⟨i.1 - 1, by omega⟩).support := by
      intro i h; dsimp only [segs]; rw [dif_neg h, SimpleGraph.Walk.support_copy]
    have hseg0_len : ∀ (i : Fin (sp.m + 1)) (h : i.1 = 0), (segs i).length = p1.length := by
      intro i h; dsimp only [segs]; rw [dif_pos h, SimpleGraph.Walk.length_copy]
    have hseg_gt_len : ∀ (i : Fin (sp.m + 1)) (h : i.1 ≠ 0),
        (segs i).length = (sp.segs ⟨i.1 - 1, by omega⟩).length := by
      intro i h; dsimp only [segs]; rw [dif_neg h, SimpleGraph.Walk.length_copy]
    refine ⟨{
      m := sp.m + 1
      verts := verts
      hverts_inj := by
        intro i j hij
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact Fin.ext (by omega)
        · rw [hv_zero i hi, hv_nz j hj] at hij
          have hv2 : sp.verts ⟨j.1 - 1, by omega⟩ ∈ p2.support :=
            ((sp.hverts_iff _).mpr ⟨⟨j.1 - 1, by omega⟩, rfl⟩).1
          exact False.elim (ha_not_p2 (hij ▸ hv2))
        · rw [hv_nz i hi, hv_zero j hj] at hij
          have hv2 : sp.verts ⟨i.1 - 1, by omega⟩ ∈ p2.support :=
            ((sp.hverts_iff _).mpr ⟨⟨i.1 - 1, by omega⟩, rfl⟩).1
          exact False.elim (ha_not_p2 (hij.symm ▸ hv2))
        · rw [hv_nz i hi, hv_nz j hj] at hij
          have heq := sp.hverts_inj hij
          exact Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega)
      hverts_W := by
        intro i
        by_cases hi : i.1 = 0
        · rw [hv_zero i hi]; exact haW
        · rw [hv_nz i hi]; exact sp.hverts_W _
      hverts_iff := by
        intro v
        constructor
        · rintro ⟨hvp, hvW⟩
          have hsup : p.support = p1.support ++ p2.support.tail := by
            rw [← hspec, SimpleGraph.Walk.support_append]
          rw [hsup, List.mem_append] at hvp
          rcases hvp with hv1 | hv2t
          · rcases hfirst v hv1 hvW with rfl | rfl
            · exact ⟨⟨0, Nat.succ_pos _⟩, hv0⟩
            · exact ⟨(⟨0, Nat.succ_pos sp.m⟩ : Fin (sp.m + 1)).succ, by rw [hv_succ, sp.hstart]⟩
          · have hv2 : v ∈ p2.support := by
              rw [walk_support_cons_tail p2]; exact List.mem_cons_of_mem _ hv2t
            obtain ⟨j, hj⟩ := (sp.hverts_iff v).mp ⟨hv2, hvW⟩
            exact ⟨j.succ, by rw [hv_succ, hj]⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i.1 = 0
          · rw [hv_zero i hi]; exact ⟨p.start_mem_support, haW⟩
          · rw [hv_nz i hi]
            have h2 := (sp.hverts_iff _).mpr ⟨⟨i.1 - 1, by omega⟩, rfl⟩
            exact ⟨hp2_sub _ h2.1, h2.2⟩
      hstart := hv0
      segs := segs
      tailWalk := tailWalk
      hsegs_path := by
        intro i
        by_cases hi : i.1 = 0
        · rw [SimpleGraph.Walk.isPath_def, hseg0_sup i hi]; exact hp1_path.support_nodup
        · rw [SimpleGraph.Walk.isPath_def, hseg_gt_sup i hi]
          exact (sp.hsegs_path ⟨i.1 - 1, by omega⟩).support_nodup
      hsegs_pos := by
        intro i
        by_cases hi : i.1 = 0
        · rw [hseg0_len i hi]; exact hp1_pos
        · rw [hseg_gt_len i hi]; exact sp.hsegs_pos ⟨i.1 - 1, by omega⟩
      htail_path := by
        rw [SimpleGraph.Walk.isPath_def]
        simpa [tailWalk] using sp.htail_path.support_nodup
      hsegs_W := by
        intro i w hw hwW
        by_cases hi : i.1 = 0
        · rw [hseg0_sup i hi] at hw
          rcases hfirst w hw hwW with rfl | rfl
          · left; exact (hv_zero i.castSucc (by simpa using hi)).symm
          · right
            have h1 : i = ⟨0, Nat.succ_pos sp.m⟩ := Fin.ext hi
            rw [h1, hv_succ, sp.hstart]
        · rw [hseg_gt_sup i hi] at hw
          rcases sp.hsegs_W ⟨i.1 - 1, by omega⟩ w hw hwW with h1 | h2
          · left
            rw [hv_nz i.castSucc (by simpa using hi)]
            exact h1
          · right
            rw [hv_succ i]
            convert h2 using 2; apply Fin.ext; dsimp; omega
      htail_W := by
        intro w hw hwW
        simp only [tailWalk, SimpleGraph.Walk.support_copy] at hw
        rw [hv_last]
        exact sp.htail_W w hw hwW
      hsegs_sub := by
        intro i w hw
        by_cases hi : i.1 = 0
        · rw [hseg0_sup i hi] at hw; exact hp1_sub w hw
        · rw [hseg_gt_sup i hi] at hw; exact hp2_sub w (sp.hsegs_sub _ w hw)
      htail_sub := by
        intro w hw
        simp only [tailWalk, SimpleGraph.Walk.support_copy] at hw
        exact hp2_sub w (sp.htail_sub w hw)
      hsegs_disj := by
        intro i j hij w hwi hwj
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact False.elim (hij (Fin.ext (by omega)))
        · rw [hseg0_sup i hi] at hwi
          rw [hseg_gt_sup j hj] at hwj
          have := hp12_inter w hwi (sp.hsegs_sub _ w hwj)
          rwa [this]
        · rw [hseg_gt_sup i hi] at hwi
          rw [hseg0_sup j hj] at hwj
          have := hp12_inter w hwj (sp.hsegs_sub _ w hwi)
          rwa [this]
        · rw [hseg_gt_sup i hi] at hwi
          rw [hseg_gt_sup j hj] at hwj
          exact sp.hsegs_disj ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
            (by intro h; apply hij; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)) w hwi hwj
      hseg_tail_disj := by
        intro i w hwi hwt
        simp only [tailWalk, SimpleGraph.Walk.support_copy] at hwt
        by_cases hi : i.1 = 0
        · rw [hseg0_sup i hi] at hwi
          have := hp12_inter w hwi (sp.htail_sub w hwt)
          rwa [this]
        · rw [hseg_gt_sup i hi] at hwi
          exact sp.hseg_tail_disj _ w hwi hwt
      hlen := by
        rw [Fin.sum_univ_succ]
        have h0 : (segs 0).length = p1.length := hseg0_len 0 rfl
        have hs : ∑ j : Fin sp.m, (segs j.succ).length = ∑ j : Fin sp.m, (sp.segs j).length := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hseg_gt_len j.succ (by simp)]
          rfl
        have ht : tailWalk.length = sp.tailWalk.length := by simp [tailWalk]
        rw [h0, hs, ht, add_assoc, sp.hlen, hlen_split]
    }⟩
  · push Not at htail
    refine ⟨{
      m := 0
      verts := fun _ => a
      hverts_inj := fun i j _ => Fin.ext (by omega)
      hverts_W := fun _ => haW
      hverts_iff := by
        intro v
        constructor
        · rintro ⟨hvp, hvW⟩
          rw [walk_support_cons_tail p, List.mem_cons] at hvp
          rcases hvp with rfl | hvt
          · exact ⟨0, rfl⟩
          · exact False.elim (htail v hvt hvW)
        · rintro ⟨_, rfl⟩
          exact ⟨p.start_mem_support, haW⟩
      hstart := rfl
      segs := fun i => Fin.elim0 i
      tailWalk := p
      hsegs_path := fun i => Fin.elim0 i
      hsegs_pos := fun i => Fin.elim0 i
      htail_path := hp
      hsegs_W := fun i => Fin.elim0 i
      htail_W := by
        intro w hw hwW
        rw [walk_support_cons_tail p, List.mem_cons] at hw
        rcases hw with rfl | hwt
        · rfl
        · exact False.elim (htail w hwt hwW)
      hsegs_sub := fun i => Fin.elim0 i
      htail_sub := fun _ hw => hw
      hsegs_disj := fun i => Fin.elim0 i
      hseg_tail_disj := fun i => Fin.elim0 i
      hlen := by simp
    }⟩

lemma cycle_to_segs {n t : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) {W : Finset (Fin n)}
    (hW_sub : W ⊆ c.support.toFinset) (hW_card : W.card = t) (ht2 : 2 ≤ t) :
    ∃ (verts : Fin t → Fin n)
      (hverts_inj : Function.Injective verts)
      (hverts_img : Finset.univ.image verts = W)
      (segs : ∀ i : Fin t, G.Walk (verts i) (verts ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩)),
      (∀ i, (segs i).IsPath) ∧
      (∀ i, 1 ≤ (segs i).length) ∧
      (∀ i w, w ∈ (segs i).support → w ∈ W →
        w = verts i ∨ w = verts ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ (segs i).support → w ∈ (segs j).support → w ∈ W) ∧
      (∀ i w, w ∈ (segs i).support → w ∈ c.support.toFinset) ∧
      (∑ i : Fin t, (segs i).length = c.length) := by
  classical
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0, hw0W⟩ := hW_ne
  have hw0c : w0 ∈ c.support := List.mem_toFinset.mp (hW_sub hw0W)
  let c' : G.Walk w0 w0 := c.rotate w0 hw0c
  have hc' : c'.IsCycle := hc.rotate hw0c
  have hlen' : c'.length = c.length := SimpleGraph.Walk.length_rotate c w0 hw0c
  have hfin_eq : c'.support.toFinset = c.support.toFinset := by
    rw [cycle_support_toFinset_eq_tail hc', cycle_support_toFinset_eq_tail hc]
    ext w
    simp only [List.mem_toFinset]
    exact (SimpleGraph.Walk.support_rotate c w0 hw0c).mem_iff
  have hc'_pos : 1 ≤ c'.length := by have := hc'.three_le_length; omega
  obtain ⟨y, p, hadj, hc'_eq⟩ := walk_unsnoc_of_pos c' hc'_pos
  have hp_len : p.length + 1 = c.length := by
    have := congr_arg SimpleGraph.Walk.length hc'_eq
    rw [SimpleGraph.Walk.length_concat, hlen'] at this
    omega
  have hp_sup_eq : p.support.toFinset = c.support.toFinset := by
    rw [← hfin_eq, hc'_eq, SimpleGraph.Walk.support_concat, List.toFinset_append]
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_singleton]
    exact ⟨Or.inl, fun hx => hx.elim id (fun h => h ▸ p.start_mem_support)⟩
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    have hnd := hc'.support_nodup
    have hsup : c'.support.tail = p.support.tail ++ [w0] := by
      have h1 : c'.support = w0 :: (p.support.tail ++ [w0]) := by
        rw [hc'_eq, SimpleGraph.Walk.support_concat]
        conv_lhs => rw [walk_support_cons_tail p]
        rfl
      rw [walk_support_cons_tail c'] at h1
      exact (List.cons.inj h1).2
    rw [hsup] at hnd
    rcases List.nodup_append.mp hnd with ⟨ht_nd, _, hdisj⟩
    rw [walk_support_cons_tail p, List.nodup_cons]
    exact ⟨fun hw0t => hdisj w0 hw0t w0 (List.mem_singleton.mpr rfl) rfl, ht_nd⟩
  obtain ⟨sp⟩ := split_path_at W p.length p rfl hp_path hw0W
  have himg_sp : Finset.univ.image sp.verts = W := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← sp.hverts_iff v]
    constructor
    · exact fun h => h.2
    · intro hvW
      exact ⟨List.mem_toFinset.mp (hp_sup_eq.symm ▸ hW_sub hvW), hvW⟩
  have hm_eq : sp.m + 1 = t := by
    have h1 := Finset.card_image_of_injective Finset.univ sp.hverts_inj
    rw [himg_sp, hW_card, Finset.card_univ, Fintype.card_fin] at h1
    omega
  let verts : Fin t → Fin n := fun i => sp.verts ⟨i.1, by omega⟩
  have hverts_inj : Function.Injective verts := by
    intro i j hij
    have hval := congr_arg Fin.val (sp.hverts_inj hij)
    exact Fin.ext hval
  have hverts_img : Finset.univ.image verts = W := by
    rw [← himg_sp]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, verts]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i.1, by omega⟩, hi⟩⟩
  have hsp0 : sp.verts ⟨0, Nat.succ_pos sp.m⟩ = w0 := sp.hstart
  have hlast_ne_w0 : sp.verts (Fin.last sp.m) ≠ w0 := by
    intro h
    have h1 := sp.hverts_inj (h.trans hsp0.symm)
    have h2 := congr_arg Fin.val h1
    simp [Fin.last] at h2
    omega
  have htail_not_w0 : w0 ∉ sp.tailWalk.support := by
    intro hw0t
    exact hlast_ne_w0 (sp.htail_W w0 hw0t hw0W).symm
  let lastSeg : G.Walk (sp.verts (Fin.last sp.m)) w0 := sp.tailWalk.concat hadj
  have hlast_path : lastSeg.IsPath := isPath_concat_of_notMem sp.htail_path hadj htail_not_w0
  let segs : ∀ i : Fin t, G.Walk (verts i) (verts ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩) :=
    fun i =>
      if h : i.1 < sp.m then
        (sp.segs ⟨i.1, h⟩).copy rfl (by
          dsimp [verts]; congr 1; apply Fin.ext; dsimp
          rw [Nat.mod_eq_of_lt (by omega)])
      else
        lastSeg.copy
          (by dsimp [verts]; congr 1; apply Fin.ext; simp [Fin.last]; omega)
          (by
            dsimp [verts]
            have hmod : (i.1 + 1) % t = 0 := by
              have hi : i.1 + 1 = t := by omega
              rw [hi, Nat.mod_self]
            have hfin : (⟨(i.1 + 1) % t, by omega⟩ : Fin (sp.m + 1)) = ⟨0, Nat.succ_pos sp.m⟩ :=
              Fin.ext hmod
            rw [hfin, hsp0])
  have hseg_lt_sup : ∀ (i : Fin t) (h : i.1 < sp.m),
      (segs i).support = (sp.segs ⟨i.1, h⟩).support := by
    intro i h; dsimp only [segs]; rw [dif_pos h, SimpleGraph.Walk.support_copy]
  have hseg_last_sup : ∀ (i : Fin t) (h : ¬ i.1 < sp.m),
      (segs i).support = sp.tailWalk.support ++ [w0] := by
    intro i h; dsimp only [segs]; rw [dif_neg h, SimpleGraph.Walk.support_copy]
    simp [lastSeg, SimpleGraph.Walk.support_concat]
  have hseg_lt_len : ∀ (i : Fin t) (h : i.1 < sp.m),
      (segs i).length = (sp.segs ⟨i.1, h⟩).length := by
    intro i h; dsimp only [segs]; rw [dif_pos h, SimpleGraph.Walk.length_copy]
  have hseg_last_len : ∀ (i : Fin t) (h : ¬ i.1 < sp.m),
      (segs i).length = sp.tailWalk.length + 1 := by
    intro i h; dsimp only [segs]; rw [dif_neg h, SimpleGraph.Walk.length_copy]
    simp [lastSeg, SimpleGraph.Walk.length_concat]
  refine ⟨verts, hverts_inj, hverts_img, segs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i.1 < sp.m
    · rw [SimpleGraph.Walk.isPath_def, hseg_lt_sup i h]; exact (sp.hsegs_path _).support_nodup
    · rw [SimpleGraph.Walk.isPath_def, hseg_last_sup i h]
      simpa [lastSeg, SimpleGraph.Walk.support_concat] using hlast_path.support_nodup
  · intro i
    by_cases h : i.1 < sp.m
    · rw [hseg_lt_len i h]; exact sp.hsegs_pos _
    · rw [hseg_last_len i h]; omega
  · intro i w hw hwW
    by_cases h : i.1 < sp.m
    · rw [hseg_lt_sup i h] at hw
      rcases sp.hsegs_W ⟨i.1, h⟩ w hw hwW with h1 | h2
      · exact Or.inl h1
      · right; dsimp [verts]; rw [h2]; congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_eq_of_lt (by omega)]
    · rw [hseg_last_sup i h, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwt | rfl
      · left; rw [sp.htail_W w hwt hwW]; dsimp [verts]; congr 1; apply Fin.ext; simp [Fin.last]; omega
      · right; dsimp [verts]
        have hmod : (i.1 + 1) % t = 0 := by
          have hi : i.1 + 1 = t := by omega
          rw [hi, Nat.mod_self]
        have hfin : (⟨(i.1 + 1) % t, by omega⟩ : Fin (sp.m + 1)) = ⟨0, Nat.succ_pos sp.m⟩ :=
          Fin.ext hmod
        rw [hfin, hsp0]
  · intro i j hij w hwi hwj
    by_cases hi : i.1 < sp.m <;> by_cases hj : j.1 < sp.m
    · rw [hseg_lt_sup i hi] at hwi; rw [hseg_lt_sup j hj] at hwj
      exact sp.hsegs_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (by intro h; exact hij (Fin.ext (by simpa using congr_arg Fin.val h))) w hwi hwj
    · rw [hseg_lt_sup i hi] at hwi
      rw [hseg_last_sup j hj, List.mem_append, List.mem_singleton] at hwj
      rcases hwj with hwt | rfl
      · exact sp.hseg_tail_disj _ w hwi hwt
      · exact hw0W
    · rw [hseg_last_sup i hi, List.mem_append, List.mem_singleton] at hwi
      rw [hseg_lt_sup j hj] at hwj
      rcases hwi with hwt | rfl
      · exact sp.hseg_tail_disj _ w hwj hwt
      · exact hw0W
    · exact False.elim (hij (Fin.ext (by omega)))
  · intro i w hw
    by_cases h : i.1 < sp.m
    · rw [hseg_lt_sup i h] at hw
      rw [← hp_sup_eq, List.mem_toFinset]
      exact sp.hsegs_sub _ w hw
    · rw [hseg_last_sup i h, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwt | rfl
      · rw [← hp_sup_eq, List.mem_toFinset]; exact sp.htail_sub w hwt
      · exact hW_sub hw0W
  · have hsum : ∑ i : Fin t, (segs i).length =
        (∑ i : Fin sp.m, (sp.segs i).length) + (sp.tailWalk.length + 1) := by
      have h1 : ∑ i : Fin t, (segs i).length =
          ∑ i : Fin (sp.m + 1), (segs ⟨i.1, by omega⟩).length := by
        refine Fintype.sum_equiv (finCongr hm_eq.symm) _ _ ?_
        intro i; rfl
      rw [h1, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact hseg_lt_len ⟨j.1, by omega⟩ j.2
      · exact hseg_last_len ⟨sp.m, by omega⟩ (by simp)
    rw [hsum, ← add_assoc, sp.hlen, hp_len]

-- Core SegConfig structure capturing the two longest cycles split at W!
def segStartOf (t : ℕ) (pi : Equiv.Perm (Fin t)) (s : Fin (2 * t)) : Fin t :=
  if h : s.1 < t then ⟨s.1, h⟩ else pi ⟨s.1 - t, by omega⟩

def segEndOf (t : ℕ) (ht : 2 ≤ t) (pi : Equiv.Perm (Fin t)) (s : Fin (2 * t)) : Fin t :=
  if h : s.1 < t then ⟨(s.1 + 1) % t, Nat.mod_lt _ (by omega)⟩
  else pi ⟨(s.1 - t + 1) % t, Nat.mod_lt _ (by omega)⟩

lemma segStartOf_ne_segEndOf {t : ℕ} (ht : 2 ≤ t) (pi : Equiv.Perm (Fin t)) (s : Fin (2 * t)) :
    segStartOf t pi s ≠ segEndOf t ht pi s := by
  unfold segStartOf segEndOf
  split_ifs with h
  · intro heq
    have hv := congr_arg Fin.val heq
    dsimp at hv
    by_cases hlt : s.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h1 : s.1 + 1 = t := by omega
      rw [h1, Nat.mod_self] at hv; omega
  · intro heq
    have h2 := pi.injective heq
    have hv := congr_arg Fin.val h2
    dsimp at hv
    by_cases hlt : s.1 - t + 1 < t
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h1 : s.1 - t + 1 = t := by omega
      rw [h1, Nat.mod_self] at hv; omega

structure SegConfig {n : ℕ} (G : SimpleGraph (Fin n)) (t L : ℕ) where
  ht : 2 ≤ t
  hL3 : 3 ≤ L
  htL : t < L
  hLmax : ∀ (w : Fin n) (γ : G.Walk w w), γ.IsCycle → γ.length ≤ L
  W : Fin t → Fin n
  hW_inj : Function.Injective W
  pi : Equiv.Perm (Fin t)
  segWalk : ∀ s : Fin (2 * t), G.Walk (W (segStartOf t pi s)) (W (segEndOf t ht pi s))
  hseg_path : ∀ s, (segWalk s).IsPath
  hseg_pos : ∀ s, 1 ≤ (segWalk s).length
  hseg_W : ∀ s w, w ∈ (segWalk s).support → w ∈ Set.range W →
    w = W (segStartOf t pi s) ∨ w = W (segEndOf t ht pi s)
  hseg_disj : ∀ s1 s2, s1 ≠ s2 → ∀ w,
    w ∈ (segWalk s1).support → w ∈ (segWalk s2).support → w ∈ Set.range W
  hC_sum : ∑ i : Fin t, (segWalk ⟨i.1, by omega⟩).length = L
  hD_sum : ∑ j : Fin t, (segWalk ⟨t + j.1, by omega⟩).length = L
  hGW_conn : (G.induce ((Finset.univ.image W : Set (Fin n))ᶜ)).Connected

open Classical in
lemma mkSegConfig {n k t : ℕ} {G : SimpleGraph (Fin n)}
    (hk3 : 3 ≤ k)
    (hconn : IsKConnected G k)
    (hdeg : ∀ w : Fin n, k ≤ G.degree w)
    {u v : Fin n} {c : G.Walk u u} {d : G.Walk v v}
    (hc : IsLongestCycle G c) (hd : IsLongestCycle G d)
    (hcd_len : c.length = d.length)
    (ht_eq : (c.support.toFinset ∩ d.support.toFinset).card = t)
    (ht2 : 2 ≤ t) (htk : t < k) :
    Nonempty (SegConfig G t c.length) := by
  let Wf : Finset (Fin n) := c.support.toFinset ∩ d.support.toFinset
  have hWc : Wf ⊆ c.support.toFinset := Finset.inter_subset_left
  have hWd : Wf ⊆ d.support.toFinset := Finset.inter_subset_right
  obtain ⟨W, hW_inj, hW_img, cSegs, hc_path, hc_pos, hc_W, hc_disj, hc_sub, hc_sum⟩ :=
    cycle_to_segs hc.1 hWc ht_eq ht2
  obtain ⟨Wd, hWd_inj, hWd_img, dSegs, hd_path, hd_pos, hd_W, hd_disj, hd_sub, hd_sum⟩ :=
    cycle_to_segs hd.1 hWd ht_eq ht2
  have hpi_ex : ∀ j : Fin t, ∃ i : Fin t, W i = Wd j := by
    intro j
    have hmem : Wd j ∈ Wf := hWd_img ▸ Finset.mem_image_of_mem Wd (Finset.mem_univ j)
    rw [← hW_img] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let piFun : Fin t → Fin t := fun j => Classical.choose (hpi_ex j)
  have hpi_spec : ∀ j, W (piFun j) = Wd j := fun j => Classical.choose_spec (hpi_ex j)
  have hpi_inj : Function.Injective piFun := by
    intro j1 j2 h
    exact hWd_inj (by rw [← hpi_spec j1, ← hpi_spec j2, h])
  let pi : Equiv.Perm (Fin t) := Equiv.ofBijective piFun (Finite.injective_iff_bijective.mp hpi_inj)
  have hpi_eq : ∀ j, W (pi j) = Wd j := hpi_spec
  have hrangeW : Set.range W = (Wf : Set (Fin n)) := by
    ext x
    rw [← hW_img]
    simp [Finset.coe_image]
  have hkL : k < c.length := longest_cycle_gt_min_deg hk3 hdeg hc
  let segWalk : ∀ s : Fin (2 * t), G.Walk (W (segStartOf t pi s)) (W (segEndOf t ht2 pi s)) :=
    fun s =>
      if h : s.1 < t then
        (cSegs ⟨s.1, h⟩).copy
          (by simp [segStartOf, h])
          (by simp [segEndOf, h])
      else
        (dSegs ⟨s.1 - t, by omega⟩).copy
          (by simp [segStartOf, h, hpi_eq])
          (by simp [segEndOf, h, hpi_eq])
  have hsw_c_sup : ∀ (s : Fin (2 * t)) (h : s.1 < t), (segWalk s).support = (cSegs ⟨s.1, h⟩).support := by
    intro s h; dsimp only [segWalk]; rw [dif_pos h, SimpleGraph.Walk.support_copy]
  have hsw_d_sup : ∀ (s : Fin (2 * t)) (h : ¬ s.1 < t), (segWalk s).support = (dSegs ⟨s.1 - t, by omega⟩).support := by
    intro s h; dsimp only [segWalk]; rw [dif_neg h, SimpleGraph.Walk.support_copy]
  have hsw_c_len : ∀ (s : Fin (2 * t)) (h : s.1 < t), (segWalk s).length = (cSegs ⟨s.1, h⟩).length := by
    intro s h; dsimp only [segWalk]; rw [dif_pos h, SimpleGraph.Walk.length_copy]
  have hsw_d_len : ∀ (s : Fin (2 * t)) (h : ¬ s.1 < t), (segWalk s).length = (dSegs ⟨s.1 - t, by omega⟩).length := by
    intro s h; dsimp only [segWalk]; rw [dif_neg h, SimpleGraph.Walk.length_copy]
  refine ⟨{
    ht := ht2
    hL3 := hc.1.three_le_length
    htL := by omega
    hLmax := hc.2
    W := W
    hW_inj := hW_inj
    pi := pi
    segWalk := segWalk
    hseg_path := by
      intro s
      by_cases h : s.1 < t
      · rw [SimpleGraph.Walk.isPath_def, hsw_c_sup s h]; exact (hc_path _).support_nodup
      · rw [SimpleGraph.Walk.isPath_def, hsw_d_sup s h]; exact (hd_path _).support_nodup
    hseg_pos := by
      intro s
      by_cases h : s.1 < t
      · rw [hsw_c_len s h]; exact hc_pos _
      · rw [hsw_d_len s h]; exact hd_pos _
    hseg_W := by
      intro s w hw hwR
      have hwWf : w ∈ Wf := by change w ∈ (Wf : Set (Fin n)); rwa [← hrangeW]
      by_cases h : s.1 < t
      · rw [hsw_c_sup s h] at hw
        simpa [segStartOf, segEndOf, h] using hc_W ⟨s.1, h⟩ w hw hwWf
      · rw [hsw_d_sup s h] at hw
        simpa [segStartOf, segEndOf, h, hpi_eq] using hd_W ⟨s.1 - t, by omega⟩ w hw hwWf
    hseg_disj := by
      intro s1 s2 hne w hw1 hw2
      rw [hrangeW]
      change w ∈ Wf
      by_cases h1 : s1.1 < t <;> by_cases h2 : s2.1 < t
      · rw [hsw_c_sup s1 h1] at hw1; rw [hsw_c_sup s2 h2] at hw2
        exact hc_disj ⟨s1.1, h1⟩ ⟨s2.1, h2⟩
          (by intro h; exact hne (Fin.ext (by simpa using congr_arg Fin.val h))) w hw1 hw2
      · rw [hsw_c_sup s1 h1] at hw1; rw [hsw_d_sup s2 h2] at hw2
        exact Finset.mem_inter.mpr ⟨hc_sub _ w hw1, hd_sub _ w hw2⟩
      · rw [hsw_d_sup s1 h1] at hw1; rw [hsw_c_sup s2 h2] at hw2
        exact Finset.mem_inter.mpr ⟨hc_sub _ w hw2, hd_sub _ w hw1⟩
      · rw [hsw_d_sup s1 h1] at hw1; rw [hsw_d_sup s2 h2] at hw2
        exact hd_disj ⟨s1.1 - t, by omega⟩ ⟨s2.1 - t, by omega⟩
          (by intro h; exact hne (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))) w hw1 hw2
    hC_sum := by
      have : ∑ i : Fin t, (segWalk ⟨i.1, by omega⟩).length = ∑ i : Fin t, (cSegs i).length :=
        Finset.sum_congr rfl fun i _ => hsw_c_len ⟨i.1, by omega⟩ i.2
      rw [this, hc_sum]
    hD_sum := by
      have : ∑ j : Fin t, (segWalk ⟨t + j.1, by omega⟩).length = ∑ j : Fin t, (dSegs j).length := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj2 : j.1 < t := j.2
        have hnotlt : ¬ (⟨t + j.1, by omega⟩ : Fin (2 * t)).1 < t := by
          change ¬ t + j.1 < t; omega
        rw [hsw_d_len ⟨t + j.1, by omega⟩ hnotlt]
        have hsub : (⟨t + j.1 - t, by omega⟩ : Fin t) = j := Fin.ext (Nat.add_sub_cancel_left t j.1)
        rw [hsub]
      rw [this, hd_sum, hcd_len]
    hGW_conn := by
      rw [hW_img]
      exact hconn.2 Wf (by rw [ht_eq]; exact htk)
  }⟩

-- ============================================================================
-- Section 3: Generic Realized Multigraph, Cycle Lifting, and Farkas Verifier
-- ============================================================================

structure RealizedMG {n : ℕ} (G : SimpleGraph (Fin n)) (nv : ℕ) (edges : List (ℕ × ℕ)) where
  hbd : ∀ e : Fin edges.length, (edges[e.1]'e.2).1 < nv ∧ (edges[e.1]'e.2).2 < nv
  hno_loop : ∀ e : Fin edges.length, (edges[e.1]'e.2).1 ≠ (edges[e.1]'e.2).2
  phi : Fin nv → Fin n
  hphi_inj : Function.Injective phi
  edgeWalk : ∀ e : Fin edges.length,
    G.Walk (phi ⟨(edges[e.1]'e.2).1, (hbd e).1⟩) (phi ⟨(edges[e.1]'e.2).2, (hbd e).2⟩)
  hedge_path : ∀ e, (edgeWalk e).IsPath
  hedge_pos : ∀ e, 1 ≤ (edgeWalk e).length
  hedge_V : ∀ e w, w ∈ (edgeWalk e).support → w ∈ Set.range phi →
    w = phi ⟨(edges[e.1]'e.2).1, (hbd e).1⟩ ∨ w = phi ⟨(edges[e.1]'e.2).2, (hbd e).2⟩
  hedge_disj : ∀ e1 e2 : Fin edges.length, e1 ≠ e2 → ∀ w,
    w ∈ (edgeWalk e1).support → w ∈ (edgeWalk e2).support → w ∈ Set.range phi

def dirEndpoints (edges : List (ℕ × ℕ)) (ed : ℕ × Bool) : ℕ × ℕ :=
  match edges[ed.1]? with
  | some (u, v) => if ed.2 then (v, u) else (u, v)
  | none => (0, 0)

def chainMatches (edges : List (ℕ × ℕ)) : List (ℕ × Bool) → Bool
  | [] => true
  | [_] => true
  | ed1 :: ed2 :: rest =>
    (dirEndpoints edges ed1).2 == (dirEndpoints edges ed2).1 && chainMatches edges (ed2 :: rest)

def isValidCycleNat (edges : List (ℕ × ℕ)) (Z : List (ℕ × Bool)) : Bool :=
  match Z with
  | [] => false
  | [_] => false
  | ed0 :: rest =>
    let lastEd := (ed0 :: rest).getLast (by simp)
    (Z.all fun ed => decide (ed.1 < edges.length)) &&
    chainMatches edges Z &&
    ((dirEndpoints edges lastEd).2 == (dirEndpoints edges ed0).1) &&
    (Z.map Prod.fst).Nodup &&
    (Z.map fun ed => (dirEndpoints edges ed).1).Nodup

def edgeLenNat {n nv : ℕ} {G : SimpleGraph (Fin n)} {edges : List (ℕ × ℕ)}
    (RM : RealizedMG G nv edges) (e : ℕ) : ℕ :=
  if h : e < edges.length then (RM.edgeWalk ⟨e, h⟩).length else 0

lemma oriented_walk_of_lt {n nv : ℕ} {G : SimpleGraph (Fin n)} {edges : List (ℕ × ℕ)}
    (RM : RealizedMG G nv edges) (ed : ℕ × Bool) (hlt : ed.1 < edges.length) :
    ∃ (hu : (dirEndpoints edges ed).1 < nv) (hv : (dirEndpoints edges ed).2 < nv)
      (p : G.Walk (RM.phi ⟨(dirEndpoints edges ed).1, hu⟩) (RM.phi ⟨(dirEndpoints edges ed).2, hv⟩)),
      p.IsPath ∧ p.length = edgeLenNat RM ed.1 ∧
      (∀ w, w ∈ p.support ↔ w ∈ (RM.edgeWalk ⟨ed.1, hlt⟩).support) := by
  have hget : edges[ed.1]? = some (edges[ed.1]'hlt) := List.getElem?_eq_getElem hlt
  have hbd := RM.hbd ⟨ed.1, hlt⟩
  cases hdir : ed.2
  · have hde : dirEndpoints edges ed = edges[ed.1]'hlt := by
      simp [dirEndpoints, hget, hdir]
    refine ⟨hde ▸ hbd.1, hde ▸ hbd.2,
      (RM.edgeWalk ⟨ed.1, hlt⟩).copy (by congr 1; ext; simp [hde]) (by congr 1; ext; simp [hde]),
      ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (RM.hedge_path ⟨ed.1, hlt⟩).support_nodup
    · simp [edgeLenNat, hlt]
    · intro w; simp
  · have hde : dirEndpoints edges ed = ((edges[ed.1]'hlt).2, (edges[ed.1]'hlt).1) := by
      simp [dirEndpoints, hget, hdir]
    refine ⟨hde ▸ hbd.2, hde ▸ hbd.1,
      (RM.edgeWalk ⟨ed.1, hlt⟩).reverse.copy (by congr 1; ext; simp [hde]) (by congr 1; ext; simp [hde]),
      ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (RM.hedge_path ⟨ed.1, hlt⟩).reverse.support_nodup
    · simp [edgeLenNat, hlt]
    · intro w; simp

lemma splice_chain_isPath {n nv : ℕ} {G : SimpleGraph (Fin n)} {edges : List (ℕ × ℕ)}
    (RM : RealizedMG G nv edges) :
    ∀ (L : List (ℕ × Bool)) (u0 v0 : ℕ) (hLne : L ≠ []),
      (dirEndpoints edges (L.head hLne)).1 = u0 →
      (dirEndpoints edges (L.getLast hLne)).2 = v0 →
      (∀ ed ∈ L, ed.1 < edges.length) →
      chainMatches edges L = true →
      (L.map Prod.fst).Nodup →
      ((L.map fun ed => (dirEndpoints edges ed).1) ++ [v0]).Nodup →
      ∃ (hu : u0 < nv) (hv : v0 < nv)
        (P : G.Walk (RM.phi ⟨u0, hu⟩) (RM.phi ⟨v0, hv⟩)),
        P.IsPath ∧
        P.length = (L.map fun ed => edgeLenNat RM ed.1).sum ∧
        (∀ w ∈ P.support, w ∈ Set.range RM.phi →
          ∃ v ∈ (L.map fun ed => (dirEndpoints edges ed).1) ++ [v0],
            ∃ hv' : v < nv, RM.phi ⟨v, hv'⟩ = w) ∧
        (∀ w ∈ P.support, w ∉ Set.range RM.phi →
          ∃ ed ∈ L, ∃ hlt : ed.1 < edges.length, w ∈ (RM.edgeWalk ⟨ed.1, hlt⟩).support) := by
  intro L
  induction L with
  | nil => intro _ _ h; exact False.elim (h rfl)
  | cons ed rest ih =>
    intro u0 v0 _ hhead hlast hall hchain hnd_e hnd_v
    have hed_lt : ed.1 < edges.length := hall ed (List.mem_cons_self ..)
    obtain ⟨hu1, hv1, p1, hp1_path, hp1_len, hp1_sup⟩ := oriented_walk_of_lt RM ed hed_lt
    have hu0_eq : (dirEndpoints edges ed).1 = u0 := hhead
    cases rest with
    | nil =>
      have hv0_eq : (dirEndpoints edges ed).2 = v0 := hlast
      subst hu0_eq; subst hv0_eq
      refine ⟨hu1, hv1, p1, hp1_path, by simp [hp1_len], ?_, ?_⟩
      · intro w hw hwR
        have hw1 := (hp1_sup w).mp hw
        rcases RM.hedge_V ⟨ed.1, hed_lt⟩ w hw1 hwR with h1 | h2
        · have hget : edges[ed.1]? = some (edges[ed.1]'hed_lt) := List.getElem?_eq_getElem hed_lt
          cases hdir : ed.2
          · refine ⟨(dirEndpoints edges ed).1, by simp, hu1, ?_⟩
            simpa [dirEndpoints, hget, hdir] using h1.symm
          · refine ⟨(dirEndpoints edges ed).2, by simp, hv1, ?_⟩
            simpa [dirEndpoints, hget, hdir] using h1.symm
        · have hget : edges[ed.1]? = some (edges[ed.1]'hed_lt) := List.getElem?_eq_getElem hed_lt
          cases hdir : ed.2
          · refine ⟨(dirEndpoints edges ed).2, by simp, hv1, ?_⟩
            simpa [dirEndpoints, hget, hdir] using h2.symm
          · refine ⟨(dirEndpoints edges ed).1, by simp, hu1, ?_⟩
            simpa [dirEndpoints, hget, hdir] using h2.symm
      · intro w hw _
        exact ⟨ed, List.mem_cons_self .., hed_lt, (hp1_sup w).mp hw⟩
    | cons ed2 tail =>
      have hne_r : ed2 :: tail ≠ [] := by simp
      simp only [chainMatches, Bool.and_eq_true, beq_iff_eq] at hchain
      have hlink : (dirEndpoints edges ed).2 = (dirEndpoints edges ed2).1 := hchain.1
      have hnd_e' := List.nodup_cons.mp hnd_e
      have hnd_v' : ((dirEndpoints edges ed).1 ::
          (((ed2 :: tail).map fun e => (dirEndpoints edges e).1) ++ [v0])).Nodup := by
        simpa using hnd_v
      rcases List.nodup_cons.mp hnd_v' with ⟨hv0_not, hnd_vr⟩
      have hlast_r : (dirEndpoints edges ((ed2 :: tail).getLast hne_r)).2 = v0 := by
        simpa [List.getLast_cons hne_r] using hlast
      obtain ⟨hu2, hv2, q, hq_path, hq_len, hq_V, hq_int⟩ :=
        ih (dirEndpoints edges ed2).1 v0 hne_r rfl hlast_r
          (fun e he => hall e (List.mem_cons_of_mem _ he)) hchain.2 hnd_e'.2 hnd_vr
      subst hu0_eq
      let p1' : G.Walk (RM.phi ⟨(dirEndpoints edges ed).1, hu1⟩)
                       (RM.phi ⟨(dirEndpoints edges ed2).1, hu2⟩) :=
        p1.copy rfl (by congr 1; apply Fin.ext; exact hlink)
      have hp1'_path : p1'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]; dsimp only [p1']; rw [SimpleGraph.Walk.support_copy]
        exact hp1_path.support_nodup
      have hp1'_sup : ∀ w, w ∈ p1'.support ↔ w ∈ (RM.edgeWalk ⟨ed.1, hed_lt⟩).support := by
        intro w; dsimp only [p1']; rw [SimpleGraph.Walk.support_copy]; exact hp1_sup w
      have hinter : ∀ w, w ∈ p1'.support → w ∈ q.support →
          w = RM.phi ⟨(dirEndpoints edges ed2).1, hu2⟩ := by
        intro w hw1 hw2
        by_cases hwR : w ∈ Set.range RM.phi
        · obtain ⟨v, hv_mem, hv_lt, hphi_v⟩ := hq_V w hw2 hwR
          have hw1' := (hp1'_sup w).mp hw1
          have hget : edges[ed.1]? = some (edges[ed.1]'hed_lt) := List.getElem?_eq_getElem hed_lt
          have hcases : w = RM.phi ⟨(dirEndpoints edges ed).1, hu1⟩ ∨
                        w = RM.phi ⟨(dirEndpoints edges ed).2, hv1⟩ := by
            rcases RM.hedge_V ⟨ed.1, hed_lt⟩ w hw1' hwR with h1 | h2
            · cases hdir : ed.2
              · left; simpa [dirEndpoints, hget, hdir] using h1
              · right; simpa [dirEndpoints, hget, hdir] using h1
            · cases hdir : ed.2
              · right; simpa [dirEndpoints, hget, hdir] using h2
              · left; simpa [dirEndpoints, hget, hdir] using h2
          rcases hcases with heq1 | heq2
          · exfalso
            have hv_eq := RM.hphi_inj (hphi_v.trans heq1)
            have hv_val : v = (dirEndpoints edges ed).1 := congr_arg Fin.val hv_eq
            exact hv0_not (hv_val ▸ hv_mem)
          · rw [heq2]; congr 1; apply Fin.ext; exact hlink
        · exfalso
          obtain ⟨ed', hed'_mem, hed'_lt, hw_ed'⟩ := hq_int w hw2 hwR
          have he_ne : (⟨ed.1, hed_lt⟩ : Fin edges.length) ≠ ⟨ed'.1, hed'_lt⟩ := by
            intro h
            have h1 : ed.1 = ed'.1 := congr_arg Fin.val h
            exact hnd_e'.1 (h1 ▸ List.mem_map_of_mem hed'_mem)
          exact hwR (RM.hedge_disj _ _ he_ne w ((hp1'_sup w).mp hw1) hw_ed')
      refine ⟨hu1, hv2, p1'.append q,
        isPath_append_of_inter_eq hp1'_path hq_path hinter, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_append]
        have hp1'_len : p1'.length = edgeLenNat RM ed.1 := by
          dsimp only [p1']; rw [SimpleGraph.Walk.length_copy, hp1_len]
        rw [hp1'_len, hq_len]; simp
      · intro w hw hwR
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
        rcases hw with hw1 | hw2t
        · have hw1' := (hp1'_sup w).mp hw1
          have hget : edges[ed.1]? = some (edges[ed.1]'hed_lt) := List.getElem?_eq_getElem hed_lt
          have hcases : w = RM.phi ⟨(dirEndpoints edges ed).1, hu1⟩ ∨
                        w = RM.phi ⟨(dirEndpoints edges ed).2, hv1⟩ := by
            rcases RM.hedge_V ⟨ed.1, hed_lt⟩ w hw1' hwR with h1 | h2
            · cases hdir : ed.2
              · left; simpa [dirEndpoints, hget, hdir] using h1
              · right; simpa [dirEndpoints, hget, hdir] using h1
            · cases hdir : ed.2
              · right; simpa [dirEndpoints, hget, hdir] using h2
              · left; simpa [dirEndpoints, hget, hdir] using h2
          rcases hcases with heq1 | heq2
          · exact ⟨(dirEndpoints edges ed).1, by simp, hu1, heq1.symm⟩
          · refine ⟨(dirEndpoints edges ed2).1, by simp, hu2, ?_⟩
            rw [heq2]; congr 1; apply Fin.ext; exact hlink.symm
        · have hw2 : w ∈ q.support := by
            rw [walk_support_cons_tail q]; exact List.mem_cons_of_mem _ hw2t
          obtain ⟨v, hv_mem, hv_lt, hphi_v⟩ := hq_V w hw2 hwR
          exact ⟨v, List.mem_cons_of_mem _ hv_mem, hv_lt, hphi_v⟩
      · intro w hw hwR
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
        rcases hw with hw1 | hw2t
        · exact ⟨ed, List.mem_cons_self .., hed_lt, (hp1'_sup w).mp hw1⟩
        · have hw2 : w ∈ q.support := by
            rw [walk_support_cons_tail q]; exact List.mem_cons_of_mem _ hw2t
          obtain ⟨ed', hed'_mem, hed'_lt, hw'⟩ := hq_int w hw2 hwR
          exact ⟨ed', List.mem_cons_of_mem _ hed'_mem, hed'_lt, hw'⟩

lemma splice_two_paths_isCycle {V : Type} {G : SimpleGraph V} {u v : V}
    {p1 : G.Walk u v} {p2 : G.Walk v u}
    (hp1 : p1.IsPath) (hp2 : p2.IsPath)
    (huv : u ≠ v) (h3 : 3 ≤ p1.length + p2.length)
    (hinter : ∀ w, w ∈ p1.support → w ∈ p2.support → w = u ∨ w = v) :
    (p1.append p2).IsCycle := by
  classical
  rw [SimpleGraph.Walk.isCycle_def]
  have hne_nil : p1.append p2 ≠ SimpleGraph.Walk.nil := by
    intro h
    have hlen := congr_arg SimpleGraph.Walk.length h
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_nil] at hlen
    omega
  have hdisj_e : ∀ e1 ∈ p1.edges, ∀ e2 ∈ p2.edges, e1 ≠ e2 := by
    intro e1 he1 e2 he2 heq
    subst heq
    induction e1 using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (p1.adj_of_mem_edges he1)
    have ha := hinter a (p1.fst_mem_support_of_mem_edges he1) (p2.fst_mem_support_of_mem_edges he2)
    have hb := hinter b (p1.snd_mem_support_of_mem_edges he1) (p2.snd_mem_support_of_mem_edges he2)
    have hlen1_of : ∀ {x y : V} (q : G.Walk x y), q.IsPath → s(x, y) ∈ q.edges → q.length = 1 := by
      intro x y q hq hmem
      cases q with
      | nil => simp at hmem
      | @cons _ z _ hxz r =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with he | hmr
        · have hzy : z = y := by
            rcases Sym2.eq_iff.mp he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact False.elim (G.ne_of_adj hxz h1)
          subst hzy
          cases r with
          | nil => rfl
          | @cons _ w _ _ r' =>
            exfalso
            have hnd := hq.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 (SimpleGraph.Walk.end_mem_support r')
        · exfalso
          have hx_in : x ∈ r.support := r.fst_mem_support_of_mem_edges hmr
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hx_in
    have hsuv1 : s(u, v) ∈ p1.edges := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact he1
      · rwa [Sym2.eq_swap]
      · exact False.elim (hab rfl)
    have hsuv2 : s(v, u) ∈ p2.edges := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · rwa [Sym2.eq_swap]
      · exact he2
      · exact False.elim (hab rfl)
    have h1 := hlen1_of p1 hp1 hsuv1
    have h2 := hlen1_of p2 hp2 hsuv2
    omega
  have htrail : (p1.append p2).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_append]
    exact List.nodup_append.mpr ⟨(SimpleGraph.Walk.isTrail_def p1).mp hp1.isTrail,
      (SimpleGraph.Walk.isTrail_def p2).mp hp2.isTrail, hdisj_e⟩
  refine ⟨htrail, hne_nil, ?_⟩
  have hsup : (p1.append p2).support.tail = p1.support.tail ++ p2.support.tail := by
    have h1 : (p1.append p2).support = u :: (p1.support.tail ++ p2.support.tail) := by
      rw [SimpleGraph.Walk.support_append]
      conv_lhs => rw [walk_support_cons_tail p1]
      rfl
    rw [walk_support_cons_tail (p1.append p2)] at h1
    exact (List.cons.inj h1).2
  rw [hsup]
  have hnd1 : (u :: p1.support.tail).Nodup := by rw [← walk_support_cons_tail p1]; exact hp1.support_nodup
  have hnd2 : (v :: p2.support.tail).Nodup := by rw [← walk_support_cons_tail p2]; exact hp2.support_nodup
  rcases List.nodup_cons.mp hnd1 with ⟨_, ht1⟩
  rcases List.nodup_cons.mp hnd2 with ⟨_, ht2⟩
  refine List.nodup_append.mpr ⟨ht1, ht2, ?_⟩
  intro w hw1 w' hw2 heq
  subst heq
  have hm1 := mem_support_and_ne_start_of_mem_tail hp1 hw1
  have hm2 := mem_support_and_ne_start_of_mem_tail hp2 hw2
  rcases hinter w hm1.1 hm2.1 with rfl | rfl
  · exact hm1.2.1 rfl
  · exact hm2.2.1 rfl

lemma cycle_sum_le_L {n nv L : ℕ} {G : SimpleGraph (Fin n)} {edges : List (ℕ × ℕ)}
    (RM : RealizedMG G nv edges)
    (hL3 : 3 ≤ L) (hLmax : ∀ (w : Fin n) (γ : G.Walk w w), γ.IsCycle → γ.length ≤ L)
    (Z : List (ℕ × Bool)) (hZ : isValidCycleNat edges Z = true) :
    (Z.map fun ed => edgeLenNat RM ed.1).sum ≤ L := by
  cases Z with
  | nil => simp [isValidCycleNat] at hZ
  | cons ed0 rest =>
    cases rest with
    | nil => simp [isValidCycleNat] at hZ
    | cons ed1 rest2 =>
      simp only [isValidCycleNat, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hZ
      rcases hZ with ⟨⟨⟨⟨hall, hchain⟩, hclose⟩, hnd_e⟩, hnd_v⟩
      cases rest2 with
      | nil =>
        have hlt0 : ed0.1 < edges.length := hall ed0 (by simp)
        have hlt1 : ed1.1 < edges.length := hall ed1 (by simp)
        by_cases hsum3 : 3 ≤ edgeLenNat RM ed0.1 + edgeLenNat RM ed1.1
        · obtain ⟨hu0, hv0, p0, hp0, hp0_len, hp0_sup⟩ := oriented_walk_of_lt RM ed0 hlt0
          obtain ⟨hu1, hv1, p1, hp1, hp1_len, hp1_sup⟩ := oriented_walk_of_lt RM ed1 hlt1
          simp only [chainMatches, Bool.and_eq_true, beq_iff_eq] at hchain
          simp only [List.getLast_cons_cons, List.getLast_singleton] at hclose
          have h01 : (dirEndpoints edges ed0).2 = (dirEndpoints edges ed1).1 := hchain.1
          have h10 : (dirEndpoints edges ed1).2 = (dirEndpoints edges ed0).1 := hclose
          let p1' : G.Walk (RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩)
                           (RM.phi ⟨(dirEndpoints edges ed0).1, hu0⟩) :=
            p1.copy (by congr 1; apply Fin.ext; exact h01.symm) (by congr 1; apply Fin.ext; exact h10)
          have hp1' : p1'.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]; dsimp only [p1']; rw [SimpleGraph.Walk.support_copy]
            exact hp1.support_nodup
          have hne_uv : RM.phi ⟨(dirEndpoints edges ed0).1, hu0⟩ ≠
                        RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩ := by
            intro h
            have h1 := RM.hphi_inj h
            have h2 := congr_arg Fin.val h1
            have hget : edges[ed0.1]? = some (edges[ed0.1]'hlt0) := List.getElem?_eq_getElem hlt0
            have hnl := RM.hno_loop ⟨ed0.1, hlt0⟩
            cases hd0 : ed0.2 <;> simp [dirEndpoints, hget, hd0] at h2
            · exact hnl h2
            · exact hnl h2.symm
          have hne_e : (⟨ed0.1, hlt0⟩ : Fin edges.length) ≠ ⟨ed1.1, hlt1⟩ := by
            intro h
            have h1 : ed0.1 = ed1.1 := congr_arg Fin.val h
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd_e
            exact hnd_e.1 h1
          have hinter : ∀ w, w ∈ p0.support → w ∈ p1'.support →
              w = RM.phi ⟨(dirEndpoints edges ed0).1, hu0⟩ ∨
              w = RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩ := by
            intro w hw0 hw1
            have hw0' := (hp0_sup w).mp hw0
            have hw1' : w ∈ (RM.edgeWalk ⟨ed1.1, hlt1⟩).support := by
              rw [← hp1_sup]; dsimp only [p1'] at hw1; rwa [SimpleGraph.Walk.support_copy] at hw1
            have hwR := RM.hedge_disj _ _ hne_e w hw0' hw1'
            have hget : edges[ed0.1]? = some (edges[ed0.1]'hlt0) := List.getElem?_eq_getElem hlt0
            rcases RM.hedge_V ⟨ed0.1, hlt0⟩ w hw0' hwR with h1 | h2
            · cases hd0 : ed0.2
              · left; simpa [dirEndpoints, hget, hd0] using h1
              · right; simpa [dirEndpoints, hget, hd0] using h1
            · cases hd0 : ed0.2
              · right; simpa [dirEndpoints, hget, hd0] using h2
              · left; simpa [dirEndpoints, hget, hd0] using h2
          have hcyc : (p0.append p1').IsCycle :=
            splice_two_paths_isCycle hp0 hp1' hne_uv (by simp [p1', hp0_len, hp1_len]; omega) hinter
          have hle := hLmax _ (p0.append p1') hcyc
          simp only [SimpleGraph.Walk.length_append, p1', SimpleGraph.Walk.length_copy,
            hp0_len, hp1_len] at hle
          simpa using hle
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
      | cons ed2 rest3 =>
        have hlt0 : ed0.1 < edges.length := hall ed0 (by simp)
        have hlt1 : ed1.1 < edges.length := hall ed1 (by simp)
        have hne3 : ed2 :: rest3 ≠ [] := by simp
        obtain ⟨hu0, hv0, p0, hp0, hp0_len, hp0_sup⟩ := oriented_walk_of_lt RM ed0 hlt0
        obtain ⟨hu1, hv1, p1, hp1, hp1_len, hp1_sup⟩ := oriented_walk_of_lt RM ed1 hlt1
        simp only [chainMatches, Bool.and_eq_true, beq_iff_eq] at hchain
        have h01 : (dirEndpoints edges ed0).2 = (dirEndpoints edges ed1).1 := hchain.1
        have h12 : (dirEndpoints edges ed1).2 = (dirEndpoints edges ed2).1 := hchain.2.1
        have hchain3 : chainMatches edges (ed2 :: rest3) = true := hchain.2.2
        have hclose3 : (dirEndpoints edges ((ed2 :: rest3).getLast hne3)).2 =
            (dirEndpoints edges ed0).1 := by
          simpa [List.getLast_cons hne3] using hclose
        have hnd_e_split : ed0.1 ≠ ed1.1 ∧
            ed0.1 ∉ (ed2 :: rest3).map Prod.fst ∧
            ed1.1 ∉ (ed2 :: rest3).map Prod.fst ∧
            ((ed2 :: rest3).map Prod.fst).Nodup := by
          rw [List.map_cons, List.nodup_cons, List.map_cons, List.mem_cons, not_or,
            List.nodup_cons] at hnd_e
          exact ⟨hnd_e.1.1, hnd_e.1.2, hnd_e.2.1, hnd_e.2.2⟩
        have hnd_v_split : (dirEndpoints edges ed0).1 ≠ (dirEndpoints edges ed1).1 ∧
            (dirEndpoints edges ed0).1 ∉ (ed2 :: rest3).map (fun e => (dirEndpoints edges e).1) ∧
            (dirEndpoints edges ed1).1 ∉ (ed2 :: rest3).map (fun e => (dirEndpoints edges e).1) ∧
            ((ed2 :: rest3).map (fun e => (dirEndpoints edges e).1)).Nodup := by
          rw [List.map_cons, List.nodup_cons, List.map_cons, List.mem_cons, not_or,
            List.nodup_cons] at hnd_v
          exact ⟨hnd_v.1.1, hnd_v.1.2, hnd_v.2.1, hnd_v.2.2⟩
        have hnd_v3 : (((ed2 :: rest3).map fun e => (dirEndpoints edges e).1) ++
            [(dirEndpoints edges ed0).1]).Nodup := by
          refine List.nodup_append.mpr ⟨hnd_v_split.2.2.2, List.nodup_singleton _, ?_⟩
          intro x hx y hy heq
          rw [List.mem_singleton] at hy; subst hy; subst heq
          exact hnd_v_split.2.1 hx
        obtain ⟨hu3, hv3, p3, hp3, hp3_len, hp3_V, hp3_int⟩ :=
          splice_chain_isPath RM (ed2 :: rest3) (dirEndpoints edges ed2).1 (dirEndpoints edges ed0).1
            hne3 rfl hclose3
            (fun e he => hall e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
            hchain3 hnd_e_split.2.2.2 hnd_v3
        let p1' : G.Walk (RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩)
                         (RM.phi ⟨(dirEndpoints edges ed2).1, hu3⟩) :=
          p1.copy (by congr 1; apply Fin.ext; exact h01.symm) (by congr 1; apply Fin.ext; exact h12)
        have hp1' : p1'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; dsimp only [p1']; rw [SimpleGraph.Walk.support_copy]
          exact hp1.support_nodup
        have hedge_end : ∀ (ed : ℕ × Bool) (hlt : ed.1 < edges.length)
            (hu : (dirEndpoints edges ed).1 < nv) (hv : (dirEndpoints edges ed).2 < nv)
            (w : Fin n), w ∈ (RM.edgeWalk ⟨ed.1, hlt⟩).support → w ∈ Set.range RM.phi →
            w = RM.phi ⟨(dirEndpoints edges ed).1, hu⟩ ∨ w = RM.phi ⟨(dirEndpoints edges ed).2, hv⟩ := by
          intro ed hlt hu hv w hw hwR
          have hget : edges[ed.1]? = some (edges[ed.1]'hlt) := List.getElem?_eq_getElem hlt
          rcases RM.hedge_V ⟨ed.1, hlt⟩ w hw hwR with h1 | h2
          · cases hdir : ed.2
            · left; simpa [dirEndpoints, hget, hdir] using h1
            · right; simpa [dirEndpoints, hget, hdir] using h1
          · cases hdir : ed.2
            · right; simpa [dirEndpoints, hget, hdir] using h2
            · left; simpa [dirEndpoints, hget, hdir] using h2
        have h01_ne : RM.phi ⟨(dirEndpoints edges ed0).1, hu0⟩ ≠
                      RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩ := by
          intro h
          have hval : (dirEndpoints edges ed0).1 = (dirEndpoints edges ed0).2 :=
            congr_arg Fin.val (RM.hphi_inj h)
          rw [h01] at hval
          exact hnd_v_split.1 hval
        have h12_inter : ∀ w, w ∈ p0.support → w ∈ p1'.support →
            w = RM.phi ⟨(dirEndpoints edges ed0).2, hv0⟩ := by
          intro w hw0 hw1
          have hw0' := (hp0_sup w).mp hw0
          have hw1' : w ∈ (RM.edgeWalk ⟨ed1.1, hlt1⟩).support := by
            rw [← hp1_sup]; dsimp only [p1'] at hw1; rwa [SimpleGraph.Walk.support_copy] at hw1
          have hne_e : (⟨ed0.1, hlt0⟩ : Fin edges.length) ≠ ⟨ed1.1, hlt1⟩ := by
            intro h; exact hnd_e_split.1 (congr_arg Fin.val h)
          have hwR := RM.hedge_disj _ _ hne_e w hw0' hw1'
          rcases hedge_end ed0 hlt0 hu0 hv0 w hw0' hwR with h0a | h0b
          · rcases hedge_end ed1 hlt1 hu1 hv1 w hw1' hwR with h1a | h1b
            · exfalso
              have := congr_arg Fin.val (RM.hphi_inj (h0a.symm.trans h1a))
              exact hnd_v_split.1 this
            · exfalso
              have hval : (dirEndpoints edges ed0).1 = (dirEndpoints edges ed2).1 := by
                rw [← h12]; exact congr_arg Fin.val (RM.hphi_inj (h0a.symm.trans h1b))
              exact hnd_v_split.2.1 (hval ▸ List.mem_cons_self ..)
          · exact h0b
        have h23_inter : ∀ w, w ∈ p1'.support → w ∈ p3.support →
            w = RM.phi ⟨(dirEndpoints edges ed2).1, hu3⟩ := by
          intro w hw1 hw3
          have hw1' : w ∈ (RM.edgeWalk ⟨ed1.1, hlt1⟩).support := by
            rw [← hp1_sup]; dsimp only [p1'] at hw1; rwa [SimpleGraph.Walk.support_copy] at hw1
          by_cases hwR : w ∈ Set.range RM.phi
          · obtain ⟨v, hv_mem, hv_lt, hphi_v⟩ := hp3_V w hw3 hwR
            rcases hedge_end ed1 hlt1 hu1 hv1 w hw1' hwR with h1a | h1b
            · exfalso
              have hv_eq : v = (dirEndpoints edges ed1).1 :=
                congr_arg Fin.val (RM.hphi_inj (hphi_v.trans h1a))
              rw [List.mem_append, List.mem_singleton] at hv_mem
              rcases hv_mem with hv_in | hv_eq0
              · exact hnd_v_split.2.2.1 (hv_eq ▸ hv_in)
              · exact hnd_v_split.1 (hv_eq0.symm.trans hv_eq)
            · rw [h1b]; congr 1; apply Fin.ext; exact h12
          · exfalso
            obtain ⟨ed', hed'_mem, hed'_lt, hwed'⟩ := hp3_int w hw3 hwR
            have hne_e : (⟨ed1.1, hlt1⟩ : Fin edges.length) ≠ ⟨ed'.1, hed'_lt⟩ := by
              intro h
              have hv : ed1.1 = ed'.1 := congr_arg Fin.val h
              exact hnd_e_split.2.2.1 (hv ▸ List.mem_map_of_mem hed'_mem)
            exact hwR (RM.hedge_disj _ _ hne_e w hw1' hwed')
        have h13_inter : ∀ w, w ∈ p0.support → w ∈ p3.support →
            w = RM.phi ⟨(dirEndpoints edges ed0).1, hu0⟩ := by
          intro w hw0 hw3
          have hw0' := (hp0_sup w).mp hw0
          by_cases hwR : w ∈ Set.range RM.phi
          · obtain ⟨v, hv_mem, hv_lt, hphi_v⟩ := hp3_V w hw3 hwR
            rcases hedge_end ed0 hlt0 hu0 hv0 w hw0' hwR with h0a | h0b
            · exact h0a
            · exfalso
              have hv_eq : v = (dirEndpoints edges ed1).1 := by
                rw [← h01]; exact congr_arg Fin.val (RM.hphi_inj (hphi_v.trans h0b))
              rw [List.mem_append, List.mem_singleton] at hv_mem
              rcases hv_mem with hv_in | hv_eq0
              · exact hnd_v_split.2.2.1 (hv_eq ▸ hv_in)
              · exact hnd_v_split.1 (hv_eq0.symm.trans hv_eq)
          · exfalso
            obtain ⟨ed', hed'_mem, hed'_lt, hwed'⟩ := hp3_int w hw3 hwR
            have hne_e : (⟨ed0.1, hlt0⟩ : Fin edges.length) ≠ ⟨ed'.1, hed'_lt⟩ := by
              intro h
              have hv : ed0.1 = ed'.1 := congr_arg Fin.val h
              exact hnd_e_split.2.1 (hv ▸ List.mem_map_of_mem hed'_mem)
            exact hwR (RM.hedge_disj _ _ hne_e w hw0' hwed')
        have hcyc : ((p0.append p1').append p3).IsCycle :=
          splice_three_paths_isCycle hp0 hp1' hp3 h01_ne h12_inter h23_inter h13_inter
        have hle := hLmax _ ((p0.append p1').append p3) hcyc
        have hp1'_len : p1'.length = edgeLenNat RM ed1.1 := by
          dsimp only [p1']; rw [SimpleGraph.Walk.length_copy, hp1_len]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
          hp0_len, hp1'_len, hp3_len] at hle
        simp only [List.map_cons, List.sum_cons] at hle ⊢
        omega

-- ============================================================================
-- Section 4: Pure-Int Computable Farkas Certificate Verifier & Soundness
-- ============================================================================

structure FarkasCert where
  alpha : Int
  terms : List (Nat × List (Nat × Bool))
  deriving DecidableEq, Repr

def edgeCoeffInCert (cEdges dEdges : List Nat) (cert : FarkasCert) (e : Nat) : Int :=
  let wTot : Int := (cert.terms.map fun t => (t.1 : Int)).sum
  let cycPart : Int := (cert.terms.map fun t => (t.1 : Int) * (t.2.countP fun ed => ed.1 == e : Int)).sum
  let cPart : Int := if e ∈ cEdges then wTot + cert.alpha else 0
  let dPart : Int := if e ∈ dEdges then cert.alpha else 0
  cycPart - cPart + dPart

def checkFarkas (edges : List (Nat × Nat)) (cEdges dEdges shortEdges longEdges : List Nat)
    (cert : FarkasCert) : Bool :=
  (cert.terms.all fun t => decide (0 < t.1) && isValidCycleNat edges t.2) &&
  cEdges.Nodup && dEdges.Nodup &&
  (cEdges.all fun e => decide (e < edges.length)) &&
  (dEdges.all fun e => decide (e < edges.length)) &&
  let idxs := List.range edges.length
  (idxs.all fun e => decide (e ∈ shortEdges) || decide (0 ≤ edgeCoeffInCert cEdges dEdges cert e)) &&
  decide (0 < (idxs.map fun e =>
    edgeCoeffInCert cEdges dEdges cert e * (if e ∈ longEdges then 2 else 1)).sum)

lemma sum_single_nodup (xs : List Nat) (a : Nat) (val : Nat → Int)
    (hnd : xs.Nodup) (hmem : a ∈ xs) :
    (xs.map fun e => if a == e then val e else 0).sum = val a := by
  induction xs with
  | nil => simp at hmem
  | cons x xt ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hxt_nd⟩
    rw [List.mem_cons] at hmem
    simp only [List.map_cons, List.sum_cons]
    rcases hmem with rfl | hmem'
    · have hzero : (xt.map fun e => if a == e then val e else 0).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
        have hne : a ≠ e := fun h => hx_not (h ▸ he)
        have hbeq : (a == e) = false := beq_false_of_ne hne
        simp [hbeq]
      simp only [beq_self_eq_true, ite_true, hzero, add_zero]
    · have hne : a ≠ x := fun h => hx_not (h ▸ hmem')
      have hbeq : (a == x) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ite_false, zero_add, ih hxt_nd hmem']

lemma sum_countP_mul {α : Type} (l : List α) (f : α → Nat) (val : Nat → Int) (m : Nat)
    (hlt : ∀ a ∈ l, f a < m) :
    ((List.range m).map fun e => (l.countP (fun a => f a == e) : Int) * val e).sum =
    (l.map fun a => val (f a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hlt_a : f a < m := hlt a (List.mem_cons_self ..)
    have hlt_r : ∀ b ∈ rest, f b < m := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
    have hsplit : ∀ e, ((a :: rest).countP (fun x => f x == e) : Int) * val e =
        (if f a == e then val e else 0) + (rest.countP (fun x => f x == e) : Int) * val e := by
      intro e
      rw [List.countP_cons]
      by_cases h : (f a == e) = true
      · simp only [h, ite_true, Nat.cast_add, Nat.cast_one]; ring
      · simp [h]
    have hmap_add : ∀ (xs : List Nat) (g1 g2 : Nat → Int),
        (xs.map fun e => g1 e + g2 e).sum = (xs.map g1).sum + (xs.map g2).sum := by
      intro xs g1 g2
      induction xs with
      | nil => simp
      | cons x xt iht => simp [iht]; ring
    simp_rw [hsplit]
    rw [hmap_add, ih hlt_r, sum_single_nodup (List.range m) (f a) val List.nodup_range (List.mem_range.mpr hlt_a)]
    simp

lemma sum_mem_filter_range (xs : List Nat) (val : Nat → Int) (m : Nat)
    (hnd : xs.Nodup) (hlt : ∀ e ∈ xs, e < m) :
    ((List.range m).map fun e => (if e ∈ xs then val e else 0)).sum = (xs.map val).sum := by
  have h1 := sum_countP_mul xs id val m hlt
  have h2 : ∀ e, (if e ∈ xs then val e else 0) = (xs.countP (fun a => a == e) : Int) * val e := by
    intro e
    have hcnt : xs.countP (fun a => a == e) = if e ∈ xs then 1 else 0 := by
      clear h1 hlt
      induction xs with
      | nil => simp
      | cons x xt iht =>
        rcases List.nodup_cons.mp hnd with ⟨hx_not, hxt_nd⟩
        rw [List.countP_cons, iht hxt_nd]
        by_cases hxe : x = e
        · subst hxe
          simp [hx_not]
        · have hbeq : (x == e) = false := beq_false_of_ne hxe
          have hmem : (e ∈ x :: xt) ↔ (e ∈ xt) := by simp [Ne.symm hxe]
          simp [hbeq, hmem]
    rw [hcnt]
    split_ifs <;> simp
  simp_rw [h2]
  exact h1

lemma farkas_unsat {n nv L : ℕ} {G : SimpleGraph (Fin n)} {edges : List (ℕ × ℕ)}
    (RM : RealizedMG G nv edges)
    (hL3 : 3 ≤ L) (hLmax : ∀ (w : Fin n) (γ : G.Walk w w), γ.IsCycle → γ.length ≤ L)
    (cEdges dEdges shortEdges longEdges : List Nat)
    (hC : (cEdges.map fun e => (edgeLenNat RM e : Int)).sum = (L : Int))
    (hD : (dEdges.map fun e => (edgeLenNat RM e : Int)).sum = (L : Int))
    (hshort : ∀ e ∈ shortEdges, e < edges.length → edgeLenNat RM e = 1)
    (hlong : ∀ e ∈ longEdges, e < edges.length → 2 ≤ edgeLenNat RM e)
    (cert : FarkasCert)
    (hcheck : checkFarkas edges cEdges dEdges shortEdges longEdges cert = true) :
    False := by
  simp only [checkFarkas, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hterms, hc_nd⟩, hd_nd⟩, hc_lt⟩, hd_lt⟩, ⟨hcoeff_ok, hlb_pos⟩⟩ := hcheck
  let val : Nat → Int := fun e => (edgeLenNat RM e : Int)
  let m := edges.length
  let wTot : Int := (cert.terms.map fun t => (t.1 : Int)).sum
  have hupper : ((List.range m).map fun e => edgeCoeffInCert cEdges dEdges cert e * val e).sum ≤ 0 := by
    have hmap_add : ∀ (xs : List Nat) (g1 g2 : Nat → Int),
        (xs.map fun e => g1 e + g2 e).sum = (xs.map g1).sum + (xs.map g2).sum := by
      intro xs g1 g2; induction xs with | nil => simp | cons x xt iht => simp [iht]; ring
    have hmap_sub : ∀ (xs : List Nat) (g1 g2 : Nat → Int),
        (xs.map fun e => g1 e - g2 e).sum = (xs.map g1).sum - (xs.map g2).sum := by
      intro xs g1 g2; induction xs with | nil => simp | cons x xt iht => simp [iht]; ring
    have hexpand : ∀ e, edgeCoeffInCert cEdges dEdges cert e * val e =
        ((cert.terms.map fun t => (t.1 : Int) * (t.2.countP fun ed => ed.1 == e : Int)).sum * val e -
         (if e ∈ cEdges then (wTot + cert.alpha) * val e else 0)) +
         (if e ∈ dEdges then cert.alpha * val e else 0) := by
      intro e
      unfold edgeCoeffInCert
      split_ifs <;> ring
    simp_rw [hexpand]
    rw [hmap_add, hmap_sub]
    have hC_term : ((List.range m).map fun e => if e ∈ cEdges then (wTot + cert.alpha) * val e else 0).sum =
        (wTot + cert.alpha) * (L : Int) := by
      rw [sum_mem_filter_range cEdges (fun e => (wTot + cert.alpha) * val e) m hc_nd hc_lt]
      have hpull : ∀ (xs : List Nat) (k : Int), (xs.map fun e => k * val e).sum = k * (xs.map val).sum := by
        intro xs k; induction xs with | nil => simp | cons x xt iht => simp [iht]; ring
      rw [hpull, hC]
    have hD_term : ((List.range m).map fun e => if e ∈ dEdges then cert.alpha * val e else 0).sum =
        cert.alpha * (L : Int) := by
      rw [sum_mem_filter_range dEdges (fun e => cert.alpha * val e) m hd_nd hd_lt]
      have hpull : ∀ (xs : List Nat) (k : Int), (xs.map fun e => k * val e).sum = k * (xs.map val).sum := by
        intro xs k; induction xs with | nil => simp | cons x xt iht => simp [iht]; ring
      rw [hpull, hD]
    rw [hC_term, hD_term]
    have hcyc_le : ((List.range m).map fun e =>
        (cert.terms.map fun t => (t.1 : Int) * (t.2.countP fun ed => ed.1 == e : Int)).sum * val e).sum ≤
        wTot * (L : Int) := by
      have hswap : ∀ (ts : List (Nat × List (Nat × Bool))),
          (∀ t ∈ ts, 0 < t.1 ∧ isValidCycleNat edges t.2 = true) →
          ((List.range m).map fun e =>
            (ts.map fun t => (t.1 : Int) * (t.2.countP fun ed => ed.1 == e : Int)).sum * val e).sum ≤
          (ts.map fun t => (t.1 : Int)).sum * (L : Int) := by
        intro ts hts
        induction ts with
        | nil => simp
        | cons t rest iht =>
          have ht_ok := hts t (List.mem_cons_self ..)
          have hrest_ok := fun x hx => hts x (List.mem_cons_of_mem _ hx)
          have h1 : ∀ e, ((t :: rest).map fun x => (x.1 : Int) * (x.2.countP fun ed => ed.1 == e : Int)).sum * val e =
              (t.1 : Int) * ((t.2.countP fun ed => ed.1 == e : Int) * val e) +
              (rest.map fun x => (x.1 : Int) * (x.2.countP fun ed => ed.1 == e : Int)).sum * val e := by
            intro e; simp [add_mul, mul_assoc]
          simp_rw [h1]
          rw [hmap_add]
          have hpull : ∀ (xs : List Nat) (k : Int) (g : Nat → Int),
              (xs.map fun e => k * g e).sum = k * (xs.map g).sum := by
            intro xs k g; induction xs with | nil => simp | cons x xt ihx => simp [ihx]; ring
          rw [hpull]
          have ht_lt : ∀ ed ∈ t.2, ed.1 < m := by
            intro ed hed
            cases hZ : t.2 with
            | nil => rw [hZ] at ht_ok; simp [isValidCycleNat] at ht_ok
            | cons e0 r0 =>
              cases r0 with
              | nil => rw [hZ] at ht_ok; simp [isValidCycleNat] at ht_ok
              | cons e1 r1 =>
                rw [hZ] at ht_ok hed
                simp only [isValidCycleNat, Bool.and_eq_true, List.all_eq_true,
                  decide_eq_true_eq] at ht_ok
                exact ht_ok.2.1.1.1.1 ed hed
          rw [sum_countP_mul t.2 Prod.fst val m ht_lt]
          have hcle := cycle_sum_le_L RM hL3 hLmax t.2 ht_ok.2
          have hcle_int : (t.2.map fun ed => val ed.1).sum ≤ (L : Int) := by
            have : (t.2.map fun ed => val ed.1).sum = ((t.2.map fun ed => edgeLenNat RM ed.1).sum : Int) := by
              induction t.2 with | nil => simp | cons x xs ihx => simp [val, ihx]
            rw [this]; exact Int.ofNat_le.mpr hcle
          have ht_nonneg : (0 : Int) ≤ (t.1 : Int) := Int.natCast_nonneg t.1
          have hmul_le : (t.1 : Int) * (t.2.map fun ed => val ed.1).sum ≤ (t.1 : Int) * (L : Int) :=
            Int.mul_le_mul_of_nonneg_left hcle_int ht_nonneg
          have hrest_le := iht hrest_ok
          simp only [List.map_cons, List.sum_cons, add_mul]
          linarith
      exact hswap cert.terms hterms
    linarith
  have hlower : ((List.range m).map fun e =>
      edgeCoeffInCert cEdges dEdges cert e * (if e ∈ longEdges then 2 else 1)).sum ≤
      ((List.range m).map fun e => edgeCoeffInCert cEdges dEdges cert e * val e).sum := by
    have hpt : ∀ e ∈ List.range m,
        edgeCoeffInCert cEdges dEdges cert e * (if e ∈ longEdges then 2 else 1) ≤
        edgeCoeffInCert cEdges dEdges cert e * val e := by
      intro e he
      have helt : e < edges.length := List.mem_range.mp he
      have hval_ge1 : (1 : Int) ≤ val e := by
        dsimp [val, edgeLenNat]; rw [dif_pos helt]
        exact Int.ofNat_le.mpr (RM.hedge_pos ⟨e, helt⟩)
      by_cases hsh : e ∈ shortEdges
      · have hval1 : val e = 1 := by
          dsimp [val]; exact_mod_cast hshort e hsh helt
        by_cases hlg : e ∈ longEdges
        · exfalso
          have hval2 := hlong e hlg helt
          have h1 := hshort e hsh helt
          omega
        · simp [hlg, hval1]
      · have hcn : 0 ≤ edgeCoeffInCert cEdges dEdges cert e :=
          (hcoeff_ok e he).resolve_left hsh
        split_ifs with hlg
        · have hval2 : (2 : Int) ≤ val e := by
            dsimp [val]; exact_mod_cast hlong e hlg helt
          exact Int.mul_le_mul_of_nonneg_left hval2 hcn
        · exact Int.mul_le_mul_of_nonneg_left hval_ge1 hcn
    clear hupper hlb_pos hterms hc_nd hd_nd hc_lt hd_lt hcoeff_ok hC hD hshort hlong
    generalize List.range m = l at hpt ⊢
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := hpt x (List.mem_cons_self ..)
      have hxs := ih (fun e he => hpt e (List.mem_cons_of_mem _ he))
      linarith
  linarith

end SmithProof
namespace SmithProof

open OMA.R_smith_longest_cycles_conjecture_R1
open OMA.S_smith_longest_cycles_conjecture

-- ============================================================================
-- Section 5: Segment Interiors, Long Segments, Bridges, and Cut Connectivity
-- ============================================================================

def SegConfig.WFinset {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) : Finset (Fin n) :=
  Finset.univ.image cfg.W

def SegConfig.segInter {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) : Finset (Fin n) :=
  (cfg.segWalk s).support.toFinset.filter (fun w => w ∉ cfg.WFinset)

def SegConfig.allVerts {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) : Finset (Fin n) :=
  Finset.univ.biUnion fun s : Fin (2 * t) => (cfg.segWalk s).support.toFinset

def SegConfig.IsLong {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) : Prop :=
  2 ≤ (cfg.segWalk s).length

lemma SegConfig.mem_WFinset_iff {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (w : Fin n) : w ∈ cfg.WFinset ↔ w ∈ Set.range cfg.W := by
  simp [SegConfig.WFinset]

lemma SegConfig.segInter_card {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) :
    (cfg.segInter s).card + 1 = (cfg.segWalk s).length := by
  let S := (cfg.segWalk s).support.toFinset
  have hScard : S.card = (cfg.segWalk s).length + 1 := by
    rw [List.toFinset_card_of_nodup (cfg.hseg_path s).support_nodup, (cfg.segWalk s).length_support]
  let a := cfg.W (segStartOf t cfg.pi s)
  let b := cfg.W (segEndOf t cfg.ht cfg.pi s)
  have hab : a ≠ b := fun h => segStartOf_ne_segEndOf cfg.ht cfg.pi s (cfg.hW_inj h)
  have hfilt : S.filter (fun w => w ∈ cfg.WFinset) = {a, b} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S, List.mem_toFinset]
    constructor
    · rintro ⟨hws, hwW⟩
      exact cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW)
    · rintro (rfl | rfl)
      · exact ⟨(cfg.segWalk s).start_mem_support, (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩⟩
      · exact ⟨(cfg.segWalk s).end_mem_support, (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ∈ cfg.WFinset)
  rw [hfilt, Finset.card_pair hab, hScard] at hpart
  have hpos := cfg.hseg_pos s
  change 2 + (cfg.segInter s).card = (cfg.segWalk s).length + 1 at hpart
  omega

lemma SegConfig.segInter_nonempty_iff {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) :
    (cfg.segInter s).Nonempty ↔ cfg.IsLong s := by
  rw [← Finset.card_pos]
  have hc := cfg.segInter_card s
  unfold SegConfig.IsLong
  omega

lemma SegConfig.segInter_disj {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {s1 s2 : Fin (2 * t)} (hne : s1 ≠ s2) :
    Disjoint (cfg.segInter s1) (cfg.segInter s2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [SegConfig.segInter, Finset.mem_filter, List.mem_toFinset] at hw1 hw2
  exact hw1.2 ((cfg.mem_WFinset_iff w).mpr (cfg.hseg_disj s1 s2 hne w hw1.1 hw2.1))

lemma SegConfig.hasLongC {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    ∃ i : Fin t, cfg.IsLong ⟨i.1, by omega⟩ := by
  by_contra hall
  push Not at hall
  have hle : ∑ i : Fin t, (cfg.segWalk ⟨i.1, by omega⟩).length ≤ ∑ _ : Fin t, 1 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hall i
    unfold SegConfig.IsLong at hi
    omega
  rw [cfg.hC_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  have := cfg.htL
  omega

lemma SegConfig.hasLongD {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    ∃ j : Fin t, cfg.IsLong ⟨t + j.1, by omega⟩ := by
  by_contra hall
  push Not at hall
  have hle : ∑ j : Fin t, (cfg.segWalk ⟨t + j.1, by omega⟩).length ≤ ∑ _ : Fin t, 1 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hall j
    unfold SegConfig.IsLong at hj
    omega
  rw [cfg.hD_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  have := cfg.htL
  omega

def SegConfig.HasBridge {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s1 s2 : Fin (2 * t)) : Prop :=
  s1 ≠ s2 ∧ ∃ (a b : Fin n) (P : G.Walk a b),
    a ∈ cfg.segInter s1 ∧ b ∈ cfg.segInter s2 ∧ P.IsPath ∧ 1 ≤ P.length ∧
    ∀ w ∈ P.support, w ∈ cfg.allVerts → w = a ∨ w = b

lemma SegConfig.HasBridge.symm {n t L : ℕ} {G : SimpleGraph (Fin n)} {cfg : SegConfig G t L}
    {s1 s2 : Fin (2 * t)} (h : cfg.HasBridge s1 s2) : cfg.HasBridge s2 s1 := by
  rcases h with ⟨hne, a, b, P, ha, hb, hP, hlen, hAV⟩
  refine ⟨hne.symm, b, a, P.reverse, hb, ha, hP.reverse, by simpa using hlen, ?_⟩
  intro w hw hwA
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
  exact (hAV w hw hwA).symm

lemma SegConfig.HasBridge.long_left {n t L : ℕ} {G : SimpleGraph (Fin n)} {cfg : SegConfig G t L}
    {s1 s2 : Fin (2 * t)} (h : cfg.HasBridge s1 s2) : cfg.IsLong s1 := by
  rcases h with ⟨_, a, _, _, ha, _⟩
  exact (cfg.segInter_nonempty_iff s1).mp ⟨a, ha⟩

lemma SegConfig.HasBridge.long_right {n t L : ℕ} {G : SimpleGraph (Fin n)} {cfg : SegConfig G t L}
    {s1 s2 : Fin (2 * t)} (h : cfg.HasBridge s1 s2) : cfg.IsLong s2 :=
  h.symm.long_left

lemma SegConfig.bridge_cut {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (A : Finset (Fin (2 * t)))
    (hA : ∃ s ∈ A, cfg.IsLong s) (hB : ∃ s ∉ A, cfg.IsLong s) :
    ∃ s1 ∈ A, ∃ s2 ∉ A, cfg.HasBridge s1 s2 := by
  classical
  let U : Finset (Fin n) := A.biUnion cfg.segInter
  let T : Finset (Fin n) := Aᶜ.biUnion cfg.segInter
  have hUne : U.Nonempty := by
    rcases hA with ⟨s, hsA, hsl⟩
    obtain ⟨a, ha⟩ := (cfg.segInter_nonempty_iff s).mpr hsl
    exact ⟨a, Finset.mem_biUnion.mpr ⟨s, hsA, ha⟩⟩
  have hTne : T.Nonempty := by
    rcases hB with ⟨s, hsB, hsl⟩
    obtain ⟨b, hb⟩ := (cfg.segInter_nonempty_iff s).mpr hsl
    exact ⟨b, Finset.mem_biUnion.mpr ⟨s, Finset.mem_compl.mpr hsB, hb⟩⟩
  have hUT : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro w hwU hwT
    rcases Finset.mem_biUnion.mp hwU with ⟨s1, hs1A, hw1⟩
    rcases Finset.mem_biUnion.mp hwT with ⟨s2, hs2B, hw2⟩
    have hne : s1 ≠ s2 := fun h => (Finset.mem_compl.mp hs2B) (h ▸ hs1A)
    exact Finset.disjoint_left.mp (cfg.segInter_disj hne) hw1 hw2
  have hUW : ∀ w ∈ U, w ∉ cfg.WFinset := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨_, _, hw1⟩
    exact (Finset.mem_filter.mp hw1).2
  have hTW : ∀ w ∈ T, w ∉ cfg.WFinset := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨_, _, hw1⟩
    exact (Finset.mem_filter.mp hw1).2
  have hex : ∃ m : ℕ, ∃ a ∈ U, ∃ b ∈ T, ∃ P : G.Walk a b,
      P.IsPath ∧ P.length = m ∧ ∀ w ∈ P.support, w ∉ cfg.WFinset := by
    obtain ⟨u0, hu0⟩ := hUne
    obtain ⟨t0, ht0⟩ := hTne
    obtain ⟨p_ind⟩ := cfg.hGW_conn ⟨u0, hUW u0 hu0⟩ ⟨t0, hTW t0 ht0⟩
    have hlift : ∀ {x y : ↑((cfg.WFinset : Set (Fin n))ᶜ)}
        (_ : (G.induce ((cfg.WFinset : Set (Fin n))ᶜ)).Walk x y),
        ∃ q : G.Walk x.1 y.1, ∀ w ∈ q.support, w ∉ cfg.WFinset := by
      intro x y q
      induction q with
      | @nil z => exact ⟨SimpleGraph.Walk.nil, fun w hw => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ z.2⟩
      | @cons x' y' _ hxy _ ih =>
        obtain ⟨q', hq'⟩ := ih
        have hxy' : G.Adj x'.1 y'.1 := hxy
        exact ⟨SimpleGraph.Walk.cons hxy' q', fun w hw => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          exact hw.elim (fun h => h ▸ x'.2) (hq' w)⟩
    obtain ⟨p0, hp0⟩ := hlift p_ind
    let r0 : G.Walk u0 t0 := (p0.toPath : G.Walk u0 t0)
    exact ⟨r0.length, u0, hu0, t0, ht0, r0, p0.toPath.2, rfl,
      fun w hw => hp0 w (SimpleGraph.Walk.support_toPath_subset_support p0 hw)⟩
  let m0 := Nat.find hex
  obtain ⟨a, haU, b, hbT, P, hP_path, hP_len, hP_noW⟩ := Nat.find_spec hex
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hUT haU (h ▸ hbT)
  have hP_U : ∀ w ∈ P.support, w ∈ U → w = a := by
    intro w hw hwU
    by_contra hne
    let P' := P.dropUntil w hw
    have hlt : P'.length < m0 := by
      have hsp := congr_arg SimpleGraph.Walk.length (P.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hP_len] at hsp
      have hpos := walk_pos_of_ne (P.takeUntil w hw) (Ne.symm hne)
      dsimp [P', m0] at hsp ⊢; omega
    exact Nat.find_min hex hlt ⟨w, hwU, b, hbT, P', hP_path.dropUntil hw, rfl,
      fun z hz => hP_noW z (SimpleGraph.Walk.support_dropUntil_subset_support P hw hz)⟩
  have hP_T : ∀ w ∈ P.support, w ∈ T → w = b := by
    intro w hw hwT
    by_contra hne
    let P' := P.takeUntil w hw
    have hlt : P'.length < m0 := by
      have hsp := congr_arg SimpleGraph.Walk.length (P.take_spec hw)
      rw [SimpleGraph.Walk.length_append, hP_len] at hsp
      have hpos := walk_pos_of_ne (P.dropUntil w hw) hne
      dsimp [P', m0] at hsp ⊢; omega
    exact Nat.find_min hex hlt ⟨a, haU, w, hwT, P', hP_path.takeUntil hw, rfl,
      fun z hz => hP_noW z (SimpleGraph.Walk.support_takeUntil_subset_support P hw hz)⟩
  rcases Finset.mem_biUnion.mp haU with ⟨s1, hs1A, ha1⟩
  rcases Finset.mem_biUnion.mp hbT with ⟨s2, hs2B, hb2⟩
  have hs2nA : s2 ∉ A := Finset.mem_compl.mp hs2B
  have hne : s1 ≠ s2 := fun h => hs2nA (h ▸ hs1A)
  refine ⟨s1, hs1A, s2, hs2nA, hne, a, b, P, ha1, hb2, hP_path, walk_pos_of_ne P hab, ?_⟩
  intro w hwP hwAV
  rcases Finset.mem_biUnion.mp hwAV with ⟨s, _, hws⟩
  have hwnW : w ∉ cfg.WFinset := hP_noW w hwP
  have hwsI : w ∈ cfg.segInter s := Finset.mem_filter.mpr ⟨hws, hwnW⟩
  by_cases hsA : s ∈ A
  · exact Or.inl (hP_U w hwP (Finset.mem_biUnion.mpr ⟨s, hsA, hwsI⟩))
  · exact Or.inr (hP_T w hwP (Finset.mem_biUnion.mpr ⟨s, Finset.mem_compl.mpr hsA, hwsI⟩))

-- ============================================================================
-- Section 6: Unified Subdivided Topology Builder + Master Refutation Lemma
-- ============================================================================

def permToList (t : ℕ) (pi : Equiv.Perm (Fin t)) : List ℕ :=
  (List.finRange t).map fun j => (pi j).1

lemma permToList_getD {t : ℕ} (pi : Equiv.Perm (Fin t)) (j : Fin t) :
    (permToList t pi).getD j.1 0 = (pi j).1 := by
  simp [permToList, List.getD_eq_getElem?_getD, j.2]

def baseSegList (t : ℕ) (piL : List ℕ) : List (ℕ × ℕ) :=
  (List.range t).map (fun i => (i, (i + 1) % t)) ++
  (List.range t).map (fun j => (piL.getD j 0, piL.getD ((j + 1) % t) 0))

lemma baseSegList_length (t : ℕ) (piL : List ℕ) : (baseSegList t piL).length = 2 * t := by
  simp [baseSegList]; omega

lemma baseSegList_getElem {t : ℕ} (ht : 2 ≤ t) (pi : Equiv.Perm (Fin t)) (s : Fin (2 * t)) :
    (baseSegList t (permToList t pi))[s.1]'(by rw [baseSegList_length]; exact s.2) =
    ((segStartOf t pi s).1, (segEndOf t ht pi s).1) := by
  unfold baseSegList segStartOf segEndOf
  by_cases h : s.1 < t
  · rw [List.getElem_append_left (by simp [h])]
    simp [h]
  · rw [List.getElem_append_right (by simp; omega)]
    have hs : s.1 - t < t := by omega
    have hmod : (s.1 - t + 1) % t < t := Nat.mod_lt _ (by omega)
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, h, dite_false]
    have h1 := permToList_getD pi ⟨s.1 - t, hs⟩
    have h2 := permToList_getD pi ⟨(s.1 - t + 1) % t, hmod⟩
    dsimp at h1 h2
    rw [h1, h2]

def buildSubdivAux (base : List (ℕ × ℕ)) (splits : ℕ → List ℕ) (t : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) × List ℕ × List ℕ × List (ℕ × List ℕ)
  | _, 0 => ([], [], [], [])
  | idx, n + 1 =>
    let s := base.length - (n + 1)
    let uv := base.getD s (0, 0)
    let mids := splits s
    let chainVerts := uv.1 :: mids ++ [uv.2]
    let newEdges := chainVerts.zip chainVerts.tail
    let k := newEdges.length
    let eids := (List.range k).map (fun r => idx + r)
    let (esR, cR, dR, mR) := buildSubdivAux base splits t (idx + k) n
    let cHere := if s < t then eids else []
    let dHere := if s < t then [] else eids
    (newEdges ++ esR, cHere ++ cR, dHere ++ dR, (s, eids) :: mR)

def buildTopo (t : ℕ) (piL : List ℕ) (splits : ℕ → List ℕ) (extra : List (ℕ × ℕ)) :
    List (ℕ × ℕ) × List ℕ × List ℕ × List (ℕ × List ℕ) :=
  let base := baseSegList t piL
  let (es, cE, dE, mp) := buildSubdivAux base splits t 0 base.length
  (es ++ extra, cE, dE, mp)

def lookupEids (mp : List (ℕ × List ℕ)) (s : ℕ) : List ℕ :=
  match mp.find? (fun p => p.1 == s) with
  | some (_, eids) => eids
  | none => []

def topo0Spec (t : ℕ) (piL : List ℕ) :=
  buildTopo t piL (fun _ => []) []

def topo1Spec (t : ℕ) (piL : List ℕ) (s1 s2 : ℕ) :=
  buildTopo t piL (fun s => if s == s1 then [t] else if s == s2 then [t + 1] else []) [(t, t + 1)]

def topoSameSpec (t : ℕ) (piL : List ℕ) (s0 s1 s2 : ℕ) :=
  buildTopo t piL
    (fun s => if s == s0 then [t] else if s == s1 then [t + 1] else if s == s2 then [t + 2] else [])
    [(t, t + 1), (t, t + 2)]

def topoSplitSpec (t : ℕ) (piL : List ℕ) (s0 s1 s2 : ℕ) (rev : Bool) :=
  buildTopo t piL
    (fun s => if s == s0 then [t, t + 1] else if s == s1 then [t + 2] else if s == s2 then [t + 3] else [])
    (if rev then [(t + 1, t + 2), (t, t + 3)] else [(t, t + 2), (t + 1, t + 3)])

def topoDisjSpec (t : ℕ) (piL : List ℕ) (s1 s2 s3 s4 : ℕ) :=
  buildTopo t piL
    (fun s => if s == s1 then [t] else if s == s2 then [t + 1] else if s == s3 then [t + 2] else if s == s4 then [t + 3] else [])
    [(t, t + 1), (t + 2, t + 3)]

structure PieceWalk {n nv : ℕ} (G : SimpleGraph (Fin n)) (phi : Fin nv → Fin n) where
  u : ℕ
  v : ℕ
  hu : u < nv
  hv : v < nv
  hne : u ≠ v
  walk : G.Walk (phi ⟨u, hu⟩) (phi ⟨v, hv⟩)
  hpath : walk.IsPath
  hpos : 1 ≤ walk.length
  hV : ∀ w ∈ walk.support, w ∈ Set.range phi → w = phi ⟨u, hu⟩ ∨ w = phi ⟨v, hv⟩

def realizedOfPieces {n nv : ℕ} {G : SimpleGraph (Fin n)} (phi : Fin nv → Fin n)
    (hphi_inj : Function.Injective phi) (ps : List (PieceWalk G phi))
    (hdisj : ∀ (i j : Fin ps.length), i ≠ j → ∀ w,
      w ∈ (ps[i.1]'i.2).walk.support → w ∈ (ps[j.1]'j.2).walk.support → w ∈ Set.range phi) :
    RealizedMG G nv (ps.map fun p => (p.u, p.v)) where
  hbd := fun e => by
    have hlt : e.1 < ps.length := by simpa using e.2
    simp only [List.getElem_map]
    exact ⟨(ps[e.1]'hlt).hu, (ps[e.1]'hlt).hv⟩
  hno_loop := fun e => by
    have hlt : e.1 < ps.length := by simpa using e.2
    simp only [List.getElem_map]
    exact (ps[e.1]'hlt).hne
  phi := phi
  hphi_inj := hphi_inj
  edgeWalk := fun e =>
    let hlt : e.1 < ps.length := by simpa using e.2
    (ps[e.1]'hlt).walk.copy
      (by congr 1; apply Fin.ext; simp)
      (by congr 1; apply Fin.ext; simp)
  hedge_path := fun e => by
    have hlt : e.1 < ps.length := by simpa using e.2
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
    exact (ps[e.1]'hlt).hpath.support_nodup
  hedge_pos := fun e => by
    have hlt : e.1 < ps.length := by simpa using e.2
    rw [SimpleGraph.Walk.length_copy]
    exact (ps[e.1]'hlt).hpos
  hedge_V := fun e w hw hwR => by
    have hlt : e.1 < ps.length := by simpa using e.2
    rw [SimpleGraph.Walk.support_copy] at hw
    rcases (ps[e.1]'hlt).hV w hw hwR with h1 | h2
    · left; simp [h1]
    · right; simp [h2]
  hedge_disj := fun e1 e2 hne w hw1 hw2 => by
    have hlt1 : e1.1 < ps.length := by simpa using e1.2
    have hlt2 : e2.1 < ps.length := by simpa using e2.2
    rw [SimpleGraph.Walk.support_copy] at hw1 hw2
    exact hdisj ⟨e1.1, hlt1⟩ ⟨e2.1, hlt2⟩
      (fun h => hne (Fin.ext (by simpa using congr_arg Fin.val h))) w hw1 hw2

lemma edgeLenNat_realizedOfPieces {n nv : ℕ} {G : SimpleGraph (Fin n)} (phi : Fin nv → Fin n)
    (hphi_inj : Function.Injective phi) (ps : List (PieceWalk G phi))
    (hdisj : ∀ (i j : Fin ps.length), i ≠ j → ∀ w,
      w ∈ (ps[i.1]'i.2).walk.support → w ∈ (ps[j.1]'j.2).walk.support → w ∈ Set.range phi)
    (e : ℕ) (he : e < ps.length) :
    edgeLenNat (realizedOfPieces phi hphi_inj ps hdisj) e = (ps[e]'he).walk.length := by
  simp [edgeLenNat, he, realizedOfPieces]

lemma split_walk_one {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v a : V}
    (p : G.Walk u v) (hp : p.IsPath) (ha : a ∈ p.support) (hau : a ≠ u) (hav : a ≠ v) :
    ∃ (p1 : G.Walk u a) (p2 : G.Walk a v),
      p1.IsPath ∧ p2.IsPath ∧ 1 ≤ p1.length ∧ 1 ≤ p2.length ∧
      p1.length + p2.length = p.length ∧
      (∀ w ∈ p1.support, w ∈ p.support) ∧
      (∀ w ∈ p2.support, w ∈ p.support) ∧
      (∀ w, w ∈ p1.support → w ∈ p2.support → w = a) := by
  let p1 := p.takeUntil a ha
  let p2 := p.dropUntil a ha
  have hspec : p1.append p2 = p := p.take_spec ha
  refine ⟨p1, p2, hp.takeUntil ha, hp.dropUntil ha,
    walk_pos_of_ne p1 hau.symm, walk_pos_of_ne p2 hav,
    by rw [← SimpleGraph.Walk.length_append, hspec],
    SimpleGraph.Walk.support_takeUntil_subset_support p ha,
    SimpleGraph.Walk.support_dropUntil_subset_support p ha, ?_⟩
  intro w hw1 hw2
  have hsup := congr_arg SimpleGraph.Walk.support hspec
  rw [SimpleGraph.Walk.support_append] at hsup
  have hnd := hp.support_nodup
  rw [← hsup] at hnd
  rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
  rw [walk_support_cons_tail p2, List.mem_cons] at hw2
  rcases hw2 with rfl | hwt
  · rfl
  · exact False.elim (hdisj w hw1 w hwt rfl)

lemma split_walk_two {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v b1 b2 : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (hb1 : b1 ∈ p.support) (hb2 : b2 ∈ p.support)
    (hb1u : b1 ≠ u) (hb1v : b1 ≠ v) (hb2u : b2 ≠ u) (hb2v : b2 ≠ v) (h12 : b1 ≠ b2) :
    (∃ (q1 : G.Walk u b1) (q2 : G.Walk b1 b2) (q3 : G.Walk b2 v),
      q1.IsPath ∧ q2.IsPath ∧ q3.IsPath ∧
      1 ≤ q1.length ∧ 1 ≤ q2.length ∧ 1 ≤ q3.length ∧
      q1.length + q2.length + q3.length = p.length ∧
      (∀ w ∈ q1.support, w ∈ p.support) ∧
      (∀ w ∈ q2.support, w ∈ p.support) ∧
      (∀ w ∈ q3.support, w ∈ p.support) ∧
      (∀ w, w ∈ q1.support → w ∈ q2.support → w = b1) ∧
      (∀ w, w ∈ q2.support → w ∈ q3.support → w = b2) ∧
      (∀ w, w ∈ q1.support → w ∉ q3.support)) ∨
    (∃ (q1 : G.Walk u b2) (q2 : G.Walk b2 b1) (q3 : G.Walk b1 v),
      q1.IsPath ∧ q2.IsPath ∧ q3.IsPath ∧
      1 ≤ q1.length ∧ 1 ≤ q2.length ∧ 1 ≤ q3.length ∧
      q1.length + q2.length + q3.length = p.length ∧
      (∀ w ∈ q1.support, w ∈ p.support) ∧
      (∀ w ∈ q2.support, w ∈ p.support) ∧
      (∀ w ∈ q3.support, w ∈ p.support) ∧
      (∀ w, w ∈ q1.support → w ∈ q2.support → w = b2) ∧
      (∀ w, w ∈ q2.support → w ∈ q3.support → w = b1) ∧
      (∀ w, w ∈ q1.support → w ∉ q3.support)) := by
  have hordered : ∀ (x y : V) (hx : x ∈ p.support),
      x ≠ u → x ≠ v → y ≠ u → y ≠ v → x ≠ y → y ∈ (p.dropUntil x hx).support →
      ∃ (q1 : G.Walk u x) (q2 : G.Walk x y) (q3 : G.Walk y v),
        q1.IsPath ∧ q2.IsPath ∧ q3.IsPath ∧
        1 ≤ q1.length ∧ 1 ≤ q2.length ∧ 1 ≤ q3.length ∧
        q1.length + q2.length + q3.length = p.length ∧
        (∀ w ∈ q1.support, w ∈ p.support) ∧
        (∀ w ∈ q2.support, w ∈ p.support) ∧
        (∀ w ∈ q3.support, w ∈ p.support) ∧
        (∀ w, w ∈ q1.support → w ∈ q2.support → w = x) ∧
        (∀ w, w ∈ q2.support → w ∈ q3.support → w = y) ∧
        (∀ w, w ∈ q1.support → w ∉ q3.support) := by
    intro x y hx hxu hxv _ hyv hxy hy_drop
    let q1 := p.takeUntil x hx
    let p2 := p.dropUntil x hx
    have hspec : q1.append p2 = p := p.take_spec hx
    have hq1 : q1.IsPath := hp.takeUntil hx
    have hp2 : p2.IsPath := hp.dropUntil hx
    have hq1_pos : 1 ≤ q1.length := walk_pos_of_ne q1 hxu.symm
    have hlen12 : q1.length + p2.length = p.length := by rw [← SimpleGraph.Walk.length_append, hspec]
    have hq1_sub := SimpleGraph.Walk.support_takeUntil_subset_support p hx
    have hp2_sub := SimpleGraph.Walk.support_dropUntil_subset_support p hx
    have h12_inter : ∀ w, w ∈ q1.support → w ∈ p2.support → w = x := by
      intro w hw1 hw2
      have hsup := congr_arg SimpleGraph.Walk.support hspec
      rw [SimpleGraph.Walk.support_append] at hsup
      have hnd := hp.support_nodup
      rw [← hsup] at hnd
      rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
      rw [walk_support_cons_tail p2, List.mem_cons] at hw2
      rcases hw2 with rfl | hwt
      · rfl
      · exact False.elim (hdisj w hw1 w hwt rfl)
    obtain ⟨q2, q3, hq2, hq3, hq2_pos, hq3_pos, hlen23, hq2_sub, hq3_sub, h23_inter⟩ :=
      split_walk_one p2 hp2 hy_drop hxy.symm hyv
    refine ⟨q1, q2, q3, hq1, hq2, hq3, hq1_pos, hq2_pos, hq3_pos, by omega,
      hq1_sub, fun w hw => hp2_sub (hq2_sub w hw), fun w hw => hp2_sub (hq3_sub w hw),
      fun w hw1 hw2 => h12_inter w hw1 (hq2_sub w hw2),
      h23_inter, ?_⟩
    intro w hw1 hw3
    have hwx : w = x := h12_inter w hw1 (hq3_sub w hw3)
    have hx3 : x ∈ q3.support := hwx ▸ hw3
    exact hxy (h23_inter x q2.start_mem_support hx3)
  by_cases hb2_in : b2 ∈ (p.dropUntil b1 hb1).support
  · exact Or.inl (hordered b1 b2 hb1 hb1u hb1v hb2u hb2v h12 hb2_in)
  · have hsup1 : p.support = (p.takeUntil b1 hb1).support ++ (p.dropUntil b1 hb1).support.tail := by
      have h := congr_arg SimpleGraph.Walk.support (p.take_spec hb1)
      rw [SimpleGraph.Walk.support_append] at h; exact h.symm
    have hsup2 : p.support = (p.takeUntil b2 hb2).support ++ (p.dropUntil b2 hb2).support.tail := by
      have h := congr_arg SimpleGraph.Walk.support (p.take_spec hb2)
      rw [SimpleGraph.Walk.support_append] at h; exact h.symm
    have hb2_in1 : b2 ∈ (p.takeUntil b1 hb1).support := by
      have hb2' := hb2; rw [hsup1, List.mem_append] at hb2'
      exact hb2'.resolve_right fun h => hb2_in (by
        rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ h)
    have hb1_in2 : b1 ∈ (p.dropUntil b2 hb2).support := by
      by_contra hnot
      have hb1_take : b1 ∈ (p.takeUntil b2 hb2).support := by
        have hb1' := hb1; rw [hsup2, List.mem_append] at hb1'
        exact hb1'.resolve_right fun h => hnot (by
          rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ h)
      have hl1 := takeUntil_length_eq_idxOf p hp hb1
      have hl2 := takeUntil_length_eq_idxOf p hp hb2
      have hlt1 : (p.takeUntil b2 hb2).length < (p.takeUntil b1 hb1).length := by
        have hspec1 := congr_arg SimpleGraph.Walk.length ((p.takeUntil b1 hb1).take_spec hb2_in1)
        rw [SimpleGraph.Walk.length_append] at hspec1
        have hpos := walk_pos_of_ne ((p.takeUntil b1 hb1).dropUntil b2 hb2_in1) h12.symm
        have heq : ((p.takeUntil b1 hb1).takeUntil b2 hb2_in1).length = (p.takeUntil b2 hb2).length := by
          rw [takeUntil_length_eq_idxOf _ (hp.takeUntil hb1) hb2_in1, hl2, hsup1,
            List.idxOf_append_of_mem hb2_in1]
        omega
      have hlt2 : (p.takeUntil b1 hb1).length < (p.takeUntil b2 hb2).length := by
        have hspec2 := congr_arg SimpleGraph.Walk.length ((p.takeUntil b2 hb2).take_spec hb1_take)
        rw [SimpleGraph.Walk.length_append] at hspec2
        have hpos := walk_pos_of_ne ((p.takeUntil b2 hb2).dropUntil b1 hb1_take) h12
        have heq : ((p.takeUntil b2 hb2).takeUntil b1 hb1_take).length = (p.takeUntil b1 hb1).length := by
          rw [takeUntil_length_eq_idxOf _ (hp.takeUntil hb2) hb1_take, hl1, hsup2,
            List.idxOf_append_of_mem hb1_take]
        omega
      omega
    exact Or.inr (hordered b2 b1 hb2 hb2u hb2v hb1u hb1v h12.symm hb1_in2)

lemma buildSubdivAux_spec {n nv : ℕ} (t : ℕ) {G : SimpleGraph (Fin n)} (phi : Fin nv → Fin n)
    (base : List (ℕ × ℕ)) (splits : ℕ → List ℕ)
    (segPieces : ∀ s : ℕ, s < base.length → List (PieceWalk G phi))
    (hseg_match : ∀ s (hs : s < base.length),
      let uv := base.getD s (0, 0)
      let cv := uv.1 :: splits s ++ [uv.2]
      (segPieces s hs).map (fun p => (p.u, p.v)) = cv.zip cv.tail) :
    ∀ (k idx : ℕ) (hk : k ≤ base.length),
      let res := buildSubdivAux base splits t idx k
      let ps := (List.range k).flatMap fun r =>
        let s := base.length - k + r
        if hs : s < base.length then segPieces s hs else []
      res.1 = ps.map (fun p => (p.u, p.v)) ∧
      (∀ p ∈ res.2.2.2, p.1 < base.length) ∧
      (∀ (val : ℕ → ℕ),
        (res.2.1.map fun e => (val e : Int)).sum =
          ((List.range k).map fun r =>
            let s := base.length - k + r
            if s < t then
              let eids := lookupEids res.2.2.2 s
              (eids.map fun e => (val e : Int)).sum
            else 0).sum) ∧
      (∀ (val : ℕ → ℕ),
        (res.2.2.1.map fun e => (val e : Int)).sum =
          ((List.range k).map fun r =>
            let s := base.length - k + r
            if s < t then 0
            else
              let eids := lookupEids res.2.2.2 s
              (eids.map fun e => (val e : Int)).sum).sum) ∧
      (∀ r (hr : r < k),
        let s := base.length - k + r
        let hs : s < base.length := by omega
        let eids := lookupEids res.2.2.2 s
        (∀ e ∈ eids, idx ≤ e ∧ e < idx + ps.length) ∧
        (eids.map fun e => if h : e - idx < ps.length then (ps[e - idx]'h).walk.length else 0) =
          (segPieces s hs).map fun p => p.walk.length) := by
  intro k
  induction k with
  | zero =>
    intro idx _
    simp [buildSubdivAux]
  | succ k ih =>
    intro idx hk
    have hk' : k ≤ base.length := by omega
    let s0 := base.length - (k + 1)
    have hs0 : s0 < base.length := by omega
    let p0 := segPieces s0 hs0
    have hp0_eq : p0.map (fun p => (p.u, p.v)) =
        let uv := base.getD s0 (0, 0)
        let cv := uv.1 :: splits s0 ++ [uv.2]
        cv.zip cv.tail := hseg_match s0 hs0
    let resR := buildSubdivAux base splits t (idx + p0.length) k
    have hih := ih (idx + p0.length) hk'
    dsimp only at hih
    let psR := (List.range k).flatMap fun r =>
      let s := base.length - k + r
      if hs : s < base.length then segPieces s hs else []
    have hps_eq : ((List.range (k + 1)).flatMap fun r =>
        let s := base.length - (k + 1) + r
        if hs : s < base.length then segPieces s hs else []) = p0 ++ psR := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [add_zero, dif_pos hs0, p0, s0]
      congr 1
      refine List.flatMap_congr fun r _ => ?_
      have hidx_eq : base.length - (k + 1) + (r + 1) = base.length - k + r := by omega
      simp only [hidx_eq]
    have hres_eq : buildSubdivAux base splits t idx (k + 1) =
        let eids0 := (List.range p0.length).map (fun r => idx + r)
        let cHere := if s0 < t then eids0 else []
        let dHere := if s0 < t then [] else eids0
        (p0.map (fun p => (p.u, p.v)) ++ resR.1, cHere ++ resR.2.1, dHere ++ resR.2.2.1, (s0, eids0) :: resR.2.2.2) := by
      unfold buildSubdivAux
      dsimp only [s0, resR]
      rw [← hp0_eq, List.length_map]
    have heids0_bd : ∀ e ∈ (List.range p0.length).map (fun r => idx + r), idx ≤ e ∧ e < idx + p0.length := by
      intro e he
      rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
      rw [List.mem_range] at hr
      omega
    have hlookup_s0 : ∀ eids0, lookupEids ((s0, eids0) :: resR.2.2.2) s0 = eids0 := by
      intro eids0; simp [lookupEids]
    have hlookup_ne : ∀ eids0 s, s ≠ s0 →
        lookupEids ((s0, eids0) :: resR.2.2.2) s = lookupEids resR.2.2.2 s := by
      intro eids0 s hne
      have hbeq : (s0 == s) = false := beq_false_of_ne hne.symm
      simp [lookupEids, hbeq]
    dsimp only
    rw [hres_eq, hps_eq]
    rcases hih with ⟨hesR, hkeysR, hcR_sum, hdR_sum, hR_eids⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, hesR]
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hs0
      · exact hkeysR p hp'
    · intro val
      rw [List.map_append, List.sum_append, hcR_sum val, List.range_succ_eq_map, List.map_cons,
        List.sum_cons, List.map_map]
      dsimp only [Function.comp_def]
      simp only [add_zero, s0, hlookup_s0]
      have htail_eq : ((List.range k).map fun x =>
          if base.length - (k + 1) + (x + 1) < t then
            ((lookupEids ((base.length - (k + 1), List.map (fun r => idx + r) (List.range p0.length)) :: resR.2.2.2)
              (base.length - (k + 1) + (x + 1))).map fun e => (val e : Int)).sum
          else 0) =
          ((List.range k).map fun r =>
            if base.length - k + r < t then
              ((lookupEids resR.2.2.2 (base.length - k + r)).map fun e => (val e : Int)).sum
            else 0) := by
        refine List.map_congr_left fun r _ => ?_
        have hidx : base.length - (k + 1) + (r + 1) = base.length - k + r := by omega
        have hne : base.length - k + r ≠ s0 := by dsimp [s0]; omega
        rw [hidx]
        exact congrArg (fun l => if base.length - k + r < t then (l.map fun e => (val e : Int)).sum else 0)
          (hlookup_ne _ _ hne)
      rw [htail_eq]
      split_ifs <;> simp [resR]
    · intro val
      rw [List.map_append, List.sum_append, hdR_sum val, List.range_succ_eq_map, List.map_cons,
        List.sum_cons, List.map_map]
      dsimp only [Function.comp_def]
      simp only [add_zero, s0, hlookup_s0]
      have htail_eq : ((List.range k).map fun x =>
          if base.length - (k + 1) + (x + 1) < t then 0
          else
            ((lookupEids ((base.length - (k + 1), List.map (fun r => idx + r) (List.range p0.length)) :: resR.2.2.2)
              (base.length - (k + 1) + (x + 1))).map fun e => (val e : Int)).sum) =
          ((List.range k).map fun r =>
            if base.length - k + r < t then 0
            else
              ((lookupEids resR.2.2.2 (base.length - k + r)).map fun e => (val e : Int)).sum) := by
        refine List.map_congr_left fun r _ => ?_
        have hidx : base.length - (k + 1) + (r + 1) = base.length - k + r := by omega
        have hne : base.length - k + r ≠ s0 := by dsimp [s0]; omega
        rw [hidx]
        exact congrArg (fun l => if base.length - k + r < t then 0 else (l.map fun e => (val e : Int)).sum)
          (hlookup_ne _ _ hne)
      rw [htail_eq]
      split_ifs <;> simp [resR]
    · intro r hr
      cases r with
      | zero =>
        simp only [add_zero, s0, hlookup_s0]
        constructor
        · intro e he; have h1 := heids0_bd e he; rw [List.length_append]; omega
        · rw [List.map_map]
          refine List.ext_getElem (by simp [p0, s0]) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
          have hi_lt : i < p0.length := by simpa [p0, s0] using hi2
          have hsub : idx + i - idx = i := Nat.add_sub_cancel_left idx i
          have hlt_app : idx + i - idx < (p0 ++ psR).length := by rw [hsub, List.length_append]; omega
          rw [dif_pos hlt_app]
          have hget : (p0 ++ psR)[idx + i - idx]'hlt_app = p0[i]'hi_lt := by
            simp only [hsub]; exact List.getElem_append_left hi_lt
          rw [hget]
      | succ r' =>
        have hr' : r' < k := by omega
        have hidx : base.length - (k + 1) + (r' + 1) = base.length - k + r' := by omega
        have hne : base.length - k + r' ≠ s0 := by dsimp [s0]; omega
        have hR := hR_eids r' hr'
        have hR1 : ∀ e ∈ lookupEids resR.2.2.2 (base.length - k + r'),
            idx + p0.length ≤ e ∧ e < idx + p0.length + psR.length := hR.1
        have hR2 : (lookupEids resR.2.2.2 (base.length - k + r')).map (fun e =>
            if h : e - (idx + p0.length) < psR.length then (psR[e - (idx + p0.length)]'h).walk.length else 0) =
            (segPieces (base.length - k + r') (by omega)).map fun p => p.walk.length := hR.2
        have hlkp : lookupEids ((s0, List.map (fun r => idx + r) (List.range p0.length)) :: resR.2.2.2)
            (base.length - (k + 1) + (r' + 1)) = lookupEids resR.2.2.2 (base.length - k + r') := by
          rw [hidx]; exact hlookup_ne _ _ hne
        rw [hlkp]
        constructor
        · intro e he; have h1 := hR1 e he; rw [List.length_append]; omega
        · have hseg_eq : segPieces (base.length - (k + 1) + (r' + 1)) (by omega) =
              segPieces (base.length - k + r') (by omega) := by simp only [hidx]
          rw [hseg_eq, ← hR2]
          refine List.map_congr_left fun e he => ?_
          have h1 := hR1 e he
          have hlt1 : e - idx < (p0 ++ psR).length := by rw [List.length_append]; omega
          have hlt2 : e - (idx + p0.length) < psR.length := by omega
          rw [dif_pos hlt1, dif_pos hlt2]
          have hge : p0.length ≤ e - idx := by omega
          have hget : (p0 ++ psR)[e - idx]'hlt1 = psR[e - idx - p0.length]'(by omega) :=
            List.getElem_append_right hge
          rw [hget]
          have hsub_eq : e - idx - p0.length = e - (idx + p0.length) := by omega
          exact congrArg (fun p : PieceWalk G phi => p.walk.length) (by simp only [hsub_eq])

-- MASTER SUBDIVIDED FARKAS REFUTATION THEOREM (handles ALL 5 topologies uniformly!)
lemma SegConfig.refute_subdivided {n t L nv : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (splits : ℕ → List ℕ) (extra : List (ℕ × ℕ))
    (phi : Fin nv → Fin n) (hphi_inj : Function.Injective phi)
    (segPieces : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi))
    (extraPieces : List (PieceWalk G phi))
    (hseg_match : ∀ s (hs : s < 2 * t),
      let uv := (baseSegList t (permToList t cfg.pi)).getD s (0, 0)
      let cv := uv.1 :: splits s ++ [uv.2]
      (segPieces s hs).map (fun p => (p.u, p.v)) = cv.zip cv.tail)
    (hseg_len : ∀ s (hs : s < 2 * t),
      ((segPieces s hs).map fun p => p.walk.length).sum = (cfg.segWalk ⟨s, hs⟩).length)
    (hseg_one : ∀ s (hs : s < 2 * t), splits s = [] → (segPieces s hs).length = 1)
    (hextra_match : extraPieces.map (fun p => (p.u, p.v)) = extra)
    (hdisj : let allP := ((List.range (2 * t)).flatMap fun s =>
        if hs : s < 2 * t then segPieces s hs else []) ++ extraPieces
      ∀ (i j : Fin allP.length), i ≠ j → ∀ w,
        w ∈ (allP[i.1]'i.2).walk.support → w ∈ (allP[j.1]'j.2).walk.support → w ∈ Set.range phi)
    (shortSegs longSegs : List ℕ)
    (hshort_unsplit : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, splits s = [] ∧ ¬ cfg.IsLong ⟨s, hs⟩)
    (hlong_unsplit : ∀ s ∈ longSegs, ∀ hs : s < 2 * t, splits s = [] ∧ cfg.IsLong ⟨s, hs⟩)
    (cert : FarkasCert)
    (hcheck : let res := buildTopo t (permToList t cfg.pi) splits extra
      checkFarkas res.1 res.2.1 res.2.2.1
        (shortSegs.flatMap (lookupEids res.2.2.2))
        (longSegs.flatMap (lookupEids res.2.2.2)) cert = true) :
    False := by
  let piL := permToList t cfg.pi
  let base := baseSegList t piL
  have hblen : base.length = 2 * t := baseSegList_length t piL
  let segP' : ∀ s : ℕ, s < base.length → List (PieceWalk G phi) := fun s hs => segPieces s (hblen ▸ hs)
  have hspec := buildSubdivAux_spec t phi base splits segP'
    (fun s hs => hseg_match s (hblen ▸ hs)) base.length 0 le_rfl
  dsimp only at hspec
  let ps := (List.range base.length).flatMap fun r =>
    let s := base.length - base.length + r
    if hs : s < base.length then segP' s hs else []
  have hps_eq : ps = (List.range (2 * t)).flatMap fun s =>
      if hs : s < 2 * t then segPieces s hs else [] := by
    dsimp only [ps, segP']
    have h1 : (List.range base.length).flatMap (fun r =>
        if hs : base.length - base.length + r < base.length then segPieces (base.length - base.length + r) (hblen ▸ hs) else []) =
        (List.range base.length).flatMap (fun r =>
        if hs : r < 2 * t then segPieces r hs else []) := by
      refine List.flatMap_congr fun r _ => ?_
      have h0 : base.length - base.length + r = r := by omega
      by_cases hr : r < 2 * t
      · have hr' : base.length - base.length + r < base.length := by omega
        rw [dif_pos hr', dif_pos hr]
        congr 1
      · have hr' : ¬ base.length - base.length + r < base.length := by omega
        rw [dif_neg hr', dif_neg hr]
    rw [h1, hblen]
  let allP := ps ++ extraPieces
  have hdisj' : ∀ (i j : Fin allP.length), i ≠ j → ∀ w,
      w ∈ (allP[i.1]'i.2).walk.support → w ∈ (allP[j.1]'j.2).walk.support → w ∈ Set.range phi := by
    have htr : ∀ (l1 l2 : List (PieceWalk G phi)), l1 = l2 →
        (∀ (i j : Fin l1.length), i ≠ j → ∀ w,
          w ∈ (l1[i.1]'i.2).walk.support → w ∈ (l1[j.1]'j.2).walk.support → w ∈ Set.range phi) →
        (∀ (i j : Fin l2.length), i ≠ j → ∀ w,
          w ∈ (l2[i.1]'i.2).walk.support → w ∈ (l2[j.1]'j.2).walk.support → w ∈ Set.range phi) := by
      rintro l1 _ rfl h; exact h
    exact htr _ allP (by dsimp only [allP]; rw [hps_eq]) hdisj
  let RM := realizedOfPieces phi hphi_inj allP hdisj'
  have hed_eq : (buildTopo t piL splits extra).1 = allP.map (fun p => (p.u, p.v)) := by
    change (buildSubdivAux base splits t 0 base.length).1 ++ extra = (ps ++ extraPieces).map (fun p => (p.u, p.v))
    rw [hspec.1, List.map_append, hextra_match]
  have hRM_len : ∀ e (he : e < ps.length), edgeLenNat RM e = (ps[e]'he).walk.length := by
    intro e he
    have he' : e < allP.length := by dsimp [allP]; rw [List.length_append]; omega
    rw [edgeLenNat_realizedOfPieces phi hphi_inj allP hdisj' e he']
    exact congrArg (fun p : PieceWalk G phi => p.walk.length) (List.getElem_append_left he)
  have hseg_sum : ∀ s (hs : s < 2 * t),
      ((lookupEids (buildTopo t piL splits extra).2.2.2 s).map fun e => (edgeLenNat RM e : Int)).sum =
      ((cfg.segWalk ⟨s, hs⟩).length : Int) := by
    intro s hs
    have hr : s < base.length := by omega
    have hsp := hspec.2.2.2.2 s hr
    have hs0 : base.length - base.length + s = s := by omega
    have hsp1 : ∀ e ∈ lookupEids (buildTopo t piL splits extra).2.2.2 s, e < ps.length := by
      intro e he
      have h1 : 0 ≤ e ∧ e < 0 + ps.length := hsp.1 e (by simpa [buildTopo, hs0] using he)
      omega
    have hsp2 : (lookupEids (buildTopo t piL splits extra).2.2.2 s).map (fun e =>
        if h : e < ps.length then (ps[e]'h).walk.length else 0) =
        (segPieces s hs).map fun p => p.walk.length := by
      have h2 := hsp.2
      simp only [hs0, Nat.sub_zero] at h2
      exact h2
    have hlen_map : ((lookupEids (buildTopo t piL splits extra).2.2.2 s).map fun e => edgeLenNat RM e) =
        (segPieces s hs).map fun p => p.walk.length := by
      rw [← hsp2]
      refine List.map_congr_left fun e he => ?_
      have hlt : e < ps.length := hsp1 e he
      rw [dif_pos hlt, hRM_len e hlt]
    have h2 : ((lookupEids (buildTopo t piL splits extra).2.2.2 s).map fun e => (edgeLenNat RM e : Int)).sum =
        (((lookupEids (buildTopo t piL splits extra).2.2.2 s).map fun e => edgeLenNat RM e).sum : Int) := by
      induction lookupEids (buildTopo t piL splits extra).2.2.2 s with | nil => simp | cons x xs ihx => simp [ihx]
    rw [h2, hlen_map, hseg_len s hs]
  have hsum_fin_int : ∀ (f : Fin t → ℕ),
      ((List.finRange t).map fun i : Fin t => (f i : Int)).sum = ((∑ i : Fin t, f i : ℕ) : Int) := by
    intro f
    have h1 : ∀ (l : List (Fin t)), (l.map fun i => (f i : Int)).sum = ((l.map f).sum : Int) := by
      intro l; induction l with | nil => simp | cons x xs ih => simp [ih]
    rw [h1, Fin.sum_univ_def]
  have hC : ((buildTopo t piL splits extra).2.1.map fun e => (edgeLenNat RM e : Int)).sum = (L : Int) := by
    have hc : ((buildTopo t piL splits extra).2.1.map fun e => (edgeLenNat RM e : Int)).sum =
        ((List.range base.length).map fun r =>
          if base.length - base.length + r < t then
            ((lookupEids (buildTopo t piL splits extra).2.2.2 (base.length - base.length + r)).map fun e => (edgeLenNat RM e : Int)).sum
          else 0).sum := hspec.2.2.1 (edgeLenNat RM)
    rw [hc]
    have h1 : ((List.range base.length).map fun r =>
        if base.length - base.length + r < t then
          ((lookupEids (buildTopo t piL splits extra).2.2.2 (base.length - base.length + r)).map fun e => (edgeLenNat RM e : Int)).sum
        else 0).sum = ((List.finRange t).map fun i : Fin t => ((cfg.segWalk ⟨i.1, by omega⟩).length : Int)).sum := by
      have h0r : base.length - base.length = 0 := Nat.sub_self _
      simp only [h0r, zero_add]
      rw [hblen, show List.range (2 * t) = List.range (t + t) from congrArg List.range (by omega),
        List.range_add, List.map_append, List.sum_append]
      have hzero : ((List.range t).map fun x =>
          if t + x < t then
            ((lookupEids (buildTopo t piL splits extra).2.2.2 (t + x)).map fun e => (edgeLenNat RM e : Int)).sum
          else 0).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
        have hnot : ¬ t + x < t := by omega
        simp [hnot]
      rw [List.map_map]
      dsimp only [Function.comp_def]
      rw [hzero, add_zero]
      have heq : ((List.range t).map fun r =>
          if r < t then
            ((lookupEids (buildTopo t piL splits extra).2.2.2 r).map fun e => (edgeLenNat RM e : Int)).sum
          else 0) =
          ((List.finRange t).map fun i : Fin t => ((cfg.segWalk ⟨i.1, by omega⟩).length : Int)) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        have hit : i < t := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range, hit, ite_true]
        have hfin : (⟨((List.finRange t)[i]'(by simpa using hit)).1, by have := ((List.finRange t)[i]'(by simpa using hit)).2; omega⟩ : Fin (2 * t)) =
            ⟨i, by omega⟩ := Fin.ext (by simp)
        rw [hfin]
        exact hseg_sum i (by omega)
      rw [heq]
    rw [h1, hsum_fin_int (fun i : Fin t => (cfg.segWalk ⟨i.1, by omega⟩).length), cfg.hC_sum]
  have hD : ((buildTopo t piL splits extra).2.2.1.map fun e => (edgeLenNat RM e : Int)).sum = (L : Int) := by
    have hd : ((buildTopo t piL splits extra).2.2.1.map fun e => (edgeLenNat RM e : Int)).sum =
        ((List.range base.length).map fun r =>
          if base.length - base.length + r < t then 0
          else
            ((lookupEids (buildTopo t piL splits extra).2.2.2 (base.length - base.length + r)).map fun e => (edgeLenNat RM e : Int)).sum).sum :=
      hspec.2.2.2.1 (edgeLenNat RM)
    rw [hd]
    have h1 : ((List.range base.length).map fun r =>
        if base.length - base.length + r < t then 0
        else
          ((lookupEids (buildTopo t piL splits extra).2.2.2 (base.length - base.length + r)).map fun e => (edgeLenNat RM e : Int)).sum).sum =
        ((List.finRange t).map fun j : Fin t => ((cfg.segWalk ⟨t + j.1, by omega⟩).length : Int)).sum := by
      have h0r : base.length - base.length = 0 := Nat.sub_self _
      simp only [h0r, zero_add]
      rw [hblen, show List.range (2 * t) = List.range (t + t) from congrArg List.range (by omega),
        List.range_add, List.map_append, List.sum_append]
      have hzero : ((List.range t).map fun r =>
          if r < t then 0
          else ((lookupEids (buildTopo t piL splits extra).2.2.2 r).map fun e => (edgeLenNat RM e : Int)).sum).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
        rw [List.mem_range] at hr
        simp [hr]
      rw [hzero, zero_add, List.map_map]
      dsimp only [Function.comp_def]
      have heq : ((List.range t).map fun x =>
          if t + x < t then 0
          else ((lookupEids (buildTopo t piL splits extra).2.2.2 (t + x)).map fun e => (edgeLenNat RM e : Int)).sum) =
          ((List.finRange t).map fun j : Fin t => ((cfg.segWalk ⟨t + j.1, by omega⟩).length : Int)) := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        have hjt : j < t := by simpa using hj1
        have hnot : ¬ t + j < t := by omega
        simp only [List.getElem_map, List.getElem_range, hnot, ite_false]
        have hfin : (⟨t + ((List.finRange t)[j]'(by simpa using hjt)).1, by have := ((List.finRange t)[j]'(by simpa using hjt)).2; omega⟩ : Fin (2 * t)) =
            ⟨t + j, by omega⟩ := Fin.ext (by simp)
        rw [hfin]
        exact hseg_sum (t + j) (by omega)
      rw [heq]
    rw [h1, hsum_fin_int (fun j : Fin t => (cfg.segWalk ⟨t + j.1, by omega⟩).length), cfg.hD_sum]
  have hmem_lookup_lt : ∀ s e, e ∈ lookupEids (buildTopo t piL splits extra).2.2.2 s → s < 2 * t := by
    intro s e he
    by_contra hge
    have hnot : lookupEids (buildTopo t piL splits extra).2.2.2 s = [] := by
      unfold lookupEids
      cases hf : ((buildTopo t piL splits extra).2.2.2).find? (fun p => p.1 == s) with
      | none => rfl
      | some p =>
        have hp_mem := List.mem_of_find?_eq_some hf
        have hp_eq : p.1 = s := by simpa using List.find?_some hf
        have hp_lt := hspec.2.1 p hp_mem
        omega
    rw [hnot] at he; simp at he
  have hlookup_unsplit : ∀ s (hs : s < 2 * t), splits s = [] →
      ∀ e ∈ lookupEids (buildTopo t piL splits extra).2.2.2 s,
        edgeLenNat RM e = (cfg.segWalk ⟨s, hs⟩).length := by
    intro s hs hsp0 e he
    have hr : s < base.length := by omega
    have hsp := hspec.2.2.2.2 s hr
    have hs0 : base.length - base.length + s = s := by omega
    have hsp1 : ∀ e' ∈ lookupEids (buildTopo t piL splits extra).2.2.2 s, e' < ps.length := by
      intro e' he'
      have h1 : 0 ≤ e' ∧ e' < 0 + ps.length := hsp.1 e' (by simpa [buildTopo, hs0] using he')
      omega
    have hsp2 : (lookupEids (buildTopo t piL splits extra).2.2.2 s).map (fun e' =>
        if h : e' < ps.length then (ps[e']'h).walk.length else 0) =
        (segPieces s hs).map fun p => p.walk.length := by
      have h2 := hsp.2
      simp only [hs0, Nat.sub_zero] at h2
      exact h2
    have hlen_map : ((lookupEids (buildTopo t piL splits extra).2.2.2 s).map fun e' => edgeLenNat RM e') =
        (segPieces s hs).map fun p => p.walk.length := by
      rw [← hsp2]
      refine List.map_congr_left fun e' he' => ?_
      have hlt' : e' < ps.length := hsp1 e' he'
      rw [dif_pos hlt', hRM_len e' hlt']
    have hlen1 : (segPieces s hs).length = 1 := hseg_one s hs hsp0
    cases hpl : segPieces s hs with
    | nil => rw [hpl] at hlen1; simp at hlen1
    | cons p rest =>
      cases rest with
      | cons _ _ => rw [hpl] at hlen1; simp at hlen1
      | nil =>
        have hsum_eq := hseg_len s hs
        rw [hpl] at hsum_eq hlen_map
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum_eq hlen_map
        have hmem : edgeLenNat RM e ∈ [p.walk.length] := by
          rw [← hlen_map]; exact List.mem_map_of_mem he
        rw [List.mem_singleton.mp hmem, hsum_eq]
  have hsh : ∀ e ∈ shortSegs.flatMap (lookupEids (buildTopo t piL splits extra).2.2.2),
      e < (allP.map fun p => (p.u, p.v)).length → edgeLenNat RM e = 1 := by
    intro e he _
    rcases List.mem_flatMap.mp he with ⟨s, hs_in, he_in⟩
    have hs : s < 2 * t := hmem_lookup_lt s e he_in
    obtain ⟨hsp0, hnl⟩ := hshort_unsplit s hs_in hs
    rw [hlookup_unsplit s hs hsp0 e he_in]
    have hpos := cfg.hseg_pos ⟨s, hs⟩
    unfold SegConfig.IsLong at hnl
    omega
  have hlg : ∀ e ∈ longSegs.flatMap (lookupEids (buildTopo t piL splits extra).2.2.2),
      e < (allP.map fun p => (p.u, p.v)).length → 2 ≤ edgeLenNat RM e := by
    intro e he _
    rcases List.mem_flatMap.mp he with ⟨s, hs_in, he_in⟩
    have hs : s < 2 * t := hmem_lookup_lt s e he_in
    obtain ⟨hsp0, hlong⟩ := hlong_unsplit s hs_in hs
    rw [hlookup_unsplit s hs hsp0 e he_in]
    exact hlong
  exact farkas_unsat RM cfg.hL3 cfg.hLmax
    (buildTopo t piL splits extra).2.1 (buildTopo t piL splits extra).2.2.1
    (shortSegs.flatMap (lookupEids (buildTopo t piL splits extra).2.2.2))
    (longSegs.flatMap (lookupEids (buildTopo t piL splits extra).2.2.2))
    hC hD hsh hlg cert (hed_eq ▸ hcheck)

end SmithProof

namespace SmithProof

open OMA.R_smith_longest_cycles_conjecture_R1
open OMA.S_smith_longest_cycles_conjecture

-- ============================================================================
-- Section 7: Concrete 5-Topology Refutations & Cherry/Disj Dichotomies
-- ============================================================================

lemma baseSegList_getD {t : ℕ} (ht : 2 ≤ t) (pi : Equiv.Perm (Fin t)) (s : ℕ) (hs : s < 2 * t) :
    (baseSegList t (permToList t pi)).getD s (0, 0) =
    ((segStartOf t pi ⟨s, hs⟩).1, (segEndOf t ht pi ⟨s, hs⟩).1) := by
  have hs' : s < (baseSegList t (permToList t pi)).length := by rw [baseSegList_length]; exact hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
  exact baseSegList_getElem ht pi ⟨s, hs⟩

def extendW {n t : ℕ} (W : Fin t → Fin n) (extras : List (Fin n)) (k : Fin (t + extras.length)) : Fin n :=
  if h : k.1 < t then W ⟨k.1, h⟩ else extras[k.1 - t]'(by omega)

lemma extendW_lt {n t : ℕ} (W : Fin t → Fin n) (extras : List (Fin n)) (i : Fin t) :
    extendW W extras ⟨i.1, by omega⟩ = W i := by
  simp [extendW, i.2]

lemma extendW_ge {n t : ℕ} (W : Fin t → Fin n) (extras : List (Fin n)) (r : ℕ) (hr : r < extras.length) :
    extendW W extras ⟨t + r, by omega⟩ = extras[r]'hr := by
  have hnot : ¬ t + r < t := by omega
  simp [extendW, hnot]

lemma extendW_inj {n t : ℕ} (W : Fin t → Fin n) (hW : Function.Injective W)
    (extras : List (Fin n)) (hnd : extras.Nodup) (hdisj : ∀ x ∈ extras, x ∉ Set.range W) :
    Function.Injective (extendW W extras) := by
  intro i j hij
  unfold extendW at hij
  by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
  · rw [dif_pos hi, dif_pos hj] at hij
    exact Fin.ext (by simpa using congr_arg Fin.val (hW hij))
  · rw [dif_pos hi, dif_neg hj] at hij
    exact False.elim (hdisj _ (List.getElem_mem _) ⟨⟨i.1, hi⟩, hij⟩)
  · rw [dif_neg hi, dif_pos hj] at hij
    exact False.elim (hdisj _ (List.getElem_mem _) ⟨⟨j.1, hj⟩, hij.symm⟩)
  · rw [dif_neg hi, dif_neg hj] at hij
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext (by omega)

lemma mem_range_extendW_iff {n t : ℕ} (W : Fin t → Fin n) (extras : List (Fin n)) (w : Fin n) :
    w ∈ Set.range (extendW W extras) ↔ w ∈ Set.range W ∨ w ∈ extras := by
  constructor
  · rintro ⟨k, rfl⟩
    unfold extendW
    split_ifs with h
    · exact Or.inl ⟨⟨k.1, h⟩, rfl⟩
    · exact Or.inr (List.getElem_mem _)
  · rintro (⟨i, rfl⟩ | hx)
    · exact ⟨⟨i.1, by omega⟩, extendW_lt W extras i⟩
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨t + r, by omega⟩, extendW_ge W extras r hr⟩

lemma append_pieces_disj {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    (ps ex : List (PieceWalk G phi))
    (hps : ∀ (i j : Fin ps.length), i ≠ j → ∀ w,
      w ∈ (ps[i.1]'i.2).walk.support → w ∈ (ps[j.1]'j.2).walk.support → w ∈ Set.range phi)
    (hex : ∀ (i j : Fin ex.length), i ≠ j → ∀ w,
      w ∈ (ex[i.1]'i.2).walk.support → w ∈ (ex[j.1]'j.2).walk.support → w ∈ Set.range phi)
    (hcross : ∀ p ∈ ps, ∀ q ∈ ex, ∀ w,
      w ∈ p.walk.support → w ∈ q.walk.support → w ∈ Set.range phi) :
    ∀ (i j : Fin (ps ++ ex).length), i ≠ j → ∀ w,
      w ∈ ((ps ++ ex)[i.1]'i.2).walk.support → w ∈ ((ps ++ ex)[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  intro i j hij w hwi hwj
  have hlen : (ps ++ ex).length = ps.length + ex.length := List.length_append
  by_cases hi : i.1 < ps.length <;> by_cases hj : j.1 < ps.length
  · rw [List.getElem_append_left hi] at hwi
    rw [List.getElem_append_left hj] at hwj
    exact hps ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congr_arg Fin.val h))) w hwi hwj
  · have hj' : j.1 - ps.length < ex.length := by omega
    rw [List.getElem_append_left hi] at hwi
    rw [List.getElem_append_right (Nat.not_lt.mp hj)] at hwj
    exact hcross _ (List.getElem_mem hi) _ (List.getElem_mem hj') w hwi hwj
  · have hi' : i.1 - ps.length < ex.length := by omega
    rw [List.getElem_append_right (Nat.not_lt.mp hi)] at hwi
    rw [List.getElem_append_left hj] at hwj
    exact hcross _ (List.getElem_mem hj) _ (List.getElem_mem hi') w hwj hwi
  · have hi' : i.1 - ps.length < ex.length := by omega
    have hj' : j.1 - ps.length < ex.length := by omega
    rw [List.getElem_append_right (Nat.not_lt.mp hi)] at hwi
    rw [List.getElem_append_right (Nat.not_lt.mp hj)] at hwj
    exact hex ⟨i.1 - ps.length, hi'⟩ ⟨j.1 - ps.length, hj'⟩
      (fun h => hij (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))) w hwi hwj

lemma pieces_disj_eq {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    {l1 l2 : List (PieceWalk G phi)} (h : l2 = l1)
    (h1 : ∀ (i j : Fin l1.length), i ≠ j → ∀ w,
      w ∈ (l1[i.1]'i.2).walk.support → w ∈ (l1[j.1]'j.2).walk.support → w ∈ Set.range phi) :
    ∀ (i j : Fin l2.length), i ≠ j → ∀ w,
      w ∈ (l2[i.1]'i.2).walk.support → w ∈ (l2[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  subst h; exact h1

lemma flatMap_pieces_disj {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    (l : List ℕ) (hnd : l.Nodup) (f : ℕ → List (PieceWalk G phi))
    (hwithin : ∀ s ∈ l, ∀ (i j : Fin (f s).length), i ≠ j → ∀ w,
      w ∈ ((f s)[i.1]'i.2).walk.support → w ∈ ((f s)[j.1]'j.2).walk.support → w ∈ Set.range phi)
    (hbetween : ∀ s1 ∈ l, ∀ s2 ∈ l, s1 ≠ s2 → ∀ a ∈ f s1, ∀ b ∈ f s2, ∀ w,
      w ∈ a.walk.support → w ∈ b.walk.support → w ∈ Set.range phi) :
    ∀ (i j : Fin (l.flatMap f).length), i ≠ j → ∀ w,
      w ∈ ((l.flatMap f)[i.1]'i.2).walk.support → w ∈ ((l.flatMap f)[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  induction l with
  | nil => intro i; exact Fin.elim0 i
  | cons s rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hs_not, hrest_nd⟩
    have hih := ih hrest_nd
      (fun s' hs' => hwithin s' (List.mem_cons_of_mem _ hs'))
      (fun s1 hs1 s2 hs2 => hbetween s1 (List.mem_cons_of_mem _ hs1) s2 (List.mem_cons_of_mem _ hs2))
    have hstep := append_pieces_disj (f s) (rest.flatMap f) (hwithin s (List.mem_cons_self ..)) hih (by
      intro p hp q hq w hwp hwq
      rcases List.mem_flatMap.mp hq with ⟨s2, hs2_in, hq_in⟩
      have hne : s ≠ s2 := fun h => hs_not (h ▸ hs2_in)
      exact hbetween s (List.mem_cons_self ..) s2 (List.mem_cons_of_mem _ hs2_in) hne p hp q hq_in w hwp hwq)
    have htr : ∀ (l1 l2 : List (PieceWalk G phi)), l1 = l2 →
        (∀ (i j : Fin l1.length), i ≠ j → ∀ w,
          w ∈ (l1[i.1]'i.2).walk.support → w ∈ (l1[j.1]'j.2).walk.support → w ∈ Set.range phi) →
        (∀ (i j : Fin l2.length), i ≠ j → ∀ w,
          w ∈ (l2[i.1]'i.2).walk.support → w ∈ (l2[j.1]'j.2).walk.support → w ∈ Set.range phi) := by
      rintro l1 _ rfl h; exact h
    exact htr _ _ (List.flatMap_cons.symm) hstep

lemma singleton_pieces_disj {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    (p : PieceWalk G phi) :
    ∀ (i j : Fin ([p] : List (PieceWalk G phi)).length), i ≠ j → ∀ w,
      w ∈ (([p] : List (PieceWalk G phi))[i.1]'i.2).walk.support →
      w ∈ (([p] : List (PieceWalk G phi))[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij
  simp only [List.length_singleton] at hiv hjv
  exact False.elim (hij (Fin.ext (by dsimp; omega)))

lemma pair_pieces_disj {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    (p1 p2 : PieceWalk G phi)
    (h12 : ∀ w, w ∈ p1.walk.support → w ∈ p2.walk.support → w ∈ Set.range phi) :
    ∀ (i j : Fin ([p1, p2] : List (PieceWalk G phi)).length), i ≠ j → ∀ w,
      w ∈ (([p1, p2] : List (PieceWalk G phi))[i.1]'i.2).walk.support →
      w ∈ (([p1, p2] : List (PieceWalk G phi))[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij w hwi hwj
  simp only [List.length_cons, List.length_nil] at hiv hjv
  interval_cases iv <;> interval_cases jv
  · exact False.elim (hij rfl)
  · exact h12 w hwi hwj
  · exact h12 w hwj hwi
  · exact False.elim (hij rfl)

lemma triple_pieces_disj {n nv : ℕ} {G : SimpleGraph (Fin n)} {phi : Fin nv → Fin n}
    (p1 p2 p3 : PieceWalk G phi)
    (h12 : ∀ w, w ∈ p1.walk.support → w ∈ p2.walk.support → w ∈ Set.range phi)
    (h23 : ∀ w, w ∈ p2.walk.support → w ∈ p3.walk.support → w ∈ Set.range phi)
    (h13 : ∀ w, w ∈ p1.walk.support → w ∈ p3.walk.support → w ∈ Set.range phi) :
    ∀ (i j : Fin ([p1, p2, p3] : List (PieceWalk G phi)).length), i ≠ j → ∀ w,
      w ∈ (([p1, p2, p3] : List (PieceWalk G phi))[i.1]'i.2).walk.support →
      w ∈ (([p1, p2, p3] : List (PieceWalk G phi))[j.1]'j.2).walk.support → w ∈ Set.range phi := by
  rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij w hwi hwj
  simp only [List.length_cons, List.length_nil] at hiv hjv
  interval_cases iv <;> interval_cases jv
  · exact False.elim (hij rfl)
  · exact h12 w hwi hwj
  · exact h13 w hwi hwj
  · exact h12 w hwj hwi
  · exact False.elim (hij rfl)
  · exact h23 w hwi hwj
  · exact h13 w hwj hwi
  · exact h23 w hwj hwi
  · exact False.elim (hij rfl)

def unsplitSegPiece {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (extras : List (Fin n)) (s : Fin (2 * t))
    (hno : ∀ x ∈ extras, x ∉ cfg.segInter s) :
    PieceWalk G (extendW cfg.W extras) where
  u := (segStartOf t cfg.pi s).1
  v := (segEndOf t cfg.ht cfg.pi s).1
  hu := by have := (segStartOf t cfg.pi s).2; omega
  hv := by have := (segEndOf t cfg.ht cfg.pi s).2; omega
  hne := fun h => segStartOf_ne_segEndOf cfg.ht cfg.pi s (Fin.ext h)
  walk := (cfg.segWalk s).copy (extendW_lt cfg.W extras _).symm (extendW_lt cfg.W extras _).symm
  hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path s).support_nodup
  hpos := by rw [SimpleGraph.Walk.length_copy]; exact cfg.hseg_pos s
  hV := by
    intro w hw hwR
    rw [SimpleGraph.Walk.support_copy] at hw
    rw [mem_range_extendW_iff] at hwR
    rcases hwR with hwW | hwx
    · rcases cfg.hseg_W s w hw hwW with h1 | h2
      · left; exact h1.trans (extendW_lt cfg.W extras _).symm
      · right; exact h2.trans (extendW_lt cfg.W extras _).symm
    · by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hw ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · left; exact h1.trans (extendW_lt cfg.W extras _).symm
        · right; exact h2.trans (extendW_lt cfg.W extras _).symm
      · exact False.elim (hno w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw, hwW⟩))

lemma splitOneSegPieces {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (extras : List (Fin n)) (s : Fin (2 * t)) (r : ℕ) (hr : r < extras.length)
    (ha : extras[r]'hr ∈ cfg.segInter s)
    (honly : ∀ x ∈ extras, x ∈ cfg.segInter s → x = extras[r]'hr) :
    ∃ (p1 p2 : PieceWalk G (extendW cfg.W extras)),
      p1.u = (segStartOf t cfg.pi s).1 ∧ p1.v = t + r ∧
      p2.u = t + r ∧ p2.v = (segEndOf t cfg.ht cfg.pi s).1 ∧
      p1.walk.length + p2.walk.length = (cfg.segWalk s).length ∧
      (∀ w ∈ p1.walk.support, w ∈ (cfg.segWalk s).support) ∧
      (∀ w ∈ p2.walk.support, w ∈ (cfg.segWalk s).support) ∧
      (∀ w, w ∈ p1.walk.support → w ∈ p2.walk.support → w ∈ Set.range (extendW cfg.W extras)) := by
  have ha_sup : extras[r]'hr ∈ (cfg.segWalk s).support := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  have ha_noW : extras[r]'hr ∉ cfg.WFinset := (Finset.mem_filter.mp ha).2
  have hau : extras[r]'hr ≠ cfg.W (segStartOf t cfg.pi s) := fun h =>
    ha_noW (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
  have hav : extras[r]'hr ≠ cfg.W (segEndOf t cfg.ht cfg.pi s) := fun h =>
    ha_noW (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
  obtain ⟨w1, w2, hw1, hw2, hpos1, hpos2, hlen, hsub1, hsub2, hinter⟩ :=
    split_walk_one (cfg.segWalk s) (cfg.hseg_path s) ha_sup hau hav
  let p1 : PieceWalk G (extendW cfg.W extras) := {
    u := (segStartOf t cfg.pi s).1, v := t + r
    hu := by have := (segStartOf t cfg.pi s).2; omega, hv := by omega
    hne := by have := (segStartOf t cfg.pi s).2; omega
    walk := w1.copy (extendW_lt cfg.W extras _).symm (extendW_ge cfg.W extras r hr).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hw1.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos1
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hws := hsub1 w hw
      by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · left; exact h1.trans (extendW_lt cfg.W extras _).symm
        · exfalso
          have : w = extras[r]'hr := hinter w hw (h2 ▸ w2.end_mem_support)
          exact hav (this.symm.trans h2)
      · rcases hwR with hwW' | hwx
        · exact False.elim (hwW ((cfg.mem_WFinset_iff w).mpr hwW'))
        · right; rw [extendW_ge cfg.W extras r hr]
          exact honly w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, hwW⟩)
  }
  let p2 : PieceWalk G (extendW cfg.W extras) := {
    u := t + r, v := (segEndOf t cfg.ht cfg.pi s).1
    hu := by omega, hv := by have := (segEndOf t cfg.ht cfg.pi s).2; omega
    hne := by have := (segEndOf t cfg.ht cfg.pi s).2; omega
    walk := w2.copy (extendW_ge cfg.W extras r hr).symm (extendW_lt cfg.W extras _).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hw2.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos2
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hws := hsub2 w hw
      by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · exfalso
          have : w = extras[r]'hr := hinter w (h1 ▸ w1.start_mem_support) hw
          exact hau (this.symm.trans h1)
        · right; exact h2.trans (extendW_lt cfg.W extras _).symm
      · rcases hwR with hwW' | hwx
        · exact False.elim (hwW ((cfg.mem_WFinset_iff w).mpr hwW'))
        · left; rw [extendW_ge cfg.W extras r hr]
          exact honly w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, hwW⟩)
  }
  refine ⟨p1, p2, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [p1, p2, hlen]
  · intro w hw; simp only [p1, SimpleGraph.Walk.support_copy] at hw; exact hsub1 w hw
  · intro w hw; simp only [p2, SimpleGraph.Walk.support_copy] at hw; exact hsub2 w hw
  · intro w hw1' hw2'
    simp only [p1, p2, SimpleGraph.Walk.support_copy] at hw1' hw2'
    rw [hinter w hw1' hw2', mem_range_extendW_iff]
    exact Or.inr (List.getElem_mem hr)

lemma splitTwoSegPieces {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (extras : List (Fin n)) (s : Fin (2 * t)) (r1 r2 : ℕ) (hr1 : r1 < extras.length) (hr2 : r2 < extras.length)
    (hne : r1 ≠ r2)
    (w1 : G.Walk (cfg.W (segStartOf t cfg.pi s)) (extras[r1]'hr1))
    (w2 : G.Walk (extras[r1]'hr1) (extras[r2]'hr2))
    (w3 : G.Walk (extras[r2]'hr2) (cfg.W (segEndOf t cfg.ht cfg.pi s)))
    (hw1 : w1.IsPath) (hw2 : w2.IsPath) (hw3 : w3.IsPath)
    (hpos1 : 1 ≤ w1.length) (hpos2 : 1 ≤ w2.length) (hpos3 : 1 ≤ w3.length)
    (hlen : w1.length + w2.length + w3.length = (cfg.segWalk s).length)
    (hsub1 : ∀ w ∈ w1.support, w ∈ (cfg.segWalk s).support)
    (hsub2 : ∀ w ∈ w2.support, w ∈ (cfg.segWalk s).support)
    (hsub3 : ∀ w ∈ w3.support, w ∈ (cfg.segWalk s).support)
    (h12 : ∀ w, w ∈ w1.support → w ∈ w2.support → w = extras[r1]'hr1)
    (h23 : ∀ w, w ∈ w2.support → w ∈ w3.support → w = extras[r2]'hr2)
    (h13 : ∀ w, w ∈ w1.support → w ∉ w3.support)
    (hb1 : extras[r1]'hr1 ∈ cfg.segInter s) (hb2 : extras[r2]'hr2 ∈ cfg.segInter s)
    (honly : ∀ x ∈ extras, x ∈ cfg.segInter s → x = extras[r1]'hr1 ∨ x = extras[r2]'hr2) :
    ∃ (p1 p2 p3 : PieceWalk G (extendW cfg.W extras)),
      p1.u = (segStartOf t cfg.pi s).1 ∧ p1.v = t + r1 ∧
      p2.u = t + r1 ∧ p2.v = t + r2 ∧
      p3.u = t + r2 ∧ p3.v = (segEndOf t cfg.ht cfg.pi s).1 ∧
      p1.walk.length + p2.walk.length + p3.walk.length = (cfg.segWalk s).length ∧
      (∀ w ∈ p1.walk.support, w ∈ (cfg.segWalk s).support) ∧
      (∀ w ∈ p2.walk.support, w ∈ (cfg.segWalk s).support) ∧
      (∀ w ∈ p3.walk.support, w ∈ (cfg.segWalk s).support) ∧
      (∀ w, w ∈ p1.walk.support → w ∈ p2.walk.support → w ∈ Set.range (extendW cfg.W extras)) ∧
      (∀ w, w ∈ p2.walk.support → w ∈ p3.walk.support → w ∈ Set.range (extendW cfg.W extras)) ∧
      (∀ w, w ∈ p1.walk.support → w ∈ p3.walk.support → w ∈ Set.range (extendW cfg.W extras)) := by
  have hb1_noW : extras[r1]'hr1 ∉ cfg.WFinset := (Finset.mem_filter.mp hb1).2
  have hb2_noW : extras[r2]'hr2 ∉ cfg.WFinset := (Finset.mem_filter.mp hb2).2
  have hb1u : extras[r1]'hr1 ≠ cfg.W (segStartOf t cfg.pi s) := fun h =>
    hb1_noW (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
  have hb2v : extras[r2]'hr2 ≠ cfg.W (segEndOf t cfg.ht cfg.pi s) := fun h =>
    hb2_noW (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
  let p1 : PieceWalk G (extendW cfg.W extras) := {
    u := (segStartOf t cfg.pi s).1, v := t + r1
    hu := by have := (segStartOf t cfg.pi s).2; omega, hv := by omega
    hne := by have := (segStartOf t cfg.pi s).2; omega
    walk := w1.copy (extendW_lt cfg.W extras _).symm (extendW_ge cfg.W extras r1 hr1).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hw1.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos1
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hws := hsub1 w hw
      by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · left; exact h1.trans (extendW_lt cfg.W extras _).symm
        · exact False.elim (h13 w hw (h2 ▸ w3.end_mem_support))
      · rcases hwR with hwW' | hwx
        · exact False.elim (hwW ((cfg.mem_WFinset_iff w).mpr hwW'))
        · rcases honly w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, hwW⟩) with rfl | rfl
          · right; rw [extendW_ge]
          · exact False.elim (h13 _ hw w3.start_mem_support)
  }
  let p2 : PieceWalk G (extendW cfg.W extras) := {
    u := t + r1, v := t + r2, hu := by omega, hv := by omega, hne := by omega
    walk := w2.copy (extendW_ge cfg.W extras r1 hr1).symm (extendW_ge cfg.W extras r2 hr2).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hw2.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos2
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hws := hsub2 w hw
      by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · exact False.elim (hb1u ((h12 w (h1 ▸ w1.start_mem_support) hw).symm.trans h1))
        · exact False.elim (hb2v ((h23 w hw (h2 ▸ w3.end_mem_support)).symm.trans h2))
      · rcases hwR with hwW' | hwx
        · exact False.elim (hwW ((cfg.mem_WFinset_iff w).mpr hwW'))
        · rcases honly w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, hwW⟩) with rfl | rfl
          · left; rw [extendW_ge]
          · right; rw [extendW_ge]
  }
  let p3 : PieceWalk G (extendW cfg.W extras) := {
    u := t + r2, v := (segEndOf t cfg.ht cfg.pi s).1
    hu := by omega, hv := by have := (segEndOf t cfg.ht cfg.pi s).2; omega
    hne := by have := (segEndOf t cfg.ht cfg.pi s).2; omega
    walk := w3.copy (extendW_ge cfg.W extras r2 hr2).symm (extendW_lt cfg.W extras _).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hw3.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos3
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hws := hsub3 w hw
      by_cases hwW : w ∈ cfg.WFinset
      · rcases cfg.hseg_W s w hws ((cfg.mem_WFinset_iff w).mp hwW) with h1 | h2
        · exact False.elim (h13 w (h1 ▸ w1.start_mem_support) hw)
        · right; exact h2.trans (extendW_lt cfg.W extras _).symm
      · rcases hwR with hwW' | hwx
        · exact False.elim (hwW ((cfg.mem_WFinset_iff w).mpr hwW'))
        · rcases honly w hwx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, hwW⟩) with rfl | rfl
          · exact False.elim (h13 _ w1.end_mem_support hw)
          · left; rw [extendW_ge]
  }
  refine ⟨p1, p2, p3, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p1, p2, p3, hlen]
  · intro w hw; simp only [p1, SimpleGraph.Walk.support_copy] at hw; exact hsub1 w hw
  · intro w hw; simp only [p2, SimpleGraph.Walk.support_copy] at hw; exact hsub2 w hw
  · intro w hw; simp only [p3, SimpleGraph.Walk.support_copy] at hw; exact hsub3 w hw
  · intro w h1 h2; simp only [p1, p2, SimpleGraph.Walk.support_copy] at h1 h2
    rw [h12 w h1 h2, mem_range_extendW_iff]; exact Or.inr (List.getElem_mem hr1)
  · intro w h2 h3; simp only [p2, p3, SimpleGraph.Walk.support_copy] at h2 h3
    rw [h23 w h2 h3, mem_range_extendW_iff]; exact Or.inr (List.getElem_mem hr2)
  · intro w h1 h3; simp only [p1, p3, SimpleGraph.Walk.support_copy] at h1 h3
    exact False.elim (h13 w h1 h3)

lemma bridgePiece {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (extras : List (Fin n)) (r1 r2 : ℕ) (hr1 : r1 < extras.length) (hr2 : r2 < extras.length)
    (hne : r1 ≠ r2)
    (P : G.Walk (extras[r1]'hr1) (extras[r2]'hr2)) (hP : P.IsPath) (hpos : 1 ≤ P.length)
    (hAV : ∀ w ∈ P.support, w ∈ cfg.allVerts → w = extras[r1]'hr1 ∨ w = extras[r2]'hr2)
    (hex_sub : ∀ x ∈ extras, x ∈ cfg.allVerts) :
    ∃ p : PieceWalk G (extendW cfg.W extras),
      p.u = t + r1 ∧ p.v = t + r2 ∧ (∀ w, w ∈ p.walk.support ↔ w ∈ P.support) := by
  let p : PieceWalk G (extendW cfg.W extras) := {
    u := t + r1, v := t + r2, hu := by omega, hv := by omega, hne := by omega
    walk := P.copy (extendW_ge cfg.W extras r1 hr1).symm (extendW_ge cfg.W extras r2 hr2).symm
    hpath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hP.support_nodup
    hpos := by rw [SimpleGraph.Walk.length_copy]; exact hpos
    hV := by
      intro w hw hwR
      rw [SimpleGraph.Walk.support_copy] at hw; rw [mem_range_extendW_iff] at hwR
      have hwAV : w ∈ cfg.allVerts := by
        rcases hwR with ⟨i, rfl⟩ | hwx
        · exact Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _,
            List.mem_toFinset.mpr (by simpa [segStartOf, i.2] using (cfg.segWalk ⟨i.1, by omega⟩).start_mem_support)⟩
        · exact hex_sub w hwx
      rcases hAV w hw hwAV with h1 | h2
      · left; rw [h1, extendW_ge]
      · right; rw [h2, extendW_ge]
  }
  exact ⟨p, rfl, rfl, fun w => by simp [p]⟩

lemma SegConfig.segInter_sub_allVerts {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) {w : Fin n} (hw : w ∈ cfg.segInter s) : w ∈ cfg.allVerts :=
  Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, (Finset.mem_filter.mp hw).1⟩

lemma SegConfig.segInter_not_rangeW {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) {w : Fin n} (hw : w ∈ cfg.segInter s) : w ∉ Set.range cfg.W :=
  fun h => (Finset.mem_filter.mp hw).2 ((cfg.mem_WFinset_iff w).mpr h)

lemma SegConfig.segWalk_sub_allVerts {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s : Fin (2 * t)) {w : Fin n} (hw : w ∈ (cfg.segWalk s).support) : w ∈ cfg.allVerts :=
  Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, List.mem_toFinset.mpr hw⟩

-- 1. Concrete Topo0 refutation
lemma SegConfig.refute_topo0 {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (shortSegs longSegs : List ℕ)
    (hshort : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, ¬ cfg.IsLong ⟨s, hs⟩)
    (hlong : ∀ s ∈ longSegs, ∀ hs : s < 2 * t, cfg.IsLong ⟨s, hs⟩)
    (cert : FarkasCert)
    (hcheck : let res := topo0Spec t (permToList t cfg.pi)
      checkFarkas res.1 res.2.1 res.2.2.1
        (shortSegs.flatMap (lookupEids res.2.2.2))
        (longSegs.flatMap (lookupEids res.2.2.2)) cert = true) :
    False := by
  let phi := extendW cfg.W []
  have hphi_inj : Function.Injective phi := extendW_inj cfg.W cfg.hW_inj [] List.nodup_nil (by simp)
  let segP : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi) := fun s hs =>
    [unsplitSegPiece cfg [] ⟨s, hs⟩ (by simp)]
  refine cfg.refute_subdivided (fun _ => []) [] phi hphi_inj segP [] ?_ ?_ ?_ rfl ?_
    shortSegs longSegs (fun s hm hs => ⟨rfl, hshort s hm hs⟩) (fun s hm hs => ⟨rfl, hlong s hm hs⟩)
    cert hcheck
  · intro s hs; rw [baseSegList_getD cfg.ht cfg.pi s hs]; simp [segP, unsplitSegPiece]
  · intro s hs; simp [segP, unsplitSegPiece]
  · intro s hs _; rfl
  · refine append_pieces_disj _ [] ?_ (fun i => Fin.elim0 i) (by simp)
    refine flatMap_pieces_disj (List.range (2 * t)) List.nodup_range _ ?_ ?_
    · intro s hs
      have hlt : s < 2 * t := List.mem_range.mp hs
      exact pieces_disj_eq (by simp [hlt, segP]; rfl) (singleton_pieces_disj _)
    · intro s1 hs1 s2 hs2 hne a ha b hb w hwa hwb
      have h1 : s1 < 2 * t := List.mem_range.mp hs1
      have h2 : s2 < 2 * t := List.mem_range.mp hs2
      simp only [dif_pos h1, dif_pos h2, segP, List.mem_singleton] at ha hb
      subst ha; subst hb
      simp only [unsplitSegPiece, SimpleGraph.Walk.support_copy] at hwa hwb
      rw [mem_range_extendW_iff]
      exact Or.inl (cfg.hseg_disj ⟨s1, h1⟩ ⟨s2, h2⟩ (fun h => hne (congr_arg Fin.val h)) w hwa hwb)

-- 2. Concrete Topo1 refutation
lemma SegConfig.refute_topo1 {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s1 s2 : Fin (2 * t)) (hbr : cfg.HasBridge s1 s2)
    (shortSegs : List ℕ)
    (hshort : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, ¬ cfg.IsLong ⟨s, hs⟩)
    (cert : FarkasCert)
    (hcheck : let res := topo1Spec t (permToList t cfg.pi) s1.1 s2.1
      checkFarkas res.1 res.2.1 res.2.2.1
        (shortSegs.flatMap (lookupEids res.2.2.2)) [] cert = true) :
    False := by
  classical
  rcases hbr with ⟨hne12, a, b, P, ha, hb, hP, hP_pos, hP_AV⟩
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp (cfg.segInter_disj hne12) ha (h ▸ hb)
  let extras : List (Fin n) := [a, b]
  have hnd_ex : extras.Nodup := by simp [extras, hab]
  have hex_noW : ∀ x ∈ extras, x ∉ Set.range cfg.W := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact cfg.segInter_not_rangeW s1 ha
    · exact cfg.segInter_not_rangeW s2 hb
  let phi := extendW cfg.W extras
  have hphi_inj := extendW_inj cfg.W cfg.hW_inj extras hnd_ex hex_noW
  obtain ⟨p1a, p1b, hu1a, hv1a, hu1b, hv1b, hlen1, hsub1a, hsub1b, hinter1⟩ :=
    splitOneSegPieces cfg extras s1 0 (by simp [extras]) ha (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj hne12) hxs hb))
  obtain ⟨p2a, p2b, hu2a, hv2a, hu2b, hv2b, hlen2, hsub2a, hsub2b, hinter2⟩ :=
    splitOneSegPieces cfg extras s2 1 (by simp [extras]) hb (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj hne12) ha hxs)
      · rfl)
  obtain ⟨pP, huP, hvP, hsupP⟩ := bridgePiece cfg extras 0 1 (by simp [extras]) (by simp [extras])
    (by omega) P hP hP_pos hP_AV (by
      intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact cfg.segInter_sub_allVerts s1 ha
      · exact cfg.segInter_sub_allVerts s2 hb)
  let splits : ℕ → List ℕ := fun s => if s == s1.1 then [t] else if s == s2.1 then [t + 1] else []
  let segP : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi) := fun s hs =>
    if h1 : s = s1.1 then [p1a, p1b]
    else if h2 : s = s2.1 then [p2a, p2b]
    else [unsplitSegPiece cfg extras ⟨s, hs⟩ (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h1 (congr_arg Fin.val h))) hxs ha
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h2 (congr_arg Fin.val h))) hxs hb)]
  have hseg_sub : ∀ s (hs : s < 2 * t), ∀ p ∈ segP s hs, ∀ w ∈ p.walk.support, w ∈ (cfg.segWalk ⟨s, hs⟩).support := by
    intro s hs p hp w hw; dsimp only [segP] at hp
    rcases eq_or_ne s s1.1 with rfl | h1
    · rw [dif_pos rfl] at hp; rw [show (⟨s1.1, hs⟩ : Fin (2 * t)) = s1 from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hsub1a w hw
      · exact hsub1b w hw
    · rw [dif_neg h1] at hp
      rcases eq_or_ne s s2.1 with rfl | h2
      · rw [dif_pos rfl] at hp; rw [show (⟨s2.1, hs⟩ : Fin (2 * t)) = s2 from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsub2a w hw
        · exact hsub2b w hw
      · rw [dif_neg h2, List.mem_singleton] at hp; subst hp; simpa [unsplitSegPiece] using hw
  refine cfg.refute_subdivided splits [(t, t + 1)] phi hphi_inj segP [pP] ?_ ?_ ?_ ?_ ?_
    shortSegs [] ?_ (by simp) cert hcheck
  · intro s hs; rw [baseSegList_getD cfg.ht cfg.pi s hs]
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [segP, splits, hu1a, hv1a, hu1b, hv1b]
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [segP, splits, h1, hu2a, hv2a, hu2b, hv2b]
      · simp [segP, splits, h1, h2, unsplitSegPiece]
  · intro s hs
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [segP, hlen1]
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [segP, h1, hlen2]
      · simp [segP, h1, h2, unsplitSegPiece]
  · intro s hs hsp
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [splits] at hsp
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [splits, h1] at hsp
      · simp [segP, h1, h2]
  · simp [huP, hvP]
  · refine append_pieces_disj _ [pP] ?_ (singleton_pieces_disj pP) ?_
    · refine flatMap_pieces_disj (List.range (2 * t)) List.nodup_range _ ?_ ?_
      · intro s hs
        have hlt : s < 2 * t := List.mem_range.mp hs
        rcases eq_or_ne s s1.1 with rfl | h1
        · exact pieces_disj_eq (by simp [hlt, segP]) (pair_pieces_disj p1a p1b hinter1)
        · rcases eq_or_ne s s2.1 with rfl | h2
          · exact pieces_disj_eq (by simp [hlt, segP, h1]) (pair_pieces_disj p2a p2b hinter2)
          · exact pieces_disj_eq (by simp [hlt, segP, h1, h2]; rfl) (singleton_pieces_disj _)
      · intro s1' hs1' s2' hs2' hne a' ha' b' hb' w hwa hwb
        have h1 : s1' < 2 * t := List.mem_range.mp hs1'; have h2 : s2' < 2 * t := List.mem_range.mp hs2'
        simp only [dif_pos h1] at ha'; simp only [dif_pos h2] at hb'
        rw [mem_range_extendW_iff]
        exact Or.inl (cfg.hseg_disj ⟨s1', h1⟩ ⟨s2', h2⟩ (fun h => hne (congr_arg Fin.val h)) w
          (hseg_sub s1' h1 a' ha' w hwa) (hseg_sub s2' h2 b' hb' w hwb))
    · intro p hp q hq w hwp hwq
      rw [List.mem_singleton] at hq; subst hq
      rcases List.mem_flatMap.mp hp with ⟨s, hs_r, hp_in⟩
      have hs : s < 2 * t := List.mem_range.mp hs_r; simp only [dif_pos hs] at hp_in
      have hwAV := cfg.segWalk_sub_allVerts ⟨s, hs⟩ (hseg_sub s hs p hp_in w hwp)
      rw [mem_range_extendW_iff]
      rcases hP_AV w ((hsupP w).mp hwq) hwAV with rfl | rfl <;> exact Or.inr (by simp [extras])
  · intro s hs_in hs
    have hnl := hshort s hs_in hs
    have hne1 : s ≠ s1.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s1 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s1).mp ⟨a, ha⟩)
    have hne2 : s ≠ s2.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s2 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s2).mp ⟨b, hb⟩)
    exact ⟨by simp [splits, hne1, hne2], hnl⟩

-- Helper: two bridges sharing an internal vertex outside allVerts yield a direct bridge!
lemma SegConfig.bridge_of_shared_internal {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {s1 s3 : Fin (2 * t)} (hne13 : s1 ≠ s3)
    {a1 a2 a3 a4 : Fin n}
    (P1 : G.Walk a1 a2) (P2 : G.Walk a3 a4)
    (ha1 : a1 ∈ cfg.segInter s1) (ha3 : a3 ∈ cfg.segInter s3)
    (hP1_AV : ∀ w ∈ P1.support, w ∈ cfg.allVerts → w = a1 ∨ w = a2)
    (hP2_AV : ∀ w ∈ P2.support, w ∈ cfg.allVerts → w = a3 ∨ w = a4)
    (hP1_path : P1.IsPath) (hP2_path : P2.IsPath)
    (z : Fin n) (hz1 : z ∈ P1.support) (hz2 : z ∈ P2.support) (hz_out : z ∉ cfg.allVerts) :
    cfg.HasBridge s1 s3 := by
  classical
  have ha13 : a1 ≠ a3 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj hne13) ha1 (h ▸ ha3)
  let q1 : G.Walk a1 z := P1.takeUntil z hz1
  let q2 : G.Walk z a3 := (P2.takeUntil z hz2).reverse
  let W0 : G.Walk a1 a3 := q1.append q2
  let Q : G.Walk a1 a3 := W0.toPath
  refine ⟨hne13, a1, a3, Q, ha1, ha3, W0.toPath.2, walk_pos_of_ne Q ha13, ?_⟩
  intro w hw hwAV
  have hwW := SimpleGraph.Walk.support_toPath_subset_support W0 hw
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW
  rcases hwW with hw1 | hw2t
  · have hw1' := SimpleGraph.Walk.support_takeUntil_subset_support P1 hz1 hw1
    rcases hP1_AV w hw1' hwAV with hwa1 | hwa2
    · exact Or.inl hwa1
    · exfalso
      have hspec := congr_arg SimpleGraph.Walk.support (P1.take_spec hz1)
      rw [SimpleGraph.Walk.support_append] at hspec
      have hnd := hP1_path.support_nodup
      rw [← hspec] at hnd
      rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
      have hza2 : z ≠ a2 := fun h => hz_out (h ▸ hwa2 ▸ hwAV)
      have ha2_tail : a2 ∈ (P1.dropUntil z hz1).support.tail :=
        end_mem_tail_support_of_pos (P1.dropUntil z hz1) (walk_pos_of_ne _ hza2)
      dsimp only [q1] at hw1
      exact hdisj a2 (hwa2 ▸ hw1) a2 ha2_tail rfl
  · have hw2 : w ∈ q2.support := by rw [walk_support_cons_tail q2]; exact List.mem_cons_of_mem _ hw2t
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
    have hw2' := SimpleGraph.Walk.support_takeUntil_subset_support P2 hz2 hw2
    rcases hP2_AV w hw2' hwAV with hwa3 | hwa4
    · exact Or.inr hwa3
    · exfalso
      have hspec := congr_arg SimpleGraph.Walk.support (P2.take_spec hz2)
      rw [SimpleGraph.Walk.support_append] at hspec
      have hnd := hP2_path.support_nodup
      rw [← hspec] at hnd
      rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
      have hza4 : z ≠ a4 := fun h => hz_out (h ▸ hwa4 ▸ hwAV)
      have ha4_tail : a4 ∈ (P2.dropUntil z hz2).support.tail :=
        end_mem_tail_support_of_pos (P2.dropUntil z hz2) (walk_pos_of_ne _ hza4)
      exact hdisj a4 (hwa4 ▸ hw2) a4 ha4_tail rfl

-- 3. Concrete TopoSame refutation
lemma SegConfig.refute_topoSame {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s0 s1 s2 : Fin (2 * t)) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (b0 a1 a2 : Fin n) (hb0 : b0 ∈ cfg.segInter s0) (ha1 : a1 ∈ cfg.segInter s1) (ha2 : a2 ∈ cfg.segInter s2)
    (P1 : G.Walk b0 a1) (P2 : G.Walk b0 a2)
    (hP1 : P1.IsPath) (hP2 : P2.IsPath) (hP1_pos : 1 ≤ P1.length) (hP2_pos : 1 ≤ P2.length)
    (hP1_AV : ∀ w ∈ P1.support, w ∈ cfg.allVerts → w = b0 ∨ w = a1)
    (hP2_AV : ∀ w ∈ P2.support, w ∈ cfg.allVerts → w = b0 ∨ w = a2)
    (hP12 : ∀ w, w ∈ P1.support → w ∈ P2.support → w = b0)
    (shortSegs : List ℕ) (hshort : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, ¬ cfg.IsLong ⟨s, hs⟩)
    (cert : FarkasCert)
    (hcheck : let res := topoSameSpec t (permToList t cfg.pi) s0.1 s1.1 s2.1
      checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] cert = true) :
    False := by
  classical
  have hb0a1 : b0 ≠ a1 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0 (h ▸ ha1)
  have hb0a2 : b0 ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0 (h ▸ ha2)
  have ha1a2 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 (h ▸ ha2)
  let extras : List (Fin n) := [b0, a1, a2]
  have hnd_ex : extras.Nodup := by simp [extras, hb0a1, hb0a2, ha1a2]
  have hex_noW : ∀ x ∈ extras, x ∉ Set.range cfg.W := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cfg.segInter_not_rangeW s0 hb0
    · exact cfg.segInter_not_rangeW s1 ha1
    · exact cfg.segInter_not_rangeW s2 ha2
  have hex_av : ∀ x ∈ extras, x ∈ cfg.allVerts := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact cfg.segInter_sub_allVerts s0 hb0
    · exact cfg.segInter_sub_allVerts s1 ha1
    · exact cfg.segInter_sub_allVerts s2 ha2
  let phi := extendW cfg.W extras
  have hphi_inj := extendW_inj cfg.W cfg.hW_inj extras hnd_ex hex_noW
  obtain ⟨p0a, p0b, hu0a, hv0a, hu0b, hv0b, hlen0, hsub0a, hsub0b, hinter0⟩ :=
    splitOneSegPieces cfg extras s0 0 (by simp [extras]) hb0 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) hxs ha1)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hxs ha2))
  obtain ⟨p1a, p1b, hu1a, hv1a, hu1b, hv1b, hlen1, hsub1a, hsub1b, hinter1⟩ :=
    splitOneSegPieces cfg extras s1 1 (by simp [extras]) ha1 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0 hxs)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) hxs ha2))
  obtain ⟨p2a, p2b, hu2a, hv2a, hu2b, hv2b, hlen2, hsub2a, hsub2b, hinter2⟩ :=
    splitOneSegPieces cfg extras s2 2 (by simp [extras]) ha2 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0 hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 hxs)
      · rfl)
  obtain ⟨pP1, huP1, hvP1, hsupP1⟩ := bridgePiece cfg extras 0 1 (by simp [extras]) (by simp [extras])
    (by omega) P1 hP1 hP1_pos hP1_AV hex_av
  obtain ⟨pP2, huP2, hvP2, hsupP2⟩ := bridgePiece cfg extras 0 2 (by simp [extras]) (by simp [extras])
    (by omega) P2 hP2 hP2_pos hP2_AV hex_av
  let splits : ℕ → List ℕ := fun s =>
    if s == s0.1 then [t] else if s == s1.1 then [t + 1] else if s == s2.1 then [t + 2] else []
  let segP : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi) := fun s hs =>
    if h0 : s = s0.1 then [p0a, p0b]
    else if h1 : s = s1.1 then [p1a, p1b]
    else if h2 : s = s2.1 then [p2a, p2b]
    else [unsplitSegPiece cfg extras ⟨s, hs⟩ (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h0 (congr_arg Fin.val h))) hxs hb0
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h1 (congr_arg Fin.val h))) hxs ha1
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h2 (congr_arg Fin.val h))) hxs ha2)]
  have hseg_sub : ∀ s (hs : s < 2 * t), ∀ p ∈ segP s hs, ∀ w ∈ p.walk.support, w ∈ (cfg.segWalk ⟨s, hs⟩).support := by
    intro s hs p hp w hw; dsimp only [segP] at hp
    rcases eq_or_ne s s0.1 with rfl | h0
    · rw [dif_pos rfl] at hp; rw [show (⟨s0.1, hs⟩ : Fin (2 * t)) = s0 from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hsub0a w hw
      · exact hsub0b w hw
    · rw [dif_neg h0] at hp
      rcases eq_or_ne s s1.1 with rfl | h1
      · rw [dif_pos rfl] at hp; rw [show (⟨s1.1, hs⟩ : Fin (2 * t)) = s1 from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsub1a w hw
        · exact hsub1b w hw
      · rw [dif_neg h1] at hp
        rcases eq_or_ne s s2.1 with rfl | h2
        · rw [dif_pos rfl] at hp; rw [show (⟨s2.1, hs⟩ : Fin (2 * t)) = s2 from rfl]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hsub2a w hw
          · exact hsub2b w hw
        · rw [dif_neg h2, List.mem_singleton] at hp; subst hp; simpa [unsplitSegPiece] using hw
  refine cfg.refute_subdivided splits [(t, t + 1), (t, t + 2)] phi hphi_inj segP [pP1, pP2] ?_ ?_ ?_ ?_ ?_
    shortSegs [] ?_ (by simp) cert hcheck
  · intro s hs; rw [baseSegList_getD cfg.ht cfg.pi s hs]
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp [segP, splits, hu0a, hv0a, hu0b, hv0b]
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [segP, splits, h0, hu1a, hv1a, hu1b, hv1b]
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [segP, splits, h0, h1, hu2a, hv2a, hu2b, hv2b]
        · simp [segP, splits, h0, h1, h2, unsplitSegPiece]
  · intro s hs
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp [segP, hlen0]
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [segP, h0, hlen1]
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [segP, h0, h1, hlen2]
        · simp [segP, h0, h1, h2, unsplitSegPiece]
  · intro s hs hsp
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp [splits] at hsp
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [splits, h0] at hsp
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [splits, h0, h1] at hsp
        · simp [segP, h0, h1, h2]
  · simp [huP1, hvP1, huP2, hvP2]
  · refine append_pieces_disj _ [pP1, pP2] ?_ ?_ ?_
    · refine flatMap_pieces_disj (List.range (2 * t)) List.nodup_range _ ?_ ?_
      · intro s hs
        have hlt : s < 2 * t := List.mem_range.mp hs
        rcases eq_or_ne s s0.1 with rfl | h0
        · exact pieces_disj_eq (by simp [hlt, segP]) (pair_pieces_disj p0a p0b hinter0)
        · rcases eq_or_ne s s1.1 with rfl | h1
          · exact pieces_disj_eq (by simp [hlt, segP, h0]) (pair_pieces_disj p1a p1b hinter1)
          · rcases eq_or_ne s s2.1 with rfl | h2
            · exact pieces_disj_eq (by simp [hlt, segP, h0, h1]) (pair_pieces_disj p2a p2b hinter2)
            · exact pieces_disj_eq (by simp [hlt, segP, h0, h1, h2]; rfl) (singleton_pieces_disj _)
      · intro s1' hs1' s2' hs2' hne a' ha' b' hb' w hwa hwb
        have h1 : s1' < 2 * t := List.mem_range.mp hs1'; have h2 : s2' < 2 * t := List.mem_range.mp hs2'
        simp only [dif_pos h1] at ha'; simp only [dif_pos h2] at hb'
        rw [mem_range_extendW_iff]
        exact Or.inl (cfg.hseg_disj ⟨s1', h1⟩ ⟨s2', h2⟩ (fun h => hne (congr_arg Fin.val h)) w
          (hseg_sub s1' h1 a' ha' w hwa) (hseg_sub s2' h2 b' hb' w hwb))
    · refine pair_pieces_disj pP1 pP2 fun w hw1 hw2 => ?_
      rw [hP12 w ((hsupP1 w).mp hw1) ((hsupP2 w).mp hw2), mem_range_extendW_iff]
      exact Or.inr (by simp [extras])
    · intro p hp q hq w hwp hwq
      rcases List.mem_flatMap.mp hp with ⟨s, hs_r, hp_in⟩
      have hs : s < 2 * t := List.mem_range.mp hs_r; simp only [dif_pos hs] at hp_in
      have hwAV := cfg.segWalk_sub_allVerts ⟨s, hs⟩ (hseg_sub s hs p hp_in w hwp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [mem_range_extendW_iff]
      rcases hq with rfl | rfl
      · rcases hP1_AV w ((hsupP1 w).mp hwq) hwAV with rfl | rfl <;> exact Or.inr (by simp [extras])
      · rcases hP2_AV w ((hsupP2 w).mp hwq) hwAV with rfl | rfl <;> exact Or.inr (by simp [extras])
  · intro s hs_in hs
    have hnl := hshort s hs_in hs
    have hne0 : s ≠ s0.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s0 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s0).mp ⟨b0, hb0⟩)
    have hne1 : s ≠ s1.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s1 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s1).mp ⟨a1, ha1⟩)
    have hne2 : s ≠ s2.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s2 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s2).mp ⟨a2, ha2⟩)
    exact ⟨by simp [splits, hne0, hne1, hne2], hnl⟩

-- 4. Concrete TopoSplit refutation (handles BOTH rev=false and rev=true!)
lemma SegConfig.refute_topoSplit {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s0 s1 s2 : Fin (2 * t)) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) (rev : Bool)
    (b0a b0b a1 a2 : Fin n)
    (hb0a : b0a ∈ cfg.segInter s0) (hb0b : b0b ∈ cfg.segInter s0) (hb_ne : b0a ≠ b0b)
    (ha1 : a1 ∈ cfg.segInter s1) (ha2 : a2 ∈ cfg.segInter s2)
    (w1 : G.Walk (cfg.W (segStartOf t cfg.pi s0)) b0a)
    (w2 : G.Walk b0a b0b)
    (w3 : G.Walk b0b (cfg.W (segEndOf t cfg.ht cfg.pi s0)))
    (hw1 : w1.IsPath) (hw2 : w2.IsPath) (hw3 : w3.IsPath)
    (hpos1 : 1 ≤ w1.length) (hpos2 : 1 ≤ w2.length) (hpos3 : 1 ≤ w3.length)
    (hlen0 : w1.length + w2.length + w3.length = (cfg.segWalk s0).length)
    (hsub1 : ∀ w ∈ w1.support, w ∈ (cfg.segWalk s0).support)
    (hsub2 : ∀ w ∈ w2.support, w ∈ (cfg.segWalk s0).support)
    (hsub3 : ∀ w ∈ w3.support, w ∈ (cfg.segWalk s0).support)
    (h12_w : ∀ w, w ∈ w1.support → w ∈ w2.support → w = b0a)
    (h23_w : ∀ w, w ∈ w2.support → w ∈ w3.support → w = b0b)
    (h13_w : ∀ w, w ∈ w1.support → w ∉ w3.support)
    (P1 : G.Walk (if rev then b0b else b0a) a1) (P2 : G.Walk (if rev then b0a else b0b) a2)
    (hP1 : P1.IsPath) (hP2 : P2.IsPath) (hP1_pos : 1 ≤ P1.length) (hP2_pos : 1 ≤ P2.length)
    (hP1_AV : ∀ w ∈ P1.support, w ∈ cfg.allVerts → w = (if rev then b0b else b0a) ∨ w = a1)
    (hP2_AV : ∀ w ∈ P2.support, w ∈ cfg.allVerts → w = (if rev then b0a else b0b) ∨ w = a2)
    (hP12 : ∀ w, w ∈ P1.support → w ∉ P2.support)
    (shortSegs : List ℕ) (hshort : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, ¬ cfg.IsLong ⟨s, hs⟩)
    (cert : FarkasCert)
    (hcheck : let res := topoSplitSpec t (permToList t cfg.pi) s0.1 s1.1 s2.1 rev
      checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] cert = true) :
    False := by
  classical
  have hba1 : b0a ≠ a1 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0a (h ▸ ha1)
  have hba2 : b0a ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0a (h ▸ ha2)
  have hbb1 : b0b ≠ a1 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0b (h ▸ ha1)
  have hbb2 : b0b ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0b (h ▸ ha2)
  have ha1a2 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 (h ▸ ha2)
  let extras : List (Fin n) := [b0a, b0b, a1, a2]
  have hnd_ex : extras.Nodup := by simp [extras, hb_ne, hba1, hba2, hbb1, hbb2, ha1a2]
  have hex_noW : ∀ x ∈ extras, x ∉ Set.range cfg.W := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cfg.segInter_not_rangeW s0 hb0a
    · exact cfg.segInter_not_rangeW s0 hb0b
    · exact cfg.segInter_not_rangeW s1 ha1
    · exact cfg.segInter_not_rangeW s2 ha2
  have hex_av : ∀ x ∈ extras, x ∈ cfg.allVerts := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cfg.segInter_sub_allVerts s0 hb0a
    · exact cfg.segInter_sub_allVerts s0 hb0b
    · exact cfg.segInter_sub_allVerts s1 ha1
    · exact cfg.segInter_sub_allVerts s2 ha2
  let phi := extendW cfg.W extras
  have hphi_inj := extendW_inj cfg.W cfg.hW_inj extras hnd_ex hex_noW
  obtain ⟨p0a, p0b, p0c, hu0a, hv0a, hu0b, hv0b, hu0c, hv0c, hlen0', hsub0a, hsub0b, hsub0c,
      h0ab, h0bc, h0ac⟩ :=
    splitTwoSegPieces cfg extras s0 0 1 (by simp [extras]) (by simp [extras]) (by omega)
      w1 w2 w3 hw1 hw2 hw3 hpos1 hpos2 hpos3 hlen0 hsub1 hsub2 hsub3 h12_w h23_w h13_w hb0a hb0b (by
        intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) hxs ha1)
        · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hxs ha2))
  obtain ⟨p1a, p1b, hu1a, hv1a, hu1b, hv1b, hlen1, hsub1a, hsub1b, hinter1⟩ :=
    splitOneSegPieces cfg extras s1 2 (by simp [extras]) ha1 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0a hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) hb0b hxs)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) hxs ha2))
  obtain ⟨p2a, p2b, hu2a, hv2a, hu2b, hv2b, hlen2, hsub2a, hsub2b, hinter2⟩ :=
    splitOneSegPieces cfg extras s2 3 (by simp [extras]) ha2 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0a hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hb0b hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 hxs)
      · rfl)
  let rP1 : ℕ := if rev then 1 else 0
  let rP2 : ℕ := if rev then 0 else 1
  have hrP1 : rP1 < extras.length := by cases rev <;> simp [rP1, extras]
  have hrP2 : rP2 < extras.length := by cases rev <;> simp [rP2, extras]
  have heq1 : extras[rP1]'hrP1 = if rev then b0b else b0a := by cases rev <;> rfl
  have heq2 : extras[rP2]'hrP2 = if rev then b0a else b0b := by cases rev <;> rfl
  obtain ⟨pP1, huP1, hvP1, hsupP1⟩ := bridgePiece cfg extras rP1 2 hrP1 (by simp [extras])
    (by cases rev <;> simp [rP1]) (P1.copy heq1.symm rfl)
    (by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hP1.support_nodup)
    (by rw [SimpleGraph.Walk.length_copy]; exact hP1_pos)
    (by intro w hw hwAV; rw [SimpleGraph.Walk.support_copy] at hw; rw [heq1]; exact hP1_AV w hw hwAV) hex_av
  obtain ⟨pP2, huP2, hvP2, hsupP2⟩ := bridgePiece cfg extras rP2 3 hrP2 (by simp [extras])
    (by cases rev <;> simp [rP2]) (P2.copy heq2.symm rfl)
    (by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hP2.support_nodup)
    (by rw [SimpleGraph.Walk.length_copy]; exact hP2_pos)
    (by intro w hw hwAV; rw [SimpleGraph.Walk.support_copy] at hw; rw [heq2]; exact hP2_AV w hw hwAV) hex_av
  let splits : ℕ → List ℕ := fun s =>
    if s == s0.1 then [t, t + 1] else if s == s1.1 then [t + 2] else if s == s2.1 then [t + 3] else []
  let extraE : List (ℕ × ℕ) := if rev then [(t + 1, t + 2), (t, t + 3)] else [(t, t + 2), (t + 1, t + 3)]
  let segP : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi) := fun s hs =>
    if h0 : s = s0.1 then [p0a, p0b, p0c]
    else if h1 : s = s1.1 then [p1a, p1b]
    else if h2 : s = s2.1 then [p2a, p2b]
    else [unsplitSegPiece cfg extras ⟨s, hs⟩ (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h0 (congr_arg Fin.val h))) hxs hb0a
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h0 (congr_arg Fin.val h))) hxs hb0b
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h1 (congr_arg Fin.val h))) hxs ha1
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h2 (congr_arg Fin.val h))) hxs ha2)]
  have hseg_sub : ∀ s (hs : s < 2 * t), ∀ p ∈ segP s hs, ∀ w ∈ p.walk.support, w ∈ (cfg.segWalk ⟨s, hs⟩).support := by
    intro s hs p hp w hw; dsimp only [segP] at hp
    rcases eq_or_ne s s0.1 with rfl | h0
    · rw [dif_pos rfl] at hp; rw [show (⟨s0.1, hs⟩ : Fin (2 * t)) = s0 from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hsub0a w hw
      · exact hsub0b w hw
      · exact hsub0c w hw
    · rw [dif_neg h0] at hp
      rcases eq_or_ne s s1.1 with rfl | h1
      · rw [dif_pos rfl] at hp; rw [show (⟨s1.1, hs⟩ : Fin (2 * t)) = s1 from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsub1a w hw
        · exact hsub1b w hw
      · rw [dif_neg h1] at hp
        rcases eq_or_ne s s2.1 with rfl | h2
        · rw [dif_pos rfl] at hp; rw [show (⟨s2.1, hs⟩ : Fin (2 * t)) = s2 from rfl]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hsub2a w hw
          · exact hsub2b w hw
        · rw [dif_neg h2, List.mem_singleton] at hp; subst hp; simpa [unsplitSegPiece] using hw
  refine cfg.refute_subdivided splits extraE phi hphi_inj segP [pP1, pP2] ?_ ?_ ?_ ?_ ?_
    shortSegs [] ?_ (by simp) cert hcheck
  · intro s hs; rw [baseSegList_getD cfg.ht cfg.pi s hs]
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp [segP, splits, hu0a, hv0a, hu0b, hv0b, hu0c, hv0c]
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [segP, splits, h0, hu1a, hv1a, hu1b, hv1b]
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [segP, splits, h0, h1, hu2a, hv2a, hu2b, hv2b]
        · simp [segP, splits, h0, h1, h2, unsplitSegPiece]
  · intro s hs
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp only [segP, dif_pos rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [show (⟨s0.1, hs⟩ : Fin (2 * t)) = s0 from rfl]; omega
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [segP, h0, hlen1]
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [segP, h0, h1, hlen2]
        · simp [segP, h0, h1, h2, unsplitSegPiece]
  · intro s hs hsp
    rcases eq_or_ne s s0.1 with rfl | h0
    · simp [splits] at hsp
    · rcases eq_or_ne s s1.1 with rfl | h1
      · simp [splits, h0] at hsp
      · rcases eq_or_ne s s2.1 with rfl | h2
        · simp [splits, h0, h1] at hsp
        · simp [segP, h0, h1, h2]
  · cases rev <;> simp [extraE, huP1, hvP1, huP2, hvP2, rP1, rP2]
  · refine append_pieces_disj _ [pP1, pP2] ?_ ?_ ?_
    · refine flatMap_pieces_disj (List.range (2 * t)) List.nodup_range _ ?_ ?_
      · intro s hs
        have hlt : s < 2 * t := List.mem_range.mp hs
        rcases eq_or_ne s s0.1 with rfl | h0
        · exact pieces_disj_eq (by simp [hlt, segP]) (triple_pieces_disj p0a p0b p0c h0ab h0bc h0ac)
        · rcases eq_or_ne s s1.1 with rfl | h1
          · exact pieces_disj_eq (by simp [hlt, segP, h0]) (pair_pieces_disj p1a p1b hinter1)
          · rcases eq_or_ne s s2.1 with rfl | h2
            · exact pieces_disj_eq (by simp [hlt, segP, h0, h1]) (pair_pieces_disj p2a p2b hinter2)
            · exact pieces_disj_eq (by simp [hlt, segP, h0, h1, h2]; rfl) (singleton_pieces_disj _)
      · intro s1' hs1' s2' hs2' hne a' ha' b' hb' w hwa hwb
        have h1 : s1' < 2 * t := List.mem_range.mp hs1'; have h2 : s2' < 2 * t := List.mem_range.mp hs2'
        simp only [dif_pos h1] at ha'; simp only [dif_pos h2] at hb'
        rw [mem_range_extendW_iff]
        exact Or.inl (cfg.hseg_disj ⟨s1', h1⟩ ⟨s2', h2⟩ (fun h => hne (congr_arg Fin.val h)) w
          (hseg_sub s1' h1 a' ha' w hwa) (hseg_sub s2' h2 b' hb' w hwb))
    · refine pair_pieces_disj pP1 pP2 fun w hw1 hw2 => ?_
      have hw1' : w ∈ P1.support := by have := (hsupP1 w).mp hw1; rwa [SimpleGraph.Walk.support_copy] at this
      have hw2' : w ∈ P2.support := by have := (hsupP2 w).mp hw2; rwa [SimpleGraph.Walk.support_copy] at this
      exact False.elim (hP12 w hw1' hw2')
    · intro p hp q hq w hwp hwq
      rcases List.mem_flatMap.mp hp with ⟨s, hs_r, hp_in⟩
      have hs : s < 2 * t := List.mem_range.mp hs_r; simp only [dif_pos hs] at hp_in
      have hwAV := cfg.segWalk_sub_allVerts ⟨s, hs⟩ (hseg_sub s hs p hp_in w hwp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [mem_range_extendW_iff]
      rcases hq with rfl | rfl
      · have hw1 : w ∈ P1.support := by have := (hsupP1 w).mp hwq; rwa [SimpleGraph.Walk.support_copy] at this
        rcases hP1_AV w hw1 hwAV with rfl | rfl
        · cases rev <;> exact Or.inr (by simp [extras])
        · exact Or.inr (by simp [extras])
      · have hw2 : w ∈ P2.support := by have := (hsupP2 w).mp hwq; rwa [SimpleGraph.Walk.support_copy] at this
        rcases hP2_AV w hw2 hwAV with rfl | rfl
        · cases rev <;> exact Or.inr (by simp [extras])
        · exact Or.inr (by simp [extras])
  · intro s hs_in hs
    have hnl := hshort s hs_in hs
    have hne0 : s ≠ s0.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s0 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s0).mp ⟨b0a, hb0a⟩)
    have hne1 : s ≠ s1.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s1 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s1).mp ⟨a1, ha1⟩)
    have hne2 : s ≠ s2.1 := fun h => hnl (by rw [show (⟨s, hs⟩ : Fin (2 * t)) = s2 from Fin.ext h]; exact (cfg.segInter_nonempty_iff s2).mp ⟨a2, ha2⟩)
    exact ⟨by simp [splits, hne0, hne1, hne2], hnl⟩

-- Full Cherry Refutation
lemma SegConfig.refute_cherry {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s0 s1 s2 : Fin (2 * t)) (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (hbr1 : cfg.HasBridge s0 s1) (hbr2 : cfg.HasBridge s0 s2) (hno12 : ¬ cfg.HasBridge s1 s2)
    (shortSegs : List ℕ) (hshort : ∀ s ∈ shortSegs, ∀ hs : s < 2 * t, ¬ cfg.IsLong ⟨s, hs⟩)
    (cSame cS0 cS1 : FarkasCert)
    (hSame : let res := topoSameSpec t (permToList t cfg.pi) s0.1 s1.1 s2.1
      checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] cSame = true)
    (hS0 : let res := topoSplitSpec t (permToList t cfg.pi) s0.1 s1.1 s2.1 false
      checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] cS0 = true)
    (hS1 : let res := topoSplitSpec t (permToList t cfg.pi) s0.1 s1.1 s2.1 true
      checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] cS1 = true) :
    False := by
  classical
  rcases hbr1 with ⟨_, b1, a1, P1, hb1, ha1, hP1, hP1_pos, hP1_AV⟩
  rcases hbr2 with ⟨_, b2, a2, P2, hb2, ha2, hP2, hP2_pos, hP2_AV⟩
  have hno_int : ∀ z, z ∈ P1.support → z ∈ P2.support → z ∈ cfg.allVerts := by
    intro z hz1 hz2
    by_contra hz_out
    exact hno12 (cfg.bridge_of_shared_internal h12 P1.reverse P2.reverse ha1 ha2
      (fun w hw hwAV => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact (hP1_AV w hw hwAV).symm)
      (fun w hw hwAV => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact (hP2_AV w hw hwAV).symm)
      hP1.reverse hP2.reverse z
      (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz1)
      (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz2) hz_out)
  have hdisj_or : ∀ w, w ∈ P1.support → w ∈ P2.support → w = b1 ∧ w = b2 := by
    intro w hw1 hw2
    have hwAV := hno_int w hw1 hw2
    rcases hP1_AV w hw1 hwAV with rfl | rfl <;> rcases hP2_AV w hw2 hwAV with h2 | h2
    · exact ⟨rfl, h2⟩
    · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h02) hb1 (h2 ▸ ha2))
    · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h01) (h2 ▸ hb2) ha1)
    · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 (h2 ▸ ha2))
  by_cases hbeq : b1 = b2
  · subst hbeq
    exact cfg.refute_topoSame s0 s1 s2 h01 h02 h12 b1 a1 a2 hb1 ha1 ha2 P1 P2 hP1 hP2 hP1_pos hP2_pos
      hP1_AV hP2_AV (fun w h1 h2 => (hdisj_or w h1 h2).1) shortSegs hshort cSame hSame
  · have hb1_sup : b1 ∈ (cfg.segWalk s0).support := List.mem_toFinset.mp (Finset.mem_filter.mp hb1).1
    have hb2_sup : b2 ∈ (cfg.segWalk s0).support := List.mem_toFinset.mp (Finset.mem_filter.mp hb2).1
    have hb1u : b1 ≠ cfg.W (segStartOf t cfg.pi s0) := fun h =>
      (Finset.mem_filter.mp hb1).2 (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
    have hb1v : b1 ≠ cfg.W (segEndOf t cfg.ht cfg.pi s0) := fun h =>
      (Finset.mem_filter.mp hb1).2 (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
    have hb2u : b2 ≠ cfg.W (segStartOf t cfg.pi s0) := fun h =>
      (Finset.mem_filter.mp hb2).2 (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
    have hb2v : b2 ≠ cfg.W (segEndOf t cfg.ht cfg.pi s0) := fun h =>
      (Finset.mem_filter.mp hb2).2 (h ▸ (cfg.mem_WFinset_iff _).mpr ⟨_, rfl⟩)
    have hP12_disj : ∀ w, w ∈ P1.support → w ∉ P2.support := fun w h1 h2 =>
      hbeq ((hdisj_or w h1 h2).1.symm.trans (hdisj_or w h1 h2).2)
    rcases split_walk_two (cfg.segWalk s0) (cfg.hseg_path s0) hb1_sup hb2_sup hb1u hb1v hb2u hb2v hbeq with
      ⟨w1, w2, w3, hw1, hw2, hw3, hp1, hp2, hp3, hlen, hs1, hs2, hs3, h12w, h23w, h13w⟩ |
      ⟨w1, w2, w3, hw1, hw2, hw3, hp1, hp2, hp3, hlen, hs1, hs2, hs3, h12w, h23w, h13w⟩
    · exact cfg.refute_topoSplit s0 s1 s2 h01 h02 h12 false b1 b2 a1 a2 hb1 hb2 hbeq ha1 ha2
        w1 w2 w3 hw1 hw2 hw3 hp1 hp2 hp3 hlen hs1 hs2 hs3 h12w h23w h13w P1 P2
        hP1 hP2 hP1_pos hP2_pos hP1_AV hP2_AV hP12_disj shortSegs hshort cS0 hS0
    · exact cfg.refute_topoSplit s0 s1 s2 h01 h02 h12 true b2 b1 a1 a2 hb2 hb1 (Ne.symm hbeq) ha1 ha2
        w1 w2 w3 hw1 hw2 hw3 hp1 hp2 hp3 hlen hs1 hs2 hs3 h12w h23w h13w P1 P2
        hP1 hP2 hP1_pos hP2_pos hP1_AV hP2_AV hP12_disj shortSegs hshort cS1 hS1

-- 5. Concrete TopoDisj refutation
lemma SegConfig.refute_disj {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s1 s2 s3 s4 : Fin (2 * t))
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h14 : s1 ≠ s4) (h23 : s2 ≠ s3) (h24 : s2 ≠ s4) (h34 : s3 ≠ s4)
    (hbr12 : cfg.HasBridge s1 s2) (hbr34 : cfg.HasBridge s3 s4) (hno13 : ¬ cfg.HasBridge s1 s3)
    (cert : FarkasCert)
    (hcheck : let res := topoDisjSpec t (permToList t cfg.pi) s1.1 s2.1 s3.1 s4.1
      checkFarkas res.1 res.2.1 res.2.2.1 [] [] cert = true) :
    False := by
  classical
  rcases hbr12 with ⟨_, a1, a2, P1, ha1, ha2, hP1, hP1_pos, hP1_AV⟩
  rcases hbr34 with ⟨_, a3, a4, P2, ha3, ha4, hP2, hP2_pos, hP2_AV⟩
  have ha12 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 (h ▸ ha2)
  have ha13 : a1 ≠ a3 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h13) ha1 (h ▸ ha3)
  have ha14 : a1 ≠ a4 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h14) ha1 (h ▸ ha4)
  have ha23 : a2 ≠ a3 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h23) ha2 (h ▸ ha3)
  have ha24 : a2 ≠ a4 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h24) ha2 (h ▸ ha4)
  have ha34 : a3 ≠ a4 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj h34) ha3 (h ▸ ha4)
  have hP12_disj : ∀ w, w ∈ P1.support → w ∉ P2.support := by
    intro w hw1 hw2
    by_cases hwAV : w ∈ cfg.allVerts
    · rcases hP1_AV w hw1 hwAV with rfl | rfl <;> rcases hP2_AV w hw2 hwAV with h | h
      · exact ha13 h
      · exact ha14 h
      · exact ha23 h
      · exact ha24 h
    · exact hno13 (cfg.bridge_of_shared_internal h13 P1 P2 ha1 ha3 hP1_AV hP2_AV hP1 hP2 w hw1 hw2 hwAV)
  let extras : List (Fin n) := [a1, a2, a3, a4]
  have hnd_ex : extras.Nodup := by simp [extras, ha12, ha13, ha14, ha23, ha24, ha34]
  have hex_noW : ∀ x ∈ extras, x ∉ Set.range cfg.W := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cfg.segInter_not_rangeW s1 ha1
    · exact cfg.segInter_not_rangeW s2 ha2
    · exact cfg.segInter_not_rangeW s3 ha3
    · exact cfg.segInter_not_rangeW s4 ha4
  have hex_av : ∀ x ∈ extras, x ∈ cfg.allVerts := by
    intro x hx; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact cfg.segInter_sub_allVerts s1 ha1
    · exact cfg.segInter_sub_allVerts s2 ha2
    · exact cfg.segInter_sub_allVerts s3 ha3
    · exact cfg.segInter_sub_allVerts s4 ha4
  let phi := extendW cfg.W extras
  have hphi_inj := extendW_inj cfg.W cfg.hW_inj extras hnd_ex hex_noW
  obtain ⟨p1a, p1b, hu1a, hv1a, hu1b, hv1b, hlen1, hsub1a, hsub1b, hinter1⟩ :=
    splitOneSegPieces cfg extras s1 0 (by simp [extras]) ha1 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) hxs ha2)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h13) hxs ha3)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h14) hxs ha4))
  obtain ⟨p2a, p2b, hu2a, hv2a, hu2b, hv2b, hlen2, hsub2a, hsub2b, hinter2⟩ :=
    splitOneSegPieces cfg extras s2 1 (by simp [extras]) ha2 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h12) ha1 hxs)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h23) hxs ha3)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h24) hxs ha4))
  obtain ⟨p3a, p3b, hu3a, hv3a, hu3b, hv3b, hlen3, hsub3a, hsub3b, hinter3⟩ :=
    splitOneSegPieces cfg extras s3 2 (by simp [extras]) ha3 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h13) ha1 hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h23) ha2 hxs)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h34) hxs ha4))
  obtain ⟨p4a, p4b, hu4a, hv4a, hu4b, hv4b, hlen4, hsub4a, hsub4b, hinter4⟩ :=
    splitOneSegPieces cfg extras s4 3 (by simp [extras]) ha4 (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h14) ha1 hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h24) ha2 hxs)
      · exact False.elim (Finset.disjoint_left.mp (cfg.segInter_disj h34) ha3 hxs)
      · rfl)
  obtain ⟨pP1, huP1, hvP1, hsupP1⟩ := bridgePiece cfg extras 0 1 (by simp [extras]) (by simp [extras])
    (by omega) P1 hP1 hP1_pos hP1_AV hex_av
  obtain ⟨pP2, huP2, hvP2, hsupP2⟩ := bridgePiece cfg extras 2 3 (by simp [extras]) (by simp [extras])
    (by omega) P2 hP2 hP2_pos hP2_AV hex_av
  let splits : ℕ → List ℕ := fun s =>
    if s == s1.1 then [t] else if s == s2.1 then [t + 1] else if s == s3.1 then [t + 2] else if s == s4.1 then [t + 3] else []
  let segP : ∀ s : ℕ, s < 2 * t → List (PieceWalk G phi) := fun s hs =>
    if h1 : s = s1.1 then [p1a, p1b]
    else if h2 : s = s2.1 then [p2a, p2b]
    else if h3 : s = s3.1 then [p3a, p3b]
    else if h4 : s = s4.1 then [p4a, p4b]
    else [unsplitSegPiece cfg extras ⟨s, hs⟩ (by
      intro x hx hxs; simp only [extras, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h1 (congr_arg Fin.val h))) hxs ha1
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h2 (congr_arg Fin.val h))) hxs ha2
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h3 (congr_arg Fin.val h))) hxs ha3
      · exact Finset.disjoint_left.mp (cfg.segInter_disj (fun h => h4 (congr_arg Fin.val h))) hxs ha4)]
  have hseg_sub : ∀ s (hs : s < 2 * t), ∀ p ∈ segP s hs, ∀ w ∈ p.walk.support, w ∈ (cfg.segWalk ⟨s, hs⟩).support := by
    intro s hs p hp w hw; dsimp only [segP] at hp
    rcases eq_or_ne s s1.1 with rfl | h1
    · rw [dif_pos rfl] at hp; rw [show (⟨s1.1, hs⟩ : Fin (2 * t)) = s1 from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hsub1a w hw
      · exact hsub1b w hw
    · rw [dif_neg h1] at hp
      rcases eq_or_ne s s2.1 with rfl | h2
      · rw [dif_pos rfl] at hp; rw [show (⟨s2.1, hs⟩ : Fin (2 * t)) = s2 from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hsub2a w hw
        · exact hsub2b w hw
      · rw [dif_neg h2] at hp
        rcases eq_or_ne s s3.1 with rfl | h3
        · rw [dif_pos rfl] at hp; rw [show (⟨s3.1, hs⟩ : Fin (2 * t)) = s3 from rfl]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hsub3a w hw
          · exact hsub3b w hw
        · rw [dif_neg h3] at hp
          rcases eq_or_ne s s4.1 with rfl | h4
          · rw [dif_pos rfl] at hp; rw [show (⟨s4.1, hs⟩ : Fin (2 * t)) = s4 from rfl]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact hsub4a w hw
            · exact hsub4b w hw
          · rw [dif_neg h4, List.mem_singleton] at hp; subst hp; simpa [unsplitSegPiece] using hw
  refine cfg.refute_subdivided splits [(t, t + 1), (t + 2, t + 3)] phi hphi_inj segP [pP1, pP2] ?_ ?_ ?_ ?_ ?_
    [] [] (by simp) (by simp) cert hcheck
  · intro s hs; rw [baseSegList_getD cfg.ht cfg.pi s hs]
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [segP, splits, hu1a, hv1a, hu1b, hv1b]
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [segP, splits, h1, hu2a, hv2a, hu2b, hv2b]
      · rcases eq_or_ne s s3.1 with rfl | h3
        · simp [segP, splits, h1, h2, hu3a, hv3a, hu3b, hv3b]
        · rcases eq_or_ne s s4.1 with rfl | h4
          · simp [segP, splits, h1, h2, h3, hu4a, hv4a, hu4b, hv4b]
          · simp [segP, splits, h1, h2, h3, h4, unsplitSegPiece]
  · intro s hs
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [segP, hlen1]
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [segP, h1, hlen2]
      · rcases eq_or_ne s s3.1 with rfl | h3
        · simp [segP, h1, h2, hlen3]
        · rcases eq_or_ne s s4.1 with rfl | h4
          · simp [segP, h1, h2, h3, hlen4]
          · simp [segP, h1, h2, h3, h4, unsplitSegPiece]
  · intro s hs hsp
    rcases eq_or_ne s s1.1 with rfl | h1
    · simp [splits] at hsp
    · rcases eq_or_ne s s2.1 with rfl | h2
      · simp [splits, h1] at hsp
      · rcases eq_or_ne s s3.1 with rfl | h3
        · simp [splits, h1, h2] at hsp
        · rcases eq_or_ne s s4.1 with rfl | h4
          · simp [splits, h1, h2, h3] at hsp
          · simp [segP, h1, h2, h3, h4]
  · simp [huP1, hvP1, huP2, hvP2]
  · refine append_pieces_disj _ [pP1, pP2] ?_ ?_ ?_
    · refine flatMap_pieces_disj (List.range (2 * t)) List.nodup_range _ ?_ ?_
      · intro s hs
        have hlt : s < 2 * t := List.mem_range.mp hs
        rcases eq_or_ne s s1.1 with rfl | h1
        · exact pieces_disj_eq (by simp [hlt, segP]) (pair_pieces_disj p1a p1b hinter1)
        · rcases eq_or_ne s s2.1 with rfl | h2
          · exact pieces_disj_eq (by simp [hlt, segP, h1]) (pair_pieces_disj p2a p2b hinter2)
          · rcases eq_or_ne s s3.1 with rfl | h3
            · exact pieces_disj_eq (by simp [hlt, segP, h1, h2]) (pair_pieces_disj p3a p3b hinter3)
            · rcases eq_or_ne s s4.1 with rfl | h4
              · exact pieces_disj_eq (by simp [hlt, segP, h1, h2, h3]) (pair_pieces_disj p4a p4b hinter4)
              · exact pieces_disj_eq (by simp [hlt, segP, h1, h2, h3, h4]; rfl) (singleton_pieces_disj _)
      · intro s1' hs1' s2' hs2' hne a' ha' b' hb' w hwa hwb
        have h1 : s1' < 2 * t := List.mem_range.mp hs1'; have h2 : s2' < 2 * t := List.mem_range.mp hs2'
        simp only [dif_pos h1] at ha'; simp only [dif_pos h2] at hb'
        rw [mem_range_extendW_iff]
        exact Or.inl (cfg.hseg_disj ⟨s1', h1⟩ ⟨s2', h2⟩ (fun h => hne (congr_arg Fin.val h)) w
          (hseg_sub s1' h1 a' ha' w hwa) (hseg_sub s2' h2 b' hb' w hwb))
    · refine pair_pieces_disj pP1 pP2 fun w hw1 hw2 =>
        False.elim (hP12_disj w ((hsupP1 w).mp hw1) ((hsupP2 w).mp hw2))
    · intro p hp q hq w hwp hwq
      rcases List.mem_flatMap.mp hp with ⟨s, hs_r, hp_in⟩
      have hs : s < 2 * t := List.mem_range.mp hs_r; simp only [dif_pos hs] at hp_in
      have hwAV := cfg.segWalk_sub_allVerts ⟨s, hs⟩ (hseg_sub s hs p hp_in w hwp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [mem_range_extendW_iff]
      rcases hq with rfl | rfl
      · rcases hP1_AV w ((hsupP1 w).mp hwq) hwAV with rfl | rfl <;> exact Or.inr (by simp [extras])
      · rcases hP2_AV w ((hsupP2 w).mp hwq) hwAV with rfl | rfl <;> exact Or.inr (by simp [extras])

end SmithProof
namespace SmithProof

open OMA.R_smith_longest_cycles_conjecture_R1
open OMA.S_smith_longest_cycles_conjecture

-- ============================================================================
-- Section 8: Symmetries, Parallel-Pair Lemmas, and Canonicalization
-- ============================================================================

-- 8.1 Generic transport of WFinset, segInter, allVerts, IsLong, HasBridge
lemma SegConfig.transport_of_perm {n t L : ℕ} {G : SimpleGraph (Fin n)}
    (cfg cfg' : SegConfig G t L)
    (hW : Set.range cfg'.W = Set.range cfg.W)
    (f : Equiv.Perm (Fin (2 * t)))
    (hlen : ∀ s, (cfg'.segWalk s).length = (cfg.segWalk (f s)).length)
    (hsup : ∀ s w, w ∈ (cfg'.segWalk s).support ↔ w ∈ (cfg.segWalk (f s)).support) :
    cfg'.WFinset = cfg.WFinset ∧
    (∀ s, cfg'.segInter s = cfg.segInter (f s)) ∧
    cfg'.allVerts = cfg.allVerts ∧
    (∀ s, cfg'.IsLong s ↔ cfg.IsLong (f s)) ∧
    (∀ s1 s2, cfg'.HasBridge s1 s2 ↔ cfg.HasBridge (f s1) (f s2)) := by
  have hWF : cfg'.WFinset = cfg.WFinset := by
    ext w
    rw [cfg'.mem_WFinset_iff, cfg.mem_WFinset_iff, hW]
  have hSI : ∀ s, cfg'.segInter s = cfg.segInter (f s) := by
    intro s; ext w
    simp only [SegConfig.segInter, Finset.mem_filter, List.mem_toFinset, hsup, hWF]
  have hAV : cfg'.allVerts = cfg.allVerts := by
    ext w
    simp only [SegConfig.allVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨s, hs⟩; exact ⟨f s, (hsup s w).mp hs⟩
    · rintro ⟨s, hs⟩; exact ⟨f.symm s, (hsup (f.symm s) w).mpr (by rw [f.apply_symm_apply]; exact hs)⟩
  have hIL : ∀ s, cfg'.IsLong s ↔ cfg.IsLong (f s) := by
    intro s; simp only [SegConfig.IsLong, hlen]
  have hHB : ∀ s1 s2, cfg'.HasBridge s1 s2 ↔ cfg.HasBridge (f s1) (f s2) := by
    intro s1 s2
    simp only [SegConfig.HasBridge, hSI, hAV, f.injective.ne_iff]
  exact ⟨hWF, hSI, hAV, hIL, hHB⟩

-- Helper arithmetic for cyclic indices on Fin t
def rotPerm (t : ℕ) (ht : 2 ≤ t) (b : ℕ) : Equiv.Perm (Fin t) where
  toFun x := ⟨(x.1 + b) % t, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.1 + (t - b % t)) % t, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext; dsimp
    have hmod : ((x.1 + b) % t + (t - b % t)) % t = (x.1 + b + (t - b % t)) % t := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have hdiv := Nat.div_add_mod b t
    have hlt := Nat.mod_lt b (show 0 < t by omega)
    have hmul : t * (b / t + 1) = t * (b / t) + t := by rw [mul_add, mul_one]
    have h2 : x.1 + b + (t - b % t) = x.1 + t * (b / t + 1) := by omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]
  right_inv x := by
    apply Fin.ext; dsimp
    have hmod : ((x.1 + (t - b % t)) % t + b) % t = (x.1 + (t - b % t) + b) % t := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have hdiv := Nat.div_add_mod b t
    have hlt := Nat.mod_lt b (show 0 < t by omega)
    have hmul : t * (b / t + 1) = t * (b / t) + t := by rw [mul_add, mul_one]
    have h2 : x.1 + (t - b % t) + b = x.1 + t * (b / t + 1) := by omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2]

def revPerm (t : ℕ) (ht : 2 ≤ t) : Equiv.Perm (Fin t) where
  toFun x := ⟨(t - x.1) % t, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(t - x.1) % t, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    apply Fin.ext; dsimp
    by_cases h0 : x.1 = 0
    · simp [h0]
    · have h1 : t - x.1 < t := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : t - (t - x.1) = x.1 := by omega
      rw [h2, Nat.mod_eq_of_lt x.2]
  right_inv x := by
    apply Fin.ext; dsimp
    by_cases h0 : x.1 = 0
    · simp [h0]
    · have h1 : t - x.1 < t := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : t - (t - x.1) = x.1 := by omega
      rw [h2, Nat.mod_eq_of_lt x.2]

lemma revPerm_invol (t : ℕ) (ht : 2 ≤ t) (x : Fin t) :
    revPerm t ht (revPerm t ht x) = x :=
  (revPerm t ht).left_inv x

def rotCSegPerm (t : ℕ) (ht : 2 ≤ t) (b : ℕ) : Equiv.Perm (Fin (2 * t)) where
  toFun s := if h : s.1 < t then ⟨(s.1 + b) % t, by have := Nat.mod_lt (s.1 + b) (show 0 < t by omega); omega⟩ else s
  invFun s := if h : s.1 < t then ⟨(s.1 + (t - b % t)) % t, by have := Nat.mod_lt (s.1 + (t - b % t)) (show 0 < t by omega); omega⟩ else s
  left_inv s := by
    by_cases h : s.1 < t
    · have hlt : (s.1 + b) % t < t := Nat.mod_lt _ (by omega)
      simp only [h, dite_true, hlt]
      have heq := congr_arg Fin.val ((rotPerm t ht b).left_inv ⟨s.1, h⟩)
      exact Fin.ext heq
    · simp [h]
  right_inv s := by
    by_cases h : s.1 < t
    · have hlt : (s.1 + (t - b % t)) % t < t := Nat.mod_lt _ (by omega)
      simp only [h, dite_true, hlt]
      have heq := congr_arg Fin.val ((rotPerm t ht b).right_inv ⟨s.1, h⟩)
      exact Fin.ext heq
    · simp [h]

def revCSegPerm (t : ℕ) : Equiv.Perm (Fin (2 * t)) where
  toFun s := if h : s.1 < t then ⟨t - 1 - s.1, by omega⟩ else s
  invFun s := if h : s.1 < t then ⟨t - 1 - s.1, by omega⟩ else s
  left_inv s := by
    by_cases h : s.1 < t
    · have hlt : t - 1 - s.1 < t := by omega
      simp only [h, dite_true, hlt]
      exact Fin.ext (by dsimp; omega)
    · simp [h]
  right_inv s := by
    by_cases h : s.1 < t
    · have hlt : t - 1 - s.1 < t := by omega
      simp only [h, dite_true, hlt]
      exact Fin.ext (by dsimp; omega)
    · simp [h]

def swapCDSegPerm (t : ℕ) : Equiv.Perm (Fin (2 * t)) where
  toFun s := if h : s.1 < t then ⟨s.1 + t, by omega⟩ else ⟨s.1 - t, by omega⟩
  invFun s := if h : s.1 < t then ⟨s.1 + t, by omega⟩ else ⟨s.1 - t, by omega⟩
  left_inv s := by
    by_cases h : s.1 < t
    · have hnot : ¬ s.1 + t < t := by omega
      simp only [h, dite_true, hnot, dite_false]; exact Fin.ext (by dsimp; omega)
    · have hlt : s.1 - t < t := by omega
      simp only [h, dite_false, hlt, dite_true]; exact Fin.ext (by dsimp; omega)
  right_inv s := by
    by_cases h : s.1 < t
    · have hnot : ¬ s.1 + t < t := by omega
      simp only [h, dite_true, hnot, dite_false]; exact Fin.ext (by dsimp; omega)
    · have hlt : s.1 - t < t := by omega
      simp only [h, dite_false, hlt, dite_true]; exact Fin.ext (by dsimp; omega)

-- 8.2 Generator 1: applyRotC
def SegConfig.applyRotC {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) (b : ℕ) :
    SegConfig G t L :=
  let eC := rotPerm t cfg.ht b
  let f := rotCSegPerm t cfg.ht b
  let W' : Fin t → Fin n := fun i => cfg.W (eC i)
  let pi' : Equiv.Perm (Fin t) := cfg.pi.trans eC.symm
  have hstart : ∀ s : Fin (2 * t), W' (segStartOf t pi' s) = cfg.W (segStartOf t cfg.pi (f s)) := by
    intro s
    by_cases h : s.1 < t
    · have hlt : (s.1 + b) % t < t := Nat.mod_lt _ (by have := cfg.ht; omega)
      simp [W', eC, f, rotPerm, rotCSegPerm, segStartOf, h, hlt]
    · simp [W', pi', eC, f, rotCSegPerm, segStartOf, h]
  have hend : ∀ s : Fin (2 * t), W' (segEndOf t cfg.ht pi' s) = cfg.W (segEndOf t cfg.ht cfg.pi (f s)) := by
    intro s
    by_cases h : s.1 < t
    · have hlt : (s.1 + b) % t < t := Nat.mod_lt _ (by have := cfg.ht; omega)
      simp only [W', eC, f, rotPerm, rotCSegPerm, segEndOf, h, dite_true, hlt, Equiv.coe_fn_mk]
      congr 1; apply Fin.ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    · simp [W', pi', eC, f, rotCSegPerm, segEndOf, h]
  have hrangeW : Set.range W' = Set.range cfg.W := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨eC i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨eC.symm i, by simp [W']⟩
  let sw : ∀ s : Fin (2 * t), G.Walk (W' (segStartOf t pi' s)) (W' (segEndOf t cfg.ht pi' s)) :=
    fun s => (cfg.segWalk (f s)).copy (hstart s).symm (hend s).symm
  have hsw_len : ∀ s, (sw s).length = (cfg.segWalk (f s)).length := fun s => SimpleGraph.Walk.length_copy ..
  { ht := cfg.ht
    hL3 := cfg.hL3
    htL := cfg.htL
    hLmax := cfg.hLmax
    W := W'
    hW_inj := cfg.hW_inj.comp eC.injective
    pi := pi'
    segWalk := sw
    hseg_path := fun s => by
      rw [SimpleGraph.Walk.isPath_def]; dsimp only [sw]; rw [SimpleGraph.Walk.support_copy]
      exact (cfg.hseg_path (f s)).support_nodup
    hseg_pos := fun s => by rw [hsw_len]; exact cfg.hseg_pos (f s)
    hseg_W := fun s w hw hwR => by
      dsimp only [sw] at hw; rw [SimpleGraph.Walk.support_copy] at hw; rw [hrangeW] at hwR
      rcases cfg.hseg_W (f s) w hw hwR with h1 | h2
      · left; exact h1.trans (hstart s).symm
      · right; exact h2.trans (hend s).symm
    hseg_disj := fun s1 s2 hne w hw1 hw2 => by
      dsimp only [sw] at hw1 hw2; rw [SimpleGraph.Walk.support_copy] at hw1 hw2; rw [hrangeW]
      exact cfg.hseg_disj (f s1) (f s2) (f.injective.ne hne) w hw1 hw2
    hC_sum := by
      have h1 : ∑ i : Fin t, (sw ⟨i.1, by omega⟩).length =
          ∑ i : Fin t, (cfg.segWalk ⟨(eC i).1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsw_len]
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, rotCSegPerm, eC, rotPerm, i.2]))
      rw [h1]
      exact (Fintype.sum_equiv eC _ (fun j : Fin t => (cfg.segWalk ⟨j.1, by omega⟩).length) (fun _ => rfl)).trans cfg.hC_sum
    hD_sum := by
      have h1 : ∑ j : Fin t, (sw ⟨t + j.1, by omega⟩).length =
          ∑ j : Fin t, (cfg.segWalk ⟨t + j.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsw_len]
        have hnot : ¬ t + j.1 < t := by omega
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, rotCSegPerm, hnot]))
      rw [h1]; exact cfg.hD_sum
    hGW_conn := by
      have himg : Finset.univ.image W' = Finset.univ.image cfg.W := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨eC i, hi⟩, fun ⟨i, hi⟩ => ⟨eC.symm i, by simpa [W'] using hi⟩⟩
      rw [himg]; exact cfg.hGW_conn
  }

lemma SegConfig.applyRotC_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) (b : ℕ) :
    permToList t (cfg.applyRotC b).pi = (permToList t cfg.pi).map (fun x => (x + (t - b % t)) % t) ∧
    (∀ s, (cfg.applyRotC b).IsLong s ↔ cfg.IsLong (rotCSegPerm t cfg.ht b s)) ∧
    (∀ s1 s2, (cfg.applyRotC b).HasBridge s1 s2 ↔
      cfg.HasBridge (rotCSegPerm t cfg.ht b s1) (rotCSegPerm t cfg.ht b s2)) := by
  have htr := cfg.transport_of_perm (cfg.applyRotC b) (by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨rotPerm t cfg.ht b i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨(rotPerm t cfg.ht b).symm i, by simp [SegConfig.applyRotC]⟩)
    (rotCSegPerm t cfg.ht b)
    (fun s => by simp [SegConfig.applyRotC])
    (fun s w => by simp [SegConfig.applyRotC])
  refine ⟨?_, htr.2.2.2.1, htr.2.2.2.2⟩
  simp [permToList, SegConfig.applyRotC, rotPerm, List.map_map]

-- 8.3 Generator 2: applyRevC
def SegConfig.applyRevC {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    SegConfig G t L :=
  let rC := revPerm t cfg.ht
  let f := revCSegPerm t
  let W' : Fin t → Fin n := fun i => cfg.W (rC i)
  let pi' : Equiv.Perm (Fin t) := cfg.pi.trans rC
  have hstart_c : ∀ (s : Fin (2 * t)) (h : s.1 < t),
      W' (segStartOf t pi' s) = cfg.W (segEndOf t cfg.ht cfg.pi (f s)) := by
    intro s h
    have hlt : t - 1 - s.1 < t := by omega
    simp only [W', rC, f, revPerm, revCSegPerm, segStartOf, segEndOf, h, dite_true, hlt, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; dsimp
    have : t - 1 - s.1 + 1 = t - s.1 := by omega
    rw [this]
  have hend_c : ∀ (s : Fin (2 * t)) (h : s.1 < t),
      W' (segEndOf t cfg.ht pi' s) = cfg.W (segStartOf t cfg.pi (f s)) := by
    intro s h
    have hlt : t - 1 - s.1 < t := by omega
    simp only [W', rC, f, revPerm, revCSegPerm, segStartOf, segEndOf, h, dite_true, hlt, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; dsimp
    by_cases hlast : s.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hlast]
      have h1 : t - (s.1 + 1) = t - 1 - s.1 := by omega
      rw [h1, Nat.mod_eq_of_lt hlt]
    · have h1 : s.1 + 1 = t := by omega
      rw [h1, Nat.mod_self]; simp; omega
  have hstart_d : ∀ (s : Fin (2 * t)) (h : ¬ s.1 < t),
      W' (segStartOf t pi' s) = cfg.W (segStartOf t cfg.pi (f s)) := by
    intro s h
    have hfs : f s = s := by apply Fin.ext; simp [f, revCSegPerm, h]
    rw [hfs]
    simp only [W', pi', rC, segStartOf, h, dite_false, Equiv.trans_apply, revPerm_invol]
  have hend_d : ∀ (s : Fin (2 * t)) (h : ¬ s.1 < t),
      W' (segEndOf t cfg.ht pi' s) = cfg.W (segEndOf t cfg.ht cfg.pi (f s)) := by
    intro s h
    have hfs : f s = s := by apply Fin.ext; simp [f, revCSegPerm, h]
    rw [hfs]
    simp only [W', pi', rC, segEndOf, h, dite_false, Equiv.trans_apply, revPerm_invol]
  have hrangeW : Set.range W' = Set.range cfg.W := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨rC i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨rC i, by simp [W', rC, revPerm_invol]⟩
  let sw : ∀ s : Fin (2 * t), G.Walk (W' (segStartOf t pi' s)) (W' (segEndOf t cfg.ht pi' s)) := fun s =>
    if h : s.1 < t then
      (cfg.segWalk (f s)).reverse.copy (hstart_c s h).symm (hend_c s h).symm
    else
      (cfg.segWalk (f s)).copy (hstart_d s h).symm (hend_d s h).symm
  have hsw_sup : ∀ s w, w ∈ (sw s).support ↔ w ∈ (cfg.segWalk (f s)).support := by
    intro s w; dsimp only [sw]
    split_ifs with h
    · simp [SimpleGraph.Walk.support_reverse]
    · simp
  have hsw_len : ∀ s, (sw s).length = (cfg.segWalk (f s)).length := by
    intro s; dsimp only [sw]
    split_ifs with h <;> simp
  { ht := cfg.ht
    hL3 := cfg.hL3
    htL := cfg.htL
    hLmax := cfg.hLmax
    W := W'
    hW_inj := cfg.hW_inj.comp rC.injective
    pi := pi'
    segWalk := sw
    hseg_path := fun s => by
      dsimp only [sw]; split_ifs with h
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact (cfg.hseg_path (f s)).reverse.support_nodup
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact (cfg.hseg_path (f s)).support_nodup
    hseg_pos := fun s => by rw [hsw_len]; exact cfg.hseg_pos (f s)
    hseg_W := fun s w hw hwR => by
      rw [hsw_sup] at hw; rw [hrangeW] at hwR
      rcases cfg.hseg_W (f s) w hw hwR with h1 | h2
      · by_cases h : s.1 < t
        · right; exact h1.trans (hend_c s h).symm
        · left; exact h1.trans (hstart_d s h).symm
      · by_cases h : s.1 < t
        · left; exact h2.trans (hstart_c s h).symm
        · right; exact h2.trans (hend_d s h).symm
    hseg_disj := fun s1 s2 hne w hw1 hw2 => by
      rw [hsw_sup] at hw1 hw2; rw [hrangeW]
      exact cfg.hseg_disj (f s1) (f s2) (f.injective.ne hne) w hw1 hw2
    hC_sum := by
      have h1 : ∑ i : Fin t, (sw ⟨i.1, by omega⟩).length =
          ∑ i : Fin t, (cfg.segWalk ⟨t - 1 - i.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsw_len]
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, revCSegPerm, i.2]))
      rw [h1]
      let eRev : Equiv.Perm (Fin t) :=
        { toFun := fun i => ⟨t - 1 - i.1, by omega⟩
          invFun := fun i => ⟨t - 1 - i.1, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      exact (Fintype.sum_equiv eRev _ (fun j : Fin t => (cfg.segWalk ⟨j.1, by omega⟩).length) (fun _ => rfl)).trans cfg.hC_sum
    hD_sum := by
      have h1 : ∑ j : Fin t, (sw ⟨t + j.1, by omega⟩).length =
          ∑ j : Fin t, (cfg.segWalk ⟨t + j.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsw_len]
        have hnot : ¬ t + j.1 < t := by omega
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, revCSegPerm, hnot]))
      rw [h1]; exact cfg.hD_sum
    hGW_conn := by
      have himg : Finset.univ.image W' = Finset.univ.image cfg.W := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨rC i, hi⟩, fun ⟨i, hi⟩ => ⟨rC i, by simpa [W', rC, revPerm_invol] using hi⟩⟩
      rw [himg]; exact cfg.hGW_conn
  }

lemma SegConfig.applyRevC_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    permToList t cfg.applyRevC.pi = (permToList t cfg.pi).map (fun x => (t - x) % t) ∧
    (∀ s, cfg.applyRevC.IsLong s ↔ cfg.IsLong (revCSegPerm t s)) ∧
    (∀ s1 s2, cfg.applyRevC.HasBridge s1 s2 ↔
      cfg.HasBridge (revCSegPerm t s1) (revCSegPerm t s2)) := by
  have htr := cfg.transport_of_perm cfg.applyRevC (by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨revPerm t cfg.ht i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨revPerm t cfg.ht i, by simp [SegConfig.applyRevC, revPerm_invol]⟩)
    (revCSegPerm t)
    (fun s => by dsimp only [SegConfig.applyRevC]; split_ifs <;> simp)
    (fun s w => by dsimp only [SegConfig.applyRevC]; split_ifs <;> simp [SimpleGraph.Walk.support_reverse])
  refine ⟨?_, htr.2.2.2.1, htr.2.2.2.2⟩
  simp [permToList, SegConfig.applyRevC, revPerm, List.map_map]

-- 8.4 Generator 3: applySwapCD
def SegConfig.applySwapCD {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    SegConfig G t L :=
  let f := swapCDSegPerm t
  let W' : Fin t → Fin n := fun i => cfg.W (cfg.pi i)
  let pi' : Equiv.Perm (Fin t) := cfg.pi.symm
  have hstart : ∀ s : Fin (2 * t), W' (segStartOf t pi' s) = cfg.W (segStartOf t cfg.pi (f s)) := by
    intro s
    by_cases h : s.1 < t
    · have hfs : f s = ⟨s.1 + t, by omega⟩ := by apply Fin.ext; simp [f, swapCDSegPerm, h]
      have hnot : ¬ s.1 + t < t := by omega
      rw [hfs]
      simp only [W', segStartOf, h, dite_true, hnot, dite_false]
      congr 2; apply Fin.ext; dsimp; omega
    · have hfs : f s = ⟨s.1 - t, by omega⟩ := by apply Fin.ext; simp [f, swapCDSegPerm, h]
      have hlt : s.1 - t < t := by omega
      rw [hfs]
      simp only [W', pi', segStartOf, h, dite_false, hlt, dite_true, Equiv.apply_symm_apply]
  have hend : ∀ s : Fin (2 * t), W' (segEndOf t cfg.ht pi' s) = cfg.W (segEndOf t cfg.ht cfg.pi (f s)) := by
    intro s
    by_cases h : s.1 < t
    · have hfs : f s = ⟨s.1 + t, by omega⟩ := by apply Fin.ext; simp [f, swapCDSegPerm, h]
      have hnot : ¬ s.1 + t < t := by omega
      rw [hfs]
      simp only [W', segEndOf, h, dite_true, hnot, dite_false]
      congr 2; apply Fin.ext; dsimp; congr 1; omega
    · have hfs : f s = ⟨s.1 - t, by omega⟩ := by apply Fin.ext; simp [f, swapCDSegPerm, h]
      have hlt : s.1 - t < t := by omega
      rw [hfs]
      simp only [W', pi', segEndOf, h, dite_false, hlt, dite_true, Equiv.apply_symm_apply]
  have hrangeW : Set.range W' = Set.range cfg.W := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact ⟨cfg.pi i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨cfg.pi.symm i, by simp [W']⟩
  let sw : ∀ s : Fin (2 * t), G.Walk (W' (segStartOf t pi' s)) (W' (segEndOf t cfg.ht pi' s)) :=
    fun s => (cfg.segWalk (f s)).copy (hstart s).symm (hend s).symm
  have hsw_len : ∀ s, (sw s).length = (cfg.segWalk (f s)).length := fun s => SimpleGraph.Walk.length_copy ..
  { ht := cfg.ht
    hL3 := cfg.hL3
    htL := cfg.htL
    hLmax := cfg.hLmax
    W := W'
    hW_inj := cfg.hW_inj.comp cfg.pi.injective
    pi := pi'
    segWalk := sw
    hseg_path := fun s => by
      rw [SimpleGraph.Walk.isPath_def]; dsimp only [sw]; rw [SimpleGraph.Walk.support_copy]
      exact (cfg.hseg_path (f s)).support_nodup
    hseg_pos := fun s => by rw [hsw_len]; exact cfg.hseg_pos (f s)
    hseg_W := fun s w hw hwR => by
      dsimp only [sw] at hw; rw [SimpleGraph.Walk.support_copy] at hw; rw [hrangeW] at hwR
      rcases cfg.hseg_W (f s) w hw hwR with h1 | h2
      · left; exact h1.trans (hstart s).symm
      · right; exact h2.trans (hend s).symm
    hseg_disj := fun s1 s2 hne w hw1 hw2 => by
      dsimp only [sw] at hw1 hw2; rw [SimpleGraph.Walk.support_copy] at hw1 hw2; rw [hrangeW]
      exact cfg.hseg_disj (f s1) (f s2) (f.injective.ne hne) w hw1 hw2
    hC_sum := by
      have h1 : ∑ i : Fin t, (sw ⟨i.1, by omega⟩).length =
          ∑ i : Fin t, (cfg.segWalk ⟨t + i.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsw_len]
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, swapCDSegPerm, i.2]; omega))
      rw [h1]; exact cfg.hD_sum
    hD_sum := by
      have h1 : ∑ j : Fin t, (sw ⟨t + j.1, by omega⟩).length =
          ∑ j : Fin t, (cfg.segWalk ⟨j.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsw_len]
        have hnot : ¬ t + j.1 < t := by omega
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [f, swapCDSegPerm, hnot]))
      rw [h1]; exact cfg.hC_sum
    hGW_conn := by
      have himg : Finset.univ.image W' = Finset.univ.image cfg.W := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨cfg.pi i, hi⟩, fun ⟨i, hi⟩ => ⟨cfg.pi.symm i, by simpa [W'] using hi⟩⟩
      rw [himg]; exact cfg.hGW_conn
  }

lemma permToList_nodup {t : ℕ} (pi : Equiv.Perm (Fin t)) : (permToList t pi).Nodup := by
  unfold permToList
  exact (List.nodup_finRange t).map fun a b hab => pi.injective (Fin.ext hab)

lemma permToList_symm {t : ℕ} (pi : Equiv.Perm (Fin t)) :
    permToList t pi.symm = (List.range t).map (fun x => (permToList t pi).idxOf x) := by
  apply List.ext_getElem
  · simp [permToList]
  · intro j hj1 hj2
    have hj : j < t := by simp [permToList] at hj1; exact hj1
    simp only [permToList, List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hnd := permToList_nodup pi
    have hidx_lt : (pi.symm ⟨j, hj⟩).1 < (permToList t pi).length := by simp [permToList]
    have hget : (permToList t pi)[(pi.symm ⟨j, hj⟩).1]'hidx_lt = j := by
      simp [permToList]
    have h1 := List.Nodup.idxOf_getElem hnd (pi.symm ⟨j, hj⟩).1 hidx_lt
    rw [hget] at h1
    exact h1.symm

lemma SegConfig.applySwapCD_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    permToList t cfg.applySwapCD.pi = (List.range t).map (fun x => (permToList t cfg.pi).idxOf x) ∧
    (∀ s, cfg.applySwapCD.IsLong s ↔ cfg.IsLong (swapCDSegPerm t s)) ∧
    (∀ s1 s2, cfg.applySwapCD.HasBridge s1 s2 ↔
      cfg.HasBridge (swapCDSegPerm t s1) (swapCDSegPerm t s2)) := by
  have htr := cfg.transport_of_perm cfg.applySwapCD (by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨cfg.pi i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨cfg.pi.symm i, by simp [SegConfig.applySwapCD]⟩)
    (swapCDSegPerm t)
    (fun s => by simp [SegConfig.applySwapCD])
    (fun s w => by simp [SegConfig.applySwapCD])
  exact ⟨permToList_symm cfg.pi, htr.2.2.2.1, htr.2.2.2.2⟩

-- 8.5 Parallel-Pair Lemmas
def isCrossParallelBool (t : ℕ) (piL : List ℕ) (i j : ℕ) : Bool :=
  let i1 := (i + 1) % t
  let pj := piL.getD j 0
  let pj1 := piL.getD ((j + 1) % t) 0
  (pj == i && pj1 == i1) || (pj == i1 && pj1 == i)

def isParSegBool (t : ℕ) (piL : List ℕ) (s1 s2 : ℕ) : Bool :=
  (decide (s1 < t ∧ t ≤ s2 ∧ s2 < 2 * t) && isCrossParallelBool t piL s1 (s2 - t)) ||
  (decide (s2 < t ∧ t ≤ s1 ∧ s1 < 2 * t) && isCrossParallelBool t piL s2 (s1 - t))

def SegConfig.IsCrossParallel {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (i j : Fin t) : Prop :=
  let i1 : Fin t := ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩
  let j1 : Fin t := ⟨(j.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩
  (cfg.pi j = i ∧ cfg.pi j1 = i1) ∨ (cfg.pi j = i1 ∧ cfg.pi j1 = i)

lemma SegConfig.isCrossParallelBool_iff {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (i j : Fin t) :
    isCrossParallelBool t (permToList t cfg.pi) i.1 j.1 = true ↔ cfg.IsCrossParallel i j := by
  have hj1 : (j.1 + 1) % t < t := Nat.mod_lt _ (by have := cfg.ht; omega)
  have hpj := permToList_getD cfg.pi j
  have hpj1 := permToList_getD cfg.pi ⟨(j.1 + 1) % t, hj1⟩
  dsimp at hpj hpj1
  simp only [isCrossParallelBool, SegConfig.IsCrossParallel, hpj, hpj1,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]

lemma SegConfig.isCrossParallel_swapCD {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    cfg.applySwapCD.IsCrossParallel j i := by
  simp only [SegConfig.IsCrossParallel, SegConfig.applySwapCD] at hpar ⊢
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
  · right; exact ⟨by rw [← h2]; simp, by rw [← h1]; simp⟩

-- Splice m consecutive C-segments starting at (i + 1) % t (1 <= m < t)
lemma SegConfig.cChainWalk {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (i : Fin t) :
    ∀ m : ℕ, 1 ≤ m → m < t →
      ∃ p : G.Walk (cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩)
                   (cfg.W ⟨(i.1 + 1 + m) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩),
        p.IsPath ∧
        p.length = ∑ r ∈ Finset.range m,
          (cfg.segWalk ⟨(i.1 + 1 + r) % t, by have := Nat.mod_lt (i.1 + 1 + r) (show 0 < t by have := cfg.ht; omega); omega⟩).length ∧
        (∀ w ∈ p.support, ∃ r < m,
          w ∈ (cfg.segWalk ⟨(i.1 + 1 + r) % t, by have := Nat.mod_lt (i.1 + 1 + r) (show 0 < t by have := cfg.ht; omega); omega⟩).support) := by
  have ht0 : 0 < t := by have := cfg.ht; omega
  intro m hm hmt
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0
      let s0 : Fin (2 * t) := ⟨(i.1 + 1) % t, by have := Nat.mod_lt (i.1 + 1) ht0; omega⟩
      have hs0_lt : s0.1 < t := Nat.mod_lt _ ht0
      refine ⟨(cfg.segWalk s0).copy
          (by simp [segStartOf, s0, hs0_lt])
          (by simp only [segEndOf, s0, hs0_lt, dite_true]; congr 1; apply Fin.ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]),
        by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path s0).support_nodup,
        by rw [SimpleGraph.Walk.length_copy, Finset.sum_range_one], ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_copy] at hw
      exact ⟨0, by omega, hw⟩
    · have hm'_pos : 1 ≤ m' := by omega
      obtain ⟨p, hp_path, hp_len, hp_sup⟩ := ih hm'_pos (by omega)
      let sm : Fin (2 * t) := ⟨(i.1 + 1 + m') % t, by have := Nat.mod_lt (i.1 + 1 + m') ht0; omega⟩
      have hsm_lt : sm.1 < t := Nat.mod_lt _ ht0
      let q : G.Walk (cfg.W ⟨(i.1 + 1 + m') % t, Nat.mod_lt _ ht0⟩)
                     (cfg.W ⟨(i.1 + 1 + (m' + 1)) % t, Nat.mod_lt _ ht0⟩) :=
        (cfg.segWalk sm).copy
          (by simp [segStartOf, sm, hsm_lt])
          (by simp only [segEndOf, sm, hsm_lt, dite_true]; congr 1; apply Fin.ext; dsimp
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path sm).support_nodup
      have hq_sup : ∀ w, w ∈ q.support ↔ w ∈ (cfg.segWalk sm).support := by
        intro w; simp [q]
      have hinter : ∀ w, w ∈ p.support → w ∈ q.support →
          w = cfg.W ⟨(i.1 + 1 + m') % t, Nat.mod_lt _ ht0⟩ := by
        intro w hwp hwq
        obtain ⟨r, hr, hwr⟩ := hp_sup w hwp
        rw [hq_sup] at hwq
        let sr : Fin (2 * t) := ⟨(i.1 + 1 + r) % t, by have := Nat.mod_lt (i.1 + 1 + r) ht0; omega⟩
        have hsr_lt : sr.1 < t := Nat.mod_lt _ ht0
        have hne_seg : sr ≠ sm := by
          intro h
          have hv : (i.1 + 1 + r) % t = (i.1 + 1 + m') % t := congr_arg Fin.val h
          have hdvd : t ∣ (m' - r) := by
            have := (Nat.modEq_iff_dvd' (show i.1 + 1 + r ≤ i.1 + 1 + m' by omega)).mp hv
            simpa [show i.1 + 1 + m' - (i.1 + 1 + r) = m' - r by omega] using this
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hwW := cfg.hseg_disj sr sm hne_seg w hwr hwq
        rcases cfg.hseg_W sm w hwq hwW with h1 | h2
        · simpa [segStartOf, sm, hsm_lt] using h1
        · exfalso
          rcases cfg.hseg_W sr w hwr hwW with h3 | h4
          · have heq := congr_arg Fin.val (cfg.hW_inj (h2.symm.trans h3))
            simp only [segEndOf, segStartOf, sm, sr, hsm_lt, hsr_lt, dite_true] at heq
            have hmod1 : ((i.1 + 1 + m') % t + 1) % t = (i.1 + 1 + m' + 1) % t := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod1] at heq
            have hdvd : t ∣ (m' + 1 - r) := by
              have := (Nat.modEq_iff_dvd' (show i.1 + 1 + r ≤ i.1 + 1 + m' + 1 by omega)).mp heq.symm
              simpa [show i.1 + 1 + m' + 1 - (i.1 + 1 + r) = m' + 1 - r by omega] using this
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          · have heq := congr_arg Fin.val (cfg.hW_inj (h2.symm.trans h4))
            simp only [segEndOf, sm, sr, hsm_lt, hsr_lt, dite_true] at heq
            have hmod1 : ((i.1 + 1 + m') % t + 1) % t = (i.1 + 1 + m' + 1) % t := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hmod2 : ((i.1 + 1 + r) % t + 1) % t = (i.1 + 1 + r + 1) % t := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hmod1, hmod2] at heq
            have hdvd : t ∣ (m' - r) := by
              have := (Nat.modEq_iff_dvd' (show i.1 + 1 + r + 1 ≤ i.1 + 1 + m' + 1 by omega)).mp heq.symm
              simpa [show i.1 + 1 + m' + 1 - (i.1 + 1 + r + 1) = m' - r by omega] using this
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
      refine ⟨p.append q, isPath_append_of_inter_eq hp_path hq_path hinter, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_append, hp_len, Finset.sum_range_succ]
        simp [q, sm]
      · intro w hw
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
        rcases hw with hwp | hwqt
        · obtain ⟨r, hr, hwr⟩ := hp_sup w hwp
          exact ⟨r, by omega, hwr⟩
        · have hwq : w ∈ q.support := by rw [walk_support_cons_tail q]; exact List.mem_cons_of_mem _ hwqt
          exact ⟨m', by omega, (hq_sup w).mp hwq⟩

lemma SegConfig.cRestWalk {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) (i : Fin t) :
    ∃ p : G.Walk (cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩) (cfg.W i),
      p.IsPath ∧ 1 ≤ p.length ∧
      p.length + (cfg.segWalk ⟨i.1, by omega⟩).length = L ∧
      (∀ w ∈ p.support, ∃ k : Fin t, k ≠ i ∧ w ∈ (cfg.segWalk ⟨k.1, by omega⟩).support) := by
  have ht := cfg.ht
  have ht0 : 0 < t := by omega
  obtain ⟨p0, hp0_path, hp0_len, hp0_sup⟩ := cfg.cChainWalk i (t - 1) (by omega) (by omega)
  have hend_eq : (⟨(i.1 + 1 + (t - 1)) % t, Nat.mod_lt _ ht0⟩ : Fin t) = i := by
    apply Fin.ext; dsimp
    have h1 : i.1 + 1 + (t - 1) = i.1 + t := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  let p := p0.copy rfl (congr_arg cfg.W hend_eq)
  have hp_len : p.length = p0.length := SimpleGraph.Walk.length_copy ..
  have hp_sup : ∀ w, w ∈ p.support ↔ w ∈ p0.support := fun w => by simp [p]
  have hsumL : p0.length + (cfg.segWalk ⟨i.1, by omega⟩).length = L := by
    rw [hp0_len]
    have hsum_all : (∑ r ∈ Finset.range (t - 1),
          (cfg.segWalk ⟨(i.1 + 1 + r) % t, by have := Nat.mod_lt (i.1 + 1 + r) ht0; omega⟩).length) +
        (cfg.segWalk ⟨i.1, by omega⟩).length =
        ∑ r : Fin t, (cfg.segWalk ⟨(i.1 + r.1) % t, by have := Nat.mod_lt (i.1 + r.1) ht0; omega⟩).length := by
      have hsplit : ∑ r : Fin t, (cfg.segWalk ⟨(i.1 + r.1) % t, by have := Nat.mod_lt (i.1 + r.1) ht0; omega⟩).length =
          ∑ r ∈ Finset.range t, (cfg.segWalk ⟨(i.1 + r) % t, by have := Nat.mod_lt (i.1 + r) ht0; omega⟩).length := by
        rw [Fin.sum_univ_eq_sum_range (fun r => (cfg.segWalk ⟨(i.1 + r) % t, by have := Nat.mod_lt (i.1 + r) ht0; omega⟩).length)]
      rw [hsplit]
      have hrange : Finset.range t = Finset.range ((t - 1) + 1) := congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by dsimp; congr 1; omega))
      · exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
    rw [hsum_all]
    let eShift : Equiv.Perm (Fin t) := rotPerm t cfg.ht i.1
    have hperm : ∑ r : Fin t, (cfg.segWalk ⟨(i.1 + r.1) % t, by have := Nat.mod_lt (i.1 + r.1) ht0; omega⟩).length =
        ∑ k : Fin t, (cfg.segWalk ⟨k.1, by omega⟩).length := by
      refine Fintype.sum_equiv eShift _ _ fun r => ?_
      exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [eShift, rotPerm, add_comm]))
    rw [hperm, cfg.hC_sum]
  refine ⟨p, by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hp0_path.support_nodup,
    ?_, by rw [hp_len, hsumL], ?_⟩
  · have hpos0 : 1 ≤ p0.length := by
      rw [hp0_len]
      have h0 : 0 ∈ Finset.range (t - 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun r => (cfg.segWalk ⟨(i.1 + 1 + r) % t, by have := Nat.mod_lt (i.1 + 1 + r) ht0; omega⟩).length)
        (fun _ _ => Nat.zero_le _) h0
      have := cfg.hseg_pos ⟨(i.1 + 1 + 0) % t, by have := Nat.mod_lt (i.1 + 1 + 0) ht0; omega⟩
      omega
    omega
  · intro w hw
    obtain ⟨r, hr, hwr⟩ := hp0_sup w ((hp_sup w).mp hw)
    let k : Fin t := ⟨(i.1 + 1 + r) % t, Nat.mod_lt _ ht0⟩
    have hki : k ≠ i := by
      intro h
      have hv : (i.1 + 1 + r) % t = i.1 := congr_arg Fin.val h
      have hv' : i.1 % t = (i.1 + 1 + r) % t := (Nat.mod_eq_of_lt i.2).trans hv.symm
      have hdvd : t ∣ (1 + r) := by
        have := (Nat.modEq_iff_dvd' (show i.1 ≤ i.1 + 1 + r by omega)).mp hv'
        simpa [show i.1 + 1 + r - i.1 = 1 + r by omega] using this
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact ⟨k, hki, hwr⟩

-- Oriented D-segment walk for a cross-parallel pair (i, j): goes from W i to W ((i+1)%t)
lemma SegConfig.orientedParDWalk {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    ∃ dW : G.Walk (cfg.W i) (cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩),
      dW.IsPath ∧ dW.length = (cfg.segWalk ⟨t + j.1, by omega⟩).length ∧
      (∀ w, w ∈ dW.support ↔ w ∈ (cfg.segWalk ⟨t + j.1, by omega⟩).support) := by
  have hnot : ¬ t + j.1 < t := by omega
  have hs_eq : segStartOf t cfg.pi ⟨t + j.1, by omega⟩ = cfg.pi j := by
    simp [segStartOf, hnot]
  have he_eq : segEndOf t cfg.ht cfg.pi ⟨t + j.1, by omega⟩ =
      cfg.pi ⟨(j.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
    simp [segEndOf, hnot]
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(cfg.segWalk ⟨t + j.1, by omega⟩).copy
        (by rw [hs_eq, h1]) (by rw [he_eq, h2]),
      by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).support_nodup,
      by rw [SimpleGraph.Walk.length_copy],
      fun w => by simp⟩
  · refine ⟨(cfg.segWalk ⟨t + j.1, by omega⟩).reverse.copy
        (by rw [he_eq, h2]) (by rw [hs_eq, h1]),
      by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).reverse.support_nodup,
      by simp,
      fun w => by simp [SimpleGraph.Walk.support_reverse]⟩

lemma SegConfig.parallel_len_le {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    (cfg.segWalk ⟨t + j.1, by omega⟩).length ≤ (cfg.segWalk ⟨i.1, by omega⟩).length := by
  obtain ⟨crest, hcr_path, hcr_pos, hcr_sum, hcr_sup⟩ := cfg.cRestWalk i
  obtain ⟨dW, hdW_path, hdW_len, hdW_sup⟩ := cfg.orientedParDWalk hpar
  by_cases h3 : 3 ≤ dW.length + crest.length
  · have hne : cfg.W i ≠ cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
      intro h
      have h1 := segStartOf_ne_segEndOf cfg.ht cfg.pi ⟨i.1, by omega⟩
      simp [segStartOf, segEndOf, i.2] at h1
      exact h1 (cfg.hW_inj h)
    have hinter : ∀ w, w ∈ dW.support → w ∈ crest.support →
        w = cfg.W i ∨ w = cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
      intro w hwd hwcr
      obtain ⟨k, _, hwk⟩ := hcr_sup w hwcr
      have hwd' := (hdW_sup w).mp hwd
      have hne_seg : (⟨t + j.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hwW := cfg.hseg_disj _ _ hne_seg w hwd' hwk
      rcases cfg.hseg_W ⟨t + j.1, by omega⟩ w hwd' hwW with h1 | h2
      · have hnot : ¬ t + j.1 < t := by omega
        simp only [segStartOf, hnot, dite_false] at h1
        have hsub : (⟨t + j.1 - t, by omega⟩ : Fin t) = j := Fin.ext (Nat.add_sub_cancel_left t j.1)
        rw [hsub] at h1
        rcases hpar with ⟨ha, _⟩ | ⟨ha, _⟩
        · left; exact h1.trans (congr_arg cfg.W ha)
        · right; exact h1.trans (congr_arg cfg.W ha)
      · have hnot : ¬ t + j.1 < t := by omega
        simp only [segEndOf, hnot, dite_false] at h2
        have hsub1 : (⟨(t + j.1 - t + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ : Fin t) =
            ⟨(j.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
          apply Fin.ext; dsimp; rw [Nat.add_sub_cancel_left]
        rw [hsub1] at h2
        rcases hpar with ⟨_, hb⟩ | ⟨_, hb⟩
        · right; exact h2.trans (congr_arg cfg.W hb)
        · left; exact h2.trans (congr_arg cfg.W hb)
    have hcyc := splice_two_paths_isCycle hdW_path hcr_path hne h3 hinter
    have hle := cfg.hLmax _ (dW.append crest) hcyc
    rw [SimpleGraph.Walk.length_append, hdW_len] at hle
    omega
  · have hpos_c := cfg.hseg_pos ⟨i.1, by omega⟩
    omega

lemma SegConfig.parallel_len_eq {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    (cfg.segWalk ⟨i.1, by omega⟩).length = (cfg.segWalk ⟨t + j.1, by omega⟩).length := by
  have h1 := cfg.parallel_len_le hpar
  have h2 := cfg.applySwapCD.parallel_len_le (cfg.isCrossParallel_swapCD hpar)
  have hnot : ¬ t + i.1 < t := by omega
  have hlen_sw : ∀ s, (cfg.applySwapCD.segWalk s).length = (cfg.segWalk (swapCDSegPerm t s)).length :=
    fun s => by simp [SegConfig.applySwapCD]
  have heq1 : (cfg.applySwapCD.segWalk ⟨t + i.1, by omega⟩).length = (cfg.segWalk ⟨i.1, by omega⟩).length := by
    rw [hlen_sw]
    exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [swapCDSegPerm, hnot]))
  have heq2 : (cfg.applySwapCD.segWalk ⟨j.1, by omega⟩).length = (cfg.segWalk ⟨t + j.1, by omega⟩).length := by
    rw [hlen_sw]
    exact congr_arg (fun x => (cfg.segWalk x).length) (Fin.ext (by simp [swapCDSegPerm, j.2]; omega))
  rw [heq1, heq2] at h2
  omega

lemma SegConfig.parallel_isLong_iff {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    cfg.IsLong ⟨i.1, by omega⟩ ↔ cfg.IsLong ⟨t + j.1, by omega⟩ := by
  simp only [SegConfig.IsLong, cfg.parallel_len_eq hpar]

-- Unified parallel-pair obstruction: NO path Q between segInter c_i and segInter d_j avoiding C_rest!
lemma SegConfig.no_path_between_par_avoiding_Crest {n t L : ℕ} {G : SimpleGraph (Fin n)}
    (cfg : SegConfig G t L) {i j : Fin t} (hpar : cfg.IsCrossParallel i j)
    {a b : Fin n} (ha : a ∈ cfg.segInter ⟨i.1, by omega⟩) (hb : b ∈ cfg.segInter ⟨t + j.1, by omega⟩)
    (Q : G.Walk a b) (hQ : Q.IsPath) (hQ_pos : 1 ≤ Q.length)
    (hQ_ci : ∀ w ∈ Q.support, w ∈ (cfg.segWalk ⟨i.1, by omega⟩).support → w = a)
    (hQ_dj : ∀ w ∈ Q.support, w ∈ (cfg.segWalk ⟨t + j.1, by omega⟩).support → w = b)
    (hQ_rest : ∀ k : Fin t, k ≠ i → ∀ w ∈ Q.support, w ∉ (cfg.segWalk ⟨k.1, by omega⟩).support) :
    False := by
  classical
  let u := cfg.W i
  let v := cfg.W ⟨(i.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩
  obtain ⟨crest, hcr_path, _, hcr_sum, hcr_sup⟩ := cfg.cRestWalk i
  obtain ⟨dW, hdW_path, hdW_len, hdW_sup⟩ := cfg.orientedParDWalk hpar
  let cW : G.Walk u v := (cfg.segWalk ⟨i.1, by omega⟩).copy
    (by simp [u, segStartOf, i.2]) (by simp [v, segEndOf, i.2])
  have hcW_path : cW.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).support_nodup
  have hcW_sup : ∀ w, w ∈ cW.support ↔ w ∈ (cfg.segWalk ⟨i.1, by omega⟩).support := fun w => by simp [cW]
  have hcW_len : cW.length = (cfg.segWalk ⟨i.1, by omega⟩).length := by simp [cW]
  have ha_sup : a ∈ cW.support := (hcW_sup a).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
  have hb_sup : b ∈ dW.support := (hdW_sup b).mpr (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
  have hau : a ≠ u := fun h => cfg.segInter_not_rangeW _ ha (h ▸ ⟨i, rfl⟩)
  have hav : a ≠ v := fun h => cfg.segInter_not_rangeW _ ha (h ▸ ⟨_, rfl⟩)
  have hbu : b ≠ u := fun h => cfg.segInter_not_rangeW _ hb (h ▸ ⟨i, rfl⟩)
  have hbv : b ≠ v := fun h => cfg.segInter_not_rangeW _ hb (h ▸ ⟨_, rfl⟩)
  obtain ⟨c1, c2, hc1, hc2, _, _, hc_sum, hc1_sub, hc2_sub, hc12⟩ := split_walk_one cW hcW_path ha_sup hau hav
  obtain ⟨d1, d2, hd1, hd2, _, _, hd_sum, hd1_sub, hd2_sub, hd12⟩ := split_walk_one dW hdW_path hb_sup hbu hbv
  have hne_cd : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨t + j.1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have hcd_inter : ∀ w, w ∈ cW.support → w ∈ dW.support → w = u ∨ w = v := by
    intro w hwc hwd
    have hwW := cfg.hseg_disj _ _ hne_cd w ((hcW_sup w).mp hwc) ((hdW_sup w).mp hwd)
    simpa [u, v, segStartOf, segEndOf, i.2] using cfg.hseg_W ⟨i.1, by omega⟩ w ((hcW_sup w).mp hwc) hwW
  have hccr_inter : ∀ w, w ∈ cW.support → w ∈ crest.support → w = u ∨ w = v := by
    intro w hwc hwcr
    obtain ⟨k, hki, hwk⟩ := hcr_sup w hwcr
    have hne : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := fun h =>
      hki (Fin.ext (by simpa using (congr_arg Fin.val h).symm))
    have hwW := cfg.hseg_disj _ _ hne w ((hcW_sup w).mp hwc) hwk
    simpa [u, v, segStartOf, segEndOf, i.2] using cfg.hseg_W ⟨i.1, by omega⟩ w ((hcW_sup w).mp hwc) hwW
  have hdcr_inter : ∀ w, w ∈ dW.support → w ∈ crest.support → w = u ∨ w = v := by
    intro w hwd hwcr
    obtain ⟨k, _, hwk⟩ := hcr_sup w hwcr
    have hne : (⟨t + j.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hwW := cfg.hseg_disj _ _ hne w ((hdW_sup w).mp hwd) hwk
    have hnot : ¬ t + j.1 < t := by omega
    have hsub : (⟨t + j.1 - t, by omega⟩ : Fin t) = j := Fin.ext (Nat.add_sub_cancel_left t j.1)
    have hsub1 : (⟨(t + j.1 - t + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ : Fin t) =
        ⟨(j.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
      apply Fin.ext; dsimp; rw [Nat.add_sub_cancel_left]
    rcases cfg.hseg_W ⟨t + j.1, by omega⟩ w ((hdW_sup w).mp hwd) hwW with h1 | h2
    · simp only [segStartOf, hnot, dite_false, hsub] at h1
      rcases hpar with ⟨h1', _⟩ | ⟨h1', _⟩
      · left; exact h1.trans (congr_arg cfg.W h1')
      · right; exact h1.trans (congr_arg cfg.W h1')
    · simp only [segEndOf, hnot, dite_false, hsub1] at h2
      rcases hpar with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · right; exact h2.trans (congr_arg cfg.W h2')
      · left; exact h2.trans (congr_arg cfg.W h2')
  have hv_not_c1 : v ∉ c1.support := fun hv1 => hav (hc12 v hv1 c2.end_mem_support).symm
  have hu_not_c2 : u ∉ c2.support := fun hu2 => hau (hc12 u c1.start_mem_support hu2).symm
  have hv_not_d1 : v ∉ d1.support := fun hv1 => hbv (hd12 v hv1 d2.end_mem_support).symm
  have hu_not_d2 : u ∉ d2.support := fun hu2 => hbu (hd12 u d1.start_mem_support hu2).symm
  have hQ_cr : ∀ w, w ∈ Q.support → w ∉ crest.support := fun w hwQ hwcr => by
    obtain ⟨k, hki, hwk⟩ := hcr_sup w hwcr
    exact hQ_rest k hki w hwQ hwk
  -- Cycle 1: c1 ++ Q ++ d2 ++ crest
  have hcyc1 : (((c1.append Q).append d2).append crest).IsCycle :=
    splice_four_paths_isCycle hc1 hQ hd2 hcr_path
      (fun w hw1 hwQ => hQ_ci w hwQ ((hcW_sup w).mp (hc1_sub w hw1)))
      (fun w hwQ hw2 => hQ_dj w hwQ ((hdW_sup w).mp (hd2_sub w hw2)))
      (fun w hw2 hwcr => (hdcr_inter w (hd2_sub w hw2) hwcr).resolve_left (fun h => hu_not_d2 (h ▸ hw2)))
      (fun w hwcr hw1 => (hccr_inter w (hc1_sub w hw1) hwcr).resolve_right (fun h => hv_not_c1 (h ▸ hw1)))
      (fun w hw1 hw2 => by
        rcases hcd_inter w (hc1_sub w hw1) (hd2_sub w hw2) with rfl | rfl
        · exact hu_not_d2 hw2
        · exact hv_not_c1 hw1)
      hQ_cr
  -- Cycle 2: d1 ++ Q.reverse ++ c2 ++ crest
  have hcyc2 : (((d1.append Q.reverse).append c2).append crest).IsCycle :=
    splice_four_paths_isCycle hd1 hQ.reverse hc2 hcr_path
      (fun w hw1 hwQ => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        exact hQ_dj w hwQ ((hdW_sup w).mp (hd1_sub w hw1)))
      (fun w hwQ hw2 => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        exact hQ_ci w hwQ ((hcW_sup w).mp (hc2_sub w hw2)))
      (fun w hw2 hwcr => (hccr_inter w (hc2_sub w hw2) hwcr).resolve_left (fun h => hu_not_c2 (h ▸ hw2)))
      (fun w hwcr hw1 => (hdcr_inter w (hd1_sub w hw1) hwcr).resolve_right (fun h => hv_not_d1 (h ▸ hw1)))
      (fun w hw1 hw2 => by
        rcases hcd_inter w (hc2_sub w hw2) (hd1_sub w hw1) with rfl | rfl
        · exact hu_not_c2 hw2
        · exact hv_not_d1 hw1)
      (fun w hwQ hwcr => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwQ
        exact hQ_cr w hwQ hwcr)
  have hle1 := cfg.hLmax _ _ hcyc1
  have hle2 := cfg.hLmax _ _ hcyc2
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle1 hle2
  have hpar_eq := cfg.parallel_len_eq hpar
  omega

lemma SegConfig.not_hasBridge_parallel {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    {i j : Fin t} (hpar : cfg.IsCrossParallel i j) :
    ¬ cfg.HasBridge ⟨i.1, by omega⟩ ⟨t + j.1, by omega⟩ := by
  rintro ⟨_, a, b, P, ha, hb, hP, hP_pos, hP_AV⟩
  refine cfg.no_path_between_par_avoiding_Crest hpar ha hb P hP hP_pos ?_ ?_ ?_
  · intro w hwP hwc
    rcases hP_AV w hwP (cfg.segWalk_sub_allVerts _ hwc) with hwa | hwb
    · exact hwa
    · exfalso; subst hwb
      have hne : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨t + j.1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      exact cfg.segInter_not_rangeW _ hb (cfg.hseg_disj _ _ hne w hwc (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1))
  · intro w hwP hwd
    rcases hP_AV w hwP (cfg.segWalk_sub_allVerts _ hwd) with hwa | hwb
    · exfalso; subst hwa
      have hne : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨t + j.1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      exact cfg.segInter_not_rangeW _ ha (cfg.hseg_disj _ _ hne w (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) hwd)
    · exact hwb
  · intro k hki w hwP hwk
    rcases hP_AV w hwP (cfg.segWalk_sub_allVerts _ hwk) with hwa | hwb
    · subst hwa
      have hne : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := fun h =>
        hki (Fin.ext (by simpa using (congr_arg Fin.val h).symm))
      exact cfg.segInter_not_rangeW _ ha (cfg.hseg_disj _ _ hne w (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1) hwk)
    · subst hwb
      have hne : (⟨t + j.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      exact cfg.segInter_not_rangeW _ hb (cfg.hseg_disj _ _ hne w (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) hwk)

-- Interior subpath helper: walk between two interior vertices of a path avoids both endpoints
lemma subpath_interior {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v b1 b2 : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (hb1 : b1 ∈ p.support) (hb2 : b2 ∈ p.support)
    (hb1u : b1 ≠ u) (hb1v : b1 ≠ v) (hb2u : b2 ≠ u) (hb2v : b2 ≠ v) :
    ∃ q : G.Walk b1 b2, ∀ w ∈ q.support, w ∈ p.support ∧ w ≠ u ∧ w ≠ v := by
  have hdrop_no_u : ∀ {x : V} (hx : x ∈ p.support), x ≠ u → u ∉ (p.dropUntil x hx).support := by
    intro x hx hxu hu_in
    have hsup := congr_arg SimpleGraph.Walk.support (p.take_spec hx)
    rw [SimpleGraph.Walk.support_append] at hsup
    have hnd := hp.support_nodup; rw [← hsup] at hnd
    rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
    rw [walk_support_cons_tail (p.dropUntil x hx), List.mem_cons] at hu_in
    rcases hu_in with rfl | hut
    · exact hxu rfl
    · exact hdisj u (p.takeUntil x hx).start_mem_support u hut rfl
  have htake_no_v : ∀ {x y : V} (r : G.Walk x v), r.IsPath → (hy : y ∈ r.support) → y ≠ v →
      v ∉ (r.takeUntil y hy).support := by
    intro x y r hr hy hyv hv_in
    have hsup := congr_arg SimpleGraph.Walk.support (r.take_spec hy)
    rw [SimpleGraph.Walk.support_append] at hsup
    have hnd := hr.support_nodup; rw [← hsup] at hnd
    rcases List.nodup_append.mp hnd with ⟨_, _, hdisj⟩
    have hv_tail : v ∈ (r.dropUntil y hy).support.tail :=
      end_mem_tail_support_of_pos (r.dropUntil y hy) (walk_pos_of_ne _ hyv)
    exact hdisj v hv_in v hv_tail rfl
  by_cases h2in : b2 ∈ (p.dropUntil b1 hb1).support
  · refine ⟨(p.dropUntil b1 hb1).takeUntil b2 h2in, fun w hw => ?_⟩
    have hw_drop := SimpleGraph.Walk.support_takeUntil_subset_support _ h2in hw
    refine ⟨SimpleGraph.Walk.support_dropUntil_subset_support p hb1 hw_drop,
      fun hwu => hdrop_no_u hb1 hb1u (hwu ▸ hw_drop),
      fun hwv => htake_no_v (p.dropUntil b1 hb1) (hp.dropUntil hb1) h2in hb2v (hwv ▸ hw)⟩
  · have h1in : b1 ∈ (p.dropUntil b2 hb2).support := by
      have hsup1 := congr_arg SimpleGraph.Walk.support (p.take_spec hb1)
      rw [SimpleGraph.Walk.support_append] at hsup1
      have h2t : b2 ∈ (p.takeUntil b1 hb1).support := by
        rw [← hsup1, List.mem_append] at hb2
        exact hb2.resolve_right (fun hm => h2in (by rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ hm))
      have hsup2 := congr_arg SimpleGraph.Walk.support (p.take_spec hb2)
      rw [SimpleGraph.Walk.support_append] at hsup2
      by_contra hnot1
      have h1t : b1 ∈ (p.takeUntil b2 hb2).support := by
        rw [← hsup2, List.mem_append] at hb1
        exact hb1.resolve_right (fun hm => hnot1 (by rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ hm))
      have hlen1 := takeUntil_length_eq_idxOf p hp hb1
      have hlen2 := takeUntil_length_eq_idxOf p hp hb2
      have hle1 : (p.takeUntil b2 hb2).length ≤ (p.takeUntil b1 hb1).length := by
        have hlen_tu : ((p.takeUntil b1 hb1).takeUntil b2 h2t).length ≤ (p.takeUntil b1 hb1).length := by
          have := congr_arg SimpleGraph.Walk.length ((p.takeUntil b1 hb1).take_spec h2t)
          rw [SimpleGraph.Walk.length_append] at this; omega
        have heq_idx : ((p.takeUntil b1 hb1).takeUntil b2 h2t).length = (p.takeUntil b2 hb2).length := by
          rw [takeUntil_length_eq_idxOf _ (hp.takeUntil hb1) h2t, hlen2]
          have hidx_app : p.support.idxOf b2 = (p.takeUntil b1 hb1).support.idxOf b2 := by
            rw [← hsup1, List.idxOf_append_of_mem h2t]
          exact hidx_app.symm
        omega
      have hle2 : (p.takeUntil b1 hb1).length ≤ (p.takeUntil b2 hb2).length := by
        have hlen_tu : ((p.takeUntil b2 hb2).takeUntil b1 h1t).length ≤ (p.takeUntil b2 hb2).length := by
          have := congr_arg SimpleGraph.Walk.length ((p.takeUntil b2 hb2).take_spec h1t)
          rw [SimpleGraph.Walk.length_append] at this; omega
        have heq_idx : ((p.takeUntil b2 hb2).takeUntil b1 h1t).length = (p.takeUntil b1 hb1).length := by
          rw [takeUntil_length_eq_idxOf _ (hp.takeUntil hb2) h1t, hlen1]
          have hidx_app : p.support.idxOf b1 = (p.takeUntil b2 hb2).support.idxOf b1 := by
            rw [← hsup2, List.idxOf_append_of_mem h1t]
          exact hidx_app.symm
        omega
      have hidx_eq : p.support.idxOf b1 = p.support.idxOf b2 := by omega
      have hb_eq : b1 = b2 := by
        have hlt1 := List.idxOf_lt_length_of_mem hb1
        have hlt2 := List.idxOf_lt_length_of_mem hb2
        have h1g := List.getElem_idxOf hlt1
        have h2g := List.getElem_idxOf hlt2
        rw [← h1g, ← h2g]; congr 1
      exact h2in (hb_eq ▸ (p.dropUntil b1 hb1).start_mem_support)
    refine ⟨((p.dropUntil b2 hb2).takeUntil b1 h1in).reverse, fun w hw => ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    have hw_drop := SimpleGraph.Walk.support_takeUntil_subset_support _ h1in hw
    refine ⟨SimpleGraph.Walk.support_dropUntil_subset_support p hb2 hw_drop,
      fun hwu => hdrop_no_u hb2 hb2u (hwu ▸ hw_drop),
      fun hwv => htake_no_v (p.dropUntil b2 hb2) (hp.dropUntil hb2) h1in hb1v (hwv ▸ hw)⟩

lemma SegConfig.not_cherry_parallel_of_D {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s0 : Fin (2 * t)) (hs0_D : t ≤ s0.1) {i j : Fin t} (hpar : cfg.IsCrossParallel i j)
    (hs0_ne_j : s0 ≠ ⟨t + j.1, by omega⟩) :
    ¬ (cfg.HasBridge s0 ⟨i.1, by omega⟩ ∧ cfg.HasBridge s0 ⟨t + j.1, by omega⟩) := by
  classical
  rintro ⟨⟨_, b1, a1, P1, hb1, ha1, _, _, hP1_AV⟩, ⟨_, b2, a2, P2, hb2, ha2, _, _, hP2_AV⟩⟩
  have hb1_sup : b1 ∈ (cfg.segWalk s0).support := List.mem_toFinset.mp (Finset.mem_filter.mp hb1).1
  have hb2_sup : b2 ∈ (cfg.segWalk s0).support := List.mem_toFinset.mp (Finset.mem_filter.mp hb2).1
  have hb1u : b1 ≠ cfg.W (segStartOf t cfg.pi s0) := fun h => cfg.segInter_not_rangeW s0 hb1 (h ▸ ⟨_, rfl⟩)
  have hb1v : b1 ≠ cfg.W (segEndOf t cfg.ht cfg.pi s0) := fun h => cfg.segInter_not_rangeW s0 hb1 (h ▸ ⟨_, rfl⟩)
  have hb2u : b2 ≠ cfg.W (segStartOf t cfg.pi s0) := fun h => cfg.segInter_not_rangeW s0 hb2 (h ▸ ⟨_, rfl⟩)
  have hb2v : b2 ≠ cfg.W (segEndOf t cfg.ht cfg.pi s0) := fun h => cfg.segInter_not_rangeW s0 hb2 (h ▸ ⟨_, rfl⟩)
  obtain ⟨q0, hq0⟩ := subpath_interior (cfg.segWalk s0) (cfg.hseg_path s0) hb1_sup hb2_sup hb1u hb1v hb2u hb2v
  have hq0_inter : ∀ w ∈ q0.support, w ∈ cfg.segInter s0 := by
    intro w hw
    rcases hq0 w hw with ⟨hws, hwu, hwv⟩
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hws, ?_⟩
    intro hwW
    rcases cfg.hseg_W s0 w hws ((cfg.mem_WFinset_iff w).mp hwW) with rfl | rfl
    · exact hwu rfl
    · exact hwv rfl
  let W0 : G.Walk a1 a2 := P1.reverse.append (q0.append P2)
  let Q : G.Walk a1 a2 := W0.toPath
  have hne_ij : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨t + j.1, by omega⟩ := by
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have ha12 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp (cfg.segInter_disj hne_ij) ha1 (h ▸ ha2)
  have hQ_mem : ∀ w ∈ Q.support, w ∈ P1.support ∨ w ∈ q0.support ∨ w ∈ P2.support := by
    intro w hw
    have hw0 := SimpleGraph.Walk.support_toPath_subset_support W0 hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw0
    rcases hw0 with h1 | h2
    · left; rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
    · have hw2 : w ∈ (q0.append P2).support := by
        rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ h2
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hw2
      rcases hw2 with hq | hp2
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (by rw [walk_support_cons_tail]; exact List.mem_cons_of_mem _ hp2))
  have hsegInter_not_other : ∀ {s s' : Fin (2 * t)}, s ≠ s' → ∀ {w}, w ∈ cfg.segInter s →
      w ∉ (cfg.segWalk s').support := fun {s s'} hne {w} hw hws' =>
    cfg.segInter_not_rangeW s hw (cfg.hseg_disj s s' hne w (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1) hws')
  refine cfg.no_path_between_par_avoiding_Crest hpar ha1 ha2 Q W0.toPath.2 (walk_pos_of_ne Q ha12) ?_ ?_ ?_
  · intro w hwQ hwc
    have hwAV := cfg.segWalk_sub_allVerts _ hwc
    have hs0_ne_i : s0 ≠ ⟨i.1, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rcases hQ_mem w hwQ with h1 | hq | h2
    · rcases hP1_AV w h1 hwAV with rfl | rfl
      · exact False.elim (hsegInter_not_other hs0_ne_i hb1 hwc)
      · rfl
    · exact False.elim (hsegInter_not_other hs0_ne_i (hq0_inter w hq) hwc)
    · rcases hP2_AV w h2 hwAV with rfl | rfl
      · exact False.elim (hsegInter_not_other hs0_ne_i hb2 hwc)
      · exact False.elim (hsegInter_not_other hne_ij.symm ha2 hwc)
  · intro w hwQ hwd
    have hwAV := cfg.segWalk_sub_allVerts _ hwd
    rcases hQ_mem w hwQ with h1 | hq | h2
    · rcases hP1_AV w h1 hwAV with rfl | rfl
      · exact False.elim (hsegInter_not_other hs0_ne_j hb1 hwd)
      · exact False.elim (hsegInter_not_other hne_ij ha1 hwd)
    · exact False.elim (hsegInter_not_other hs0_ne_j (hq0_inter w hq) hwd)
    · rcases hP2_AV w h2 hwAV with rfl | rfl
      · exact False.elim (hsegInter_not_other hs0_ne_j hb2 hwd)
      · rfl
  · intro k hki w hwQ hwk
    have hwAV := cfg.segWalk_sub_allVerts _ hwk
    have hs0_ne_k : s0 ≠ ⟨k.1, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hi_ne_k : (⟨i.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := fun h =>
      hki (Fin.ext (by simpa using (congr_arg Fin.val h).symm))
    have hj_ne_k : (⟨t + j.1, by omega⟩ : Fin (2 * t)) ≠ ⟨k.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    rcases hQ_mem w hwQ with h1 | hq | h2
    · rcases hP1_AV w h1 hwAV with rfl | rfl
      · exact hsegInter_not_other hs0_ne_k hb1 hwk
      · exact hsegInter_not_other hi_ne_k ha1 hwk
    · exact hsegInter_not_other hs0_ne_k (hq0_inter w hq) hwk
    · rcases hP2_AV w h2 hwAV with rfl | rfl
      · exact hsegInter_not_other hs0_ne_k hb2 hwk
      · exact hsegInter_not_other hj_ne_k ha2 hwk

lemma SegConfig.not_cherry_parallel {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (s0 : Fin (2 * t)) {i j : Fin t} (hpar : cfg.IsCrossParallel i j)
    (hs0_ne_i : s0 ≠ ⟨i.1, by omega⟩) (hs0_ne_j : s0 ≠ ⟨t + j.1, by omega⟩) :
    ¬ (cfg.HasBridge s0 ⟨i.1, by omega⟩ ∧ cfg.HasBridge s0 ⟨t + j.1, by omega⟩) := by
  by_cases hD : t ≤ s0.1
  · exact cfg.not_cherry_parallel_of_D s0 hD hpar hs0_ne_j
  · rintro ⟨h1, h2⟩
    have hlt : s0.1 < t := by omega
    let s0' : Fin (2 * t) := ⟨s0.1 + t, by omega⟩
    have hsw := cfg.applySwapCD_spec.2.2
    have h1' : cfg.applySwapCD.HasBridge s0' ⟨t + i.1, by omega⟩ := by
      rw [hsw]
      have hf1 : swapCDSegPerm t s0' = s0 := by
        apply Fin.ext; simp [s0', swapCDSegPerm, show ¬ s0.1 + t < t by omega]
      have hf2 : swapCDSegPerm t ⟨t + i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
        apply Fin.ext; simp [swapCDSegPerm, show ¬ t + i.1 < t by omega]
      rwa [hf1, hf2]
    have h2' : cfg.applySwapCD.HasBridge s0' ⟨j.1, by omega⟩ := by
      rw [hsw]
      have hf1 : swapCDSegPerm t s0' = s0 := by
        apply Fin.ext; simp [s0', swapCDSegPerm, show ¬ s0.1 + t < t by omega]
      have hf2 : swapCDSegPerm t ⟨j.1, by omega⟩ = ⟨t + j.1, by omega⟩ := by
        apply Fin.ext; simp [swapCDSegPerm, j.2]; omega
      rwa [hf1, hf2]
    have hne' : s0' ≠ ⟨t + i.1, by omega⟩ := by
      intro h; exact hs0_ne_i (Fin.ext (by
        have hv : s0.1 + t = t + i.1 := congr_arg Fin.val h
        change s0.1 = i.1; omega))
    exact cfg.applySwapCD.not_cherry_parallel_of_D s0' (by dsimp [s0']; omega)
      (cfg.isCrossParallel_swapCD hpar) hne' ⟨h2', h1'⟩

-- 8.6 Generator 4: applySwapPar
def swapParSegPerm (t : ℕ) (i j : Fin t) : Equiv.Perm (Fin (2 * t)) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨t + j.1, by omega⟩

def SegConfig.applySwapPar {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (i j : Fin t) (hpar : cfg.IsCrossParallel i j) : SegConfig G t L :=
  let si : Fin (2 * t) := ⟨i.1, by omega⟩
  let sj : Fin (2 * t) := ⟨t + j.1, by omega⟩
  let f := swapParSegPerm t i j
  have hfl : f si = sj := Equiv.swap_apply_left si sj
  have hfr : f sj = si := Equiv.swap_apply_right si sj
  have hfo : ∀ s, s ≠ si → s ≠ sj → f s = s := fun s h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hnot_j : ¬ t + j.1 < t := by omega
  have hsub_j : (⟨t + j.1 - t, by omega⟩ : Fin t) = j := Fin.ext (Nat.add_sub_cancel_left t j.1)
  have hsub_j1 : (⟨(t + j.1 - t + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ : Fin t) =
      ⟨(j.1 + 1) % t, Nat.mod_lt _ (by have := cfg.ht; omega)⟩ := by
    apply Fin.ext; dsimp; rw [Nat.add_sub_cancel_left]
  have hsame_or : (segStartOf t cfg.pi sj = segStartOf t cfg.pi si ∧
      segEndOf t cfg.ht cfg.pi sj = segEndOf t cfg.ht cfg.pi si) ∨
    (segStartOf t cfg.pi sj = segEndOf t cfg.ht cfg.pi si ∧
      segEndOf t cfg.ht cfg.pi sj = segStartOf t cfg.pi si) := by
    simp only [segStartOf, segEndOf, si, sj, i.2, dite_true, hnot_j, dite_false, hsub_j, hsub_j1]
    exact hpar
  let sw : ∀ s : Fin (2 * t), G.Walk (cfg.W (segStartOf t cfg.pi s)) (cfg.W (segEndOf t cfg.ht cfg.pi s)) :=
    fun s =>
      if h1 : s = si then
        if hdir : segStartOf t cfg.pi sj = segStartOf t cfg.pi si ∧
            segEndOf t cfg.ht cfg.pi sj = segEndOf t cfg.ht cfg.pi si then
          (cfg.segWalk sj).copy (by rw [h1, hdir.1]) (by rw [h1, hdir.2])
        else
          have hopp := hsame_or.resolve_left hdir
          (cfg.segWalk sj).reverse.copy (by rw [h1, hopp.2]) (by rw [h1, hopp.1])
      else if h2 : s = sj then
        if hdir : segStartOf t cfg.pi sj = segStartOf t cfg.pi si ∧
            segEndOf t cfg.ht cfg.pi sj = segEndOf t cfg.ht cfg.pi si then
          (cfg.segWalk si).copy (by rw [h2, hdir.1]) (by rw [h2, hdir.2])
        else
          have hopp := hsame_or.resolve_left hdir
          (cfg.segWalk si).reverse.copy (by rw [h2, hopp.1]) (by rw [h2, hopp.2])
      else cfg.segWalk s
  have hsw_len : ∀ s, (sw s).length = (cfg.segWalk (f s)).length := by
    intro s; dsimp only [sw]
    by_cases h1 : s = si
    · subst h1; rw [dif_pos rfl, hfl]; split_ifs <;> simp
    · by_cases h2 : s = sj
      · subst h2; rw [dif_neg h1, dif_pos rfl, hfr]; split_ifs <;> simp
      · rw [dif_neg h1, dif_neg h2, hfo s h1 h2]
  have hsw_sup : ∀ s w, w ∈ (sw s).support ↔ w ∈ (cfg.segWalk (f s)).support := by
    intro s w; dsimp only [sw]
    by_cases h1 : s = si
    · subst h1; rw [dif_pos rfl, hfl]; split_ifs <;> simp [SimpleGraph.Walk.support_reverse]
    · by_cases h2 : s = sj
      · subst h2; rw [dif_neg h1, dif_pos rfl, hfr]; split_ifs <;> simp [SimpleGraph.Walk.support_reverse]
      · rw [dif_neg h1, dif_neg h2, hfo s h1 h2]
  { ht := cfg.ht
    hL3 := cfg.hL3
    htL := cfg.htL
    hLmax := cfg.hLmax
    W := cfg.W
    hW_inj := cfg.hW_inj
    pi := cfg.pi
    segWalk := sw
    hseg_path := fun s => by
      dsimp only [sw]
      split_ifs <;> try (rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).support_nodup)
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).reverse.support_nodup
      · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (cfg.hseg_path _).reverse.support_nodup
      · exact cfg.hseg_path s
    hseg_pos := fun s => by rw [hsw_len]; exact cfg.hseg_pos (f s)
    hseg_W := fun s w hw hwR => by
      rw [hsw_sup] at hw
      rcases cfg.hseg_W (f s) w hw hwR with h1 | h2
      · by_cases hs1 : s = si
        · subst hs1; rw [hfl] at h1
          rcases hsame_or with ⟨ha, _⟩ | ⟨ha, _⟩
          · left; exact h1.trans (congr_arg cfg.W ha)
          · right; exact h1.trans (congr_arg cfg.W ha)
        · by_cases hs2 : s = sj
          · subst hs2; rw [hfr] at h1
            rcases hsame_or with ⟨ha, _⟩ | ⟨_, hb⟩
            · left; exact h1.trans (congr_arg cfg.W ha.symm)
            · right; exact h1.trans (congr_arg cfg.W hb.symm)
          · rw [hfo s hs1 hs2] at h1; exact Or.inl h1
      · by_cases hs1 : s = si
        · subst hs1; rw [hfl] at h2
          rcases hsame_or with ⟨_, hb⟩ | ⟨_, hb⟩
          · right; exact h2.trans (congr_arg cfg.W hb)
          · left; exact h2.trans (congr_arg cfg.W hb)
        · by_cases hs2 : s = sj
          · subst hs2; rw [hfr] at h2
            rcases hsame_or with ⟨_, hb⟩ | ⟨ha, _⟩
            · right; exact h2.trans (congr_arg cfg.W hb.symm)
            · left; exact h2.trans (congr_arg cfg.W ha.symm)
          · rw [hfo s hs1 hs2] at h2; exact Or.inr h2
    hseg_disj := fun s1 s2 hne w hw1 hw2 => by
      rw [hsw_sup] at hw1 hw2
      exact cfg.hseg_disj (f s1) (f s2) (f.injective.ne hne) w hw1 hw2
    hC_sum := by
      have h1 : ∑ k : Fin t, (sw ⟨k.1, by omega⟩).length = ∑ k : Fin t, (cfg.segWalk ⟨k.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsw_len]
        by_cases hki : k = i
        · subst hki; rw [show (⟨k.1, by omega⟩ : Fin (2 * t)) = si from rfl, hfl]
          exact (cfg.parallel_len_eq hpar).symm
        · have hne1 : (⟨k.1, by omega⟩ : Fin (2 * t)) ≠ si := fun h =>
            hki (Fin.ext (by simpa [si] using congr_arg Fin.val h))
          have hne2 : (⟨k.1, by omega⟩ : Fin (2 * t)) ≠ sj := by
            intro h; have := congr_arg Fin.val h; dsimp [sj] at this; omega
          rw [hfo _ hne1 hne2]
      rw [h1]; exact cfg.hC_sum
    hD_sum := by
      have h1 : ∑ k : Fin t, (sw ⟨t + k.1, by omega⟩).length = ∑ k : Fin t, (cfg.segWalk ⟨t + k.1, by omega⟩).length := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsw_len]
        by_cases hkj : k = j
        · subst hkj; rw [show (⟨t + k.1, by omega⟩ : Fin (2 * t)) = sj from rfl, hfr]
          exact cfg.parallel_len_eq hpar
        · have hne1 : (⟨t + k.1, by omega⟩ : Fin (2 * t)) ≠ si := by
            intro h; have := congr_arg Fin.val h; dsimp [si] at this; omega
          have hne2 : (⟨t + k.1, by omega⟩ : Fin (2 * t)) ≠ sj := by
            intro h; exact hkj (Fin.ext (by have := congr_arg Fin.val h; dsimp [sj] at this; omega))
          rw [hfo _ hne1 hne2]
      rw [h1]; exact cfg.hD_sum
    hGW_conn := cfg.hGW_conn
  }

lemma SegConfig.applySwapPar_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (i j : Fin t) (hpar : cfg.IsCrossParallel i j) :
    permToList t (cfg.applySwapPar i j hpar).pi = permToList t cfg.pi ∧
    (∀ s, (cfg.applySwapPar i j hpar).IsLong s ↔ cfg.IsLong (swapParSegPerm t i j s)) ∧
    (∀ s1 s2, (cfg.applySwapPar i j hpar).HasBridge s1 s2 ↔
      cfg.HasBridge (swapParSegPerm t i j s1) (swapParSegPerm t i j s2)) := by
  let si : Fin (2 * t) := ⟨i.1, by omega⟩
  let sj : Fin (2 * t) := ⟨t + j.1, by omega⟩
  have hfl : swapParSegPerm t i j si = sj := Equiv.swap_apply_left si sj
  have hfr : swapParSegPerm t i j sj = si := Equiv.swap_apply_right si sj
  have hfo : ∀ s, s ≠ si → s ≠ sj → swapParSegPerm t i j s = s :=
    fun s h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have htr := cfg.transport_of_perm (cfg.applySwapPar i j hpar) rfl (swapParSegPerm t i j)
    (fun s => by
      dsimp only [SegConfig.applySwapPar]
      by_cases h1 : s = si
      · subst h1; rw [dif_pos rfl, hfl]; split_ifs <;> simp [si, sj]
      · by_cases h2 : s = sj
        · subst h2; rw [dif_neg h1, dif_pos rfl, hfr]; split_ifs <;> simp [si, sj]
        · rw [dif_neg h1, dif_neg h2, hfo s h1 h2])
    (fun s w => by
      dsimp only [SegConfig.applySwapPar]
      by_cases h1 : s = si
      · subst h1; rw [dif_pos rfl, hfl]; split_ifs <;> simp [si, sj, SimpleGraph.Walk.support_reverse]
      · by_cases h2 : s = sj
        · subst h2; rw [dif_neg h1, dif_pos rfl, hfr]; split_ifs <;> simp [si, sj, SimpleGraph.Walk.support_reverse]
        · rw [dif_neg h1, dif_neg h2, hfo s h1 h2])
  exact ⟨rfl, htr.2.2.2.1, htr.2.2.2.2⟩

-- 8.7 Composable Symmetry Lists (AtomSymm)
inductive AtomSymm where
  | rotC (b : ℕ) : AtomSymm
  | revC : AtomSymm
  | swapCD : AtomSymm
  | swapPar (i j : ℕ) : AtomSymm
  deriving DecidableEq

def applyAtomPi (t : ℕ) (piL : List ℕ) : AtomSymm → List ℕ
  | .rotC b => piL.map (fun x => (x + (t - b % t)) % t)
  | .revC => piL.map (fun x => (t - x) % t)
  | .swapCD => (List.range t).map (fun x => piL.idxOf x)
  | .swapPar _ _ => piL

def applyAtomOldSeg (t : ℕ) : AtomSymm → ℕ → ℕ
  | .rotC b, s => if s < t then (s + b) % t else s
  | .revC, s => if s < t then t - 1 - s else s
  | .swapCD, s => if s < t then s + t else s - t
  | .swapPar i j, s => if s == i then t + j else if s == t + j then i else s

def isValidAtom (t : ℕ) (piL : List ℕ) : AtomSymm → Bool
  | .rotC _ => true
  | .revC => true
  | .swapCD => true
  | .swapPar i j => decide (i < t ∧ j < t) && isCrossParallelBool t piL i j

def applySymmPi (t : ℕ) (piL : List ℕ) : List AtomSymm → List ℕ
  | [] => piL
  | a :: rest => applySymmPi t (applyAtomPi t piL a) rest

def applySymmOldSeg (t : ℕ) : List AtomSymm → ℕ → ℕ
  | [], s => s
  | a :: rest, s => applyAtomOldSeg t a (applySymmOldSeg t rest s)

def isValidSymm (t : ℕ) (piL : List ℕ) : List AtomSymm → Bool
  | [] => true
  | a :: rest => isValidAtom t piL a && isValidSymm t (applyAtomPi t piL a) rest

lemma applyAtomOldSeg_lt {t : ℕ} (ht : 2 ≤ t) (piL : List ℕ) (a : AtomSymm)
    (hvalid : isValidAtom t piL a = true) {s : ℕ} (hs : s < 2 * t) :
    applyAtomOldSeg t a s < 2 * t := by
  cases a with
  | rotC b =>
    dsimp [applyAtomOldSeg]; split_ifs
    · have := Nat.mod_lt (s + b) (show 0 < t by omega); omega
    · exact hs
  | revC => dsimp [applyAtomOldSeg]; split_ifs <;> omega
  | swapCD => dsimp [applyAtomOldSeg]; split_ifs <;> omega
  | swapPar i j =>
    simp only [isValidAtom, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    dsimp [applyAtomOldSeg]; split_ifs <;> omega

lemma applySymmOldSeg_lt {t : ℕ} (ht : 2 ≤ t) (piL : List ℕ) (gs : List AtomSymm)
    (hvalid : isValidSymm t piL gs = true) {s : ℕ} (hs : s < 2 * t) :
    applySymmOldSeg t gs s < 2 * t := by
  induction gs generalizing piL with
  | nil => exact hs
  | cons a rest ih =>
    simp only [isValidSymm, Bool.and_eq_true] at hvalid
    exact applyAtomOldSeg_lt ht piL a hvalid.1 (ih (applyAtomPi t piL a) hvalid.2)

def SegConfig.applyAtom {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (a : AtomSymm) (h : isValidAtom t (permToList t cfg.pi) a = true) : SegConfig G t L :=
  match a, h with
  | .rotC b, _ => cfg.applyRotC b
  | .revC, _ => cfg.applyRevC
  | .swapCD, _ => cfg.applySwapCD
  | .swapPar i j, h =>
    have hbd : i < t ∧ j < t := by
      simp only [isValidAtom, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hpar : cfg.IsCrossParallel ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ := by
      rw [← cfg.isCrossParallelBool_iff]
      simp only [isValidAtom, Bool.and_eq_true] at h; exact h.2
    cfg.applySwapPar ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ hpar

lemma SegConfig.applyAtom_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (a : AtomSymm) (h : isValidAtom t (permToList t cfg.pi) a = true) :
    permToList t (cfg.applyAtom a h).pi = applyAtomPi t (permToList t cfg.pi) a ∧
    (∀ s : Fin (2 * t), (cfg.applyAtom a h).IsLong s ↔
      cfg.IsLong ⟨applyAtomOldSeg t a s.1, applyAtomOldSeg_lt cfg.ht _ a h s.2⟩) ∧
    (∀ s1 s2 : Fin (2 * t), (cfg.applyAtom a h).HasBridge s1 s2 ↔
      cfg.HasBridge ⟨applyAtomOldSeg t a s1.1, applyAtomOldSeg_lt cfg.ht _ a h s1.2⟩
                    ⟨applyAtomOldSeg t a s2.1, applyAtomOldSeg_lt cfg.ht _ a h s2.2⟩) := by
  cases a with
  | rotC b =>
    rcases cfg.applyRotC_spec b with ⟨hpi, hL, hB⟩
    have hseg : ∀ s : Fin (2 * t), rotCSegPerm t cfg.ht b s =
        ⟨applyAtomOldSeg t (.rotC b) s.1, applyAtomOldSeg_lt cfg.ht _ (.rotC b) h s.2⟩ := fun s =>
      Fin.ext (by dsimp [rotCSegPerm, applyAtomOldSeg]; split_ifs <;> rfl)
    refine ⟨hpi, fun s => ?_, fun s1 s2 => ?_⟩
    · change (cfg.applyRotC b).IsLong s ↔ _; rw [hL, hseg]
    · change (cfg.applyRotC b).HasBridge s1 s2 ↔ _; rw [hB, hseg, hseg]
  | revC =>
    rcases cfg.applyRevC_spec with ⟨hpi, hL, hB⟩
    have hseg : ∀ s : Fin (2 * t), revCSegPerm t s =
        ⟨applyAtomOldSeg t .revC s.1, applyAtomOldSeg_lt cfg.ht _ .revC h s.2⟩ := fun s =>
      Fin.ext (by dsimp [revCSegPerm, applyAtomOldSeg]; split_ifs <;> rfl)
    refine ⟨hpi, fun s => ?_, fun s1 s2 => ?_⟩
    · change cfg.applyRevC.IsLong s ↔ _; rw [hL, hseg]
    · change cfg.applyRevC.HasBridge s1 s2 ↔ _; rw [hB, hseg, hseg]
  | swapCD =>
    rcases cfg.applySwapCD_spec with ⟨hpi, hL, hB⟩
    have hseg : ∀ s : Fin (2 * t), swapCDSegPerm t s =
        ⟨applyAtomOldSeg t .swapCD s.1, applyAtomOldSeg_lt cfg.ht _ .swapCD h s.2⟩ := fun s =>
      Fin.ext (by dsimp [swapCDSegPerm, applyAtomOldSeg]; split_ifs <;> rfl)
    refine ⟨hpi, fun s => ?_, fun s1 s2 => ?_⟩
    · change cfg.applySwapCD.IsLong s ↔ _; rw [hL, hseg]
    · change cfg.applySwapCD.HasBridge s1 s2 ↔ _; rw [hB, hseg, hseg]
  | swapPar i j =>
    have hbd : i < t ∧ j < t := by
      simp only [isValidAtom, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hpar : cfg.IsCrossParallel ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ := by
      rw [← cfg.isCrossParallelBool_iff]
      simp only [isValidAtom, Bool.and_eq_true] at h; exact h.2
    rcases cfg.applySwapPar_spec ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ hpar with ⟨hpi, hL, hB⟩
    have hseg : ∀ s : Fin (2 * t),
        swapParSegPerm t ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ s =
        ⟨applyAtomOldSeg t (.swapPar i j) s.1, applyAtomOldSeg_lt cfg.ht _ (.swapPar i j) h s.2⟩ := by
      intro s; apply Fin.ext; dsimp [swapParSegPerm, applyAtomOldSeg]
      by_cases h1 : s = ⟨i, by omega⟩
      · subst h1; simp
      · by_cases h2 : s = ⟨t + j, by omega⟩
        · subst h2
          have hne : t + j ≠ i := by omega
          simp [hne]
        · have hne1 : s.1 ≠ i := fun heq => h1 (Fin.ext heq)
          have hne2 : s.1 ≠ t + j := fun heq => h2 (Fin.ext heq)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [hne1, hne2]
    refine ⟨hpi, fun s => ?_, fun s1 s2 => ?_⟩
    · rw [show cfg.applyAtom (.swapPar i j) h = cfg.applySwapPar ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ hpar from rfl, hL, hseg]
    · rw [show cfg.applyAtom (.swapPar i j) h = cfg.applySwapPar ⟨i, hbd.1⟩ ⟨j, hbd.2⟩ hpar from rfl, hB, hseg, hseg]

def SegConfig.applySymm {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L) :
    (gs : List AtomSymm) → isValidSymm t (permToList t cfg.pi) gs = true → SegConfig G t L
  | [], _ => cfg
  | a :: rest, h =>
    have h1 : isValidAtom t (permToList t cfg.pi) a = true := (Bool.and_eq_true ..).mp h |>.1
    have h2 : isValidSymm t (applyAtomPi t (permToList t cfg.pi) a) rest = true := (Bool.and_eq_true ..).mp h |>.2
    let cfg1 := cfg.applyAtom a h1
    cfg1.applySymm rest (by rw [(cfg.applyAtom_spec a h1).1]; exact h2)

lemma SegConfig.applySymm_spec {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (gs : List AtomSymm) (h : isValidSymm t (permToList t cfg.pi) gs = true) :
    permToList t (cfg.applySymm gs h).pi = applySymmPi t (permToList t cfg.pi) gs ∧
    (∀ s : Fin (2 * t), (cfg.applySymm gs h).IsLong s ↔
      cfg.IsLong ⟨applySymmOldSeg t gs s.1, applySymmOldSeg_lt cfg.ht _ gs h s.2⟩) ∧
    (∀ s1 s2 : Fin (2 * t), (cfg.applySymm gs h).HasBridge s1 s2 ↔
      cfg.HasBridge ⟨applySymmOldSeg t gs s1.1, applySymmOldSeg_lt cfg.ht _ gs h s1.2⟩
                    ⟨applySymmOldSeg t gs s2.1, applySymmOldSeg_lt cfg.ht _ gs h s2.2⟩) := by
  induction gs generalizing cfg with
  | nil => exact ⟨rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | cons a rest ih =>
    have h1 : isValidAtom t (permToList t cfg.pi) a = true := (Bool.and_eq_true ..).mp h |>.1
    have h2 : isValidSymm t (applyAtomPi t (permToList t cfg.pi) a) rest = true := (Bool.and_eq_true ..).mp h |>.2
    let cfg1 := cfg.applyAtom a h1
    have hsp1 := cfg.applyAtom_spec a h1
    have h2' : isValidSymm t (permToList t cfg1.pi) rest = true := by rw [hsp1.1]; exact h2
    rcases ih cfg1 h2' with ⟨hpi_r, hL_r, hB_r⟩
    refine ⟨?_, ?_, ?_⟩
    · change permToList t (cfg1.applySymm rest h2').pi = applySymmPi t (applyAtomPi t (permToList t cfg.pi) a) rest
      rw [hpi_r, hsp1.1]
    · intro s
      change (cfg1.applySymm rest h2').IsLong s ↔ _
      rw [hL_r s, hsp1.2.1]; rfl
    · intro s1 s2
      change (cfg1.applySymm rest h2').HasBridge s1 s2 ↔ _
      rw [hB_r s1 s2, hsp1.2.2]; rfl

-- 8.8 Canonical Permutations (46 total for t = 2..7) and Canonicalization Theorem
def canonicalPerms : ℕ → List (List ℕ)
  | 2 => [[0, 1]]
  | 3 => [[0, 1, 2]]
  | 4 => [[0, 1, 2, 3], [0, 1, 3, 2]]
  | 5 => [[0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 4, 2], [0, 2, 4, 1, 3]]
  | 6 => [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 5, 4], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 4, 3],
          [0, 1, 3, 2, 5, 4], [0, 1, 3, 5, 2, 4], [0, 1, 3, 5, 4, 2], [0, 1, 4, 5, 2, 3],
          [0, 1, 5, 3, 4, 2], [0, 2, 4, 1, 5, 3]]
  | 7 => [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 5, 6, 4], [0, 1, 2, 3, 6, 5, 4],
          [0, 1, 2, 4, 3, 6, 5], [0, 1, 2, 4, 5, 6, 3], [0, 1, 2, 4, 6, 3, 5], [0, 1, 2, 4, 6, 5, 3],
          [0, 1, 2, 5, 6, 3, 4], [0, 1, 2, 5, 6, 4, 3], [0, 1, 2, 6, 4, 5, 3], [0, 1, 3, 2, 4, 6, 5],
          [0, 1, 3, 2, 5, 6, 4], [0, 1, 3, 4, 6, 2, 5], [0, 1, 3, 5, 2, 6, 4], [0, 1, 3, 5, 4, 6, 2],
          [0, 1, 3, 5, 6, 2, 4], [0, 1, 3, 5, 6, 4, 2], [0, 1, 3, 6, 2, 5, 4], [0, 1, 3, 6, 4, 2, 5],
          [0, 1, 3, 6, 4, 5, 2], [0, 1, 4, 3, 6, 5, 2], [0, 1, 4, 6, 2, 5, 3], [0, 1, 4, 6, 3, 5, 2],
          [0, 1, 5, 6, 3, 4, 2], [0, 2, 4, 1, 6, 3, 5], [0, 2, 4, 6, 1, 3, 5], [0, 2, 5, 1, 3, 6, 4]]
  | _ => []

def allPermsAux : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun x => (allPermsAux n (xs.erase x)).map (x :: ·)

lemma mem_allPermsAux_of_perm : ∀ (l xs : List ℕ), l.Perm xs → l ∈ allPermsAux l.length xs := by
  intro l
  induction l with
  | nil => intro xs _; simp [allPermsAux]
  | cons x rest ih =>
    intro xs hp
    have hx : x ∈ xs := hp.subset (List.mem_cons_self ..)
    have hrest : rest.Perm (xs.erase x) := (hp.trans (List.perm_cons_erase hx)).cons_inv
    simp only [List.length_cons, allPermsAux, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, rest, ih (xs.erase x) hrest, rfl⟩

-- Fast O(t) geometric symmetry search (computes invPi ONCE, builds AtomSymm ONLY on match!)
def fastFindInCands (t : ℕ) (canons : List (List ℕ)) (p0 : List ℕ) (sw : Bool) : Option (List AtomSymm) :=
  let ds := List.range t
  let rec tryD : List ℕ → Option (List AtomSymm)
    | [] => none
    | d :: rest =>
      let q0 := (List.range t).map fun j => p0.getD ((j + d) % t) 0
      let b0 := q0.headD 0
      let c0 := q0.map fun x => (x + (t - b0 % t)) % t
      if canons.contains c0 then
        some (if sw then [.rotC d, .swapCD, .rotC b0] else [.swapCD, .rotC d, .swapCD, .rotC b0])
      else
        let c0r := q0.map fun x => ((t - x) % t + (t - ((t - b0) % t) % t)) % t
        if canons.contains c0r then
          some (if sw then [.rotC d, .swapCD, .revC, .rotC ((t - b0) % t)]
                else [.swapCD, .rotC d, .swapCD, .revC, .rotC ((t - b0) % t)])
        else
          let q1 := (List.range t).map fun j => p0.getD ((t - j + d) % t) 0
          let b1 := q1.headD 0
          let c1 := q1.map fun x => (x + (t - b1 % t)) % t
          if canons.contains c1 then
            some (if sw then [.rotC d, .revC, .swapCD, .rotC b1]
                  else [.swapCD, .rotC d, .revC, .swapCD, .rotC b1])
          else
            let c1r := q1.map fun x => ((t - x) % t + (t - ((t - b1) % t) % t)) % t
            if canons.contains c1r then
              some (if sw then [.rotC d, .revC, .swapCD, .revC, .rotC ((t - b1) % t)]
                    else [.swapCD, .rotC d, .revC, .swapCD, .revC, .rotC ((t - b1) % t)])
            else tryD rest
  tryD ds

def findCanonSymm (t : ℕ) (piL : List ℕ) : List AtomSymm :=
  let canons := canonicalPerms t
  match fastFindInCands t canons piL false with
  | some gs => gs
  | none =>
    let invPi := (List.range t).map fun x => piL.idxOf x
    match fastFindInCands t canons invPi true with
    | some gs => gs
    | none => []

def isGeomSymm : List AtomSymm → Bool
  | [] => true
  | .swapPar _ _ :: _ => false
  | _ :: rest => isGeomSymm rest

lemma isValidSymm_of_isGeomSymm (t : ℕ) (piL : List ℕ) (gs : List AtomSymm)
    (hg : isGeomSymm gs = true) : isValidSymm t piL gs = true := by
  induction gs generalizing piL with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | rotC _ => exact ih _ hg
    | revC => exact ih _ hg
    | swapCD => exact ih _ hg
    | swapPar _ _ => simp [isGeomSymm] at hg

lemma fastFindInCands_geom (t : ℕ) (canons : List (List ℕ)) (p0 : List ℕ) (sw : Bool)
    (gs : List AtomSymm) (h : fastFindInCands t canons p0 sw = some gs) :
    isGeomSymm gs = true := by
  unfold fastFindInCands at h
  suffices ∀ ds, fastFindInCands.tryD t canons p0 sw ds = some gs → isGeomSymm gs = true from this _ h
  intro ds
  induction ds with
  | nil => intro h0; simp [fastFindInCands.tryD] at h0
  | cons d rest ih =>
    intro h0; unfold fastFindInCands.tryD at h0
    dsimp only at h0
    split_ifs at h0 <;> first | (injection h0 with h0; subst h0; rfl) | exact ih h0

lemma findCanonSymm_geom (t : ℕ) (piL : List ℕ) : isGeomSymm (findCanonSymm t piL) = true := by
  unfold findCanonSymm
  dsimp only
  cases h1 : fastFindInCands t (canonicalPerms t) piL false with
  | some gs => exact fastFindInCands_geom t _ piL false gs h1
  | none =>
    cases h2 : fastFindInCands t (canonicalPerms t) ((List.range t).map fun x => piL.idxOf x) true with
    | some gs => exact fastFindInCands_geom t _ _ true gs h2
    | none => rfl

def checkCanonOne (t : ℕ) (rest : List ℕ) : Bool :=
  let piL := 0 :: rest
  decide (applySymmPi t piL (findCanonSymm t piL) ∈ canonicalPerms t)

def checkCanonAll (t : ℕ) : Bool :=
  (allPermsAux (t - 1) (List.range' 1 (t - 1))).all (checkCanonOne t)

def checkCanon7Pair (x y : ℕ) : Bool :=
  (allPermsAux 4 (((List.range' 1 6).erase x).erase y)).all fun tail4 => checkCanonOne 7 (x :: y :: tail4)

def checkCanon7Half (x : ℕ) (hi : Bool) : Bool :=
  (((List.range' 1 6).erase x).filter (fun y => if hi then decide (4 ≤ y) else decide (y < 4))).all
    (checkCanon7Pair x)

lemma checkCanonAll_2 : checkCanonAll 2 = true := by decide
lemma checkCanonAll_3 : checkCanonAll 3 = true := by decide
lemma checkCanonAll_4 : checkCanonAll 4 = true := by decide
lemma checkCanonAll_5 : checkCanonAll 5 = true := by decide
lemma checkCanonAll_6 : checkCanonAll 6 = true := by decide
lemma checkCanon7_1a : checkCanon7Half 1 false = true := by decide
lemma checkCanon7_1b : checkCanon7Half 1 true = true := by decide
lemma checkCanon7_2a : checkCanon7Half 2 false = true := by decide
lemma checkCanon7_2b : checkCanon7Half 2 true = true := by decide
lemma checkCanon7_3a : checkCanon7Half 3 false = true := by decide
lemma checkCanon7_3b : checkCanon7Half 3 true = true := by decide
lemma checkCanon7_4a : checkCanon7Half 4 false = true := by decide
lemma checkCanon7_4b : checkCanon7Half 4 true = true := by decide
lemma checkCanon7_5a : checkCanon7Half 5 false = true := by decide
lemma checkCanon7_5b : checkCanon7Half 5 true = true := by decide
lemma checkCanon7_6a : checkCanon7Half 6 false = true := by decide
lemma checkCanon7_6b : checkCanon7Half 6 true = true := by decide

lemma checkCanon7_of_half (x : ℕ) (ha : checkCanon7Half x false = true) (hb : checkCanon7Half x true = true) :
    ∀ tail5 ∈ allPermsAux 5 ((List.range' 1 6).erase x), checkCanonOne 7 (x :: tail5) = true := by
  intro tail5 ht5
  change tail5 ∈ ((List.range' 1 6).erase x).flatMap
    (fun y => (allPermsAux 4 (((List.range' 1 6).erase x).erase y)).map (y :: ·)) at ht5
  rw [List.mem_flatMap] at ht5
  rcases ht5 with ⟨y, hy, hmap⟩
  rw [List.mem_map] at hmap
  rcases hmap with ⟨tail4, ht4, rfl⟩
  by_cases hlt : y < 4
  · have hyf : y ∈ ((List.range' 1 6).erase x).filter (fun y => if false then decide (4 ≤ y) else decide (y < 4)) :=
      List.mem_filter.mpr ⟨hy, by simp [hlt]⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp ha y hyf) tail4 ht4
  · have hge : 4 ≤ y := by omega
    have hyf : y ∈ ((List.range' 1 6).erase x).filter (fun y => if true then decide (4 ≤ y) else decide (y < 4)) :=
      List.mem_filter.mpr ⟨hy, by simp [hge]⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp hb y hyf) tail4 ht4

lemma checkCanonAll_7 : checkCanonAll 7 = true := by
  unfold checkCanonAll
  rw [List.all_eq_true]
  intro rest hrest
  change rest ∈ (List.range' 1 6).flatMap (fun x => (allPermsAux 5 ((List.range' 1 6).erase x)).map (x :: ·)) at hrest
  rw [List.mem_flatMap] at hrest
  rcases hrest with ⟨x, hx, hmap⟩
  rw [List.mem_map] at hmap
  rcases hmap with ⟨tail5, ht5, rfl⟩
  have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
    simp [List.range'] at hx; omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCanon7_of_half 1 checkCanon7_1a checkCanon7_1b tail5 ht5
  · exact checkCanon7_of_half 2 checkCanon7_2a checkCanon7_2b tail5 ht5
  · exact checkCanon7_of_half 3 checkCanon7_3a checkCanon7_3b tail5 ht5
  · exact checkCanon7_of_half 4 checkCanon7_4a checkCanon7_4b tail5 ht5
  · exact checkCanon7_of_half 5 checkCanon7_5a checkCanon7_5b tail5 ht5
  · exact checkCanon7_of_half 6 checkCanon7_6a checkCanon7_6b tail5 ht5

lemma permToList_perm_range {t : ℕ} (pi : Equiv.Perm (Fin t)) :
    (permToList t pi).Perm (List.range t) := by
  refine (List.perm_ext_iff_of_nodup (permToList_nodup pi) List.nodup_range).mpr fun x => ?_
  simp only [permToList, List.mem_map, List.mem_finRange, true_and, List.mem_range]
  constructor
  · rintro ⟨j, rfl⟩; exact (pi j).2
  · intro hx; exact ⟨pi.symm ⟨x, hx⟩, by simp⟩

lemma SegConfig.canonize {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (ht7 : t ≤ 7) :
    ∃ cfg' : SegConfig G t L, permToList t cfg'.pi ∈ canonicalPerms t := by
  have ht2 := cfg.ht
  -- First rotate D so pi' 0 = 0
  let d0 : ℕ := (cfg.pi.symm ⟨0, by omega⟩).1
  let rot0 : List AtomSymm := [.swapCD, .rotC d0, .swapCD]
  have hrot0 : isValidSymm t (permToList t cfg.pi) rot0 = true :=
    isValidSymm_of_isGeomSymm t _ rot0 rfl
  let cfg0 := cfg.applySymm rot0 hrot0
  have hpi0_head : cfg0.pi ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have hsp := (cfg.applySymm_spec rot0 hrot0).1
    have h0_lt : 0 < (permToList t cfg0.pi).length := by simp [permToList]; omega
    have hget0 : (permToList t cfg0.pi)[0]'h0_lt = (cfg0.pi ⟨0, by omega⟩).1 := by simp [permToList]
    have hpi0_eq : (permToList t cfg0.pi)[0]'h0_lt = 0 := by
      have hd0_lt : d0 < t := (cfg.pi.symm ⟨0, by omega⟩).2
      have hnd := permToList_nodup cfg.pi
      have hidx_zero : (permToList t cfg.pi).idxOf 0 = d0 := by
        have hlt : d0 < (permToList t cfg.pi).length := by simp [permToList, hd0_lt]
        have hget : (permToList t cfg.pi)[d0]'hlt = 0 := by simp [permToList, d0]
        have := List.Nodup.idxOf_getElem hnd d0 hlt
        rwa [hget] at this
      let Lmid : List ℕ := (List.range t).map fun y => ((permToList t cfg.pi).idxOf y + (t - d0 % t)) % t
      have hrot_pi : applySymmPi t (permToList t cfg.pi) rot0 = (List.range t).map (fun x => Lmid.idxOf x) := by
        simp [rot0, applySymmPi, applyAtomPi, Lmid, List.map_map, Function.comp_def]
      have hLmid_head : Lmid.head? = some 0 := by
        have hne : Lmid ≠ [] := by intro h; have := congr_arg List.length h; simp [Lmid] at this; omega
        have h0_L : 0 < Lmid.length := by simp [Lmid]; omega
        have hval : Lmid[0]'h0_L = 0 := by
          simp only [Lmid, List.getElem_map, List.getElem_range, hidx_zero, Nat.mod_eq_of_lt hd0_lt]
          have : d0 + (t - d0) = t := by omega
          rw [this, Nat.mod_self]
        cases hL : Lmid with
        | nil => exact False.elim (hne hL)
        | cons a tl => simp [hL] at hval; simp [hval]
      have hLmid_idx0 : Lmid.idxOf 0 = 0 := by
        cases hL : Lmid with
        | nil => simp [hL] at hLmid_head
        | cons a tl =>
          simp only [hL, List.head?_cons, Option.some.injEq] at hLmid_head
          subst hLmid_head; simp
      have hval0 : (applySymmPi t (permToList t cfg.pi) rot0).getD 0 99 = 0 := by
        rw [hrot_pi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        simp only [List.getElem_map, List.getElem_range, hLmid_idx0]
      have hgetD : (permToList t cfg0.pi).getD 0 99 = (permToList t cfg0.pi)[0]'h0_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt, Option.getD_some]
      rw [← hgetD, hsp, hval0]
    exact Fin.ext (hget0.symm.trans hpi0_eq)
  -- Express permToList t cfg0.pi = 0 :: rest with rest.Perm (List.range' 1 (t - 1))
  have hcons : permToList t cfg0.pi = 0 :: (permToList t cfg0.pi).tail := by
    have hne : permToList t cfg0.pi ≠ [] := by intro h; have := congr_arg List.length h; simp [permToList] at this; omega
    cases hl : permToList t cfg0.pi with
    | nil => exact False.elim (hne hl)
    | cons a rest =>
      have h0 : (permToList t cfg0.pi)[0]'(by simp [permToList]; omega) = a := by simp [hl]
      have h0' : (permToList t cfg0.pi)[0]'(by simp [permToList]; omega) = 0 := by
        simp [permToList, hpi0_head]
      rw [← h0, h0']; rfl
  have hrange_cons : List.range t = 0 :: List.range' 1 (t - 1) := by
    have ht_eq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht_eq]
    rw [List.range_eq_range', List.range'_succ]
  have hperm_rest : (permToList t cfg0.pi).tail.Perm (List.range' 1 (t - 1)) := by
    have hp := permToList_perm_range cfg0.pi
    rw [hcons, hrange_cons] at hp
    exact hp.cons_inv
  have hlen_rest : (permToList t cfg0.pi).tail.length = t - 1 := by
    rw [hperm_rest.length_eq, List.length_range']
  have hmem_all : (permToList t cfg0.pi).tail ∈ allPermsAux (t - 1) (List.range' 1 (t - 1)) := by
    have h := mem_allPermsAux_of_perm (permToList t cfg0.pi).tail (List.range' 1 (t - 1)) hperm_rest
    rwa [hlen_rest] at h
  have hcheck : checkCanonAll t = true := by
    have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkCanonAll_2
    · exact checkCanonAll_3
    · exact checkCanonAll_4
    · exact checkCanonAll_5
    · exact checkCanonAll_6
    · exact checkCanonAll_7
  have hhit : checkCanonOne t (permToList t cfg0.pi).tail = true :=
    List.all_eq_true.mp hcheck _ hmem_all
  simp only [checkCanonOne, decide_eq_true_eq, ← hcons] at hhit
  let gs := findCanonSymm t (permToList t cfg0.pi)
  have hgs_valid : isValidSymm t (permToList t cfg0.pi) gs = true :=
    isValidSymm_of_isGeomSymm t _ gs (findCanonSymm_geom t _)
  refine ⟨cfg0.applySymm gs hgs_valid, ?_⟩
  rw [(cfg0.applySymm_spec gs hgs_valid).1]
  exact hhit

end SmithProof
namespace SmithProof

open OMA.R_smith_longest_cycles_conjecture_R1
open OMA.S_smith_longest_cycles_conjecture

-- ============================================================================
-- Section 9: t = 7 Identity Leaf Proof & Generic Certificate-Tree Verifier
-- ============================================================================

lemma list_contains_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.contains x = true ↔ x ∈ l := by
  simp

lemma fin_ne_of_val {m a b : ℕ} {ha : a < m} {hb : b < m} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun heq => h (congr_arg Fin.val heq)

def pairEqNat (a b u v : ℕ) : Bool :=
  (a == u && b == v) || (a == v && b == u)

lemma pairEqNat_iff (a b u v : ℕ) :
    pairEqNat a b u v = true ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp [pairEqNat]

-- 9.1 t = 7 Identity Leaf (11 Farkas Certificates + Max Degree <= 2 + 19-node DFS)

def id7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]

def dist7 (a b : ℕ) : ℕ :=
  let d := (a % 7 + 7 - b % 7) % 7
  min d (7 - d)

def pairEq7 (a b c d : ℕ) : Bool :=
  (a % 7 == c % 7 && b % 7 == d % 7) || (a % 7 == d % 7 && b % 7 == c % 7)

def badResiduePair (a b c d : ℕ) : Bool :=
  pairEq7 a b c d || pairEq7 (a + 1) (b + 1) c d || pairEq7 (a + 6) (b + 6) c d

def rot7Symm (b : ℕ) : List AtomSymm :=
  [.rotC b, .swapCD, .rotC b, .swapCD]

def rev7Symm : List AtomSymm :=
  [.revC, .swapCD, .revC, .swapCD]

def flipListSymm (flips : List ℕ) : List AtomSymm :=
  flips.map fun i => .swapPar i i

def t7Symm (b : ℕ) (rev : Bool) (flips : List ℕ) : List AtomSymm :=
  flipListSymm flips ++ rot7Symm b ++ (if rev then rev7Symm else [])

structure T7IdCerts where
  cBridge : FarkasCert
  cCh23Same : FarkasCert
  cCh23S0 : FarkasCert
  cCh23S1 : FarkasCert
  cCh34Same : FarkasCert
  cCh34S0 : FarkasCert
  cCh34S1 : FarkasCert
  cDisj2Same : FarkasCert
  cDisj2Shift : FarkasCert
  cDisj3Same : FarkasCert
  cDisj3Shift : FarkasCert

def checkT7IdCerts (certs : T7IdCerts) : Bool :=
  let rB := topo1Spec 7 id7 0 1
  let r23s := topoSameSpec 7 id7 0 2 3
  let r23a := topoSplitSpec 7 id7 0 2 3 false
  let r23b := topoSplitSpec 7 id7 0 2 3 true
  let r34s := topoSameSpec 7 id7 0 3 4
  let r34a := topoSplitSpec 7 id7 0 3 4 false
  let r34b := topoSplitSpec 7 id7 0 3 4 true
  let rD2a := topoDisjSpec 7 id7 0 2 7 9
  let rD2b := topoDisjSpec 7 id7 0 2 1 3
  let rD3a := topoDisjSpec 7 id7 0 3 7 10
  let rD3b := topoDisjSpec 7 id7 0 3 1 4
  checkFarkas rB.1 rB.2.1 rB.2.2.1 [] [] certs.cBridge &&
  checkFarkas r23s.1 r23s.2.1 r23s.2.2.1 [] [] certs.cCh23Same &&
  checkFarkas r23a.1 r23a.2.1 r23a.2.2.1 [] [] certs.cCh23S0 &&
  checkFarkas r23b.1 r23b.2.1 r23b.2.2.1 [] [] certs.cCh23S1 &&
  checkFarkas r34s.1 r34s.2.1 r34s.2.2.1 [] [] certs.cCh34Same &&
  checkFarkas r34a.1 r34a.2.1 r34a.2.2.1 [] [] certs.cCh34S0 &&
  checkFarkas r34b.1 r34b.2.1 r34b.2.2.1 [] [] certs.cCh34S1 &&
  checkFarkas rD2a.1 rD2a.2.1 rD2a.2.2.1 [] [] certs.cDisj2Same &&
  checkFarkas rD2b.1 rD2b.2.1 rD2b.2.2.1 [] [] certs.cDisj2Shift &&
  checkFarkas rD3a.1 rD3a.2.1 rD3a.2.2.1 [] [] certs.cDisj3Same &&
  checkFarkas rD3b.1 rD3b.2.1 rD3b.2.2.1 [] [] certs.cDisj3Shift

def findT7Bridge1Symm (u v : ℕ) : List AtomSymm :=
  let s0 := if (u % 7 + 1) % 7 == v % 7 then u else v
  let s1 := if (u % 7 + 1) % 7 == v % 7 then v else u
  let b := s0 % 7
  let fl := (if 7 ≤ s0 then [b] else []) ++ (if 7 ≤ s1 then [(b + 1) % 7] else [])
  t7Symm b false fl

lemma t7Bridge1Symm_ok :
    ∀ u v : Fin 14, dist7 u.1 v.1 = 1 →
      let gs := findT7Bridge1Symm u.1 v.1
      isValidSymm 7 id7 gs = true ∧
      applySymmPi 7 id7 gs = id7 ∧
      pairEqNat (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 1) u.1 v.1 = true := by
  decide

def findT7CherrySymm (s0 s1 s2 : ℕ) : Bool × List AtomSymm :=
  let r0 := s0 % 7
  let r1 := s1 % 7
  let r2 := s2 % 7
  let d1 := (r1 + 7 - r0) % 7
  let d2 := (r2 + 7 - r0) % 7
  let fl := (if 7 ≤ s0 then [r0] else []) ++ (if 7 ≤ s1 then [r1] else []) ++ (if 7 ≤ s2 then [r2] else [])
  if (d1 == 2 && d2 == 3) || (d1 == 3 && d2 == 2) then (false, t7Symm r0 false fl)
  else if (d1 == 3 && d2 == 4) || (d1 == 4 && d2 == 3) then (true, t7Symm r0 false fl)
  else (false, t7Symm ((r0 + 1) % 7) true fl)

lemma t7CherrySymm_ok :
    ∀ s0 s1 s2 : Fin 14,
      2 ≤ dist7 s0.1 s1.1 → 2 ≤ dist7 s0.1 s2.1 → dist7 s1.1 s2.1 = 1 →
      let res := findT7CherrySymm s0.1 s1.1 s2.1
      let a := if res.1 then 3 else 2
      let b := if res.1 then 4 else 3
      isValidSymm 7 id7 res.2 = true ∧
      applySymmPi 7 id7 res.2 = id7 ∧
      applySymmOldSeg 7 res.2 0 = s0.1 ∧
      pairEqNat (applySymmOldSeg 7 res.2 a) (applySymmOldSeg 7 res.2 b) s1.1 s2.1 = true := by
  decide

def d7ResidueSymm (b : ℕ) (rev : Bool) : List AtomSymm :=
  rot7Symm b ++ (if rev then rev7Symm else [])

def d7ResidueCands : List (ℕ × Bool) :=
  (List.range 7).flatMap fun b => [(b, false), (b, true)]

def pairPairEq7 (r1 r2 r3 r4 a b c d : ℕ) : Bool :=
  (pairEq7 r1 r2 a b && pairEq7 r3 r4 c d) ||
  (pairEq7 r1 r2 c d && pairEq7 r3 r4 a b)

def findT7DisjD7 (a b c d : ℕ) : ℕ × List AtomSymm :=
  let targets : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(0, 0, 2, 0, 2), (1, 0, 2, 1, 3), (2, 0, 3, 0, 3), (3, 0, 3, 1, 4)]
  match d7ResidueCands.findSome? fun (rot, rev) =>
    let gs := d7ResidueSymm rot rev
    targets.findSome? fun (k, r1, r2, r3, r4) =>
      if pairPairEq7 (applySymmOldSeg 7 gs r1) (applySymmOldSeg 7 gs r2)
                     (applySymmOldSeg 7 gs r3) (applySymmOldSeg 7 gs r4) a b c d
      then some (k, gs) else none
  with
  | some ans => ans
  | none => (0, [])

lemma t7DisjD7_ok :
    ∀ a b c d : Fin 7,
      2 ≤ dist7 a.1 b.1 → 2 ≤ dist7 c.1 d.1 → badResiduePair a.1 b.1 c.1 d.1 = true →
      let ans := findT7DisjD7 a.1 b.1 c.1 d.1
      let k := ans.1
      let gs := ans.2
      isValidSymm 7 id7 gs = true ∧
      applySymmPi 7 id7 gs = id7 ∧
      ((k = 0 ∧ pairPairEq7 (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 2)
                            (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 2) a.1 b.1 c.1 d.1 = true) ∨
       (k = 1 ∧ pairPairEq7 (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 2)
                            (applySymmOldSeg 7 gs 1) (applySymmOldSeg 7 gs 3) a.1 b.1 c.1 d.1 = true) ∨
       (k = 2 ∧ pairPairEq7 (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 3)
                            (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 3) a.1 b.1 c.1 d.1 = true) ∨
       (k = 3 ∧ pairPairEq7 (applySymmOldSeg 7 gs 0) (applySymmOldSeg 7 gs 3)
                            (applySymmOldSeg 7 gs 1) (applySymmOldSeg 7 gs 4) a.1 b.1 c.1 d.1 = true)) := by
  decide

lemma t7D7_mod7 :
    ∀ rot : Fin 7, ∀ rev : Bool, ∀ s : Fin 14,
      applySymmOldSeg 7 (d7ResidueSymm rot.1 rev) s.1 % 7 =
      applySymmOldSeg 7 (d7ResidueSymm rot.1 rev) (s.1 % 7) % 7 := by
  decide

lemma t7D7_bij :
    ∀ rot : Fin 7, ∀ rev : Bool, ∀ s : Fin 14,
      ∃ s' : Fin 14, applySymmOldSeg 7 (d7ResidueSymm rot.1 rev) s'.1 = s.1 := by
  decide

lemma findT7DisjD7_form :
    ∀ a b c d : Fin 7,
      2 ≤ dist7 a.1 b.1 → 2 ≤ dist7 c.1 d.1 → badResiduePair a.1 b.1 c.1 d.1 = true →
      ∃ rot : Fin 7, ∃ rev : Bool, (findT7DisjD7 a.1 b.1 c.1 d.1).2 = d7ResidueSymm rot.1 rev := by
  decide

lemma t7Flip2Same_ok :
    ∀ b1 b2 : Bool,
      let fl := (if b1 then [0] else []) ++ (if b2 then [2] else [])
      let gs := flipListSymm fl
      isValidSymm 7 id7 gs = true ∧ applySymmPi 7 id7 gs = id7 ∧
      applySymmOldSeg 7 gs 0 = (if b1 then 7 else 0) ∧
      applySymmOldSeg 7 gs 2 = (if b2 then 9 else 2) ∧
      applySymmOldSeg 7 gs 7 = (if b1 then 0 else 7) ∧
      applySymmOldSeg 7 gs 9 = (if b2 then 2 else 9) := by
  decide

lemma t7Flip2Shift_ok :
    ∀ b1 b2 b3 b4 : Bool,
      let fl := (if b1 then [0] else []) ++ (if b2 then [2] else []) ++
                (if b3 then [1] else []) ++ (if b4 then [3] else [])
      let gs := flipListSymm fl
      isValidSymm 7 id7 gs = true ∧ applySymmPi 7 id7 gs = id7 ∧
      applySymmOldSeg 7 gs 0 = (if b1 then 7 else 0) ∧
      applySymmOldSeg 7 gs 2 = (if b2 then 9 else 2) ∧
      applySymmOldSeg 7 gs 1 = (if b3 then 8 else 1) ∧
      applySymmOldSeg 7 gs 3 = (if b4 then 10 else 3) := by
  decide

lemma t7Flip3Same_ok :
    ∀ b1 b2 : Bool,
      let fl := (if b1 then [0] else []) ++ (if b2 then [3] else [])
      let gs := flipListSymm fl
      isValidSymm 7 id7 gs = true ∧ applySymmPi 7 id7 gs = id7 ∧
      applySymmOldSeg 7 gs 0 = (if b1 then 7 else 0) ∧
      applySymmOldSeg 7 gs 3 = (if b2 then 10 else 3) ∧
      applySymmOldSeg 7 gs 7 = (if b1 then 0 else 7) ∧
      applySymmOldSeg 7 gs 10 = (if b2 then 3 else 10) := by
  decide

lemma t7Flip3Shift_ok :
    ∀ b1 b2 b3 b4 : Bool,
      let fl := (if b1 then [0] else []) ++ (if b2 then [3] else []) ++
                (if b3 then [1] else []) ++ (if b4 then [4] else [])
      let gs := flipListSymm fl
      isValidSymm 7 id7 gs = true ∧ applySymmPi 7 id7 gs = id7 ∧
      applySymmOldSeg 7 gs 0 = (if b1 then 7 else 0) ∧
      applySymmOldSeg 7 gs 3 = (if b2 then 10 else 3) ∧
      applySymmOldSeg 7 gs 1 = (if b3 then 8 else 1) ∧
      applySymmOldSeg 7 gs 4 = (if b4 then 11 else 4) := by
  decide

lemma t7_no_deg3_res :
    ∀ r0 r1 r2 r3 : Fin 7,
      2 ≤ dist7 r0.1 r1.1 → 2 ≤ dist7 r0.1 r2.1 → 2 ≤ dist7 r0.1 r3.1 →
      2 ≤ dist7 r1.1 r2.1 → 2 ≤ dist7 r1.1 r3.1 → 2 ≤ dist7 r2.1 r3.1 → False := by
  decide

lemma id7_isCrossParallel {n L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G 7 L)
    (hpi : permToList 7 cfg.pi = id7) (i : Fin 7) :
    cfg.IsCrossParallel i i := by
  rw [← cfg.isCrossParallelBool_iff, hpi]
  revert i; decide

lemma t7_no_bridge_dist01 {n L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G 7 L)
    (hpi : permToList 7 cfg.pi = id7) (certs : T7IdCerts) (hc : checkT7IdCerts certs = true)
    (u v : Fin 14) (hbr : cfg.HasBridge u v) : 2 ≤ dist7 u.1 v.1 := by
  by_contra hlt
  have h01 : dist7 u.1 v.1 = 0 ∨ dist7 u.1 v.1 = 1 := by omega
  rcases h01 with h0 | h1
  · have hmod : u.1 % 7 = v.1 % 7 := by
      have h : ∀ a b : Fin 14, dist7 a.1 b.1 = 0 → a.1 % 7 = b.1 % 7 := by decide
      exact h u v h0
    have hne : u ≠ v := hbr.1
    let r : Fin 7 := ⟨u.1 % 7, Nat.mod_lt _ (by omega)⟩
    have hpar := id7_isCrossParallel cfg hpi r
    by_cases hu : u.1 < 7
    · have hv : v.1 = 7 + u.1 := by omega
      have hu_eq : u = ⟨r.1, by omega⟩ := Fin.ext (by simp [r, Nat.mod_eq_of_lt hu])
      have hv_eq : v = ⟨7 + r.1, by omega⟩ := Fin.ext (by simp [r, Nat.mod_eq_of_lt hu, hv])
      exact cfg.not_hasBridge_parallel hpar (hu_eq ▸ hv_eq ▸ hbr)
    · have hv : v.1 < 7 := by omega
      have hu_eq : u = ⟨7 + r.1, by omega⟩ := Fin.ext (by simp [r]; omega)
      have hv_eq : v = ⟨r.1, by omega⟩ := Fin.ext (by simp [r, hmod, Nat.mod_eq_of_lt hv])
      exact cfg.not_hasBridge_parallel hpar (hu_eq ▸ hv_eq ▸ hbr.symm)
  · rcases t7Bridge1Symm_ok u v h1 with ⟨hval, hpi', hpair⟩
    have hval' : isValidSymm 7 (permToList 7 cfg.pi) (findT7Bridge1Symm u.1 v.1) = true := by
      rwa [hpi]
    let cfg' := cfg.applySymm (findT7Bridge1Symm u.1 v.1) hval'
    have hsp := cfg.applySymm_spec (findT7Bridge1Symm u.1 v.1) hval'
    have hpi_cfg' : permToList 7 cfg'.pi = id7 := by rw [hsp.1, hpi, hpi']
    have hbr' : cfg'.HasBridge ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [hsp.2.2]
      rcases (pairEqNat_iff ..).mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · convert hbr using 1 <;> exact Fin.ext (by assumption)
      · convert hbr.symm using 1 <;> exact Fin.ext (by assumption)
    have hchk : let res := topo1Spec 7 (permToList 7 cfg'.pi) 0 1
        checkFarkas res.1 res.2.1 res.2.2.1 ([].flatMap (lookupEids res.2.2.2)) [] certs.cBridge = true := by
      rw [hpi_cfg']
      simp only [checkT7IdCerts, Bool.and_eq_true] at hc
      simpa using hc.1.1.1.1.1.1.1.1.1.1
    exact cfg'.refute_topo1 ⟨0, by omega⟩ ⟨1, by omega⟩ hbr' [] (by simp) certs.cBridge hchk

lemma t7_no_cherry_dist01 {n L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G 7 L)
    (hpi : permToList 7 cfg.pi = id7) (certs : T7IdCerts) (hc : checkT7IdCerts certs = true)
    (s0 s1 s2 : Fin 14) (h12 : s1 ≠ s2)
    (hb1 : cfg.HasBridge s0 s1) (hb2 : cfg.HasBridge s0 s2) :
    2 ≤ dist7 s1.1 s2.1 := by
  have hd01 := t7_no_bridge_dist01 cfg hpi certs hc s0 s1 hb1
  have hd02 := t7_no_bridge_dist01 cfg hpi certs hc s0 s2 hb2
  by_contra hlt
  have h01 : dist7 s1.1 s2.1 = 0 ∨ dist7 s1.1 s2.1 = 1 := by omega
  rcases h01 with h0 | h1
  · have hmod : s1.1 % 7 = s2.1 % 7 := by
      have h : ∀ a b : Fin 14, dist7 a.1 b.1 = 0 → a.1 % 7 = b.1 % 7 := by decide
      exact h s1 s2 h0
    let r : Fin 7 := ⟨s1.1 % 7, Nat.mod_lt _ (by omega)⟩
    have hpar := id7_isCrossParallel cfg hpi r
    by_cases hs1 : s1.1 < 7
    · have hs2 : s2.1 = 7 + s1.1 := by omega
      have e1 : s1 = ⟨r.1, by omega⟩ := Fin.ext (by simp [r, Nat.mod_eq_of_lt hs1])
      have e2 : s2 = ⟨7 + r.1, by omega⟩ := Fin.ext (by simp [r, Nat.mod_eq_of_lt hs1, hs2])
      exact cfg.not_cherry_parallel s0 hpar (e1 ▸ hb1.1) (e2 ▸ hb2.1) ⟨e1 ▸ hb1, e2 ▸ hb2⟩
    · have hs2 : s2.1 < 7 := by omega
      have e1 : s1 = ⟨7 + r.1, by omega⟩ := Fin.ext (by simp [r]; omega)
      have e2 : s2 = ⟨r.1, by omega⟩ := Fin.ext (by simp [r, hmod, Nat.mod_eq_of_lt hs2])
      exact cfg.not_cherry_parallel s0 hpar (e2 ▸ hb2.1) (e1 ▸ hb1.1) ⟨e2 ▸ hb2, e1 ▸ hb1⟩
  · rcases t7CherrySymm_ok s0 s1 s2 hd01 hd02 h1 with ⟨hval, hpi', hm0, hpair⟩
    let res := findT7CherrySymm s0.1 s1.1 s2.1
    have hval' : isValidSymm 7 (permToList 7 cfg.pi) res.2 = true := by rwa [hpi]
    let cfg' := cfg.applySymm res.2 hval'
    have hsp := cfg.applySymm_spec res.2 hval'
    have hpi_cfg' : permToList 7 cfg'.pi = id7 := by rw [hsp.1, hpi, hpi']
    simp only [checkT7IdCerts, Bool.and_eq_true] at hc
    cases hkind : res.1
    · simp only [res, hkind, Bool.false_eq_true, ite_false] at hpair
      have hbr_a : cfg'.HasBridge ⟨0, by omega⟩ ⟨2, by omega⟩ ∧ cfg'.HasBridge ⟨0, by omega⟩ ⟨3, by omega⟩ := by
        rw [hsp.2.2, hsp.2.2]
        rcases (pairEqNat_iff ..).mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨by convert hb1 using 1 <;> exact Fin.ext (by assumption),
                 by convert hb2 using 1 <;> exact Fin.ext (by assumption)⟩
        · exact ⟨by convert hb2 using 1 <;> exact Fin.ext (by assumption),
                 by convert hb1 using 1 <;> exact Fin.ext (by assumption)⟩
      have hno23 : ¬ cfg'.HasBridge ⟨2, by omega⟩ ⟨3, by omega⟩ := fun h => by
        have := t7_no_bridge_dist01 cfg' hpi_cfg' certs (by simp [checkT7IdCerts, hc]) ⟨2, by omega⟩ ⟨3, by omega⟩ h
        simp [dist7] at this
      exact cfg'.refute_cherry ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
        hbr_a.1 hbr_a.2 hno23 [] (by simp) certs.cCh23Same certs.cCh23S0 certs.cCh23S1
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.1.1.1.1.1.2)
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.1.1.1.1.2)
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.1.1.1.2)
    · simp only [res, hkind, ite_true] at hpair
      have hbr_a : cfg'.HasBridge ⟨0, by omega⟩ ⟨3, by omega⟩ ∧ cfg'.HasBridge ⟨0, by omega⟩ ⟨4, by omega⟩ := by
        rw [hsp.2.2, hsp.2.2]
        rcases (pairEqNat_iff ..).mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨by convert hb1 using 1 <;> exact Fin.ext (by assumption),
                 by convert hb2 using 1 <;> exact Fin.ext (by assumption)⟩
        · exact ⟨by convert hb2 using 1 <;> exact Fin.ext (by assumption),
                 by convert hb1 using 1 <;> exact Fin.ext (by assumption)⟩
      have hno34 : ¬ cfg'.HasBridge ⟨3, by omega⟩ ⟨4, by omega⟩ := fun h => by
        have := t7_no_bridge_dist01 cfg' hpi_cfg' certs (by simp [checkT7IdCerts, hc]) ⟨3, by omega⟩ ⟨4, by omega⟩ h
        simp [dist7] at this
      exact cfg'.refute_cherry ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
        (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
        hbr_a.1 hbr_a.2 hno34 [] (by simp) certs.cCh34Same certs.cCh34S0 certs.cCh34S1
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.1.1.2)
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.1.2)
        (by rw [hpi_cfg']; simpa using hc.1.1.1.1.2)

lemma t7_no_disj_bad {n L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G 7 L)
    (hpi : permToList 7 cfg.pi = id7) (certs : T7IdCerts) (hc : checkT7IdCerts certs = true)
    (u1 v1 u2 v2 : Fin 14)
    (h12 : u1 ≠ v1) (h13 : u1 ≠ u2) (h14 : u1 ≠ v2) (h23 : v1 ≠ u2) (h24 : v1 ≠ v2) (h34 : u2 ≠ v2)
    (hbr1 : cfg.HasBridge u1 v1) (hbr2 : cfg.HasBridge u2 v2)
    (hbad : badResiduePair (u1.1 % 7) (v1.1 % 7) (u2.1 % 7) (v2.1 % 7) = true) : False := by
  have hd1 := t7_no_bridge_dist01 cfg hpi certs hc u1 v1 hbr1
  have hd2 := t7_no_bridge_dist01 cfg hpi certs hc u2 v2 hbr2
  let a : Fin 7 := ⟨u1.1 % 7, Nat.mod_lt _ (by omega)⟩
  let b : Fin 7 := ⟨v1.1 % 7, Nat.mod_lt _ (by omega)⟩
  let c : Fin 7 := ⟨u2.1 % 7, Nat.mod_lt _ (by omega)⟩
  let d : Fin 7 := ⟨v2.1 % 7, Nat.mod_lt _ (by omega)⟩
  have hda : 2 ≤ dist7 a.1 b.1 := by simpa [a, b, dist7] using hd1
  have hdc : 2 ≤ dist7 c.1 d.1 := by simpa [c, d, dist7] using hd2
  rcases t7DisjD7_ok a b c d hda hdc hbad with ⟨hval, hpi', hcases⟩
  obtain ⟨rot, rev, hform⟩ := findT7DisjD7_form a b c d hda hdc hbad
  let gs := (findT7DisjD7 a.1 b.1 c.1 d.1).2
  have hval' : isValidSymm 7 (permToList 7 cfg.pi) gs = true := by rwa [hpi]
  let cfg1 := cfg.applySymm gs hval'
  have hsp1 := cfg.applySymm_spec gs hval'
  have hpi1 : permToList 7 cfg1.pi = id7 := by rw [hsp1.1, hpi, hpi']
  have hpre : ∀ s : Fin 14, ∃ s' : Fin 14, applySymmOldSeg 7 gs s'.1 = s.1 := fun s => by
    change ∃ s' : Fin 14, applySymmOldSeg 7 (findT7DisjD7 a.1 b.1 c.1 d.1).2 s'.1 = s.1
    rw [hform]; exact t7D7_bij rot rev s
  obtain ⟨x1, hx1⟩ := hpre u1
  obtain ⟨y1, hy1⟩ := hpre v1
  obtain ⟨x2, hx2⟩ := hpre u2
  obtain ⟨y2, hy2⟩ := hpre v2
  have hx1_br : cfg1.HasBridge x1 y1 := by
    rw [hsp1.2.2]; convert hbr1 using 1 <;> exact Fin.ext (by assumption)
  have hx2_br : cfg1.HasBridge x2 y2 := by
    rw [hsp1.2.2]; convert hbr2 using 1 <;> exact Fin.ext (by assumption)
  have hx_ne : x1 ≠ y1 ∧ x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2 ∧ x2 ≠ y2 := by
    refine ⟨fun h => h12 (Fin.ext (hx1.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hy1))),
            fun h => h13 (Fin.ext (hx1.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hx2))),
            fun h => h14 (Fin.ext (hx1.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hy2))),
            fun h => h23 (Fin.ext (hy1.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hx2))),
            fun h => h24 (Fin.ext (hy1.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hy2))),
            fun h => h34 (Fin.ext (hx2.symm.trans (congr_arg (fun z : Fin 14 => applySymmOldSeg 7 gs z.1) h |>.trans hy2)))⟩
  have hmod_inj : ∀ r : Fin 7, ∀ z : Fin 14,
      applySymmOldSeg 7 gs r.1 % 7 = applySymmOldSeg 7 gs z.1 % 7 → z.1 % 7 = r.1 := by
    intro r z hm
    change applySymmOldSeg 7 (findT7DisjD7 a.1 b.1 c.1 d.1).2 r.1 % 7 =
      applySymmOldSeg 7 (findT7DisjD7 a.1 b.1 c.1 d.1).2 z.1 % 7 at hm
    rw [hform] at hm
    have hm' := t7D7_mod7 rot rev z
    rw [hm'] at hm
    have hfin : ∀ rot' : Fin 7, ∀ rev' : Bool, ∀ r' w' : Fin 7,
        applySymmOldSeg 7 (d7ResidueSymm rot'.1 rev') r'.1 % 7 =
        applySymmOldSeg 7 (d7ResidueSymm rot'.1 rev') w'.1 % 7 → w'.1 = r'.1 := by decide
    exact hfin rot rev r ⟨z.1 % 7, Nat.mod_lt _ (by omega)⟩ hm
  have hres_align : ∀ (r1 r2 r3 r4 : Fin 7),
      pairPairEq7 (applySymmOldSeg 7 gs r1.1) (applySymmOldSeg 7 gs r2.1)
                  (applySymmOldSeg 7 gs r3.1) (applySymmOldSeg 7 gs r4.1) a.1 b.1 c.1 d.1 = true →
      ∃ p1 q1 p2 q2 : Fin 14,
        p1 ≠ q1 ∧ p1 ≠ p2 ∧ p1 ≠ q2 ∧ q1 ≠ p2 ∧ q1 ≠ q2 ∧ p2 ≠ q2 ∧
        cfg1.HasBridge p1 q1 ∧ cfg1.HasBridge p2 q2 ∧
        p1.1 % 7 = r1.1 ∧ q1.1 % 7 = r2.1 ∧ p2.1 % 7 = r3.1 ∧ q2.1 % 7 = r4.1 := by
    intro r1 r2 r3 r4 hpp
    have ha_m : a.1 % 7 = applySymmOldSeg 7 gs x1.1 % 7 := by dsimp [a]; rw [Nat.mod_mod, hx1]
    have hb_m : b.1 % 7 = applySymmOldSeg 7 gs y1.1 % 7 := by dsimp [b]; rw [Nat.mod_mod, hy1]
    have hc_m : c.1 % 7 = applySymmOldSeg 7 gs x2.1 % 7 := by dsimp [c]; rw [Nat.mod_mod, hx2]
    have hd_m : d.1 % 7 = applySymmOldSeg 7 gs y2.1 % 7 := by dsimp [d]; rw [Nat.mod_mod, hy2]
    unfold pairPairEq7 pairEq7 at hpp
    rw [ha_m, hb_m, hc_m, hd_m] at hpp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpp
    rcases hpp with ⟨hA | hA, hB | hB⟩ | ⟨hA | hA, hB | hB⟩
    · exact ⟨x1, y1, x2, y2, hx_ne.1, hx_ne.2.1, hx_ne.2.2.1, hx_ne.2.2.2.1, hx_ne.2.2.2.2.1, hx_ne.2.2.2.2.2,
        hx1_br, hx2_br, hmod_inj r1 x1 hA.1, hmod_inj r2 y1 hA.2, hmod_inj r3 x2 hB.1, hmod_inj r4 y2 hB.2⟩
    · exact ⟨x1, y1, y2, x2, hx_ne.1, hx_ne.2.2.1, hx_ne.2.1, hx_ne.2.2.2.2.1, hx_ne.2.2.2.1, hx_ne.2.2.2.2.2.symm,
        hx1_br, hx2_br.symm, hmod_inj r1 x1 hA.1, hmod_inj r2 y1 hA.2, hmod_inj r3 y2 hB.1, hmod_inj r4 x2 hB.2⟩
    · exact ⟨y1, x1, x2, y2, hx_ne.1.symm, hx_ne.2.2.2.1, hx_ne.2.2.2.2.1, hx_ne.2.1, hx_ne.2.2.1, hx_ne.2.2.2.2.2,
        hx1_br.symm, hx2_br, hmod_inj r1 y1 hA.1, hmod_inj r2 x1 hA.2, hmod_inj r3 x2 hB.1, hmod_inj r4 y2 hB.2⟩
    · exact ⟨y1, x1, y2, x2, hx_ne.1.symm, hx_ne.2.2.2.2.1, hx_ne.2.2.2.1, hx_ne.2.2.1, hx_ne.2.1, hx_ne.2.2.2.2.2.symm,
        hx1_br.symm, hx2_br.symm, hmod_inj r1 y1 hA.1, hmod_inj r2 x1 hA.2, hmod_inj r3 y2 hB.1, hmod_inj r4 x2 hB.2⟩
    · exact ⟨x2, y2, x1, y1, hx_ne.2.2.2.2.2, hx_ne.2.1.symm, hx_ne.2.2.2.1.symm, hx_ne.2.2.1.symm, hx_ne.2.2.2.2.1.symm, hx_ne.1,
        hx2_br, hx1_br, hmod_inj r1 x2 hA.1, hmod_inj r2 y2 hA.2, hmod_inj r3 x1 hB.1, hmod_inj r4 y1 hB.2⟩
    · exact ⟨x2, y2, y1, x1, hx_ne.2.2.2.2.2, hx_ne.2.2.2.1.symm, hx_ne.2.1.symm, hx_ne.2.2.2.2.1.symm, hx_ne.2.2.1.symm, hx_ne.1.symm,
        hx2_br, hx1_br.symm, hmod_inj r1 x2 hA.1, hmod_inj r2 y2 hA.2, hmod_inj r3 y1 hB.1, hmod_inj r4 x1 hB.2⟩
    · exact ⟨y2, x2, x1, y1, hx_ne.2.2.2.2.2.symm, hx_ne.2.2.1.symm, hx_ne.2.2.2.2.1.symm, hx_ne.2.1.symm, hx_ne.2.2.2.1.symm, hx_ne.1,
        hx2_br.symm, hx1_br, hmod_inj r1 y2 hA.1, hmod_inj r2 x2 hA.2, hmod_inj r3 x1 hB.1, hmod_inj r4 y1 hB.2⟩
    · exact ⟨y2, x2, y1, x1, hx_ne.2.2.2.2.2.symm, hx_ne.2.2.2.2.1.symm, hx_ne.2.2.1.symm, hx_ne.2.2.2.1.symm, hx_ne.2.1.symm, hx_ne.1.symm,
        hx2_br.symm, hx1_br.symm, hmod_inj r1 y2 hA.1, hmod_inj r2 x2 hA.2, hmod_inj r3 y1 hB.1, hmod_inj r4 x1 hB.2⟩
  have hval_of_mod : ∀ (z : Fin 14) (r : ℕ), r < 7 → z.1 % 7 = r →
      z.1 = (if decide (7 ≤ z.1) then 7 + r else r) := by
    intro z r hr hm
    by_cases h : 7 ≤ z.1 <;> simp [h] <;> omega
  have hval_other : ∀ (z1 z2 : Fin 14) (r : ℕ), r < 7 → z1.1 % 7 = r → z2.1 % 7 = r → z1 ≠ z2 →
      z2.1 = (if decide (7 ≤ z1.1) then r else 7 + r) := by
    intro z1 z2 r hr hm1 hm2 hne
    have hne' : z1.1 ≠ z2.1 := fun h => hne (Fin.ext h)
    by_cases h : 7 ≤ z1.1 <;> simp [h] <;> omega
  simp only [checkT7IdCerts, Bool.and_eq_true] at hc
  rcases hcases with ⟨_, hpp⟩ | ⟨_, hpp⟩ | ⟨_, hpp⟩ | ⟨_, hpp⟩
  · -- Case 0: (0, 2, 7, 9)
    obtain ⟨p1, q1, p2, q2, _, hp12, _, _, hq12, _, hbp, hbq, hr1, hr2, hr3, hr4⟩ :=
      hres_align ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ hpp
    let b1 : Bool := decide (7 ≤ p1.1); let b2 : Bool := decide (7 ≤ q1.1)
    rcases t7Flip2Same_ok b1 b2 with ⟨hv, hpi2, he0, he2, he7, he9⟩
    let gs2 := flipListSymm ((if b1 then [0] else []) ++ (if b2 then [2] else []))
    have hv' : isValidSymm 7 (permToList 7 cfg1.pi) gs2 = true := by rwa [hpi1]
    let cfg2 := cfg1.applySymm gs2 hv'
    have hsp2 := cfg1.applySymm_spec gs2 hv'
    have hpi2' : permToList 7 cfg2.pi = id7 := by rw [hsp2.1, hpi1, hpi2]
    have ep1 : p1.1 = (if b1 then 7 else 0) := hval_of_mod p1 0 (by omega) hr1
    have eq1 : q1.1 = (if b2 then 9 else 2) := hval_of_mod q1 2 (by omega) hr2
    have ep2 : p2.1 = (if b1 then 0 else 7) := hval_other p1 p2 0 (by omega) hr1 hr3 hp12
    have eq2 : q2.1 = (if b2 then 2 else 9) := hval_other q1 q2 2 (by omega) hr2 hr4 hq12
    have hbr_a : cfg2.HasBridge ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [hsp2.2.2]; convert hbp using 1
      · exact Fin.ext (he0.trans ep1.symm)
      · exact Fin.ext (he2.trans eq1.symm)
    have hbr_b : cfg2.HasBridge ⟨7, by omega⟩ ⟨9, by omega⟩ := by
      rw [hsp2.2.2]; convert hbq using 1
      · exact Fin.ext (he7.trans ep2.symm)
      · exact Fin.ext (he9.trans eq2.symm)
    have hno : ¬ cfg2.HasBridge ⟨0, by omega⟩ ⟨7, by omega⟩ := fun h => by
      have := t7_no_bridge_dist01 cfg2 hpi2' certs (by simp [checkT7IdCerts, hc]) ⟨0, by omega⟩ ⟨7, by omega⟩ h
      simp [dist7] at this
    exact cfg2.refute_disj ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨7, by omega⟩ ⟨9, by omega⟩
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      hbr_a hbr_b hno certs.cDisj2Same (by rw [hpi2']; exact hc.1.1.1.2)
  · -- Case 1: (0, 2, 1, 3)
    obtain ⟨p1, q1, p2, q2, _, _, _, _, _, _, hbp, hbq, hr1, hr2, hr3, hr4⟩ :=
      hres_align ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ hpp
    let b1 : Bool := decide (7 ≤ p1.1); let b2 : Bool := decide (7 ≤ q1.1)
    let b3 : Bool := decide (7 ≤ p2.1); let b4 : Bool := decide (7 ≤ q2.1)
    rcases t7Flip2Shift_ok b1 b2 b3 b4 with ⟨hv, hpi2, he0, he2, he1, he3⟩
    let gs2 := flipListSymm ((if b1 then [0] else []) ++ (if b2 then [2] else []) ++
                             (if b3 then [1] else []) ++ (if b4 then [3] else []))
    have hv' : isValidSymm 7 (permToList 7 cfg1.pi) gs2 = true := by rwa [hpi1]
    let cfg2 := cfg1.applySymm gs2 hv'
    have hsp2 := cfg1.applySymm_spec gs2 hv'
    have hpi2' : permToList 7 cfg2.pi = id7 := by rw [hsp2.1, hpi1, hpi2]
    have ep1 : p1.1 = (if b1 then 7 else 0) := hval_of_mod p1 0 (by omega) hr1
    have eq1 : q1.1 = (if b2 then 9 else 2) := hval_of_mod q1 2 (by omega) hr2
    have ep2 : p2.1 = (if b3 then 8 else 1) := hval_of_mod p2 1 (by omega) hr3
    have eq2 : q2.1 = (if b4 then 10 else 3) := hval_of_mod q2 3 (by omega) hr4
    have hbr_a : cfg2.HasBridge ⟨0, by omega⟩ ⟨2, by omega⟩ := by
      rw [hsp2.2.2]; convert hbp using 1
      · exact Fin.ext (he0.trans ep1.symm)
      · exact Fin.ext (he2.trans eq1.symm)
    have hbr_b : cfg2.HasBridge ⟨1, by omega⟩ ⟨3, by omega⟩ := by
      rw [hsp2.2.2]; convert hbq using 1
      · exact Fin.ext (he1.trans ep2.symm)
      · exact Fin.ext (he3.trans eq2.symm)
    have hno : ¬ cfg2.HasBridge ⟨0, by omega⟩ ⟨1, by omega⟩ := fun h => by
      have := t7_no_bridge_dist01 cfg2 hpi2' certs (by simp [checkT7IdCerts, hc]) ⟨0, by omega⟩ ⟨1, by omega⟩ h
      simp [dist7] at this
    exact cfg2.refute_disj ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      hbr_a hbr_b hno certs.cDisj2Shift (by rw [hpi2']; exact hc.1.1.2)
  · -- Case 2: (0, 3, 7, 10)
    obtain ⟨p1, q1, p2, q2, _, hp12, _, _, hq12, _, hbp, hbq, hr1, hr2, hr3, hr4⟩ :=
      hres_align ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ hpp
    let b1 : Bool := decide (7 ≤ p1.1); let b2 : Bool := decide (7 ≤ q1.1)
    rcases t7Flip3Same_ok b1 b2 with ⟨hv, hpi2, he0, he3, he7, he10⟩
    let gs2 := flipListSymm ((if b1 then [0] else []) ++ (if b2 then [3] else []))
    have hv' : isValidSymm 7 (permToList 7 cfg1.pi) gs2 = true := by rwa [hpi1]
    let cfg2 := cfg1.applySymm gs2 hv'
    have hsp2 := cfg1.applySymm_spec gs2 hv'
    have hpi2' : permToList 7 cfg2.pi = id7 := by rw [hsp2.1, hpi1, hpi2]
    have ep1 : p1.1 = (if b1 then 7 else 0) := hval_of_mod p1 0 (by omega) hr1
    have eq1 : q1.1 = (if b2 then 10 else 3) := hval_of_mod q1 3 (by omega) hr2
    have ep2 : p2.1 = (if b1 then 0 else 7) := hval_other p1 p2 0 (by omega) hr1 hr3 hp12
    have eq2 : q2.1 = (if b2 then 3 else 10) := hval_other q1 q2 3 (by omega) hr2 hr4 hq12
    have hbr_a : cfg2.HasBridge ⟨0, by omega⟩ ⟨3, by omega⟩ := by
      rw [hsp2.2.2]; convert hbp using 1
      · exact Fin.ext (he0.trans ep1.symm)
      · exact Fin.ext (he3.trans eq1.symm)
    have hbr_b : cfg2.HasBridge ⟨7, by omega⟩ ⟨10, by omega⟩ := by
      rw [hsp2.2.2]; convert hbq using 1
      · exact Fin.ext (he7.trans ep2.symm)
      · exact Fin.ext (he10.trans eq2.symm)
    have hno : ¬ cfg2.HasBridge ⟨0, by omega⟩ ⟨7, by omega⟩ := fun h => by
      have := t7_no_bridge_dist01 cfg2 hpi2' certs (by simp [checkT7IdCerts, hc]) ⟨0, by omega⟩ ⟨7, by omega⟩ h
      simp [dist7] at this
    exact cfg2.refute_disj ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨7, by omega⟩ ⟨10, by omega⟩
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      hbr_a hbr_b hno certs.cDisj3Same (by rw [hpi2']; exact hc.1.2)
  · -- Case 3: (0, 3, 1, 4)
    obtain ⟨p1, q1, p2, q2, _, _, _, _, _, _, hbp, hbq, hr1, hr2, hr3, hr4⟩ :=
      hres_align ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ hpp
    let b1 : Bool := decide (7 ≤ p1.1); let b2 : Bool := decide (7 ≤ q1.1)
    let b3 : Bool := decide (7 ≤ p2.1); let b4 : Bool := decide (7 ≤ q2.1)
    rcases t7Flip3Shift_ok b1 b2 b3 b4 with ⟨hv, hpi2, he0, he3, he1, he4⟩
    let gs2 := flipListSymm ((if b1 then [0] else []) ++ (if b2 then [3] else []) ++
                             (if b3 then [1] else []) ++ (if b4 then [4] else []))
    have hv' : isValidSymm 7 (permToList 7 cfg1.pi) gs2 = true := by rwa [hpi1]
    let cfg2 := cfg1.applySymm gs2 hv'
    have hsp2 := cfg1.applySymm_spec gs2 hv'
    have hpi2' : permToList 7 cfg2.pi = id7 := by rw [hsp2.1, hpi1, hpi2]
    have ep1 : p1.1 = (if b1 then 7 else 0) := hval_of_mod p1 0 (by omega) hr1
    have eq1 : q1.1 = (if b2 then 10 else 3) := hval_of_mod q1 3 (by omega) hr2
    have ep2 : p2.1 = (if b3 then 8 else 1) := hval_of_mod p2 1 (by omega) hr3
    have eq2 : q2.1 = (if b4 then 11 else 4) := hval_of_mod q2 4 (by omega) hr4
    have hbr_a : cfg2.HasBridge ⟨0, by omega⟩ ⟨3, by omega⟩ := by
      rw [hsp2.2.2]; convert hbp using 1
      · exact Fin.ext (he0.trans ep1.symm)
      · exact Fin.ext (he3.trans eq1.symm)
    have hbr_b : cfg2.HasBridge ⟨1, by omega⟩ ⟨4, by omega⟩ := by
      rw [hsp2.2.2]; convert hbq using 1
      · exact Fin.ext (he1.trans ep2.symm)
      · exact Fin.ext (he4.trans eq2.symm)
    have hno : ¬ cfg2.HasBridge ⟨0, by omega⟩ ⟨1, by omega⟩ := fun h => by
      have := t7_no_bridge_dist01 cfg2 hpi2' certs (by simp [checkT7IdCerts, hc]) ⟨0, by omega⟩ ⟨1, by omega⟩ h
      simp [dist7] at this
    exact cfg2.refute_disj ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega)) (fin_ne_of_val (by omega))
      hbr_a hbr_b hno certs.cDisj3Shift (by rw [hpi2']; exact hc.2)

-- Hamiltonian path in any connected graph of max degree <= 2 on Fin m
lemma exists_ham_path_of_deg_le_two {m : ℕ} (V : Finset (Fin m)) (hVne : V.Nonempty)
    (E : Fin m → Fin m → Prop) (hEsym : ∀ x y, E x y → E y x)
    (hdeg2 : ∀ x ∈ V, ∀ y1 y2 y3, y1 ∈ V → y2 ∈ V → y3 ∈ V →
      y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 → E x y1 → E x y2 → E x y3 → False)
    (hconn : ∀ A : Finset (Fin m), (∃ x ∈ A, x ∈ V) → (∃ y ∉ A, y ∈ V) →
      ∃ x ∈ A, ∃ y ∉ A, x ∈ V ∧ y ∈ V ∧ E x y) :
    ∃ p : List (Fin m), p.Nodup ∧ (∀ x, x ∈ p ↔ x ∈ V) ∧
      ∀ i (hi : i + 1 < p.length), E (p[i]'(by omega)) (p[i + 1]'hi) := by
  classical
  let IsP (p : List (Fin m)) : Prop :=
    p.Nodup ∧ (∀ x ∈ p, x ∈ V) ∧ ∀ i (hi : i + 1 < p.length), E (p[i]'(by omega)) (p[i + 1]'hi)
  let HasLen (k : ℕ) : Prop := ∃ p : List (Fin m), IsP p ∧ p.length = k
  obtain ⟨v0, hv0⟩ := hVne
  have h1 : HasLen 1 := ⟨[v0], ⟨List.nodup_singleton _, fun x hx => by simp at hx; exact hx ▸ hv0,
    fun i hi => by simp at hi⟩, rfl⟩
  have hbd : ∀ k, HasLen k → k ≤ m := by
    rintro k ⟨p, ⟨hnd, _, _⟩, rfl⟩
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : p.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ p.toFinset
    omega
  let S : Finset ℕ := (Finset.range (m + 1)).filter HasLen
  have hSne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd 1 h1; omega), h1⟩⟩
  let k0 := S.max' hSne
  obtain ⟨p, ⟨hp_nd, hp_V, hp_E⟩, hp_len⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hp_pos : 1 ≤ p.length := by
    have : 1 ≤ k0 := Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd 1 h1; omega), h1⟩)
    omega
  have hp_max : ∀ q : List (Fin m), IsP q → q.length ≤ p.length := by
    intro q hq
    have hqS : q.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbd q.length ⟨q, hq, rfl⟩; omega), ⟨q, hq, rfl⟩⟩
    rw [hp_len]; exact Finset.le_max' S q.length hqS
  refine ⟨p, hp_nd, fun x => ⟨hp_V x, fun hxV => ?_⟩, hp_E⟩
  by_contra hx_not
  have hA_ex : ∃ z ∈ p.toFinset, z ∈ V := by
    have hne : p ≠ [] := by intro h; simp [h] at hp_pos
    cases hpl : p with
    | nil => exact False.elim (hne hpl)
    | cons a tl => exact ⟨a, by simp, hp_V a (by simp [hpl])⟩
  have hB_ex : ∃ z ∉ p.toFinset, z ∈ V := ⟨x, by simpa using hx_not, hxV⟩
  obtain ⟨u, huA, y, hyB, huV, hyV, huy⟩ := hconn p.toFinset hA_ex hB_ex
  have hu_p : u ∈ p := List.mem_toFinset.mp huA
  have hy_not : y ∉ p := fun h => hyB (List.mem_toFinset.mpr h)
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hu_p
  by_cases h0 : idx = 0
  · let q := y :: p
    have hq : IsP q := by
      refine ⟨List.nodup_cons.mpr ⟨hy_not, hp_nd⟩, fun z hz => ?_, fun i hi => ?_⟩
      · rw [List.mem_cons] at hz; exact hz.elim (fun h => h ▸ hyV) (hp_V z)
      · cases i with
        | zero =>
          simp only [q, List.getElem_cons_zero, List.getElem_cons_succ]
          have : p[0]'(by omega) = u := by simpa [h0] using hidx_eq
          rw [this]; exact hEsym u y huy
        | succ i' =>
          simp only [q, List.getElem_cons_succ]
          exact hp_E i' (by simpa [q] using hi)
    have hle := hp_max q hq
    simp [q] at hle
  · by_cases hlast : idx + 1 = p.length
    · let q := p ++ [y]
      have hq : IsP q := by
        refine ⟨List.nodup_append.mpr ⟨hp_nd, List.nodup_singleton _, fun a ha b hb heq => by
            rw [List.mem_singleton] at hb; subst hb; subst heq; exact hy_not ha⟩,
          fun z hz => by
            rw [List.mem_append, List.mem_singleton] at hz; exact hz.elim (hp_V z) (fun h => h ▸ hyV),
          fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < p.length
        · simp only [q, List.getElem_append_left (show i < p.length by omega), List.getElem_append_left hilt]
          exact hp_E i hilt
        · have hi_eq : i = idx := by omega
          have h1 : q[i]'(by simp [q]; omega) = u := by
            simp only [q, List.getElem_append_left (show i < p.length by omega)]
            subst hi_eq; exact hidx_eq
          have h2 : q[i + 1]'(by simp [q]; omega) = y := by
            simp only [q, List.getElem_append_right (show p.length ≤ i + 1 by omega)]
            simp [show i + 1 - p.length = 0 by omega]
          rw [h1, h2]; exact huy
      have hle := hp_max q hq
      simp [q] at hle
    · have hprev_lt : idx - 1 < p.length := by omega
      have hnext_lt : idx + 1 < p.length := by omega
      let y1 := p[idx - 1]'hprev_lt
      let y2 := p[idx + 1]'hnext_lt
      have hy1V : y1 ∈ V := hp_V y1 (List.getElem_mem hprev_lt)
      have hy2V : y2 ∈ V := hp_V y2 (List.getElem_mem hnext_lt)
      have h12 : y1 ≠ y2 := fun h => by
        have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
      have h13 : y1 ≠ y := fun h => hy_not (h ▸ List.getElem_mem hprev_lt)
      have h23 : y2 ≠ y := fun h => hy_not (h ▸ List.getElem_mem hnext_lt)
      have hE1 : E u y1 := by
        have hstep := hp_E (idx - 1) (by omega)
        have he1 : p[idx - 1 + 1]'(by omega) = u :=
          (show p[idx - 1 + 1]'(by omega) = p[idx]'hidx_lt from by congr 1; omega).trans hidx_eq
        rw [he1] at hstep; exact hEsym y1 u hstep
      have hE2 : E u y2 := by
        have hstep := hp_E idx hnext_lt
        rw [hidx_eq] at hstep; exact hstep
      exact hdeg2 u huV y1 y2 y hy1V hy2V hyV h12 h13 h23 hE1 hE2 huy

-- 19-node DFS refuting any valid residue path for t = 7 id
def IsValidT7Path (rs : List ℕ) : Prop :=
  2 ≤ rs.length ∧ rs.length ≤ 14 ∧
  (∀ r ∈ rs, r < 7) ∧
  (∀ r < 7, rs.count r = 0 ∨ rs.count r = 2) ∧
  (∀ i (hi : i + 1 < rs.length), 2 ≤ dist7 (rs[i]'(by omega)) (rs[i + 1]'hi)) ∧
  (∀ i (hi : i + 2 < rs.length), 2 ≤ dist7 (rs[i]'(by omega)) (rs[i + 2]'hi)) ∧
  (∀ i j (hij : i + 2 ≤ j) (hj : j + 1 < rs.length),
    badResiduePair (rs[i]'(by omega)) (rs[i + 1]'(by omega)) (rs[j]'(by omega)) (rs[j + 1]'hj) = false)

def t7CanExtend (path : List ℕ) (nxt : ℕ) : Bool :=
  decide (path.count nxt < 2) &&
  match path.getLast? with
  | none => true
  | some u =>
    decide (2 ≤ dist7 u nxt) &&
    (match path.dropLast.getLast? with
     | none => true
     | some prev => decide (2 ≤ dist7 prev nxt)) &&
    ((List.range (path.length - 2)).all fun i =>
      !badResiduePair (path.getD i 0) (path.getD (i + 1) 0) u nxt)

def t7DfsNoValid : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel + 1, path =>
    !((List.range 7).all fun r => path.count r == 0 || path.count r == 2) &&
    ((List.range 7).all fun nxt =>
      if t7CanExtend path nxt then t7DfsNoValid fuel (path ++ [nxt]) else true)

lemma t7Dfs_02 : t7DfsNoValid 14 [0, 2] = true := by decide
lemma t7Dfs_03 : t7DfsNoValid 14 [0, 3] = true := by decide

lemma t7DfsNoValid_sound : ∀ (fuel : ℕ) (pref suf : List ℕ),
    suf.length < fuel → t7DfsNoValid fuel pref = true → IsValidT7Path (pref ++ suf) → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro pref suf hlt hdfs hval
    simp only [t7DfsNoValid, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hdfs
    rcases hdfs with ⟨hnot_even, hstep⟩
    cases suf with
    | nil =>
      rw [List.append_nil] at hval
      have hall : (List.range 7).all (fun r => pref.count r == 0 || pref.count r == 2) = true := by
        rw [List.all_eq_true]; intro r hr
        rcases hval.2.2.2.1 r (List.mem_range.mp hr) with h0 | h2
        · simp [h0]
        · simp [h2]
      rw [hall] at hnot_even; cases hnot_even
    | cons nxt rest =>
      have hnxt_lt : nxt < 7 := hval.2.2.1 nxt (by simp)
      have hcan : t7CanExtend pref nxt = true := by
        unfold t7CanExtend
        have hcnt_le : pref.count nxt + 1 ≤ (pref ++ nxt :: rest).count nxt := by
          rw [List.count_append, List.count_cons_self]; omega
        have hcnt_tot : (pref ++ nxt :: rest).count nxt = 0 ∨ (pref ++ nxt :: rest).count nxt = 2 :=
          hval.2.2.2.1 nxt hnxt_lt
        have hcnt_lt : pref.count nxt < 2 := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, hcnt_lt, true_and]
        cases hlast : pref.getLast? with
        | none => rfl
        | some u =>
          have hpref_ne : pref ≠ [] := by intro h; simp [h] at hlast
          have hpref_pos : 0 < pref.length := List.length_pos_of_ne_nil hpref_ne
          have hu_eq : pref[pref.length - 1]'(by omega) = u := by
            have h1 : pref.getLast? = pref[pref.length - 1]? := List.getLast?_eq_getElem?
            rw [hlast, List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1.symm
          have hnxt_at : (pref ++ nxt :: rest)[pref.length]'(by simp) = nxt := by
            rw [List.getElem_append_right (le_refl _)]; simp
          have hd_un : 2 ≤ dist7 u nxt := by
            have h1 := hval.2.2.2.2.1 (pref.length - 1) (by simp; omega)
            rw [List.getElem_append_left (by omega), hu_eq] at h1
            have h2 : (pref ++ nxt :: rest)[pref.length - 1 + 1]'(by simp; omega) = nxt :=
              (show (pref ++ nxt :: rest)[pref.length - 1 + 1]'(by simp; omega) =
                (pref ++ nxt :: rest)[pref.length]'(by simp) from by congr 1; omega).trans hnxt_at
            rwa [h2] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq, hd_un, true_and]
          constructor
          · cases hprev : pref.dropLast.getLast? with
            | none => rfl
            | some prev =>
              have hdl_ne : pref.dropLast ≠ [] := by intro h; simp [h] at hprev
              have hpref2 : 2 ≤ pref.length := by
                have := List.length_pos_of_ne_nil hdl_ne; rw [List.length_dropLast] at this; omega
              have hprev_eq : pref[pref.length - 2]'(by omega) = prev := by
                have hdl_len : pref.dropLast.length = pref.length - 1 := List.length_dropLast
                have h1 : pref.dropLast.getLast? = pref.dropLast[pref.dropLast.length - 1]? := List.getLast?_eq_getElem?
                rw [hprev, hdl_len, List.getElem?_eq_getElem (by omega)] at h1
                have h2 := Option.some.inj h1.symm
                rw [List.getElem_dropLast] at h2
                exact (show pref[pref.length - 2]'(by omega) = pref[pref.length - 1 - 1]'(by omega) from by congr 1).trans h2
              have hd_pn : 2 ≤ dist7 prev nxt := by
                have h1 := hval.2.2.2.2.2.1 (pref.length - 2) (by simp; omega)
                rw [List.getElem_append_left (by omega), hprev_eq] at h1
                have h2 : (pref ++ nxt :: rest)[pref.length - 2 + 2]'(by simp; omega) = nxt :=
                  (show (pref ++ nxt :: rest)[pref.length - 2 + 2]'(by simp; omega) =
                    (pref ++ nxt :: rest)[pref.length]'(by simp) from by congr 1; omega).trans hnxt_at
                rwa [h2] at h1
              simp [hd_pn]
          · rw [List.all_eq_true]
            intro i hi
            have hi_lt : i < pref.length - 2 := List.mem_range.mp hi
            have hb := hval.2.2.2.2.2.2 i (pref.length - 1) (by omega) (by simp; omega)
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                List.getElem_append_left (by omega), hu_eq] at hb
            have h2 : (pref ++ nxt :: rest)[pref.length - 1 + 1]'(by simp; omega) = nxt :=
              (show (pref ++ nxt :: rest)[pref.length - 1 + 1]'(by simp; omega) =
                (pref ++ nxt :: rest)[pref.length]'(by simp) from by congr 1; omega).trans hnxt_at
            rw [h2] at hb
            have hg1 : pref.getD i 0 = pref[i]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hg2 : pref.getD (i + 1) 0 = pref[i + 1]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            rw [hg1, hg2, hb]; rfl
      have hnext := hstep nxt hnxt_lt
      rw [if_pos hcan] at hnext
      have happ : (pref ++ [nxt]) ++ rest = pref ++ nxt :: rest := by simp
      exact ih (pref ++ [nxt]) rest (by simp at hlt; omega) hnext (happ.symm ▸ hval)

lemma shift_badResiduePair (k a b c d : ℕ) :
    badResiduePair ((a + k) % 7) ((b + k) % 7) ((c + k) % 7) ((d + k) % 7) = badResiduePair a b c d := by
  have h : ∀ k' a' b' c' d' : Fin 7,
      badResiduePair ((a'.1 + k'.1) % 7) ((b'.1 + k'.1) % 7) ((c'.1 + k'.1) % 7) ((d'.1 + k'.1) % 7) =
      badResiduePair a'.1 b'.1 c'.1 d'.1 := by decide
  have hk := h ⟨k % 7, Nat.mod_lt _ (by omega)⟩ ⟨a % 7, Nat.mod_lt _ (by omega)⟩
    ⟨b % 7, Nat.mod_lt _ (by omega)⟩ ⟨c % 7, Nat.mod_lt _ (by omega)⟩ ⟨d % 7, Nat.mod_lt _ (by omega)⟩
  have hmod : ∀ x : ℕ, (x % 7 + k % 7) % 7 = (x + k) % 7 := fun x => (Nat.add_mod x k 7).symm
  simp only [hmod] at hk
  have hbp : badResiduePair (a % 7) (b % 7) (c % 7) (d % 7) = badResiduePair a b c d := by
    simp [badResiduePair, pairEq7, Nat.add_mod]
  exact hk.trans hbp

lemma shift_dist7 (k a b : ℕ) :
    dist7 ((a + k) % 7) ((b + k) % 7) = dist7 a b := by
  have h : ∀ k' a' b' : Fin 7, dist7 ((a'.1 + k'.1) % 7) ((b'.1 + k'.1) % 7) = dist7 a'.1 b'.1 := by decide
  have hk := h ⟨k % 7, Nat.mod_lt _ (by omega)⟩ ⟨a % 7, Nat.mod_lt _ (by omega)⟩ ⟨b % 7, Nat.mod_lt _ (by omega)⟩
  have hmod : ∀ x : ℕ, (x % 7 + k % 7) % 7 = (x + k) % 7 := fun x => (Nat.add_mod x k 7).symm
  simp only [hmod] at hk
  simpa [dist7] using hk

lemma neg_badResiduePair (a b c d : ℕ) :
    badResiduePair ((7 - a % 7) % 7) ((7 - b % 7) % 7) ((7 - c % 7) % 7) ((7 - d % 7) % 7) = badResiduePair a b c d := by
  have h : ∀ a' b' c' d' : Fin 7,
      badResiduePair ((7 - a'.1) % 7) ((7 - b'.1) % 7) ((7 - c'.1) % 7) ((7 - d'.1) % 7) =
      badResiduePair a'.1 b'.1 c'.1 d'.1 := by decide
  have hk := h ⟨a % 7, Nat.mod_lt _ (by omega)⟩ ⟨b % 7, Nat.mod_lt _ (by omega)⟩
    ⟨c % 7, Nat.mod_lt _ (by omega)⟩ ⟨d % 7, Nat.mod_lt _ (by omega)⟩
  have hbp : badResiduePair (a % 7) (b % 7) (c % 7) (d % 7) = badResiduePair a b c d := by
    simp [badResiduePair, pairEq7, Nat.add_mod]
  exact hk.trans hbp

lemma neg_dist7 (a b : ℕ) :
    dist7 ((7 - a % 7) % 7) ((7 - b % 7) % 7) = dist7 a b := by
  have h : ∀ a' b' : Fin 7, dist7 ((7 - a'.1) % 7) ((7 - b'.1) % 7) = dist7 a'.1 b'.1 := by decide
  have hk := h ⟨a % 7, Nat.mod_lt _ (by omega)⟩ ⟨b % 7, Nat.mod_lt _ (by omega)⟩
  simpa [dist7] using hk

lemma SegConfig.refute_t7_id {n L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G 7 L)
    (hpi : permToList 7 cfg.pi = id7) (certs : T7IdCerts) (hc : checkT7IdCerts certs = true) :
    False := by
  classical
  let V : Finset (Fin 14) := Finset.univ.filter cfg.IsLong
  obtain ⟨i0, hi0⟩ := cfg.hasLongC
  have hVne : V.Nonempty := ⟨⟨i0.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hdeg2 : ∀ x ∈ V, ∀ y1 y2 y3, y1 ∈ V → y2 ∈ V → y3 ∈ V →
      y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      cfg.HasBridge x y1 → cfg.HasBridge x y2 → cfg.HasBridge x y3 → False := by
    intro x _ y1 y2 y3 _ _ _ h12 h13 h23 hb1 hb2 hb3
    exact t7_no_deg3_res ⟨x.1 % 7, Nat.mod_lt _ (by omega)⟩
      ⟨y1.1 % 7, Nat.mod_lt _ (by omega)⟩ ⟨y2.1 % 7, Nat.mod_lt _ (by omega)⟩
      ⟨y3.1 % 7, Nat.mod_lt _ (by omega)⟩
      (by simpa [dist7] using t7_no_bridge_dist01 cfg hpi certs hc x y1 hb1)
      (by simpa [dist7] using t7_no_bridge_dist01 cfg hpi certs hc x y2 hb2)
      (by simpa [dist7] using t7_no_bridge_dist01 cfg hpi certs hc x y3 hb3)
      (by simpa [dist7] using t7_no_cherry_dist01 cfg hpi certs hc x y1 y2 h12 hb1 hb2)
      (by simpa [dist7] using t7_no_cherry_dist01 cfg hpi certs hc x y1 y3 h13 hb1 hb3)
      (by simpa [dist7] using t7_no_cherry_dist01 cfg hpi certs hc x y2 y3 h23 hb2 hb3)
  have hconn : ∀ A : Finset (Fin 14), (∃ x ∈ A, x ∈ V) → (∃ y ∉ A, y ∈ V) →
      ∃ x ∈ A, ∃ y ∉ A, x ∈ V ∧ y ∈ V ∧ cfg.HasBridge x y := by
    intro A ⟨x, hxA, hxV⟩ ⟨y, hyA, hyV⟩
    obtain ⟨u, huA, v, hvA, hbr⟩ := cfg.bridge_cut A
      ⟨x, hxA, (Finset.mem_filter.mp hxV).2⟩ ⟨y, hyA, (Finset.mem_filter.mp hyV).2⟩
    exact ⟨u, huA, v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr.long_left⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr.long_right⟩, hbr⟩
  obtain ⟨p, hp_nd, hp_mem, hp_E⟩ :=
    exists_ham_path_of_deg_le_two V hVne cfg.HasBridge (fun _ _ h => h.symm) hdeg2 hconn
  let rs : List ℕ := p.map fun s => s.1 % 7
  have hp_len_ge2 : 2 ≤ p.length := by
    have h1 : (⟨i0.1, by omega⟩ : Fin 14) ∈ p := (hp_mem _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩)
    have h2 : (⟨7 + i0.1, by omega⟩ : Fin 14) ∈ p := (hp_mem _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (cfg.parallel_isLong_iff (id7_isCrossParallel cfg hpi i0)).mp hi0⟩)
    have hne : (⟨i0.1, by omega⟩ : Fin 14) ≠ ⟨7 + i0.1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hc2 : 2 ≤ p.toFinset.card := by
      have hsub : ({⟨i0.1, by omega⟩, ⟨7 + i0.1, by omega⟩} : Finset (Fin 14)) ⊆ p.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact List.mem_toFinset.mpr h1
        · exact List.mem_toFinset.mpr h2
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    rw [List.toFinset_card_of_nodup hp_nd] at hc2; exact hc2
  have hp_len_le14 : p.length ≤ 14 := by
    have h1 := List.toFinset_card_of_nodup hp_nd
    have h2 : p.toFinset.card ≤ 14 := by simpa [Fintype.card_fin] using Finset.card_le_univ p.toFinset
    omega
  have hrs_cnt : ∀ r < 7, rs.count r = 0 ∨ rs.count r = 2 := by
    intro r hr
    let sC : Fin 14 := ⟨r, by omega⟩
    let sD : Fin 14 := ⟨7 + r, by omega⟩
    have hCD_ne : sC ≠ sD := by intro h; have := congr_arg Fin.val h; dsimp [sC, sD] at this; omega
    have hpar_r := cfg.parallel_isLong_iff (id7_isCrossParallel cfg hpi ⟨r, hr⟩)
    have hcnt_eq : rs.count r = (p.filter (fun s : Fin 14 => s.1 % 7 == r)).length := by
      simp [rs, List.count_eq_length_filter, List.filter_map]; rfl
    rw [hcnt_eq]
    have hfilt_nd : (p.filter (fun s : Fin 14 => s.1 % 7 == r)).Nodup := hp_nd.filter _
    rw [← List.toFinset_card_of_nodup hfilt_nd]
    by_cases hL : cfg.IsLong sC
    · right
      have hset : (p.filter (fun s : Fin 14 => s.1 % 7 == r)).toFinset = {sC, sD} := by
        ext z; simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hzm⟩
          by_cases hz : z.1 < 7
          · left; exact Fin.ext (by simp [sC]; omega)
          · right; exact Fin.ext (by simp [sD]; omega)
        · rintro (rfl | rfl)
          · exact ⟨(hp_mem sC).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩), Nat.mod_eq_of_lt hr⟩
          · exact ⟨(hp_mem sD).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_r.mp hL⟩), by
              dsimp [sD]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]⟩
      rw [hset, Finset.card_pair hCD_ne]
    · left
      have hset : (p.filter (fun s : Fin 14 => s.1 % 7 == r)).toFinset = ∅ := by
        ext z; simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.notMem_empty, iff_false, not_and]
        intro hzp hzm
        have hzL : cfg.IsLong z := (Finset.mem_filter.mp ((hp_mem z).mp hzp)).2
        by_cases hz : z.1 < 7
        · exact hL (by convert hzL using 1; exact Fin.ext (by simp [sC]; omega))
        · exact hL (hpar_r.mpr (by convert hzL using 1; exact Fin.ext (by simp; omega)))
      rw [hset, Finset.card_empty]
  have hrs_valid : IsValidT7Path rs := by
    refine ⟨by simpa [rs] using hp_len_ge2, by simpa [rs] using hp_len_le14,
      fun r hr => by rcases List.mem_map.mp hr with ⟨s, _, rfl⟩; exact Nat.mod_lt _ (by omega),
      hrs_cnt, ?_, ?_, ?_⟩
    · intro i hi
      simp only [rs, List.length_map] at hi
      simp only [rs, List.getElem_map]
      simpa [dist7] using t7_no_bridge_dist01 cfg hpi certs hc _ _ (hp_E i hi)
    · intro i hi
      simp only [rs, List.length_map] at hi
      simp only [rs, List.getElem_map]
      have hne : p[i]'(by omega) ≠ p[i + 2]'hi := fun h => by
        have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
      simpa [dist7] using t7_no_cherry_dist01 cfg hpi certs hc (p[i + 1]'(by omega))
        (p[i]'(by omega)) (p[i + 2]'hi) hne (hp_E i (by omega)).symm (hp_E (i + 1) hi)
    · intro i j hij hj
      simp only [rs, List.length_map] at hj
      simp only [rs, List.getElem_map]
      by_contra hbad
      have hbad' : badResiduePair ((p[i]'(by omega)).1 % 7) ((p[i + 1]'(by omega)).1 % 7)
          ((p[j]'(by omega)).1 % 7) ((p[j + 1]'hj).1 % 7) = true := by
        cases h : badResiduePair _ _ _ _ <;> simp_all
      have hne_idx : ∀ a b : ℕ, (ha : a < p.length) → (hb : b < p.length) → a ≠ b → p[a]'ha ≠ p[b]'hb :=
        fun a b ha hb hne h => hne ((List.Nodup.getElem_inj_iff hp_nd).mp h)
      exact t7_no_disj_bad cfg hpi certs hc (p[i]'(by omega)) (p[i + 1]'(by omega))
        (p[j]'(by omega)) (p[j + 1]'hj)
        (hne_idx i (i + 1) _ _ (by omega)) (hne_idx i j _ _ (by omega))
        (hne_idx i (j + 1) _ _ (by omega)) (hne_idx (i + 1) j _ _ (by omega))
        (hne_idx (i + 1) (j + 1) _ _ (by omega)) (hne_idx j (j + 1) _ _ (by omega))
        (hp_E i (by omega)) (hp_E j hj) hbad'
  -- Shift rs so rs1[0] = 0
  let k := (7 - rs[0]'(by have := hrs_valid.1; omega)) % 7
  let rs1 : List ℕ := rs.map fun r => (r + k) % 7
  have hvalid_map : ∀ (f : ℕ → ℕ) (inv : ℕ → ℕ) (l : List ℕ),
      (∀ r < 7, f r < 7 ∧ inv r < 7 ∧ inv (f r) = r ∧ f (inv r) = r) →
      (∀ a b, dist7 (f a) (f b) = dist7 a b) →
      (∀ a b c d, badResiduePair (f a) (f b) (f c) (f d) = badResiduePair a b c d) →
      IsValidT7Path l → IsValidT7Path (l.map f) := by
    intro f inv l hbij hd hbp hv
    refine ⟨by simpa using hv.1, by simpa using hv.2.1,
      fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (hbij x (hv.2.2.1 x hx)).1,
      fun r hr => ?_,
      fun i hi => by simp only [List.length_map] at hi; simp only [List.getElem_map, hd]; exact hv.2.2.2.2.1 i hi,
      fun i hi => by simp only [List.length_map] at hi; simp only [List.getElem_map, hd]; exact hv.2.2.2.2.2.1 i hi,
      fun i j hij hj => by simp only [List.length_map] at hj; simp only [List.getElem_map, hbp]; exact hv.2.2.2.2.2.2 i j hij hj⟩
    have hcnt : (l.map f).count r = l.count (inv r) := by
      rw [List.count_eq_length_filter, List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr
      intro x hx
      have hx7 := hv.2.2.1 x hx
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, beq_iff_eq]
      exact ⟨fun h => by rw [← h, (hbij x hx7).2.2.1], fun h => by rw [h, (hbij r hr).2.2.2]⟩
    rw [hcnt]; exact hv.2.2.2.1 (inv r) (hbij r hr).2.1
  have hrs1_valid : IsValidT7Path rs1 :=
    hvalid_map (fun r => (r + k) % 7) (fun r => (r + (7 - k % 7)) % 7) rs
      (fun r hr => ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
        by have := (rotPerm 7 (by omega) k).left_inv ⟨r, hr⟩; exact congr_arg Fin.val this,
        by have := (rotPerm 7 (by omega) k).right_inv ⟨r, hr⟩; exact congr_arg Fin.val this⟩)
      (shift_dist7 k) (shift_badResiduePair k) hrs_valid
  have hrs1_0 : rs1[0]'(by have := hrs1_valid.1; omega) = 0 := by
    simp only [rs1, List.getElem_map, k]
    have hr0 : rs[0]'(by have := hrs_valid.1; omega) < 7 := hrs_valid.2.2.1 _ (List.getElem_mem _)
    have : ∀ x : Fin 7, (x.1 + (7 - x.1) % 7) % 7 = 0 := by decide
    exact this ⟨rs[0]'(by have := hrs_valid.1; omega), hr0⟩
  have hrs1_1_lt : rs1[1]'(by have := hrs1_valid.1; omega) < 7 := hrs1_valid.2.2.1 _ (List.getElem_mem _)
  have hrs1_1_d : 2 ≤ dist7 0 (rs1[1]'(by have := hrs1_valid.1; omega)) := by
    have := hrs1_valid.2.2.2.2.1 0 (by have := hrs1_valid.1; omega)
    rwa [hrs1_0] at this
  have hkill_023 : ∀ (l : List ℕ) (hl : IsValidT7Path l),
      l[0]'(by have := hl.1; omega) = 0 →
      (l[1]'(by have := hl.1; omega) = 2 ∨ l[1]'(by have := hl.1; omega) = 3) → False := by
    intro l hl h0 h1
    cases l with
    | nil => have := hl.1; simp at this
    | cons a l1 =>
      cases l1 with
      | nil => have := hl.1; simp at this
      | cons b rest =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
        subst h0
        have hlen_r : rest.length < 14 := by have := hl.2.1; simp at this; omega
        rcases h1 with rfl | rfl
        · exact t7DfsNoValid_sound 14 [0, 2] rest hlen_r t7Dfs_02 (by simpa using hl)
        · exact t7DfsNoValid_sound 14 [0, 3] rest hlen_r t7Dfs_03 (by simpa using hl)
  have hcases1 : rs1[1]'(by have := hrs1_valid.1; omega) = 2 ∨ rs1[1]'(by have := hrs1_valid.1; omega) = 3 ∨
      rs1[1]'(by have := hrs1_valid.1; omega) = 4 ∨ rs1[1]'(by have := hrs1_valid.1; omega) = 5 := by
    have : ∀ x : Fin 7, 2 ≤ dist7 0 x.1 → x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by decide
    exact this ⟨rs1[1]'(by have := hrs1_valid.1; omega), hrs1_1_lt⟩ hrs1_1_d
  rcases hcases1 with h2 | h3 | h4 | h5
  · exact hkill_023 rs1 hrs1_valid hrs1_0 (Or.inl h2)
  · exact hkill_023 rs1 hrs1_valid hrs1_0 (Or.inr h3)
  · let rs2 := rs1.map fun r => (7 - r % 7) % 7
    have hrs2_valid : IsValidT7Path rs2 :=
      hvalid_map (fun r => (7 - r % 7) % 7) (fun r => (7 - r % 7) % 7) rs1
        (fun r hr => ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          by have : ∀ x : Fin 7, (7 - ((7 - x.1 % 7) % 7) % 7) % 7 = x.1 := by decide
             exact this ⟨r, hr⟩,
          by have : ∀ x : Fin 7, (7 - ((7 - x.1 % 7) % 7) % 7) % 7 = x.1 := by decide
             exact this ⟨r, hr⟩⟩)
        neg_dist7 neg_badResiduePair hrs1_valid
    exact hkill_023 rs2 hrs2_valid (by simp [rs2, hrs1_0]) (Or.inr (by simp [rs2, h4]))
  · let rs2 := rs1.map fun r => (7 - r % 7) % 7
    have hrs2_valid : IsValidT7Path rs2 :=
      hvalid_map (fun r => (7 - r % 7) % 7) (fun r => (7 - r % 7) % 7) rs1
        (fun r hr => ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          by have : ∀ x : Fin 7, (7 - ((7 - x.1 % 7) % 7) % 7) % 7 = x.1 := by decide
             exact this ⟨r, hr⟩,
          by have : ∀ x : Fin 7, (7 - ((7 - x.1 % 7) % 7) % 7) % 7 = x.1 := by decide
             exact this ⟨r, hr⟩⟩)
        neg_dist7 neg_badResiduePair hrs1_valid
    exact hkill_023 rs2 hrs2_valid (by simp [rs2, hrs1_0]) (Or.inl (by simp [rs2, h5]))

-- 9.2 Generic Certificate-Tree Verifier for ALL 46 Canonical Permutations

def defaultCert : FarkasCert := ⟨0, []⟩

def shortOf (t : ℕ) (M : List ℕ) : List ℕ :=
  (List.range (2 * t)).filter fun s => !M.contains s

def isAutPreservingShort (t : ℕ) (piL : List ℕ) (shortSegs : List ℕ) (gs : List AtomSymm) : Bool :=
  isValidSymm t piL gs &&
  (applySymmPi t piL gs == piL) &&
  shortSegs.all fun x => shortSegs.contains (applySymmOldSeg t gs x)

lemma SegConfig.applySymm_shortOf {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (piL M : List ℕ) (hpi : permToList t cfg.pi = piL)
    (hM : ∀ s : Fin (2 * t), s.1 ∉ M → ¬ cfg.IsLong s)
    (gs : List AtomSymm) (hgs : isAutPreservingShort t piL (shortOf t M) gs = true) :
    ∃ (hval : isValidSymm t (permToList t cfg.pi) gs = true),
      permToList t (cfg.applySymm gs hval).pi = piL ∧
      (∀ s ∈ shortOf t M, ∀ hs : s < 2 * t, ¬ (cfg.applySymm gs hval).IsLong ⟨s, hs⟩) := by
  simp only [isAutPreservingShort, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hgs
  have hval : isValidSymm t (permToList t cfg.pi) gs = true := hpi.symm ▸ hgs.1.1
  have hsp := cfg.applySymm_spec gs hval
  refine ⟨hval, by rw [hsp.1, hpi, hgs.1.2], fun s hs_in hs => ?_⟩
  rw [hsp.2.1]
  have hmem := (list_contains_iff ..).mp (hgs.2 s hs_in)
  simp only [shortOf, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hmem
  exact hM _ (fun h => by rw [(list_contains_iff M _).mpr h] at hmem; cases hmem.2)

def checkEdgeReps (table : List FarkasCert) (t : ℕ) (piL shortSegs : List ℕ)
    (edgeReps : List (ℕ × ℕ × ℕ)) : Bool :=
  edgeReps.all fun (r1, r2, cid) =>
    decide (r1 < 2 * t ∧ r2 < 2 * t ∧ r1 ≠ r2) &&
    let res := topo1Spec t piL r1 r2
    checkFarkas res.1 res.2.1 res.2.2.1 (shortSegs.flatMap (lookupEids res.2.2.2)) [] (table.getD cid defaultCert)

def checkNoEdgeOne (t : ℕ) (piL shortSegs : List ℕ)
    (edgeReps : List (ℕ × ℕ × ℕ))
    (noEdge : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm)) (u v : ℕ) : Bool :=
  isParSegBool t piL u v ||
  match noEdge.find? (fun e => e.1 == min u v && e.2.1 == max u v) with
  | some (_, _, r1, r2, gs) =>
    isAutPreservingShort t piL shortSegs gs &&
    edgeReps.any (fun r => r.1 == r1 && r.2.1 == r2) &&
    pairEqNat (applySymmOldSeg t gs r1) (applySymmOldSeg t gs r2) u v
  | none => false

lemma SegConfig.refute_of_checkNoEdgeOne {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (table : List FarkasCert) (piL M : List ℕ) (hpi : permToList t cfg.pi = piL)
    (hM : ∀ s : Fin (2 * t), s.1 ∉ M → ¬ cfg.IsLong s)
    (edgeReps : List (ℕ × ℕ × ℕ)) (noEdge : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm))
    (hreps : checkEdgeReps table t piL (shortOf t M) edgeReps = true)
    (u v : Fin (2 * t)) (hno : checkNoEdgeOne t piL (shortOf t M) edgeReps noEdge u.1 v.1 = true) :
    ¬ cfg.HasBridge u v := by
  intro hbr
  unfold checkNoEdgeOne at hno
  rw [Bool.or_eq_true] at hno
  rcases hno with hpar | hcert
  · simp only [isParSegBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpar
    rcases hpar with ⟨⟨hu, hv1, hv2⟩, hcp⟩ | ⟨⟨hv, hu1, hu2⟩, hcp⟩
    · have hcp' : cfg.IsCrossParallel ⟨u.1, hu⟩ ⟨v.1 - t, by omega⟩ := by
        rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
      have ev : v = ⟨t + (v.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
      exact cfg.not_hasBridge_parallel hcp' (ev ▸ hbr)
    · have hcp' : cfg.IsCrossParallel ⟨v.1, hv⟩ ⟨u.1 - t, by omega⟩ := by
        rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
      have eu : u = ⟨t + (u.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
      exact cfg.not_hasBridge_parallel hcp' (eu ▸ hbr.symm)
  · cases hf : noEdge.find? (fun e => e.1 == min u.1 v.1 && e.2.1 == max u.1 v.1) with
    | none => rw [hf] at hcert; cases hcert
    | some entry =>
      rcases entry with ⟨eu, ev, r1, r2, gs⟩
      rw [hf] at hcert
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hcert
      rcases hcert with ⟨⟨hgs, ⟨⟨a, b, cid⟩, hrep_mem, rfl, rfl⟩⟩, hpair⟩
      have hrep_ok := List.all_eq_true.mp hreps ⟨a, b, cid⟩ hrep_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep_ok
      rcases hrep_ok with ⟨⟨ha_lt, hb_lt, _⟩, hfk⟩
      obtain ⟨hval, hpi', hsh'⟩ := cfg.applySymm_shortOf piL M hpi hM gs hgs
      let cfg' := cfg.applySymm gs hval
      have hsp := cfg.applySymm_spec gs hval
      have hbr' : cfg'.HasBridge ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ := by
        rw [hsp.2.2]
        rcases (pairEqNat_iff ..).mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · convert hbr using 1 <;> exact Fin.ext (by assumption)
        · convert hbr.symm using 1 <;> exact Fin.ext (by assumption)
      exact cfg'.refute_topo1 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hbr' (shortOf t M) hsh'
        (table.getD cid defaultCert) (by rw [hpi']; exact hfk)

def checkL2Reps (table : List FarkasCert) (t : ℕ) (piL : List ℕ)
    (l2Reps : List (ℕ × ℕ × ℕ)) : Bool :=
  l2Reps.all fun (r1, r2, cid) =>
    decide (r1 < 2 * t ∧ r2 < 2 * t ∧ r1 ≠ r2) &&
    let res := topo1Spec t piL r1 r2
    let sh := (List.range (2 * t)).filter fun x => x != r1 && x != r2
    checkFarkas res.1 res.2.1 res.2.2.1 (sh.flatMap (lookupEids res.2.2.2)) [] (table.getD cid defaultCert)

def checkL2Pair (t : ℕ) (piL : List ℕ)
    (l2Reps : List (ℕ × ℕ × ℕ))
    (l2Map : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm)) (u v : ℕ) : Bool :=
  match l2Map.find? (fun e => e.1 == min u v && e.2.1 == max u v) with
  | some (_, _, r1, r2, gs) =>
    isValidSymm t piL gs &&
    (applySymmPi t piL gs == piL) &&
    l2Reps.any (fun r => r.1 == r1 && r.2.1 == r2) &&
    pairEqNat (applySymmOldSeg t gs r1) (applySymmOldSeg t gs r2) u v &&
    ((List.range (2 * t)).all fun x =>
      x == r1 || x == r2 || (applySymmOldSeg t gs x != u && applySymmOldSeg t gs x != v))
  | none => false

def checkCherryReps (table : List FarkasCert) (t : ℕ) (piL shortSegs : List ℕ)
    (cherryReps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  cherryReps.all fun (r0, r1, r2, cS, c0, c1) =>
    decide (r0 < 2 * t ∧ r1 < 2 * t ∧ r2 < 2 * t ∧ r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2) &&
    let resS := topoSameSpec t piL r0 r1 r2
    let res0 := topoSplitSpec t piL r0 r1 r2 false
    let res1 := topoSplitSpec t piL r0 r1 r2 true
    checkFarkas resS.1 resS.2.1 resS.2.2.1 (shortSegs.flatMap (lookupEids resS.2.2.2)) [] (table.getD cS defaultCert) &&
    checkFarkas res0.1 res0.2.1 res0.2.2.1 (shortSegs.flatMap (lookupEids res0.2.2.2)) [] (table.getD c0 defaultCert) &&
    checkFarkas res1.1 res1.2.1 res1.2.2.1 (shortSegs.flatMap (lookupEids res1.2.2.2)) [] (table.getD c1 defaultCert)

def checkPruneStep (t : ℕ) (piL shortSegs : List ℕ)
    (cherryReps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (cherryMap : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List AtomSymm))
    (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  let hasEdge (a b : ℕ) : Bool := E.contains (min a b, max a b)
  let checkSide (s0 s1 : ℕ) : Bool :=
    (List.range (2 * t)).all fun w =>
      if w != s0 && w != s1 && hasEdge s0 w then
        isParSegBool t piL s1 w ||
        (!hasEdge s1 w &&
          match cherryMap.find? (fun c => c.1 == s0 && c.2.1 == min s1 w && c.2.2.1 == max s1 w) with
          | some (_, _, _, r0, r1, r2, gs) =>
            isAutPreservingShort t piL shortSegs gs &&
            cherryReps.any (fun r => r.1 == r0 && r.2.1 == r1 && r.2.2.1 == r2) &&
            (applySymmOldSeg t gs r0 == s0) &&
            pairEqNat (applySymmOldSeg t gs r1) (applySymmOldSeg t gs r2) s1 w
          | none => false)
      else true
  checkSide u v && checkSide v u

def runPruneSeq (t : ℕ) (piL shortSegs : List ℕ)
    (cherryReps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (cherryMap : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List AtomSymm)) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | E, [] => some E
  | E, (u, v) :: rest =>
    if checkPruneStep t piL shortSegs cherryReps cherryMap E u v then
      runPruneSeq t piL shortSegs cherryReps cherryMap
        (E.filter fun e => e != (min u v, max u v)) rest
    else none

def checkCompEntry (t : ℕ) (piL : List ℕ) (childSets : List (List ℕ))
    (entry : List ℕ × Option (ℕ × List AtomSymm)) : Bool :=
  match entry.2 with
  | none => (entry.1.all fun s => decide (t ≤ s)) || (entry.1.all fun s => decide (s < t))
  | some (idx, gs) =>
    match childSets[idx]? with
    | none => false
    | some cCanon =>
      isValidSymm t piL gs &&
      (applySymmPi t piL gs == piL) &&
      ((List.range (2 * t)).all fun x => cCanon.contains x || !entry.1.contains (applySymmOldSeg t gs x))

inductive ProofNode where
  | emptySide : ProofNode
  | parClose (pairs : List (ℕ × ℕ)) (next : ProofNode) : ProofNode
  | baseShort
      (reps : List (ℕ × ℕ))
      (elim : List (ℕ × ℕ × List AtomSymm))
      (next : ProofNode) : ProofNode
  | splitComps
      (comps : List (List ℕ × Option (ℕ × List AtomSymm)))
      (edgeReps : List (ℕ × ℕ × ℕ))
      (noEdge : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm))
      (children : List (List ℕ × ProofNode)) : ProofNode
  | cherryPrune
      (initEdges : List (ℕ × ℕ))
      (edgeReps : List (ℕ × ℕ × ℕ))
      (noEdge : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm))
      (l2Reps : List (ℕ × ℕ × ℕ))
      (l2Map : List (ℕ × ℕ × ℕ × ℕ × List AtomSymm))
      (cherryReps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
      (cherryMap : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List AtomSymm))
      (pruneSeq : List (ℕ × ℕ))
      (comps : List (List ℕ × Option (ℕ × List AtomSymm)))
      (children : List (List ℕ × ProofNode)) : ProofNode
  | t7Id (certs : T7IdCerts) : ProofNode

mutual
def checkProofNode (table : List FarkasCert) (t : ℕ) (piL : List ℕ) (M : List ℕ) : ProofNode → Bool
  | .emptySide =>
    (M.all fun s => decide (t ≤ s)) || (M.all fun s => decide (s < t))
  | .parClose pairs next =>
    (pairs.all fun (s, p) => isParSegBool t piL s p && !M.contains p) &&
    let rem := pairs.map Prod.fst
    checkProofNode table t piL (M.filter fun s => !rem.contains s) next
  | .baseShort reps elim next =>
    let sh := shortOf t M
    let res0 := topo0Spec t piL
    let shE := sh.flatMap (lookupEids res0.2.2.2)
    (reps.all fun (r, cid) =>
      decide (r < 2 * t) &&
      checkFarkas res0.1 res0.2.1 res0.2.2.1 shE (lookupEids res0.2.2.2 r) (table.getD cid defaultCert)) &&
    (elim.all fun (s, r, gs) =>
      isAutPreservingShort t piL sh gs &&
      reps.any (fun p => p.1 == r) &&
      (applySymmOldSeg t gs r == s)) &&
    let rem := elim.map Prod.fst
    checkProofNode table t piL (M.filter fun s => !rem.contains s) next
  | .splitComps comps edgeReps noEdge children =>
    let sh := shortOf t M
    let childSets := children.map Prod.fst
    checkEdgeReps table t piL sh edgeReps &&
    (M.all fun s => comps.any fun e => e.1.contains s) &&
    (comps.all fun e =>
      e.1.all fun u =>
        M.all fun v =>
          if e.1.contains v then true
          else checkNoEdgeOne t piL sh edgeReps noEdge u v) &&
    (comps.all (checkCompEntry t piL childSets)) &&
    checkProofChildren table t piL children
  | .cherryPrune initEdges edgeReps noEdge l2Reps l2Map cherryReps cherryMap pruneSeq comps children =>
    let sh := shortOf t M
    let childSets := children.map Prod.fst
    checkEdgeReps table t piL sh edgeReps &&
    (M.all fun u => M.all fun v =>
      if u < v && !initEdges.contains (u, v) then checkNoEdgeOne t piL sh edgeReps noEdge u v
      else true) &&
    checkL2Reps table t piL l2Reps &&
    (initEdges.all fun (u, v) =>
      if u < t && t ≤ v then checkL2Pair t piL l2Reps l2Map u v else true) &&
    checkCherryReps table t piL sh cherryReps &&
    match runPruneSeq t piL sh cherryReps cherryMap initEdges pruneSeq with
    | none => false
    | some Efin =>
      (M.all fun s => comps.any fun e => e.1.contains s) &&
      (comps.all fun e => Efin.all fun (u, v) => e.1.contains u == e.1.contains v) &&
      (comps.all (checkCompEntry t piL childSets)) &&
      checkProofChildren table t piL children
  | .t7Id certs =>
    decide (t = 7) && (piL == id7) && checkT7IdCerts certs

def checkProofChildren (table : List FarkasCert) (t : ℕ) (piL : List ℕ) : List (List ℕ × ProofNode) → Bool
  | [] => true
  | (c, nd) :: rest => checkProofNode table t piL c nd && checkProofChildren table t piL rest
end

-- Helper lemma: component reduction via bridge_cut (shared between splitComps and cherryPrune)
lemma SegConfig.eval_comps {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (piL M : List ℕ) (hpi : permToList t cfg.pi = piL)
    (hM : ∀ s : Fin (2 * t), s.1 ∉ M → ¬ cfg.IsLong s)
    (comps : List (List ℕ × Option (ℕ × List AtomSymm)))
    (children : List (List ℕ × ProofNode))
    (hcover : M.all (fun s => comps.any fun e => e.1.contains s) = true)
    (hcut : ∀ e ∈ comps, ∀ u v : Fin (2 * t), u.1 ∈ e.1 → v.1 ∈ M → v.1 ∉ e.1 → ¬ cfg.HasBridge u v)
    (hentries : comps.all (checkCompEntry t piL (children.map Prod.fst)) = true)
    (hchild : ∀ p ∈ children, ∀ cfg' : SegConfig G t L,
      permToList t cfg'.pi = piL → (∀ s : Fin (2 * t), s.1 ∉ p.1 → ¬ cfg'.IsLong s) → False) :
    False := by
  classical
  obtain ⟨i0, hi0⟩ := cfg.hasLongC
  have hi0M : i0.1 ∈ M := by by_contra hnot; exact hM ⟨i0.1, by omega⟩ hnot hi0
  have hcov0 := List.all_eq_true.mp hcover i0.1 hi0M
  rw [List.any_eq_true] at hcov0
  rcases hcov0 with ⟨⟨c, om⟩, hc_mem, hi0c⟩
  have hi0c' : i0.1 ∈ c := (list_contains_iff c _).mp hi0c
  have hall_in_c : ∀ s : Fin (2 * t), s.1 ∉ c → ¬ cfg.IsLong s := by
    intro s hs_not hsL
    let A : Finset (Fin (2 * t)) := Finset.univ.filter fun x => x.1 ∈ c
    have hA : ∃ x ∈ A, cfg.IsLong x := ⟨⟨i0.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0c'⟩, hi0⟩
    have hB : ∃ y ∉ A, cfg.IsLong y := ⟨s, by simp [A, hs_not], hsL⟩
    obtain ⟨u, huA, v, hvA, hbr⟩ := cfg.bridge_cut A hA hB
    have huc : u.1 ∈ c := (Finset.mem_filter.mp huA).2
    have hvc : v.1 ∉ c := by simpa [A] using hvA
    have hvM : v.1 ∈ M := by by_contra hnot; exact hM v hnot hbr.long_right
    exact hcut (c, om) hc_mem u v huc hvM hvc hbr
  have hentry := List.all_eq_true.mp hentries (c, om) hc_mem
  unfold checkCompEntry at hentry
  dsimp only at hentry
  cases om with
  | none =>
    simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hentry
    rcases hentry with hge | hlt
    · have := hge i0.1 hi0c'; omega
    · obtain ⟨j0, hj0⟩ := cfg.hasLongD
      have hj0c : t + j0.1 ∈ c := by by_contra hnot; exact hall_in_c ⟨t + j0.1, by omega⟩ hnot hj0
      have := hlt (t + j0.1) hj0c; omega
  | some p =>
    rcases p with ⟨idx, gs⟩
    dsimp only at hentry
    cases hget : (children.map Prod.fst)[idx]? with
    | none => rw [hget] at hentry; cases hentry
    | some cCanon =>
      rw [hget] at hentry
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hentry
      rcases hentry with ⟨⟨hval, hpi'⟩, hmap_c⟩
      have hidx_lt : idx < children.length := by
        have := (List.getElem?_eq_some_iff.mp hget).1; simpa using this
      have hcCanon_eq : (children[idx]'hidx_lt).1 = cCanon := by
        have := (List.getElem?_eq_some_iff.mp hget).2
        simpa [List.getElem_map] using this
      have hval' : isValidSymm t (permToList t cfg.pi) gs = true := hpi.symm ▸ hval
      let cfg' := cfg.applySymm gs hval'
      have hsp := cfg.applySymm_spec gs hval'
      refine hchild (children[idx]'hidx_lt) (List.getElem_mem hidx_lt) cfg' (by rw [hsp.1, hpi, hpi']) ?_
      intro s hs_not
      rw [hsp.2.1]
      apply hall_in_c
      intro hmem_c
      have hm := hmap_c s.1 (List.mem_range.mpr s.2)
      rcases hm with h1 | h2
      · exact hs_not (hcCanon_eq ▸ (list_contains_iff cCanon _).mp h1)
      · rw [(list_contains_iff c _).mpr hmem_c] at h2; cases h2

-- Main Soundness Theorem: ONE universal theorem refuting ANY canonical perm with checkProofNode = true!
mutual
theorem eval_proof_node {n t L : ℕ} {G : SimpleGraph (Fin n)}
    (table : List FarkasCert) (piL : List ℕ) (M : List ℕ) (cfg : SegConfig G t L)
    (hpi : permToList t cfg.pi = piL)
    (hM : ∀ s : Fin (2 * t), s.1 ∉ M → ¬ cfg.IsLong s) :
    (node : ProofNode) → checkProofNode table t piL M node = true → False
  | .emptySide, hchk => by
    simp only [checkProofNode, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hge | hlt
    · obtain ⟨i0, hi0⟩ := cfg.hasLongC
      have hiM : i0.1 ∈ M := by by_contra hnot; exact hM ⟨i0.1, by omega⟩ hnot hi0
      have := hge i0.1 hiM; omega
    · obtain ⟨j0, hj0⟩ := cfg.hasLongD
      have hjM : t + j0.1 ∈ M := by by_contra hnot; exact hM ⟨t + j0.1, by omega⟩ hnot hj0
      have := hlt (t + j0.1) hjM; omega
  | .parClose pairs next, hchk => by
    simp only [checkProofNode, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨hpairs, hnext⟩
    refine eval_proof_node table piL (M.filter fun s => !(pairs.map Prod.fst).contains s) cfg hpi ?_ next hnext
    intro s hs_not
    by_cases hsM : s.1 ∈ M
    · have hs_in_rem : (pairs.map Prod.fst).contains s.1 = true := by
        by_contra hne
        have hfalse : (pairs.map Prod.fst).contains s.1 = false := Bool.eq_false_iff.mpr hne
        exact hs_not (List.mem_filter.mpr ⟨hsM, by rw [hfalse]; rfl⟩)
      have hmem_rem : s.1 ∈ pairs.map Prod.fst := (list_contains_iff ..).mp hs_in_rem
      rcases List.mem_map.mp hmem_rem with ⟨⟨s', p⟩, hsp_mem, hs'eq⟩
      dsimp at hs'eq; subst hs'eq
      rcases hpairs (s.1, p) hsp_mem with ⟨hpar, hp_notM⟩
      have hp_nM : p ∉ M := fun h => by rw [(list_contains_iff M p).mpr h] at hp_notM; cases hp_notM
      simp only [isParSegBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpar
      rcases hpar with ⟨⟨hs_lt, hp_ge, hp_lt⟩, hcp⟩ | ⟨⟨hp_lt, hs_ge, hs_lt⟩, hcp⟩
      · have hcp' : cfg.IsCrossParallel ⟨s.1, hs_lt⟩ ⟨p - t, by omega⟩ := by
          rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
        intro hsL
        have hpL : cfg.IsLong ⟨t + (p - t), by omega⟩ := (cfg.parallel_isLong_iff hcp').mp hsL
        exact hM ⟨t + (p - t), by omega⟩ (by simpa [show t + (p - t) = p by omega] using hp_nM) hpL
      · have hcp' : cfg.IsCrossParallel ⟨p, hp_lt⟩ ⟨s.1 - t, by omega⟩ := by
          rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
        intro hsL
        have hsL' : cfg.IsLong ⟨t + (s.1 - t), by omega⟩ := by
          rwa [show (⟨t + (s.1 - t), by omega⟩ : Fin (2 * t)) = s from Fin.ext (by dsimp; omega)]
        exact hM ⟨p, by omega⟩ hp_nM ((cfg.parallel_isLong_iff hcp').mpr hsL')
    · exact hM s hsM
  | .baseShort reps elim next, hchk => by
    simp only [checkProofNode, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨hreps, helim⟩, hnext⟩
    refine eval_proof_node table piL (M.filter fun s => !(elim.map Prod.fst).contains s) cfg hpi ?_ next hnext
    intro s hs_not
    by_cases hsM : s.1 ∈ M
    · have hs_in_rem : (elim.map Prod.fst).contains s.1 = true := by
        by_contra hne
        have hfalse : (elim.map Prod.fst).contains s.1 = false := Bool.eq_false_iff.mpr hne
        exact hs_not (List.mem_filter.mpr ⟨hsM, by rw [hfalse]; rfl⟩)
      rcases List.mem_map.mp ((list_contains_iff ..).mp hs_in_rem) with ⟨⟨s', r, gs⟩, he_mem, hs'eq⟩
      dsimp at hs'eq; subst hs'eq
      have he_ok := helim (s.1, r, gs) he_mem
      simp only [List.any_eq_true, beq_iff_eq] at he_ok
      rcases he_ok with ⟨⟨hgs, ⟨⟨r', cid⟩, hrep_mem, rfl⟩⟩, hmaps⟩
      have hrep_ok := hreps (r', cid) hrep_mem
      simp only [decide_eq_true_eq] at hrep_ok
      rcases hrep_ok with ⟨hr_lt, hfk⟩
      obtain ⟨hval, hpi', hsh'⟩ := cfg.applySymm_shortOf piL M hpi hM gs hgs
      let cfg' := cfg.applySymm gs hval
      have hsp := cfg.applySymm_spec gs hval
      intro hsL
      have hrL : cfg'.IsLong ⟨r', hr_lt⟩ := by
        rw [hsp.2.1]; convert hsL using 1; exact Fin.ext hmaps
      have hlong : ∀ x ∈ [r'], ∀ hx : x < 2 * t, cfg'.IsLong ⟨x, hx⟩ := by
        intro x hx hx_lt; rw [List.mem_singleton] at hx; subst hx; exact hrL
      exact cfg'.refute_topo0 (shortOf t M) [r'] hsh' hlong (table.getD cid defaultCert) (by
        rw [hpi']; simpa using hfk)
    · exact hM s hsM
  | .splitComps comps edgeReps noEdge children, hchk => by
    simp only [checkProofNode, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hreps, hcover⟩, hcross⟩, hentries⟩, hch⟩
    refine cfg.eval_comps piL M hpi hM comps children hcover ?_ hentries
      (eval_proof_children table piL children hch)
    intro e he_mem u v huc hvM hvc
    have h1 := List.all_eq_true.mp hcross e he_mem
    have h2 := List.all_eq_true.mp h1 u.1 huc
    have h3 := List.all_eq_true.mp h2 v.1 hvM
    have hvf : e.1.contains v.1 = false := Bool.eq_false_iff.mpr fun h => hvc ((list_contains_iff ..).mp h)
    rw [if_neg (by rw [hvf]; decide)] at h3
    exact cfg.refute_of_checkNoEdgeOne table piL M hpi hM edgeReps noEdge hreps u v h3
  | .cherryPrune initEdges edgeReps noEdge l2Reps l2Map cherryReps cherryMap pruneSeq comps children, hchk => by
    unfold checkProofNode at hchk
    dsimp only at hchk
    cases hrun : runPruneSeq t piL (shortOf t M) cherryReps cherryMap initEdges pruneSeq with
    | none => rw [hrun] at hchk; simp at hchk
    | some Efin =>
      rw [hrun] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hreps, hinit⟩, hl2reps⟩, hl2map⟩, hchreps⟩, ⟨⟨⟨hcover, hEcut⟩, hentries⟩, hch⟩⟩
      have hE0 : ∀ u v : Fin (2 * t), cfg.HasBridge u v → (min u.1 v.1, max u.1 v.1) ∈ initEdges := by
        intro u v hbr
        have huM : u.1 ∈ M := by by_contra h; exact hM u h hbr.long_left
        have hvM : v.1 ∈ M := by by_contra h; exact hM v h hbr.long_right
        have hne : u.1 ≠ v.1 := fun h => hbr.1 (Fin.ext h)
        by_contra hnot
        have hcf : initEdges.contains (min u.1 v.1, max u.1 v.1) = false :=
          Bool.eq_false_iff.mpr fun h => hnot ((list_contains_iff ..).mp h)
        by_cases huv : u.1 < v.1
        · have hmin : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
          have hmax : max u.1 v.1 = v.1 := Nat.max_eq_right (by omega)
          have hchk_uv := List.all_eq_true.mp (List.all_eq_true.mp hinit u.1 huM) v.1 hvM
          rw [hmin, hmax] at hcf
          rw [if_pos (by rw [hcf]; simp [huv])] at hchk_uv
          exact cfg.refute_of_checkNoEdgeOne table piL M hpi hM edgeReps noEdge hreps u v hchk_uv hbr
        · have hvu : v.1 < u.1 := by omega
          have hmin : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
          have hmax : max u.1 v.1 = u.1 := Nat.max_eq_left (by omega)
          have hchk_vu := List.all_eq_true.mp (List.all_eq_true.mp hinit v.1 hvM) u.1 huM
          rw [hmin, hmax] at hcf
          rw [if_pos (by rw [hcf]; simp [hvu])] at hchk_vu
          exact cfg.refute_of_checkNoEdgeOne table piL M hpi hM edgeReps noEdge hreps v u hchk_vu hbr.symm
      have h3long : ∀ u v : Fin (2 * t), cfg.HasBridge u v →
          ∃ w : Fin (2 * t), w ≠ u ∧ w ≠ v ∧ (cfg.HasBridge u w ∨ cfg.HasBridge v w) := by
        intro u v hbr
        by_contra hno3
        push Not at hno3
        have hall_uv : ∀ s : Fin (2 * t), s ≠ u → s ≠ v → ¬ cfg.IsLong s := by
          intro s hsu hsv hsL
          let A : Finset (Fin (2 * t)) := {u, v}
          have hA : ∃ x ∈ A, cfg.IsLong x := ⟨u, by simp [A], hbr.long_left⟩
          have hB : ∃ y ∉ A, cfg.IsLong y := ⟨s, by simp [A, hsu, hsv], hsL⟩
          obtain ⟨x, hxA, w, hwA, hbxw⟩ := cfg.bridge_cut A hA hB
          simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at hxA hwA
          rcases hxA with rfl | rfl
          · exact (hno3 w hwA.1 hwA.2).1 hbxw
          · exact (hno3 w hwA.1 hwA.2).2 hbxw
        obtain ⟨i0, hi0⟩ := cfg.hasLongC
        obtain ⟨j0, hj0⟩ := cfg.hasLongD
        have hi_uv : (⟨i0.1, by omega⟩ : Fin (2 * t)) = u ∨ (⟨i0.1, by omega⟩ : Fin (2 * t)) = v := by
          by_contra h; push Not at h; exact hall_uv _ h.1 h.2 hi0
        have hj_uv : (⟨t + j0.1, by omega⟩ : Fin (2 * t)) = u ∨ (⟨t + j0.1, by omega⟩ : Fin (2 * t)) = v := by
          by_contra h; push Not at h; exact hall_uv _ h.1 h.2 hj0
        have hcd : ∃ (cS dS : Fin (2 * t)), cS.1 < t ∧ t ≤ dS.1 ∧ cfg.HasBridge cS dS ∧
            (∀ s : Fin (2 * t), s ≠ cS → s ≠ dS → ¬ cfg.IsLong s) := by
          rcases hi_uv with rfl | rfl <;> rcases hj_uv with hjeq | hjeq
          · have := congr_arg Fin.val hjeq; dsimp at this; omega
          · rw [← hjeq] at hbr hall_uv; exact ⟨_, _, i0.2, by dsimp; omega, hbr, hall_uv⟩
          · rw [← hjeq] at hbr hall_uv
            exact ⟨_, _, i0.2, by dsimp; omega, hbr.symm, fun s h1 h2 => hall_uv s h2 h1⟩
          · have := congr_arg Fin.val hjeq; dsimp at this; omega
        rcases hcd with ⟨cS, dS, hc_lt, hd_ge, hbr_cd, hall_cd⟩
        have hmem_init : (cS.1, dS.1) ∈ initEdges := by
          have := hE0 cS dS hbr_cd
          rwa [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at this
        have hl2p := List.all_eq_true.mp hl2map (cS.1, dS.1) hmem_init
        rw [if_pos (by simp [hc_lt, hd_ge])] at hl2p
        unfold checkL2Pair at hl2p
        rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at hl2p
        cases hf : l2Map.find? (fun e => e.1 == cS.1 && e.2.1 == dS.1) with
        | none => rw [hf] at hl2p; cases hl2p
        | some entry =>
          rcases entry with ⟨_, _, r1, r2, gs⟩
          rw [hf] at hl2p
          simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
            Bool.or_eq_true, bne_iff_ne] at hl2p
          rcases hl2p with ⟨⟨⟨⟨hval, hpi'⟩, ⟨⟨a, b, cid⟩, hrep_mem, rfl, rfl⟩⟩, hpair⟩, hout⟩
          have hrep_ok := List.all_eq_true.mp hl2reps (a, b, cid) hrep_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep_ok
          rcases hrep_ok with ⟨⟨ha_lt, hb_lt, _⟩, hfk⟩
          have hval' : isValidSymm t (permToList t cfg.pi) gs = true := hpi.symm ▸ hval
          let cfg' := cfg.applySymm gs hval'
          have hsp := cfg.applySymm_spec gs hval'
          have hbr' : cfg'.HasBridge ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ := by
            rw [hsp.2.2]
            rcases (pairEqNat_iff ..).mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · convert hbr_cd using 1 <;> exact Fin.ext (by assumption)
            · convert hbr_cd.symm using 1 <;> exact Fin.ext (by assumption)
          have hsh' : ∀ s ∈ (List.range (2 * t)).filter (fun x => x != a && x != b),
              ∀ hs : s < 2 * t, ¬ cfg'.IsLong ⟨s, hs⟩ := by
            intro s hs_f hs
            rw [List.mem_filter, Bool.and_eq_true, bne_iff_ne, bne_iff_ne] at hs_f
            rcases hs_f with ⟨_, hne_a, hne_b⟩
            rw [hsp.2.1]
            have h1 := hout s (List.mem_range.mpr hs)
            rcases h1 with (rfl | rfl) | ⟨hnc, hnd⟩
            · exact False.elim (hne_a rfl)
            · exact False.elim (hne_b rfl)
            · exact hall_cd _ (fun h => hnc (congr_arg Fin.val h)) (fun h => hnd (congr_arg Fin.val h))
          exact cfg'.refute_topo1 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hbr' _ hsh' (table.getD cid defaultCert)
            (by rw [hsp.1, hpi, hpi']; exact hfk)
      have hprune : ∀ (seq : List (ℕ × ℕ)) (E : List (ℕ × ℕ)),
          (∀ u v : Fin (2 * t), cfg.HasBridge u v → (min u.1 v.1, max u.1 v.1) ∈ E) →
          runPruneSeq t piL (shortOf t M) cherryReps cherryMap E seq = some Efin →
          ∀ u v : Fin (2 * t), cfg.HasBridge u v → (min u.1 v.1, max u.1 v.1) ∈ Efin := by
        intro seq
        induction seq with
        | nil =>
          intro E hE hr; simp [runPruneSeq] at hr; subst hr; exact hE
        | cons uv rest ih_seq =>
          rcases uv with ⟨pu, pv⟩
          intro E hE hr
          unfold runPruneSeq at hr
          split_ifs at hr with hstep
          · refine ih_seq (E.filter fun e => e != (min pu pv, max pu pv)) ?_ hr
            intro a b hbr_ab
            refine List.mem_filter.mpr ⟨hE a b hbr_ab, ?_⟩
            simp only [bne_iff_ne]
            intro heq
            have hside : ∀ (s0 s1 : Fin (2 * t)), cfg.HasBridge s0 s1 →
                ((List.range (2 * t)).all fun w =>
                  if w != s0.1 && w != s1.1 && E.contains (min s0.1 w, max s0.1 w) then
                    isParSegBool t piL s1.1 w ||
                    (!E.contains (min s1.1 w, max s1.1 w) &&
                      match cherryMap.find? (fun c => c.1 == s0.1 && c.2.1 == min s1.1 w && c.2.2.1 == max s1.1 w) with
                      | some (_, _, _, r0, r1, r2, gs) =>
                        isAutPreservingShort t piL (shortOf t M) gs &&
                        cherryReps.any (fun r => r.1 == r0 && r.2.1 == r1 && r.2.2.1 == r2) &&
                        (applySymmOldSeg t gs r0 == s0.1) &&
                        pairEqNat (applySymmOldSeg t gs r1) (applySymmOldSeg t gs r2) s1.1 w
                      | none => false)
                  else true) = true →
                ∀ w : Fin (2 * t), w ≠ s0 → w ≠ s1 → ¬ cfg.HasBridge s0 w := by
              intro s0 s1 hbr01 hchk_side w hw0 hw1 hbr0w
              have hEw : E.contains (min s0.1 w.1, max s0.1 w.1) = true :=
                (list_contains_iff ..).mpr (hE s0 w hbr0w)
              have hw_ok := List.all_eq_true.mp hchk_side w.1 (List.mem_range.mpr w.2)
              have hcond : (w.1 != s0.1 && w.1 != s1.1 && E.contains (min s0.1 w.1, max s0.1 w.1)) = true := by
                have hne0 : w.1 ≠ s0.1 := fun h => hw0 (Fin.ext h)
                have hne1 : w.1 ≠ s1.1 := fun h => hw1 (Fin.ext h)
                rw [hEw]; simp [hne0, hne1]
              rw [if_pos hcond, Bool.or_eq_true] at hw_ok
              rcases hw_ok with hpar | hcert
              · simp only [isParSegBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpar
                rcases hpar with ⟨⟨h1lt, hwge, hwlt⟩, hcp⟩ | ⟨⟨hwlt, h1ge, h1lt⟩, hcp⟩
                · have hcp' : cfg.IsCrossParallel ⟨s1.1, h1lt⟩ ⟨w.1 - t, by omega⟩ := by
                    rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
                  have ew : w = ⟨t + (w.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
                  exact cfg.not_cherry_parallel s0 hcp' hbr01.1 (ew ▸ hbr0w.1) ⟨hbr01, ew ▸ hbr0w⟩
                · have hcp' : cfg.IsCrossParallel ⟨w.1, hwlt⟩ ⟨s1.1 - t, by omega⟩ := by
                    rw [← cfg.isCrossParallelBool_iff, hpi]; exact hcp
                  have e1 : s1 = ⟨t + (s1.1 - t), by omega⟩ := Fin.ext (by dsimp; omega)
                  exact cfg.not_cherry_parallel s0 hcp' hbr0w.1 (e1 ▸ hbr01.1) ⟨hbr0w, e1 ▸ hbr01⟩
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcert
                rcases hcert with ⟨hno1w_E, hfind⟩
                have hno1w : ¬ cfg.HasBridge s1 w := fun h => by
                  rw [(list_contains_iff E _).mpr (hE s1 w h)] at hno1w_E; cases hno1w_E
                cases hf : cherryMap.find? (fun c => c.1 == s0.1 && c.2.1 == min s1.1 w.1 && c.2.2.1 == max s1.1 w.1) with
                | none => rw [hf] at hfind; cases hfind
                | some entry =>
                  rcases entry with ⟨_, _, _, r0, r1, r2, gs⟩
                  rw [hf] at hfind
                  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hfind
                  rcases hfind with ⟨⟨⟨hgs, ⟨⟨a0, a1, a2, cS, c0, c1⟩, hrep_mem, ⟨ha0e, ha1e⟩, ha2e⟩⟩, hm0⟩, hpair⟩
                  dsimp at ha0e ha1e ha2e; subst ha0e ha1e ha2e
                  have hrep_ok := List.all_eq_true.mp hchreps (a0, a1, a2, cS, c0, c1) hrep_mem
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrep_ok
                  rcases hrep_ok with ⟨⟨ha0, ha1, ha2, h01, h02, h12⟩, ⟨hfS, hf0⟩, hf1⟩
                  obtain ⟨hval, hpi', hsh'⟩ := cfg.applySymm_shortOf piL M hpi hM gs hgs
                  let cfg' := cfg.applySymm gs hval
                  have hsp := cfg.applySymm_spec gs hval
                  have hch_cfg' : cfg'.HasBridge ⟨a0, ha0⟩ ⟨a1, ha1⟩ ∧ cfg'.HasBridge ⟨a0, ha0⟩ ⟨a2, ha2⟩ ∧
                      ¬ cfg'.HasBridge ⟨a1, ha1⟩ ⟨a2, ha2⟩ := by
                    rw [hsp.2.2, hsp.2.2, hsp.2.2]
                    rcases (pairEqNat_iff ..).mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · exact ⟨by convert hbr01 using 1; exact Fin.ext hm0; exact Fin.ext ha,
                             by convert hbr0w using 1; exact Fin.ext hm0; exact Fin.ext hb,
                             fun h => hno1w (by convert h using 1; exact Fin.ext ha.symm; exact Fin.ext hb.symm)⟩
                    · exact ⟨by convert hbr0w using 1; exact Fin.ext hm0; exact Fin.ext ha,
                             by convert hbr01 using 1; exact Fin.ext hm0; exact Fin.ext hb,
                             fun h => hno1w (by convert h.symm using 1; exact Fin.ext hb.symm; exact Fin.ext ha.symm)⟩
                  exact cfg'.refute_cherry ⟨a0, ha0⟩ ⟨a1, ha1⟩ ⟨a2, ha2⟩
                    (fun h => h01 (congr_arg Fin.val h)) (fun h => h02 (congr_arg Fin.val h))
                    (fun h => h12 (congr_arg Fin.val h))
                    hch_cfg'.1 hch_cfg'.2.1 hch_cfg'.2.2 (shortOf t M) hsh'
                    (table.getD cS defaultCert) (table.getD c0 defaultCert) (table.getD c1 defaultCert)
                    (by rw [hpi']; exact hfS) (by rw [hpi']; exact hf0) (by rw [hpi']; exact hf1)
            unfold checkPruneStep at hstep
            rcases Bool.and_eq_true_iff.mp hstep with ⟨hstep1, hstep2⟩
            obtain ⟨w, hwa, hwb, hbrw⟩ := h3long a b hbr_ab
            have hab_eq : (a.1 = pu ∧ b.1 = pv) ∨ (a.1 = pv ∧ b.1 = pu) := by
              have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
              dsimp at h1 h2; omega
            rcases hab_eq with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
            · rcases hbrw with h1 | h2
              · exact hside a b hbr_ab (ha_eq.symm ▸ hb_eq.symm ▸ hstep1) w hwa hwb h1
              · exact hside b a hbr_ab.symm (hb_eq.symm ▸ ha_eq.symm ▸ hstep2) w hwb hwa h2
            · rcases hbrw with h1 | h2
              · exact hside a b hbr_ab (ha_eq.symm ▸ hb_eq.symm ▸ hstep2) w hwa hwb h1
              · exact hside b a hbr_ab.symm (hb_eq.symm ▸ ha_eq.symm ▸ hstep1) w hwb hwa h2
      have hEfin := hprune pruneSeq initEdges hE0 hrun
      refine cfg.eval_comps piL M hpi hM comps children hcover ?_ hentries
        (eval_proof_children table piL children hch)
      intro e he_mem u v huc _ hvc hbr
      have hmem := hEfin u v hbr
      have hcut_e := List.all_eq_true.mp (List.all_eq_true.mp hEcut e he_mem) (min u.1 v.1, max u.1 v.1) hmem
      have h1 : e.1.contains u.1 = true := (list_contains_iff ..).mpr huc
      have h2 : e.1.contains v.1 = false := Bool.eq_false_iff.mpr fun h => hvc ((list_contains_iff ..).mp h)
      by_cases huv : u.1 ≤ v.1
      · rw [Nat.min_eq_left huv, Nat.max_eq_right huv, h1, h2] at hcut_e; simp at hcut_e
      · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), h1, h2] at hcut_e; simp at hcut_e
  | .t7Id certs, hchk => by
    simp only [checkProofNode, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, rfl⟩, hc⟩
    exact cfg.refute_t7_id hpi certs hc

theorem eval_proof_children {n t L : ℕ} {G : SimpleGraph (Fin n)}
    (table : List FarkasCert) (piL : List ℕ) :
    (children : List (List ℕ × ProofNode)) →
    checkProofChildren table t piL children = true →
    ∀ p ∈ children, ∀ cfg' : SegConfig G t L,
      permToList t cfg'.pi = piL →
      (∀ s : Fin (2 * t), s.1 ∉ p.1 → ¬ cfg'.IsLong s) → False
  | [], _, _, hp, _, _, _ => by simp at hp
  | (c, nd) :: rest, hchk, p, hp, cfg', hpi', hM' => by
    simp only [checkProofChildren, Bool.and_eq_true] at hchk
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact eval_proof_node table piL c cfg' hpi' hM' nd hchk.1
    · exact eval_proof_children table piL rest hchk.2 p hp' cfg' hpi' hM'
end

-- Convenience top-level wrapper for each canonical permutation
lemma SegConfig.refute_by_tree {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (table : List FarkasCert) (piL : List ℕ) (node : ProofNode)
    (hpi : permToList t cfg.pi = piL)
    (hchk : checkProofNode table t piL (List.range (2 * t)) node = true) :
    False :=
  eval_proof_node table piL (List.range (2 * t)) cfg hpi
    (fun s hnot => False.elim (hnot (List.mem_range.mpr s.2))) node hchk

end SmithProof
namespace SmithProof

-- ============================================================================
-- Section 10: All 46 Canonical Permutation Certificate Trees & Final Assembly
-- ============================================================================

private def certTable_0 : List FarkasCert := [
]

private def proofTree_0 : ProofNode :=
  .splitComps [([0, 1], none), ([2, 3], none)]
  []
  []
  []

private lemma check_case_0 :
    checkProofNode certTable_0 2 [0, 1] (List.range 4) proofTree_0 = true := by
  decide

private def certTable_1 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (7, false)]), (1, [(0, false), (8, false), (2, true), (6, false), (4, false)]), (1, [(1, false), (5, true), (4, true), (3, true), (8, true)])]⟩
]

private def proofTree_1 : ProofNode :=
  .splitComps [([0, 1, 2], none), ([3, 4, 5], none)]
  [(0, 1, 0)]
  [(0, 4, 0, 1, [.swapPar 1 1]), (0, 5, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (1, 3, 0, 1, [.swapPar 0 0]), (1, 5, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 1 1]), (2, 3, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 1 1]), (2, 4, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0])]
  []

private lemma check_case_1 :
    checkProofNode certTable_1 3 [0, 1, 2] (List.range 6) proofTree_1 = true := by
  decide

private def certTable_2 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (4, false), (8, true), (2, true), (6, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (9, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (8, false), (5, false)]), (1, [(0, false), (10, false), (2, true), (7, false), (4, false), (5, false)]), (1, [(1, false), (6, true), (5, true), (4, true), (3, true), (10, true)])]⟩
]

private def proofTree_2 : ProofNode :=
  .splitComps [([0, 2, 4, 6], some (0, [])), ([1, 3, 5, 7], some (0, [.rotC 1, .swapCD, .rotC 1, .swapCD]))]
  [(0, 1, 1)]
  [(0, 1, 0, 1, []), (0, 3, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (0, 5, 0, 1, [.swapPar 1 1]), (0, 7, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD]), (1, 4, 0, 1, [.swapPar 0 0]), (1, 6, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 1 1]), (2, 3, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD]), (2, 5, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (2, 7, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 1 1]), (3, 4, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 1 1]), (3, 6, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (4, 5, 0, 1, [.swapCD]), (4, 7, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (5, 6, 0, 1, [.swapCD, .rotC 1, .swapCD, .rotC 1, .swapCD]), (6, 7, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 2, .swapCD])]
  [([0, 2, 4, 6], .splitComps [([0, 2], none), ([4, 6], none)]
    [(0, 2, 0)]
    [(0, 6, 0, 2, [.swapPar 2 2]), (2, 4, 0, 2, [.swapPar 0 0])]
    [])]

private lemma check_case_2 :
    checkProofNode certTable_2 4 [0, 1, 2, 3] (List.range 8) proofTree_2 = true := by
  decide

private def certTable_3 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (8, true), (5, false)]), (1, [(0, false), (10, false), (2, true), (7, false), (4, true), (9, false)]), (1, [(1, false), (6, true), (5, true), (4, true), (3, true), (10, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (3, true), (8, true), (7, true), (6, true)]), (1, [(1, false), (2, false), (9, false), (5, true), (4, true), (10, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (7, false), (3, true), (9, false)]), (1, [(2, false), (8, true), (4, false), (5, false), (6, false), (10, true)])]⟩
]

private def proofTree_3 : ProofNode :=
  .splitComps [([0, 1, 2, 3], none), ([4, 5, 6, 7], none)]
  [(0, 1, 0), (0, 2, 1), (1, 5, 2)]
  [(0, 5, 0, 1, [.swapCD, .swapPar 0 0]), (0, 6, 0, 2, [.swapPar 2 2]), (0, 7, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (1, 4, 0, 1, [.swapPar 0 0]), (1, 5, 1, 5, []), (1, 6, 0, 1, [.revC, .rotC 1, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (1, 7, 1, 5, [.revC, .rotC 1, .swapCD, .rotC 2, .swapCD]), (2, 4, 0, 2, [.swapPar 0 0]), (2, 5, 0, 1, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (2, 7, 0, 1, [.swapCD, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (3, 4, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 5, 1, 5, [.rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (3, 6, 0, 1, [.rotC 2, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (3, 7, 1, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  []

private lemma check_case_3 :
    checkProofNode certTable_3 4 [0, 1, 3, 2] (List.range 8) proofTree_3 = true := by
  decide

private def certTable_4 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (2, true), (8, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (7, true), (11, true), (10, true), (9, true), (3, true), (12, true)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (12, false)]), (1, [(0, false), (1, false), (9, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (3, false), (13, true), (14, false), (5, true), (11, false), (7, false), (8, false)]), (1, [(2, false), (10, false), (4, true), (13, true), (14, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (4, true), (3, true), (2, true), (15, false), (6, true), (12, false), (8, false)]), (1, [(1, false), (15, false), (7, false), (13, false), (9, false), (10, false), (11, false), (5, true), (14, true)])]⟩,
  ⟨(-2 : Int), [(2, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (13, false)]), (2, [(0, false), (1, false), (2, false), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (14, false), (4, true), (3, true), (9, true), (8, true), (12, true), (6, false), (15, true)]), (1, [(1, false), (14, false), (5, false), (11, true), (3, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (11, false), (6, false), (7, false), (8, false)])]⟩
]

private def proofTree_4 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 8), (1, 9), (2, 4), (2, 5), (2, 9), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]
  [(0, 1, 0)]
  [(0, 1, 0, 1, []), (0, 4, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD]), (0, 6, 0, 1, [.swapPar 1 1]), (0, 9, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD]), (1, 5, 0, 1, [.swapPar 0 0]), (1, 7, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 1 1]), (2, 3, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD]), (2, 6, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (2, 8, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 1 1]), (3, 4, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 7, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (3, 9, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 1 1]), (4, 5, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 1 1]), (4, 8, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (5, 6, 0, 1, [.swapCD]), (5, 9, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 4, .swapCD]), (6, 7, 0, 1, [.swapCD, .rotC 1, .swapCD, .rotC 1, .swapCD]), (7, 8, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 2, .swapCD]), (8, 9, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD])]
  [(0, 2, 1)]
  [(0, 7, 0, 2, [.swapPar 2 2]), (0, 8, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (1, 8, 0, 2, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2]), (1, 9, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (2, 5, 0, 2, [.swapPar 0 0]), (2, 9, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2]), (3, 5, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 2 2]), (3, 6, 0, 2, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (4, 6, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2]), (4, 7, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0])]
  [(0, 2, 3, 2, 3, 4)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 8, 0, 2, 3, [.swapPar 3 3]), (0, 3, 7, 0, 2, 3, [.swapPar 2 2]), (0, 7, 8, 0, 2, 3, [.swapPar 2 2, .swapPar 3 3]), (1, 3, 4, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD]), (1, 3, 9, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 3 3]), (1, 4, 8, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2]), (1, 8, 9, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2, .swapPar 3 3]), (2, 0, 4, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD]), (2, 0, 9, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2]), (2, 4, 5, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 3 3]), (2, 5, 9, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 3 3, .swapPar 2 2]), (3, 0, 1, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 0, 6, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 3 3]), (3, 1, 5, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 2 2]), (3, 5, 6, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 2 2, .swapPar 3 3]), (4, 1, 2, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD]), (4, 1, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 3 3]), (4, 2, 6, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2]), (4, 6, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2, .swapPar 3 3]), (5, 2, 3, 0, 2, 3, [.swapPar 0 0]), (5, 2, 8, 0, 2, 3, [.swapPar 0 0, .swapPar 3 3]), (5, 3, 7, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (5, 7, 8, 0, 2, 3, [.swapCD]), (6, 3, 4, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (6, 3, 9, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 3 3]), (6, 4, 8, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 2 2]), (6, 8, 9, 0, 2, 3, [.swapCD, .rotC 1, .swapCD, .rotC 1, .swapCD]), (7, 0, 4, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (7, 0, 9, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 2 2]), (7, 4, 5, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 3 3]), (7, 5, 9, 0, 2, 3, [.swapCD, .rotC 2, .swapCD, .rotC 2, .swapCD]), (8, 0, 1, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (8, 0, 6, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (8, 1, 5, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (8, 5, 6, 0, 2, 3, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (9, 1, 2, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (9, 1, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 3 3]), (9, 2, 6, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (9, 6, 7, 0, 2, 3, [.swapCD, .rotC 4, .swapCD, .rotC 4, .swapCD])]
  [(0, 2), (0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 8), (1, 9), (2, 4), (2, 5), (2, 9), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]
  [([0], none), ([1], none), ([2], none), ([3], none), ([4], none), ([5], none), ([6], none), ([7], none), ([8], none), ([9], none)]
  []

private lemma check_case_4 :
    checkProofNode certTable_4 5 [0, 1, 2, 3, 4] (List.range 10) proofTree_4 = true := by
  decide

private def certTable_5 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (4, false), (5, false), (9, true), (2, true), (7, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (9, false), (4, true), (11, false)]), (1, [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (10, true), (6, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (9, false), (5, true), (11, false)]), (1, [(0, false), (12, false), (2, true), (8, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (7, true), (6, true), (5, true), (4, true), (3, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (8, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (12, false), (4, true), (10, true), (9, true), (2, true), (7, true)]), (1, [(1, false), (2, false), (3, false), (11, false), (6, true), (5, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, true), (5, false), (6, false)]), (1, [(0, false), (1, false), (8, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (12, false), (5, true), (4, true), (3, true), (2, true), (7, true)]), (1, [(1, false), (2, false), (9, false), (4, true), (11, false), (6, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (4, true), (10, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (5, true), (12, true), (3, false), (11, false)]), (1, [(0, false), (8, false), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, true), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (5, true), (4, true), (11, false)]), (1, [(0, false), (1, false), (9, false), (4, true), (3, true), (12, false), (6, false)]), (1, [(0, false), (8, false), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (10, true), (9, true), (5, false)]), (1, [(3, false), (4, false), (8, true), (7, true), (6, true), (11, true), (12, true)])]⟩
]

private def proofTree_5 : ProofNode :=
  .splitComps [([0, 2, 5, 7], some (0, [])), ([1, 4, 6, 9], some (0, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])), ([3], none), ([8], none)]
  [(0, 1, 2), (0, 3, 3), (0, 4, 4), (2, 3, 5), (2, 4, 6), (2, 9, 7)]
  [(0, 1, 0, 1, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 6, 0, 1, [.swapPar 1 1]), (0, 8, 0, 3, [.swapPar 3 3]), (0, 9, 0, 4, [.swapCD, .swapPar 0 0]), (1, 2, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (1, 3, 0, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (1, 5, 0, 1, [.swapPar 0 0]), (1, 7, 0, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (1, 8, 0, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 6, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 8, 2, 3, [.swapPar 3 3]), (2, 9, 2, 9, []), (3, 4, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (3, 5, 0, 3, [.swapPar 0 0]), (3, 6, 0, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 7, 2, 3, [.swapCD, .swapPar 3 3]), (3, 9, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (4, 5, 0, 4, [.swapPar 0 0]), (4, 7, 2, 9, [.swapCD]), (4, 8, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (5, 6, 0, 1, [.swapCD]), (5, 8, 0, 3, [.swapCD]), (5, 9, 0, 4, [.swapCD]), (6, 7, 0, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (6, 8, 0, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (7, 8, 2, 3, [.swapCD]), (7, 9, 2, 4, [.swapCD]), (8, 9, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  [([0, 2, 5, 7], .splitComps [([0, 2], none), ([5, 7], none)]
    [(0, 2, 0), (2, 7, 1)]
    [(0, 7, 0, 2, [.swapCD, .swapPar 0 0]), (2, 5, 0, 2, [.swapPar 0 0]), (2, 7, 2, 7, [])]
    [])]

private lemma check_case_5 :
    checkProofNode certTable_5 5 [0, 1, 2, 4, 3] (List.range 10) proofTree_5 = true := by
  decide

private def certTable_6 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (9, false), (5, false), (6, false)]), (1, [(0, false), (12, false), (5, true), (4, true), (3, true), (2, true), (7, true)]), (1, [(1, false), (8, false), (4, false), (10, false), (11, false), (6, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (5, false), (10, false), (3, false), (8, true), (7, true)]), (1, [(1, false), (2, false), (11, false), (6, true), (9, true), (4, false), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (9, false), (6, false)]), (1, [(0, false), (12, false), (3, true), (10, true), (5, true), (8, true), (7, true)]), (1, [(1, false), (2, false), (11, false), (6, true), (5, true), (4, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (9, false), (6, false)]), (1, [(0, false), (12, false), (2, true), (8, false), (5, false), (10, false), (11, false)]), (1, [(1, false), (7, true), (6, true), (5, true), (4, true), (3, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (8, false), (4, false), (10, false), (11, false)]), (1, [(2, false), (3, false), (9, false), (5, false), (6, false), (7, false), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (7, false), (8, false), (9, false), (12, true), (2, false), (11, false)]), (1, [(1, false), (12, false), (10, false), (3, false), (4, false), (5, false), (6, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (10, true), (3, false), (4, false), (5, false)]), (1, [(2, false), (9, true), (8, true), (7, true), (6, true), (11, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, true), (3, true), (8, true), (12, true), (5, false)]), (1, [(2, false), (9, false), (4, false), (12, false), (7, true), (6, true), (11, true)])]⟩
]

private def proofTree_6 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4], none), ([5, 6, 7, 8, 9], none)]
  [(0, 1, 3), (0, 2, 2), (0, 3, 1), (0, 4, 0), (1, 6, 4), (1, 8, 5), (1, 9, 6), (4, 6, 7)]
  [(0, 6, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (0, 7, 0, 3, [.swapPar 3 2]), (0, 8, 0, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (0, 9, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 5, 0, 1, [.swapPar 0 0]), (1, 6, 1, 6, []), (1, 7, 0, 2, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (2, 5, 0, 2, [.swapPar 0 0]), (2, 6, 1, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (2, 7, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (2, 8, 1, 9, [.swapCD, .rotC 2, .swapCD, .rotC 3, .swapCD]), (2, 9, 1, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (3, 5, 0, 3, [.swapPar 0 0]), (3, 6, 0, 4, [.swapCD, .rotC 2, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 8, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 9, 0, 2, [.swapCD, .rotC 2, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 5, 0, 4, [.swapPar 0 0]), (4, 6, 4, 6, []), (4, 7, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (4, 8, 1, 6, [.swapCD, .rotC 2, .swapCD, .rotC 3, .swapCD]), (4, 9, 1, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  []

private lemma check_case_6 :
    checkProofNode certTable_6 5 [0, 1, 3, 4, 2] (List.range 10) proofTree_6 = true := by
  decide

private def certTable_7 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (7, false), (2, true), (10, false), (4, false), (5, false)]), (1, [(1, false), (9, true), (8, true), (3, false), (11, false), (6, false), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (8, false), (9, false), (2, false), (3, false), (11, false)]), (1, [(1, false), (10, false), (4, false), (5, false), (6, false), (7, false), (12, true)])]⟩
]

private def proofTree_7 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4], none), ([5, 6, 7, 8, 9], none)]
  [(0, 5, 0), (0, 6, 1)]
  [(0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 7, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 2, .swapCD]), (0, 8, 0, 5, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (0, 9, 0, 5, [.swapCD, .revC]), (1, 5, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (1, 6, 0, 5, [.swapCD, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (1, 7, 0, 5, [.swapCD, .revC, .rotC 2, .swapCD, .rotC 1, .swapCD]), (1, 8, 0, 5, [.rotC 1, .swapCD, .rotC 3, .swapCD]), (1, 9, 0, 6, [.swapCD, .revC]), (2, 5, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .rotC 2, .swapCD]), (2, 6, 0, 5, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (2, 7, 0, 6, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (2, 8, 0, 5, [.revC, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (2, 9, 0, 5, [.swapCD, .rotC 4, .swapCD, .revC, .rotC 2, .swapCD]), (3, 5, 0, 6, [.revC, .swapCD]), (3, 6, 0, 5, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 7, 0, 5, [.swapCD, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (3, 8, 0, 5, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 9, 0, 5, [.rotC 3, .swapCD, .rotC 4, .swapCD]), (4, 5, 0, 5, [.revC, .swapCD]), (4, 6, 0, 5, [.swapCD, .revC, .rotC 3, .swapCD, .rotC 4, .swapCD]), (4, 7, 0, 5, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 8, 0, 6, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 9, 0, 5, [.revC, .swapCD, .revC, .swapCD])]
  []

private lemma check_case_7 :
    checkProofNode certTable_7 5 [0, 2, 4, 1, 3] (List.range 10) proofTree_7 = true := by
  decide

private def certTable_8 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(1, false), (8, true), (7, true), (12, true), (11, true), (4, true), (3, true), (14, true)]), (1, [(0, false), (14, false), (2, true), (9, false), (10, false), (5, false), (6, false), (13, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (15, true), (16, false), (5, true), (12, false), (7, false), (8, false), (9, false)]), (1, [(4, false), (11, true), (10, true), (9, true), (14, true), (13, true), (6, true), (16, true), (15, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (17, false), (6, true), (13, false), (8, false), (9, false)]), (1, [(1, false), (17, false), (7, false), (14, false), (15, false), (10, false), (11, false), (12, false), (5, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, false), (9, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (16, false), (4, true), (3, true), (10, true), (9, true), (8, true), (13, true), (6, false), (17, true)]), (1, [(1, false), (16, false), (5, false), (12, true), (3, true), (10, true), (9, true), (8, true), (7, true), (17, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, false), (7, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (10, true), (3, false), (14, true)])]⟩
]

private def proofTree_8 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 4), (0, 8), (0, 9), (0, 10), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10), (1, 11), (2, 4), (2, 5), (2, 6), (2, 10), (2, 11), (3, 5), (3, 6), (3, 7), (3, 11), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (6, 10), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11), (9, 11)]
  [(0, 1, 0)]
  [(0, 1, 0, 1, []), (0, 5, 0, 1, [.rotC 5, .swapCD, .rotC 5, .swapCD]), (0, 7, 0, 1, [.swapPar 1 1]), (0, 11, 0, 1, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 1 1]), (2, 3, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD]), (2, 7, 0, 1, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (2, 9, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 1 1]), (3, 4, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 8, 0, 1, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (3, 10, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 1 1]), (4, 5, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD]), (4, 9, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 11, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 1 1]), (5, 6, 0, 1, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 1 1]), (5, 10, 0, 1, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (6, 7, 0, 1, [.swapCD]), (6, 11, 0, 1, [.swapCD, .rotC 5, .swapCD, .rotC 5, .swapCD]), (7, 8, 0, 1, [.swapCD, .rotC 1, .swapCD, .rotC 1, .swapCD]), (8, 9, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 2, .swapCD]), (9, 10, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (10, 11, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 4, .swapCD])]
  [(0, 2, 1), (0, 3, 1)]
  [(0, 8, 0, 2, [.swapPar 2 2]), (0, 9, 0, 3, [.swapPar 3 3]), (0, 10, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (1, 9, 0, 2, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2]), (1, 10, 0, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 3 3]), (1, 11, 0, 2, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 0 0]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 10, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2]), (2, 11, 0, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 3 3]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 0, 2, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (3, 11, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 2 2]), (4, 6, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2]), (4, 7, 0, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (4, 8, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (5, 7, 0, 2, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 2 2]), (5, 8, 0, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (5, 9, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0])]
  [(0, 2, 3, 2, 3, 4)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 9, 0, 2, 3, [.swapPar 3 3]), (0, 3, 4, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 3, 8, 0, 2, 3, [.swapPar 2 2]), (0, 3, 10, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (0, 4, 9, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (0, 8, 9, 0, 2, 3, [.swapPar 2 2, .swapPar 3 3]), (0, 9, 10, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3, .swapPar 2 2]), (1, 3, 4, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD]), (1, 3, 10, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 3 3]), (1, 4, 5, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (1, 4, 9, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2]), (1, 4, 11, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (1, 5, 10, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 3 3]), (1, 9, 10, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 2 2, .swapPar 3 3]), (1, 10, 11, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 3 3, .swapPar 2 2]), (2, 0, 5, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 0, 11, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (2, 4, 5, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD]), (2, 4, 11, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 3 3]), (2, 5, 6, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (2, 5, 10, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2]), (2, 6, 11, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2, .swapPar 3 3]), (2, 10, 11, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2, .swapPar 3 3]), (3, 0, 1, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (3, 0, 5, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 0, 7, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 2 2]), (3, 0, 11, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 2 2]), (3, 1, 6, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 3 3]), (3, 5, 6, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 3 3]), (3, 6, 7, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 3 3, .swapPar 2 2]), (3, 6, 11, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 3 3, .swapPar 2 2]), (4, 0, 1, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD]), (4, 0, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 3 3]), (4, 1, 2, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD]), (4, 1, 6, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2]), (4, 1, 8, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 2 2]), (4, 2, 7, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 3 3]), (4, 6, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2, .swapPar 3 3]), (4, 7, 8, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 3 3, .swapPar 2 2]), (5, 1, 2, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD]), (5, 1, 8, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 3 3]), (5, 2, 3, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD]), (5, 2, 7, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 2 2]), (5, 2, 9, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 2 2]), (5, 3, 8, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 3 3]), (5, 7, 8, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 2 2, .swapPar 3 3]), (5, 8, 9, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 3 3, .swapPar 2 2]), (6, 2, 3, 0, 2, 3, [.swapPar 0 0]), (6, 2, 9, 0, 2, 3, [.swapPar 0 0, .swapPar 3 3]), (6, 3, 4, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (6, 3, 8, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (6, 3, 10, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 2 2]), (6, 4, 9, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (6, 8, 9, 0, 2, 3, [.swapCD]), (6, 9, 10, 0, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 3, 4, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0]), (7, 3, 10, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 3 3]), (7, 4, 5, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (7, 4, 9, 0, 2, 3, [.rotC 1, .swapCD, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 2 2]), (7, 4, 11, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (7, 5, 10, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 3 3]), (7, 9, 10, 0, 2, 3, [.swapCD, .rotC 1, .swapCD, .rotC 1, .swapCD]), (7, 10, 11, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 0, 5, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (8, 0, 11, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (8, 4, 5, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (8, 4, 11, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 3 3]), (8, 5, 6, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (8, 5, 10, 0, 2, 3, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 2 2]), (8, 6, 11, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (8, 10, 11, 0, 2, 3, [.swapCD, .rotC 2, .swapCD, .rotC 2, .swapCD]), (9, 0, 1, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (9, 0, 5, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (9, 0, 7, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 2 2]), (9, 0, 11, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (9, 1, 6, 0, 2, 3, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0, .swapPar 3 3]), (9, 5, 6, 0, 2, 3, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (9, 6, 7, 0, 2, 3, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (9, 6, 11, 0, 2, 3, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (10, 0, 1, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (10, 0, 7, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 3 3]), (10, 1, 2, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (10, 1, 6, 0, 2, 3, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (10, 1, 8, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 2 2]), (10, 2, 7, 0, 2, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0, .swapPar 3 3]), (10, 6, 7, 0, 2, 3, [.swapCD, .rotC 4, .swapCD, .rotC 4, .swapCD]), (10, 7, 8, 0, 2, 3, [.swapCD, .revC, .rotC 1, .swapCD, .revC, .rotC 1, .swapCD]), (11, 1, 2, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 0 0]), (11, 1, 8, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (11, 2, 3, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 0 0]), (11, 2, 7, 0, 2, 3, [.rotC 5, .swapCD, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 2 2]), (11, 2, 9, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 0 0, .swapPar 2 2]), (11, 3, 8, 0, 2, 3, [.revC, .swapCD, .revC, .swapCD, .swapPar 0 0, .swapPar 3 3]), (11, 7, 8, 0, 2, 3, [.swapCD, .rotC 5, .swapCD, .rotC 5, .swapCD]), (11, 8, 9, 0, 2, 3, [.swapCD, .revC, .swapCD, .revC, .swapCD])]
  [(0, 3), (0, 9), (1, 4), (1, 10), (2, 5), (2, 11), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (8, 11)]
  [([0, 2, 4, 6, 8, 10], some (0, [])), ([1, 3, 5, 7, 9, 11], some (0, [.rotC 1, .swapCD, .rotC 1, .swapCD]))]
  [([0, 2, 4, 6, 8, 10], .splitComps [([0, 2, 4], none), ([6, 8, 10], none)]
    [(0, 2, 5)]
    [(0, 8, 0, 2, [.swapPar 2 2]), (0, 10, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 10, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 2 2]), (4, 6, 0, 2, [.rotC 4, .swapCD, .rotC 4, .swapCD, .swapPar 2 2]), (4, 8, 0, 2, [.rotC 2, .swapCD, .rotC 2, .swapCD, .swapPar 0 0])]
    [])]

private lemma check_case_8 :
    checkProofNode certTable_8 6 [0, 1, 2, 3, 4, 5] (List.range 12) proofTree_8 = true := by
  decide

private def certTable_9 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (2, true), (9, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (13, true), (12, true), (11, true), (10, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (6, false), (12, false), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (11, false), (7, false), (13, true), (5, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, false), (5, true), (12, true), (7, false)]), (1, [(4, false), (13, false), (8, false), (9, false), (10, false), (11, false), (6, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, false), (6, true), (5, true), (13, false)]), (1, [(4, false), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (14, true), (4, false), (12, true), (6, false)]), (1, [(2, false), (3, false), (14, false), (11, false), (5, true), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (5, true), (4, true), (14, false), (13, false)]), (1, [(2, false), (3, false), (14, false), (12, true), (11, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (15, true), (16, false), (5, true), (12, false), (7, true), (14, false), (9, false)]), (1, [(2, false), (11, false), (4, true), (15, true), (16, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (17, false), (6, true), (13, false), (8, true), (15, false)]), (1, [(1, false), (17, false), (7, false), (14, true), (9, false), (10, false), (11, false), (12, false), (5, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, true), (9, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (16, false), (4, true), (3, true), (10, true), (15, true), (8, false), (13, true), (6, false), (17, true)]), (1, [(1, false), (16, false), (5, false), (12, true), (3, true), (10, true), (9, true), (8, true), (7, true), (17, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false)])]⟩,
  ⟨(-2 : Int), [(1, [(4, false), (15, true), (16, false), (12, false), (13, false), (14, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false)]), (1, [(2, false), (3, false), (11, false), (16, true), (15, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (4, true), (3, true), (2, true), (17, false), (13, false), (7, true), (15, false)]), (1, [(1, false), (17, false), (12, true), (11, true), (10, true), (9, true), (8, true), (14, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (17, false), (12, true), (4, true), (3, true), (2, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (16, false), (5, true), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (17, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (15, true), (16, false), (2, true), (10, false), (4, false), (12, false), (7, true), (14, false)]), (1, [(5, false), (6, false), (13, true), (8, false), (9, false), (10, false), (11, false)]), (1, [(1, false), (9, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, true), (6, false), (17, false), (2, true), (11, false), (4, false), (13, false), (8, true), (15, false)]), (1, [(1, false), (10, true), (9, true), (14, false), (7, true), (17, false), (3, false), (12, false), (5, false), (16, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, true), (9, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (12, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (16, true), (6, true), (17, false), (2, true), (11, false), (4, false), (13, false), (8, true), (15, false)]), (1, [(1, false), (10, true), (15, true), (8, false), (13, true), (4, true), (3, true), (17, true), (6, false), (16, false)]), (1, [(5, false), (6, false), (7, false), (14, true), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (15, true), (16, false), (6, true), (13, true), (8, false)]), (1, [(0, false), (10, false), (3, false), (12, false), (7, true), (16, true), (15, false), (5, false), (14, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (16, false), (6, false), (7, false), (17, true), (3, false), (4, false), (13, false), (9, false)]), (1, [(0, false), (11, false), (4, false), (5, false), (16, true), (2, false), (17, false), (8, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (17, false), (8, false), (13, true), (4, true), (3, true), (16, false), (6, false), (15, false)]), (1, [(0, false), (11, false), (4, false), (5, false), (16, true), (2, true), (17, false), (7, true), (14, true), (9, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (15, true), (16, false), (7, true), (6, true), (14, false)]), (1, [(0, false), (10, false), (3, false), (12, false), (6, true), (5, true), (15, true), (16, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (5, true), (4, true), (3, true), (17, false), (8, true), (7, true), (15, false)]), (1, [(2, false), (17, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (6, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (4, false), (5, false), (16, true), (2, true), (17, false), (8, true), (7, true), (15, false)]), (1, [(2, false), (16, false), (6, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (17, true)]), (1, [(1, false), (2, false), (3, false), (12, false), (13, false), (14, false), (15, false), (10, false)])]⟩,
  ⟨(-4 : Int), [(2, [(0, false), (9, false), (10, false), (4, false), (15, true), (16, false), (12, false), (13, false), (14, false)]), (1, [(5, false), (13, true), (7, false), (8, false), (9, false), (10, false), (11, false), (16, true), (15, false)]), (1, [(3, false), (11, false), (16, true), (15, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (6, true), (14, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (11, false), (12, false), (13, false), (14, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (4, false), (12, false), (17, true), (2, true), (16, false), (6, false), (14, true), (8, false)]), (1, [(1, false), (16, false), (5, true), (11, true), (3, true), (17, false), (13, false), (7, true), (15, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (11, false), (5, false), (16, true), (2, true), (17, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (17, false), (12, true), (4, true), (3, true), (16, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (15, true), (16, false), (13, true), (12, true), (7, false)]), (1, [(3, false), (11, false), (6, true), (5, true), (15, true), (16, false), (14, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (2, false), (10, false), (11, false), (12, false), (13, false), (14, false)]), (1, [(1, false), (2, false), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (6, false), (13, true), (12, true), (11, true), (3, true), (17, false), (15, false)]), (1, [(2, false), (17, false), (14, true), (7, false), (8, false), (9, false), (10, false), (4, false), (5, false), (16, true)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (10, false), (4, false), (5, false), (16, true), (2, true), (17, false), (14, true), (7, false), (8, false)]), (1, [(0, false), (10, false), (11, false), (12, false), (13, false), (6, true), (16, true), (2, true), (17, false), (15, false)]), (2, [(1, false), (2, false), (3, false), (11, false), (12, false), (13, false), (14, false), (15, false), (9, false)]), (1, [(2, false), (16, false), (5, true), (11, true), (10, true), (9, true), (8, true), (13, false), (14, false), (17, true)]), (1, [(2, false), (16, false), (6, false), (7, false), (12, true), (4, true), (10, true), (9, true), (15, true), (17, true)])]⟩
]

private def proofTree_9 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 8), (0, 9), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10), (1, 11), (2, 5), (2, 6), (2, 11), (3, 6), (3, 7), (4, 7), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (7, 11), (8, 11)]
  [(0, 1, 0), (0, 4, 1), (0, 5, 2), (3, 4, 3), (3, 5, 4), (3, 9, 5), (3, 11, 6)]
  [(0, 1, 0, 1, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 7, 0, 1, [.swapPar 1 1]), (0, 10, 0, 4, [.swapPar 4 4]), (0, 11, 0, 5, [.swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 3, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 4, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 7, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 9, 0, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 10, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 4 4]), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 8, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 9, 3, 9, []), (3, 10, 3, 4, [.swapPar 4 4]), (3, 11, 3, 11, []), (4, 5, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (4, 6, 0, 4, [.swapPar 0 0]), (4, 8, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 9, 3, 4, [.swapCD, .swapPar 4 4]), (4, 11, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 4 4]), (5, 6, 0, 5, [.swapPar 0 0]), (5, 9, 3, 11, [.swapCD]), (5, 10, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 4 4]), (5, 11, 3, 9, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (6, 7, 0, 1, [.swapCD]), (6, 10, 0, 4, [.swapCD]), (6, 11, 0, 5, [.swapCD]), (7, 8, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (8, 9, 0, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (8, 10, 0, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 10, 3, 4, [.swapCD]), (9, 11, 3, 5, [.swapCD]), (10, 11, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  [(0, 2, 7), (0, 3, 7), (1, 3, 7), (1, 4, 7)]
  [(0, 8, 0, 2, [.swapPar 2 2]), (0, 9, 0, 3, [.swapCD, .swapPar 0 0]), (1, 9, 1, 3, [.swapCD, .swapPar 1 1]), (1, 10, 1, 4, [.swapPar 4 4]), (1, 11, 1, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 11, 0, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 1, 3, [.swapPar 1 1]), (4, 7, 1, 4, [.swapPar 1 1]), (5, 7, 1, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (5, 8, 0, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0])]
  [(0, 2, 3, 8, 9, 10), (0, 3, 9, 11, 12, 13), (1, 3, 4, 17, 18, 19), (1, 3, 5, 20, 21, 22), (1, 3, 9, 23, 24, 25), (1, 3, 11, 26, 27, 28), (3, 0, 1, 14, 15, 16)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 9, 0, 2, 3, [.swapCD, .swapPar 0 0, .swapPar 2 2]), (0, 3, 8, 0, 2, 3, [.swapPar 2 2]), (0, 3, 9, 0, 3, 9, []), (0, 8, 9, 0, 2, 3, [.swapCD, .swapPar 0 0]), (1, 3, 4, 1, 3, 4, []), (1, 3, 5, 1, 3, 5, []), (1, 3, 9, 1, 3, 9, []), (1, 3, 10, 1, 3, 4, [.swapPar 4 4]), (1, 3, 11, 1, 3, 11, []), (1, 4, 5, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (1, 4, 9, 1, 3, 4, [.swapCD, .swapPar 1 1, .swapPar 4 4]), (1, 4, 11, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 4 4]), (1, 5, 9, 1, 3, 11, [.swapCD, .swapPar 1 1]), (1, 5, 10, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 4 4]), (1, 5, 11, 1, 3, 9, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (1, 9, 10, 1, 3, 4, [.swapCD, .swapPar 1 1]), (1, 9, 11, 1, 3, 5, [.swapCD, .swapPar 1 1]), (1, 10, 11, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 0, 5, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 0, 11, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (2, 5, 6, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (2, 5, 11, 0, 3, 9, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 6, 11, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 0, 1, 3, 0, 1, []), (3, 0, 7, 3, 0, 1, [.swapPar 1 1]), (3, 1, 6, 3, 0, 1, [.swapPar 0 0]), (3, 6, 7, 3, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (5, 1, 2, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (5, 1, 8, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (5, 2, 7, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (5, 7, 8, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 0 0]), (6, 2, 3, 0, 2, 3, [.swapPar 0 0]), (6, 2, 9, 0, 2, 3, [.swapCD, .swapPar 2 2]), (6, 3, 8, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (6, 3, 9, 0, 3, 9, [.swapPar 0 0]), (6, 8, 9, 0, 2, 3, [.swapCD]), (7, 3, 4, 1, 3, 4, [.swapPar 1 1]), (7, 3, 5, 1, 3, 5, [.swapPar 1 1]), (7, 3, 9, 1, 3, 9, [.swapPar 1 1]), (7, 3, 10, 1, 3, 4, [.swapPar 1 1, .swapPar 4 4]), (7, 3, 11, 1, 3, 11, [.swapPar 1 1]), (7, 4, 5, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (7, 4, 9, 1, 3, 4, [.swapCD, .swapPar 4 4]), (7, 4, 11, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 4 4]), (7, 5, 9, 1, 3, 11, [.swapCD]), (7, 5, 10, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 4 4]), (7, 5, 11, 1, 3, 9, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (7, 9, 10, 1, 3, 4, [.swapCD]), (7, 9, 11, 1, 3, 5, [.swapCD]), (7, 10, 11, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (8, 0, 5, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (8, 0, 11, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (8, 5, 6, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (8, 5, 11, 0, 3, 9, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (8, 6, 11, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 0, 1, 3, 0, 1, [.swapCD, .swapPar 0 0, .swapPar 1 1]), (9, 0, 7, 3, 0, 1, [.swapCD, .swapPar 0 0]), (9, 1, 6, 3, 0, 1, [.swapCD, .swapPar 1 1]), (9, 6, 7, 3, 0, 1, [.swapCD]), (11, 1, 2, 3, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 0 0]), (11, 1, 8, 3, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (11, 2, 7, 3, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (11, 7, 8, 3, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  [(0, 2), (0, 3), (0, 8), (0, 9), (1, 3), (1, 4), (1, 5), (1, 9), (1, 10), (1, 11), (2, 5), (2, 6), (2, 11), (3, 6), (3, 7), (4, 7), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (7, 11), (8, 11)]
  [([0], none), ([1], none), ([2], none), ([3], none), ([4], none), ([5], none), ([6], none), ([7], none), ([8], none), ([9], none), ([10], none), ([11], none)]
  []

private lemma check_case_9 :
    checkProofNode certTable_9 6 [0, 1, 2, 3, 5, 4] (List.range 12) proofTree_9 = true := by
  decide

private def certTable_10 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (8, false), (3, true), (10, true), (5, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false)]), (1, [(0, false), (14, false), (10, false), (11, false), (12, false), (3, true), (8, true), (7, true)]), (1, [(1, false), (8, false), (3, false), (13, false), (6, true), (5, true), (10, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (4, false), (12, true), (6, true), (10, true), (2, true), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (10, false), (4, true), (12, true), (6, false)]), (1, [(1, false), (9, false), (14, true), (3, false), (4, false), (11, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, false), (7, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (10, false), (6, false), (12, false), (13, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (6, false), (12, false), (4, false), (10, true), (2, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (13, false), (7, true), (11, true), (5, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (9, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (2, false), (10, false), (5, false), (12, false), (13, false), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (11, true), (5, true), (4, true), (3, true), (8, true), (7, true)]), (1, [(1, false), (2, false), (9, false), (10, false), (6, false), (13, true), (12, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (12, true), (11, true), (5, true), (9, true), (2, true), (7, true)]), (1, [(1, false), (8, false), (3, false), (4, false), (10, false), (6, false), (13, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (5, true), (11, false), (12, false), (13, false)]), (1, [(0, false), (1, false), (10, false), (4, true), (3, true), (14, false), (6, false), (7, false)]), (1, [(0, false), (9, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (6, true), (5, true), (4, true), (13, false)]), (1, [(3, false), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (9, false), (10, false), (11, false), (14, true), (3, false), (13, false)]), (1, [(1, false), (2, false), (14, false), (12, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (12, true), (4, false), (10, false), (6, false)]), (1, [(3, false), (11, true), (5, true), (9, true), (8, true), (7, true), (13, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, false), (5, true), (11, false), (7, false)]), (1, [(0, false), (1, false), (10, false), (4, true), (14, false), (6, false), (12, false), (13, false)]), (1, [(0, false), (9, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (5, true), (4, true), (14, false), (7, false)]), (1, [(3, false), (14, false), (6, true), (11, true), (10, true), (9, true), (8, true), (13, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (2, false), (12, true), (14, true), (4, false), (5, false), (6, false)]), (1, [(1, false), (9, false), (10, false), (11, false), (14, true), (3, true), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (5, true), (14, false), (7, false)]), (1, [(0, false), (1, false), (10, false), (4, false), (14, false), (6, true), (12, false), (13, false)]), (1, [(0, false), (9, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (2, false), (12, true), (4, true), (10, true), (14, true), (6, false)]), (1, [(1, false), (9, false), (14, true), (5, true), (11, true), (3, true), (13, false), (7, false)])]⟩
]

private def proofTree_10 : ProofNode :=
  .splitComps [([0, 2, 3, 6, 8], some (0, [])), ([1, 5, 7, 10, 11], some (0, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])), ([4], none), ([9], none)]
  [(0, 1, 4), (0, 4, 5), (0, 5, 6), (0, 10, 7), (0, 11, 8), (2, 4, 9), (2, 5, 10), (2, 10, 11), (2, 11, 12), (3, 4, 13), (3, 5, 14), (3, 10, 15), (4, 5, 16), (5, 8, 17)]
  [(0, 1, 0, 1, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 7, 0, 1, [.swapPar 1 1]), (0, 9, 0, 4, [.swapPar 4 3]), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (1, 2, 0, 11, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 3, 0, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 4, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 4 3]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 9, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 4, 2, 4, []), (2, 5, 2, 5, []), (2, 7, 0, 11, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 9, 2, 4, [.swapPar 4 3]), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 7, 0, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (3, 9, 3, 4, [.swapPar 4 3]), (3, 10, 3, 10, []), (3, 11, 2, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (4, 5, 4, 5, []), (4, 6, 0, 4, [.swapPar 0 0]), (4, 7, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 3]), (4, 8, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 3]), (4, 10, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 3]), (4, 11, 2, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 3]), (5, 6, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 4, 5, [.swapPar 4 3]), (6, 7, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (6, 9, 0, 4, [.swapPar 0 0, .swapPar 4 3]), (6, 10, 0, 10, [.swapPar 0 0]), (6, 11, 0, 11, [.swapPar 0 0]), (7, 8, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (7, 9, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 9, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 10, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 11, 2, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 10, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 11, 2, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [([0, 2, 3, 6, 8], .baseShort [(3, 0)] [(3, 3, [])]
    (.splitComps [([0, 2], none), ([6, 8], none)]
      [(0, 2, 2), (0, 8, 1), (2, 8, 3)]
      [(0, 8, 0, 8, []), (2, 6, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, [])]
      []))]

private lemma check_case_10 :
    checkProofNode certTable_10 6 [0, 1, 2, 4, 5, 3] (List.range 12) proofTree_10 = true := by
  decide

private def certTable_11 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (2, true), (9, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (13, true), (12, true), (11, true), (10, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, true), (7, false)]), (1, [(0, false), (1, false), (9, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (4, true), (12, true), (6, false), (10, true), (2, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (13, false), (7, true), (6, true), (5, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (6, true), (5, true), (4, true), (13, false)]), (1, [(3, false), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (14, true), (3, false), (12, true), (11, true), (6, false)]), (1, [(2, false), (14, false), (10, false), (5, true), (4, true), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(3, false), (15, true), (16, false), (11, false), (12, false), (13, false), (14, false), (8, false), (9, false)]), (1, [(2, false), (10, false), (16, true), (15, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (17, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (4, true), (10, true), (2, true), (17, false), (12, false), (13, false), (6, true), (15, false)]), (1, [(0, false), (16, false), (4, true), (10, true), (2, true), (17, false), (12, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (17, false), (11, true), (10, true), (9, true), (8, true), (13, false), (14, false), (5, true), (16, true)]), (2, [(1, false), (17, false), (11, true), (3, true), (9, true), (8, true), (7, true), (6, true), (5, true), (16, true)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (17, false), (11, true), (3, true), (2, true), (16, false), (5, false), (14, true), (13, true), (8, false)]), (1, [(0, false), (17, false), (11, true), (10, true), (2, true), (16, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (17, false), (11, true), (10, true), (2, true), (16, false), (5, false), (14, true), (7, false), (8, false)]), (1, [(1, false), (16, false), (4, true), (10, true), (9, true), (15, true), (14, true), (13, true), (12, true), (17, true)]), (2, [(1, false), (16, false), (4, true), (3, true), (9, true), (15, true), (6, false), (7, false), (12, true), (17, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, false), (12, false), (5, true), (14, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (15, true), (4, false), (5, false), (6, false), (7, false), (11, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (8, false), (14, true), (5, false), (6, false), (16, true), (15, false)]), (1, [(3, false), (4, false), (13, true), (12, true), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (14, true), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (17, false), (8, false), (13, false), (6, true), (15, false)]), (1, [(0, false), (1, false), (11, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false), (12, true), (2, true), (10, true)]), (1, [(1, false), (2, false), (12, false), (9, false), (15, true), (6, false), (7, false), (17, true), (4, true), (16, false)]), (1, [(3, false), (4, false), (5, false), (14, true), (13, true), (9, false), (10, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (14, true), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (11, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (16, true), (5, false), (6, false), (13, true), (8, true), (17, true), (3, true), (2, true), (10, true)]), (1, [(1, false), (2, false), (12, false), (9, false), (15, true), (6, false), (7, false), (17, true), (4, false), (16, false)])]⟩
]

private def proofTree_11 : ProofNode :=
  .cherryPrune [(0, 2), (0, 8), (1, 5), (1, 11), (2, 4), (2, 6), (2, 9), (3, 5), (3, 8), (4, 11), (5, 7), (5, 10), (6, 8), (7, 11), (8, 10), (9, 11)]
  [(0, 1, 0), (0, 3, 1), (0, 5, 2), (2, 5, 3), (2, 8, 4)]
  [(0, 1, 0, 1, []), (0, 3, 0, 3, []), (0, 4, 0, 3, [.swapCD, .swapPar 0 0, .swapPar 3 4]), (0, 5, 0, 5, []), (0, 7, 0, 1, [.swapPar 1 1]), (0, 9, 0, 3, [.swapCD, .swapPar 0 0]), (0, 10, 0, 3, [.swapPar 3 4]), (0, 11, 0, 5, [.swapCD, .swapPar 0 0]), (1, 2, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (1, 3, 0, 3, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 3 4, .swapPar 0 0]), (1, 4, 0, 3, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 9, 0, 3, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (1, 10, 0, 3, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 3 4]), (2, 3, 0, 5, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (2, 5, 2, 5, []), (2, 7, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 8, 2, 8, []), (2, 10, 0, 5, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (2, 11, 2, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 4, 0, 1, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 0, 3, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 9, 0, 1, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 1 1]), (3, 11, 0, 5, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 5, 0, 5, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (4, 6, 0, 3, [.swapCD, .swapPar 3 4]), (4, 7, 0, 3, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 3 4]), (4, 8, 0, 5, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (4, 10, 0, 1, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (5, 6, 0, 5, [.swapPar 0 0]), (5, 8, 2, 8, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (5, 9, 0, 5, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (5, 11, 2, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (6, 7, 0, 1, [.swapCD]), (6, 9, 0, 3, [.swapCD]), (6, 10, 0, 3, [.swapPar 0 0, .swapPar 3 4]), (6, 11, 0, 5, [.swapCD]), (7, 8, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (7, 9, 0, 3, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 3 4, .swapPar 0 0]), (7, 10, 0, 3, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (8, 9, 0, 5, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (8, 11, 2, 5, [.swapCD]), (9, 10, 0, 1, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (10, 11, 0, 5, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD])]
  [(0, 2, 5)]
  [(0, 8, 0, 2, [.swapCD, .swapPar 0 0]), (1, 11, 0, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 9, 0, 2, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 8, 0, 2, [.swapCD, .revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 11, 0, 2, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (5, 7, 0, 2, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (5, 10, 0, 2, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0])]
  [(0, 2, 8, 6, 7, 8), (2, 0, 4, 9, 10, 11)]
  [(0, 2, 8, 0, 2, 8, []), (1, 5, 11, 0, 2, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 0, 4, 2, 0, 4, []), (2, 0, 9, 2, 0, 4, [.swapPar 4 3]), (2, 4, 6, 2, 0, 4, [.swapPar 0 0]), (2, 6, 9, 2, 0, 4, [.swapPar 0 0, .swapPar 4 3]), (3, 5, 8, 0, 2, 8, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (4, 2, 11, 0, 2, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (5, 1, 3, 2, 0, 4, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (5, 1, 10, 2, 0, 4, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (5, 3, 7, 2, 0, 4, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 4 3]), (5, 7, 10, 2, 0, 4, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 4 3, .swapPar 0 0]), (6, 2, 8, 0, 2, 8, [.swapPar 0 0]), (7, 5, 11, 0, 2, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (8, 0, 3, 2, 0, 4, [.swapCD, .swapPar 0 0, .swapPar 4 3]), (8, 0, 10, 2, 0, 4, [.swapCD, .swapPar 0 0]), (8, 3, 6, 2, 0, 4, [.swapCD, .swapPar 4 3]), (8, 6, 10, 2, 0, 4, [.swapCD]), (9, 2, 11, 0, 2, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (10, 5, 8, 0, 2, 8, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (11, 1, 4, 2, 0, 4, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 4 3, .swapPar 0 0]), (11, 1, 9, 2, 0, 4, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 4 3]), (11, 4, 7, 2, 0, 4, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (11, 7, 9, 2, 0, 4, [.swapCD, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD])]
  [(0, 2), (0, 8), (1, 5), (1, 11), (2, 4), (2, 6), (2, 9), (3, 5), (3, 8), (4, 11), (5, 7), (5, 10), (6, 8), (7, 11), (8, 10), (9, 11)]
  [([0], none), ([1], none), ([2], none), ([3], none), ([4], none), ([5], none), ([6], none), ([7], none), ([8], none), ([9], none), ([10], none), ([11], none)]
  []

private lemma check_case_11 :
    checkProofNode certTable_11 6 [0, 1, 2, 5, 4, 3] (List.range 12) proofTree_11 = true := by
  decide

private def certTable_12 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (5, false), (6, false), (11, true), (3, false), (9, true), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, false), (11, false), (5, true), (13, false)]), (1, [(2, false), (8, true), (7, true), (6, true), (12, false), (4, true), (14, false), (10, true)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (9, false), (5, false), (11, true), (3, true), (7, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (10, true), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (4, true), (11, false), (6, true), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false)]), (1, [(0, false), (14, false), (4, false), (9, true), (2, false), (11, false), (6, true), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (10, false), (3, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false)]), (1, [(0, false), (1, false), (14, false), (3, true), (10, true), (5, false), (6, false), (7, false)]), (1, [(0, false), (9, false), (4, true), (14, true), (2, false), (11, false), (6, true), (13, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false)]), (1, [(0, false), (1, false), (2, false), (10, true), (4, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (14, false), (4, true), (3, true), (11, false), (6, true), (13, false)]), (1, [(0, false), (9, false), (3, true), (2, true), (14, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (10, true), (4, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (14, false), (6, false), (11, true), (3, false), (4, false), (13, false)]), (1, [(0, false), (9, false), (3, true), (2, true), (14, false), (5, true), (12, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (10, true), (9, true), (4, false), (5, false), (6, false)]), (1, [(2, false), (3, false), (8, true), (7, true), (13, true), (12, true), (11, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false)]), (1, [(0, false), (1, false), (10, true), (3, true), (14, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (9, false), (4, false), (14, true), (2, true), (11, false), (6, true), (13, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, true), (3, true), (14, false), (6, false), (12, false), (13, false)]), (1, [(0, false), (9, false), (4, false), (5, false), (14, true), (2, true), (11, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩
]

private def proofTree_12 : ProofNode :=
  .splitComps [([0, 3, 6, 9], some (0, [])), ([1, 5, 7, 11], some (1, [])), ([2], none), ([4], none), ([8], none), ([10], none)]
  [(0, 1, 3), (0, 2, 4), (1, 2, 5), (1, 3, 6), (1, 4, 7), (1, 9, 8), (2, 3, 9), (2, 4, 10)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 4, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 5, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 7, 0, 1, [.swapCD, .swapPar 0 0]), (0, 8, 0, 2, [.swapPar 2 2]), (0, 10, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (0, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 2, 1, 2, []), (1, 3, 1, 3, []), (1, 4, 1, 4, []), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 1, 2, [.swapPar 2 2]), (1, 9, 1, 9, []), (1, 10, 1, 4, [.swapPar 4 4]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 5, 1, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 7, 1, 2, [.swapCD, .swapPar 2 2]), (2, 9, 2, 3, [.swapCD, .swapPar 2 2]), (2, 10, 2, 4, [.swapPar 4 4]), (2, 11, 1, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (3, 4, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 5, 1, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 7, 1, 9, [.swapCD]), (3, 8, 2, 3, [.swapPar 2 2]), (3, 10, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (3, 11, 1, 9, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 5, 1, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 6, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 7, 1, 4, [.swapCD, .swapPar 4 4]), (4, 8, 2, 4, [.swapPar 2 2]), (4, 9, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (4, 11, 1, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (5, 6, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 8, 1, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (5, 9, 1, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 10, 1, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 2 2]), (6, 7, 0, 1, [.swapCD]), (6, 8, 0, 2, [.swapCD]), (6, 10, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 1, 2, [.swapCD]), (7, 9, 1, 3, [.swapCD]), (7, 10, 1, 4, [.swapCD]), (8, 9, 2, 3, [.swapCD]), (8, 10, 2, 4, [.swapCD]), (8, 11, 1, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 11, 1, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (10, 11, 1, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [([0, 3, 6, 9], .splitComps [([0, 3], none), ([6, 9], none)]
    [(0, 3, 0), (3, 9, 1)]
    [(0, 9, 0, 3, [.swapCD, .swapPar 0 0]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 9, 3, 9, [])]
    []),
   ([1, 5, 7, 11], .baseShort [(1, 2)] [(1, 1, []), (5, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 1, [.swapCD]), (11, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
    (.emptySide))]

private lemma check_case_12 :
    checkProofNode certTable_12 6 [0, 1, 3, 2, 5, 4] (List.range 12) proofTree_12 = true := by
  decide

private def certTable_13 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (8, true), (2, false), (3, false), (10, false), (5, true), (13, false)]), (1, [(1, false), (7, true), (6, true), (11, false), (12, false), (4, true), (9, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (10, false), (11, false), (2, true), (8, false), (4, false), (13, false)]), (1, [(1, false), (7, true), (6, true), (5, true), (12, true), (3, false), (9, false), (14, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (14, false), (11, false), (2, true), (8, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (14, false), (10, true), (9, true), (4, false), (12, true), (2, true), (7, true)]), (1, [(1, false), (7, true), (13, true), (5, false), (9, true), (3, true), (11, true), (14, true)]), (1, [(1, false), (8, false), (3, true), (12, false), (13, false), (6, true), (10, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, true), (10, true), (5, false), (13, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (4, true), (12, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (14, true), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (14, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (9, true), (4, false), (12, true), (11, true), (6, false)]), (1, [(2, false), (3, false), (8, true), (7, true), (13, true), (5, false), (10, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (3, true), (2, true), (14, false), (10, true), (5, true), (13, false)]), (1, [(1, false), (14, false), (11, false), (12, false), (4, true), (9, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, false), (12, true), (14, true), (2, false), (10, true), (6, false)]), (1, [(1, false), (14, false), (11, true), (3, false), (9, false), (5, true), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, false), (5, false), (10, false), (2, true), (14, false), (13, false)]), (1, [(1, false), (14, false), (12, true), (11, true), (3, false), (9, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (3, true), (12, false), (6, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (11, true), (7, false), (13, true), (5, true), (4, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (14, true), (3, false), (10, false), (11, false), (12, false), (13, false)]), (1, [(1, false), (2, false), (14, false), (9, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (3, true), (14, false), (10, false), (11, false), (12, false), (13, false)]), (1, [(1, false), (2, false), (14, false), (9, true), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, false), (12, true), (2, false), (14, false), (10, true), (6, false)]), (1, [(1, false), (11, true), (14, true), (3, false), (9, false), (5, true), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, false), (12, true), (14, true), (2, true), (10, true), (6, false)]), (1, [(1, false), (11, false), (14, true), (3, false), (9, false), (5, true), (13, false), (7, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (8, false), (9, false), (5, true), (11, true), (2, false), (14, false), (13, false)]), (1, [(0, false), (8, false), (3, true), (14, false), (12, true), (11, true), (10, true), (6, false)]), (1, [(1, false), (2, false), (14, false), (12, true), (4, true), (9, false), (6, false), (7, false)]), (1, [(1, false), (10, true), (5, true), (4, true), (3, true), (14, false), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (5, false), (6, false), (11, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (12, false), (13, false), (7, true), (10, true), (4, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (14, true), (3, true), (10, false), (11, false), (12, false), (13, false)]), (1, [(1, false), (2, false), (9, true), (14, true), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (9, false), (14, true), (4, false), (12, true), (11, true), (6, false)]), (1, [(1, false), (2, false), (3, false), (14, false), (10, false), (5, true), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (2, true), (12, false), (4, true), (14, false), (10, true), (6, false)]), (1, [(1, false), (11, true), (14, true), (3, true), (9, false), (5, true), (13, false), (7, false)])]⟩
]

private def proofTree_13 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5], none), ([6, 7, 8, 9, 10, 11], none)]
  [(0, 1, 3), (0, 2, 9), (0, 3, 15), (0, 7, 0), (0, 8, 1), (0, 9, 2), (1, 7, 4), (1, 8, 5), (1, 9, 6), (1, 10, 7), (1, 11, 8), (2, 7, 10), (2, 8, 11), (2, 9, 12), (2, 10, 13), (2, 11, 14), (3, 7, 16), (3, 8, 17), (3, 9, 18)]
  [(0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 8, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 11, 0, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 7, 1, 7, []), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (2, 6, 0, 2, [.swapPar 0 0]), (2, 7, 2, 7, []), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 3, 7, []), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 8, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 11, 3, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 6, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 7, 2, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 8, 2, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 9, 2, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 10, 2, 8, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 11, 2, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 6, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 7, 1, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 8, 1, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 9, 1, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 10, 1, 8, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 11, 1, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  []

private lemma check_case_13 :
    checkProofNode certTable_13 6 [0, 1, 3, 5, 2, 4] (List.range 12) proofTree_13 = true := by
  decide

private def certTable_14 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (8, true), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (7, true), (13, true), (12, true), (11, true), (10, true), (9, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (9, true), (8, true), (2, false), (12, true), (5, false), (6, false)]), (1, [(1, false), (7, true), (13, true), (3, false), (4, false), (11, true), (10, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (3, true), (12, true), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (6, false), (11, false), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (2, false), (13, false), (7, true), (10, true), (4, false), (5, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (11, true), (5, false), (9, true), (8, true), (2, false), (13, false)]), (1, [(1, false), (7, true), (6, true), (10, false), (4, true), (3, true), (12, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, true), (7, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (10, false), (6, true), (12, false), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (9, false), (10, false), (5, true), (12, false), (13, false)]), (1, [(2, false), (3, false), (4, false), (11, true), (6, false), (7, false), (8, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, false), (5, false), (10, true), (14, true), (2, false), (13, false)]), (1, [(1, false), (14, false), (9, true), (3, true), (12, true), (11, true), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, true), (7, false)]), (1, [(0, false), (14, false), (5, false), (6, false), (10, true), (9, true), (2, false), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (12, false), (3, false), (4, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (9, false), (5, true), (11, false), (14, true), (2, false), (13, false)]), (1, [(1, false), (14, false), (12, false), (3, false), (4, false), (10, true), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (12, true), (3, false), (4, false), (5, false), (6, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (8, true), (7, true), (13, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, true), (7, false)]), (1, [(0, false), (14, false), (3, true), (12, true), (6, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, false), (7, true), (6, true), (5, true), (4, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (14, true), (3, false), (10, false), (5, true), (12, false), (13, false)]), (1, [(1, false), (2, false), (14, false), (9, false), (4, false), (11, true), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (3, true), (14, false), (10, false), (5, true), (12, false), (13, false)]), (1, [(1, false), (2, false), (14, false), (9, true), (4, false), (11, true), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, true), (6, false), (7, false)]), (1, [(0, false), (14, false), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (5, true), (12, false), (13, false), (7, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (4, false), (10, true), (9, true), (14, true), (6, false)]), (1, [(2, false), (3, false), (11, true), (5, false), (14, false), (8, true), (7, true), (13, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, true), (10, true), (14, true), (6, false)]), (1, [(4, false), (5, false), (14, false), (9, true), (8, true), (7, true), (13, true), (12, true)])]⟩
]

private def proofTree_14 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5], none), ([6, 7, 8, 9, 10, 11], none)]
  [(0, 1, 5), (0, 2, 11), (0, 3, 8), (0, 4, 2), (0, 5, 14), (0, 7, 0), (0, 8, 1), (0, 10, 3), (0, 11, 4), (1, 7, 6), (1, 8, 7), (1, 10, 9), (1, 11, 10), (2, 7, 12), (2, 8, 13), (5, 7, 15), (5, 8, 16)]
  [(0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 4, [.swapPar 4 3]), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (1, 6, 0, 1, [.swapPar 0 0]), (1, 7, 1, 7, []), (1, 8, 1, 8, []), (1, 9, 0, 3, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (2, 6, 0, 2, [.swapPar 0 0]), (2, 7, 2, 7, []), (2, 8, 2, 8, []), (2, 9, 0, 2, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (2, 10, 2, 7, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (2, 11, 2, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 1, 10, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 8, 1, 11, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 9, 0, 1, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 10, 1, 7, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (3, 11, 1, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (4, 6, 0, 4, [.swapPar 0 0]), (4, 7, 0, 10, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (4, 8, 0, 11, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (4, 10, 0, 7, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (4, 11, 0, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (5, 6, 0, 5, [.swapPar 0 0]), (5, 7, 5, 7, []), (5, 8, 5, 8, []), (5, 9, 0, 5, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (5, 10, 5, 7, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD]), (5, 11, 5, 8, [.revC, .rotC 1, .swapCD, .rotC 3, .swapCD])]
  []

private lemma check_case_14 :
    checkProofNode certTable_14 6 [0, 1, 3, 5, 4, 2] (List.range 12) proofTree_14 = true := by
  decide

private def certTable_15 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, true), (4, true), (3, true), (11, false)]), (1, [(1, false), (2, false), (11, false), (5, true), (4, true), (7, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (10, false), (7, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (12, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (6, false), (11, false), (4, false), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (10, false), (7, false)]), (1, [(0, false), (14, false), (4, false), (12, true), (2, true), (9, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (13, true), (5, false), (6, false), (11, false), (3, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (4, true), (3, true), (2, true), (9, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (13, true), (12, true), (11, true), (10, true), (5, true), (14, true)])]⟩
]

private def proofTree_15 : ProofNode :=
  .splitComps [([0], none), ([1, 3, 5, 7, 9, 11], some (0, [])), ([2], none), ([4], none), ([6], none), ([8], none), ([10], none)]
  [(0, 1, 1), (0, 2, 2), (0, 3, 3)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 3, 0, 3, []), (0, 4, 0, 2, [.swapCD, .swapPar 0 0, .swapPar 2 4]), (0, 5, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 7, 0, 1, [.swapCD, .swapPar 0 0]), (0, 8, 0, 2, [.swapCD, .swapPar 0 0]), (0, 9, 0, 3, [.swapCD, .swapPar 0 0]), (0, 10, 0, 2, [.swapPar 2 4]), (0, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (1, 4, 0, 3, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (1, 6, 0, 1, [.swapPar 0 0]), (1, 8, 0, 3, [.rotC 4, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (1, 10, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (2, 3, 0, 1, [.rotC 2, .swapCD, .rotC 4, .swapCD]), (2, 4, 0, 2, [.rotC 2, .swapCD, .rotC 4, .swapCD]), (2, 5, 0, 3, [.rotC 2, .swapCD, .rotC 4, .swapCD]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 7, 0, 3, [.swapCD, .rotC 4, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (2, 8, 0, 2, [.rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 2 4]), (2, 9, 0, 1, [.swapCD, .revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 11, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (3, 4, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 8, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 10, 0, 1, [.rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (4, 5, 0, 1, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 6, 0, 2, [.swapCD, .swapPar 2 4]), (4, 7, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD, .swapPar 0 0]), (4, 9, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (4, 10, 0, 2, [.rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (4, 11, 0, 3, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (5, 6, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 8, 0, 1, [.rotC 4, .swapCD, .rotC 2, .swapCD, .swapPar 0 0]), (5, 10, 0, 3, [.rotC 2, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (6, 7, 0, 1, [.swapCD]), (6, 8, 0, 2, [.swapCD]), (6, 9, 0, 3, [.swapCD]), (6, 10, 0, 2, [.swapPar 0 0, .swapPar 2 4]), (6, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (7, 10, 0, 3, [.swapCD, .rotC 4, .swapCD, .rotC 2, .swapCD]), (8, 9, 0, 1, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (8, 10, 0, 2, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (8, 11, 0, 3, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (9, 10, 0, 1, [.swapCD, .revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (10, 11, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 2, .swapCD])]
  [([1, 3, 5, 7, 9, 11], .baseShort [(1, 0)] [(1, 1, []), (3, 1, [.rotC 2, .swapCD, .rotC 4, .swapCD]), (5, 1, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (7, 1, [.swapCD]), (9, 1, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (11, 1, [.swapCD, .rotC 4, .swapCD, .rotC 2, .swapCD])]
    (.emptySide))]

private lemma check_case_15 :
    checkProofNode certTable_15 6 [0, 1, 4, 5, 2, 3] (List.range 12) proofTree_15 = true := by
  decide

private def certTable_16 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(1, false), (2, false), (12, true), (11, true), (10, true), (9, true), (6, false), (7, false)]), (1, [(1, false), (14, false), (9, true), (5, true), (11, true), (3, true), (13, false), (7, false)]), (1, [(2, false), (13, false), (7, false), (8, false), (5, true), (4, true), (10, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (14, false), (12, true), (3, false), (10, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (11, true), (4, true), (9, true), (8, true), (7, true), (13, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (12, true), (5, true), (10, true), (7, false)]), (1, [(0, false), (14, false), (2, true), (9, false), (6, true), (5, true), (4, true), (13, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false)]), (1, [(0, false), (14, false), (3, true), (12, true), (5, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, false), (7, true), (6, true), (5, true), (4, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (5, false), (12, false), (3, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, false), (7, true), (6, true), (11, true), (4, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (14, false), (3, true), (12, true), (5, true), (10, true), (7, false)]), (1, [(0, false), (9, false), (6, true), (5, true), (4, true), (14, true), (2, false), (13, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (1, false), (2, false), (12, true), (4, true), (10, true), (6, false), (7, false)]), (1, [(0, false), (1, false), (14, false), (6, true), (5, true), (4, true), (3, true), (13, false)]), (1, [(0, false), (9, false), (5, true), (4, true), (3, true), (2, true), (14, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (9, false), (5, true), (11, true), (3, true), (13, false)]), (1, [(2, false), (12, true), (4, true), (10, true), (6, false), (7, false), (8, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (9, false), (4, false), (11, false), (14, true), (2, false), (13, false)]), (1, [(1, false), (14, false), (12, false), (3, false), (10, false), (5, false), (6, false), (7, false)])]⟩
]

private def proofTree_16 : ProofNode :=
  .splitComps [([0], none), ([1, 4, 8, 11], some (0, [])), ([2, 5, 7, 10], some (0, [.swapCD])), ([3], none), ([6], none), ([9], none)]
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (1, 2, 5), (1, 5, 6), (1, 7, 7), (1, 10, 8)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 3, 0, 3, []), (0, 4, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 5, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (0, 7, 0, 1, [.swapCD, .swapPar 0 0]), (0, 8, 0, 2, [.swapCD, .swapPar 0 0]), (0, 9, 0, 3, [.swapPar 3 3]), (0, 10, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (0, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 2, 1, 2, []), (1, 3, 0, 2, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (1, 5, 1, 5, []), (1, 6, 0, 1, [.swapPar 0 0]), (1, 7, 1, 7, []), (1, 9, 0, 2, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (1, 10, 1, 10, []), (2, 3, 0, 1, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (2, 4, 1, 5, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (2, 6, 0, 2, [.swapPar 0 0]), (2, 8, 1, 7, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (2, 9, 0, 1, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (2, 11, 1, 10, [.revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (3, 4, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 5, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (3, 6, 0, 3, [.swapPar 0 0]), (3, 7, 0, 2, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (3, 8, 0, 1, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (3, 10, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 11, 0, 2, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 5, 1, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (4, 6, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 7, 1, 10, [.swapCD]), (4, 9, 0, 1, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 10, 1, 7, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (5, 6, 0, 1, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 8, 1, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 9, 0, 2, [.rotC 3, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (5, 11, 1, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 7, 0, 1, [.swapCD]), (6, 8, 0, 2, [.swapCD]), (6, 9, 0, 3, [.swapCD]), (6, 10, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 11, 0, 1, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 1, 2, [.swapCD]), (7, 9, 0, 2, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (7, 11, 1, 5, [.swapCD]), (8, 9, 0, 1, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (8, 10, 1, 5, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (9, 10, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (9, 11, 0, 2, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD]), (10, 11, 1, 2, [.swapCD, .rotC 3, .swapCD, .rotC 3, .swapCD])]
  [([1, 4, 8, 11], .splitComps [([1, 4], none), ([8, 11], none)]
    [(1, 8, 0), (1, 11, 1)]
    [(1, 8, 1, 8, []), (1, 11, 1, 11, []), (4, 8, 1, 11, [.rotC 3, .swapCD, .rotC 3, .swapCD]), (4, 11, 1, 8, [.rotC 3, .swapCD, .rotC 3, .swapCD])]
    [])]

private lemma check_case_16 :
    checkProofNode certTable_16 6 [0, 1, 5, 3, 4, 2] (List.range 12) proofTree_16 = true := by
  decide

private def certTable_17 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (8, false), (2, true), (11, false), (5, true), (4, true), (13, false)]), (1, [(1, false), (10, true), (9, true), (3, false), (12, true), (6, false), (7, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (9, false), (10, false), (2, false), (3, false), (12, true), (6, false)]), (1, [(1, false), (11, false), (5, true), (4, true), (13, false), (7, false), (8, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (14, false), (10, false), (11, false), (12, false), (4, false), (8, true), (7, true)]), (1, [(1, false), (2, false), (3, false), (13, false), (6, true), (5, true), (9, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (8, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(2, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, false), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (14, true), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (14, false), (11, false), (12, false), (13, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (5, true), (4, true), (12, true), (14, true), (2, false), (7, true)]), (1, [(1, false), (14, false), (11, true), (6, false), (13, true), (3, true), (8, false), (9, false)])]⟩
]

private def proofTree_17 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5], none), ([6, 7, 8, 9, 10, 11], none)]
  [(0, 6, 0), (0, 7, 1), (0, 8, 2), (1, 6, 3), (1, 9, 4), (1, 10, 5)]
  [(0, 6, 0, 6, []), (0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 6, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (0, 10, 0, 7, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (0, 11, 0, 8, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (1, 6, 1, 6, []), (1, 7, 1, 6, [.swapCD, .revC, .rotC 3, .swapCD, .rotC 1, .swapCD]), (1, 8, 0, 6, [.swapCD, .revC, .rotC 3, .swapCD, .rotC 1, .swapCD]), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 0, 7, [.swapCD, .rotC 5, .swapCD, .revC, .rotC 3, .swapCD]), (2, 6, 1, 6, [.swapCD, .rotC 5, .swapCD, .revC, .rotC 3, .swapCD]), (2, 7, 1, 6, [.revC, .rotC 2, .swapCD, .revC, .rotC 4, .swapCD]), (2, 8, 0, 7, [.swapCD, .revC, .rotC 3, .swapCD, .rotC 1, .swapCD]), (2, 9, 1, 10, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (2, 10, 1, 9, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (2, 11, 0, 6, [.swapCD, .rotC 5, .swapCD, .revC, .rotC 3, .swapCD]), (3, 6, 0, 7, [.revC, .rotC 2, .swapCD, .revC, .rotC 4, .swapCD]), (3, 7, 0, 6, [.revC, .rotC 2, .swapCD, .revC, .rotC 4, .swapCD]), (3, 8, 0, 8, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (3, 9, 0, 7, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (3, 10, 0, 6, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (3, 11, 0, 8, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (4, 6, 1, 10, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (4, 7, 1, 9, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (4, 8, 0, 6, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (4, 9, 1, 6, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (4, 10, 1, 6, [.rotC 3, .swapCD, .revC, .rotC 1, .swapCD]), (4, 11, 0, 7, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 6, 1, 9, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (5, 7, 1, 10, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (5, 8, 0, 7, [.swapCD, .rotC 2, .swapCD, .rotC 4, .swapCD]), (5, 9, 1, 6, [.revC, .rotC 5, .swapCD, .rotC 3, .swapCD]), (5, 10, 1, 6, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 11, 0, 6, [.swapCD, .revC, .swapCD, .revC, .swapCD])]
  []

private lemma check_case_17 :
    checkProofNode certTable_17 6 [0, 2, 4, 1, 5, 3] (List.range 12) proofTree_17 = true := by
  decide

private def certTable_18 : List FarkasCert := [
]

private def proofTree_18 : ProofNode :=
  .t7Id {
  cBridge := ⟨(-2 : Int), [(1, [(1, false), (9, true), (8, true), (14, true), (13, true), (5, true), (11, true), (3, true), (16, true)]), (1, [(0, false), (16, false), (2, true), (10, false), (11, false), (12, false), (6, false), (7, false), (15, false)]), (1, [(4, false), (12, false), (13, false), (14, false), (15, false), (9, false), (10, false)])]⟩,
  cCh23Same := ⟨(-5 : Int), [(1, [(4, false), (12, true), (11, true), (10, true), (16, true), (8, true), (7, true), (6, true), (18, true), (17, false)]), (2, [(3, false), (17, true), (18, false), (5, true), (13, false), (14, false), (15, false), (9, false), (10, false), (11, false)]), (2, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(2, false), (12, false), (13, false), (7, false), (8, false), (16, false), (10, false)]), (1, [(2, false), (12, false), (4, true), (17, true), (18, false), (6, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  cCh23S0 := ⟨(-2 : Int), [(1, [(1, false), (19, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (5, true), (18, true)]), (1, [(1, false), (19, false), (6, true), (14, false), (15, false), (16, false), (17, false), (11, false), (12, false), (4, false), (18, true)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  cCh23S1 := ⟨(-5 : Int), [(1, [(1, false), (18, false), (5, false), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true), (19, true)]), (1, [(1, false), (18, false), (4, true), (12, true), (11, true), (17, true), (16, true), (15, true), (14, true), (6, false), (19, true)]), (1, [(1, false), (18, false), (4, true), (12, true), (11, true), (10, true), (16, true), (15, true), (14, true), (6, false), (19, true)]), (2, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(3, false), (13, false), (14, false), (8, false), (9, false), (17, false), (11, false)]), (1, [(1, false), (18, false), (5, false), (13, true), (3, true), (11, true), (17, true), (16, true), (15, true), (7, true), (19, true)])]⟩,
  cCh34Same := ⟨(-2 : Int), [(1, [(4, false), (17, true), (18, false), (6, true), (14, false), (8, false), (9, false), (10, false), (11, false), (12, false)]), (1, [(0, false), (1, false), (11, false), (3, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(2, false), (12, false), (13, false), (5, true), (17, true), (18, false), (7, false), (15, false), (16, false), (10, false)])]⟩,
  cCh34S0 := ⟨(-2 : Int), [(1, [(1, false), (19, false), (7, true), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false), (5, false), (18, true)]), (1, [(1, false), (19, false), (8, false), (16, false), (17, false), (11, false), (12, false), (4, false), (14, false), (6, true), (18, true)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  cCh34S1 := ⟨(-2 : Int), [(1, [(1, false), (18, false), (5, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true), (7, false), (19, true)]), (1, [(1, false), (18, false), (6, false), (14, true), (4, true), (12, true), (11, true), (17, true), (16, true), (8, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  cDisj2Same := ⟨(-1 : Int), [(1, [(1, false), (2, false), (12, false), (19, true), (9, true), (17, true), (7, true), (6, true), (14, true), (4, true), (18, true)]), (1, [(0, false), (18, false), (3, true), (11, true), (10, true), (19, false), (13, false), (5, false), (15, false), (16, false), (8, false)])]⟩,
  cDisj2Shift := ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (12, true), (2, false), (19, false), (6, true), (14, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (7, true), (19, true), (3, false), (13, false), (5, true), (18, true)])]⟩,
  cDisj3Same := ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (12, true), (2, true), (10, true), (19, false), (14, false), (6, false), (7, false), (17, false)]), (1, [(1, false), (11, false), (3, false), (13, false), (19, true), (9, true), (8, true), (16, true), (15, true), (5, true), (18, true)])]⟩,
  cDisj3Shift := ⟨(-1 : Int), [(1, [(0, false), (18, false), (5, true), (4, true), (12, true), (2, false), (19, false), (7, true), (15, false), (9, false), (10, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (8, true), (19, true), (3, false), (13, false), (14, false), (6, true), (18, true)])]⟩
}

private lemma check_case_18 :
    checkProofNode certTable_18 7 [0, 1, 2, 3, 4, 5, 6] (List.range 14) proofTree_18 = true := by
  decide

private def certTable_19 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(1, false), (9, true), (15, true), (7, false), (13, true), (12, true), (4, true), (3, true), (16, true)]), (1, [(0, false), (16, false), (2, true), (10, false), (11, false), (5, false), (6, false), (14, true), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, false), (14, false), (5, true), (12, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (3, false), (4, false), (13, false), (8, false), (15, true), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (12, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (3, false), (4, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (3, true), (11, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (10, true), (9, true), (15, true), (14, true), (13, true), (12, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (14, true), (8, false)]), (1, [(5, false), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (7, true), (6, true), (15, false)]), (1, [(5, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (12, false), (16, true), (5, false), (14, true), (7, false)]), (1, [(3, false), (4, false), (16, false), (13, false), (6, true), (15, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (12, false), (6, true), (5, true), (16, false), (15, false)]), (1, [(3, false), (4, false), (16, false), (14, true), (13, true), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (17, true), (18, false), (5, true), (13, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(4, false), (12, true), (11, true), (10, true), (16, true), (15, true), (14, true), (6, true), (18, true), (17, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (6, true), (14, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (19, false), (7, false), (15, false), (16, false), (17, false), (11, false), (12, false), (13, false), (5, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, true), (10, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, false), (9, true), (17, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (18, false), (4, true), (3, true), (11, true), (10, true), (9, true), (8, true), (14, true), (6, false), (19, true)]), (1, [(1, false), (18, false), (5, false), (13, true), (3, true), (11, true), (10, true), (9, true), (8, true), (7, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (13, false), (5, true), (17, true), (18, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(4, false), (17, true), (18, false), (6, true), (14, false), (15, false), (16, false), (10, false), (11, false), (12, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (6, false), (14, true), (13, true), (12, true), (2, true), (19, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (19, false), (7, true), (15, false), (16, false), (17, false), (11, false), (3, false), (4, false), (5, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, true), (10, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (18, false), (5, true), (4, true), (3, true), (11, true), (17, true), (9, false), (15, true), (7, false), (19, true)]), (1, [(1, false), (18, false), (6, false), (14, true), (4, true), (3, true), (11, true), (10, true), (9, true), (8, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (9, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (4, false), (17, true), (18, false), (6, true), (14, false), (8, true), (16, false)]), (1, [(0, false), (11, false), (3, false), (13, false), (5, true), (17, true), (18, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (5, true), (4, true), (3, true), (19, false), (7, true), (15, false), (9, true), (17, false)]), (1, [(2, false), (19, false), (8, false), (16, true), (10, false), (11, false), (12, false), (13, false), (14, false), (6, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, true), (10, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (12, false), (4, false), (5, false), (18, true), (2, true), (19, false), (7, true), (15, false), (9, true), (17, false)]), (1, [(0, false), (12, false), (4, false), (14, false), (6, true), (18, true), (2, true), (19, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (5, false), (17, true), (18, false), (7, true), (15, true), (9, false)]), (1, [(6, false), (16, false), (10, false), (11, false), (12, false), (13, false), (14, false), (8, true), (18, true), (17, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (8, true), (16, true), (10, false)]), (1, [(2, false), (19, false), (9, false), (15, true), (14, true), (13, true), (12, true), (11, true), (17, true), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (8, true), (7, true), (18, true), (3, false), (4, false), (5, false), (15, false), (10, false)]), (1, [(2, false), (18, false), (6, true), (14, true), (13, true), (12, true), (11, true), (17, true), (16, true), (9, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (5, false), (17, true), (18, false), (8, true), (7, true), (16, false)]), (1, [(6, false), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (18, true), (17, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (9, true), (8, true), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (7, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (12, false), (4, false), (5, false), (6, false), (18, true), (2, true), (19, false), (9, true), (8, true), (17, false)]), (1, [(2, false), (18, false), (7, false), (16, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (19, true)]), (1, [(1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (11, false), (12, false), (5, false), (17, true), (18, false), (14, false), (15, false), (16, false)]), (1, [(3, false), (12, false), (13, false), (18, true), (17, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (11, false), (4, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (12, true), (3, true), (19, false), (15, false), (16, false), (17, false)]), (1, [(2, false), (19, false), (14, true), (13, true), (4, true), (11, true), (10, true), (9, true), (8, true), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (14, true), (13, true), (4, true), (3, true), (18, false), (7, false), (8, false), (9, false)]), (1, [(2, false), (18, false), (6, true), (5, true), (12, true), (11, true), (10, true), (17, true), (16, true), (15, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, false), (12, false), (13, false), (14, false), (6, true), (17, true), (18, false), (16, false)]), (1, [(4, false), (5, false), (17, true), (18, false), (15, true), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (12, true), (3, true), (19, false), (16, true), (15, true), (9, false)]), (1, [(2, false), (19, false), (17, false), (10, false), (11, false), (4, false), (13, false), (14, false), (8, true), (7, true), (18, true)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (11, false), (4, false), (5, false), (6, false), (18, true), (2, true), (19, false), (16, true), (8, false), (9, false)]), (1, [(0, false), (11, false), (4, false), (13, false), (6, false), (18, true), (2, true), (19, false), (16, true), (15, true), (9, false)]), (2, [(2, false), (18, false), (7, false), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (17, true), (19, true)]), (1, [(1, false), (2, false), (3, false), (12, false), (13, false), (14, false), (8, true), (16, false), (17, false), (10, false)]), (1, [(1, false), (2, false), (3, false), (12, false), (5, false), (14, false), (15, false), (16, false), (17, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (17, true), (18, false), (2, true), (11, false), (4, false), (5, false), (14, false), (8, true), (16, false)]), (1, [(1, false), (10, true), (16, true), (15, true), (14, true), (13, true), (12, true), (3, true), (18, true), (17, false)]), (1, [(6, false), (7, false), (15, true), (9, false), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (7, false), (19, false), (2, true), (12, false), (4, false), (14, false), (15, false), (9, true), (17, false)]), (1, [(1, false), (11, true), (10, true), (16, false), (8, true), (19, false), (3, false), (13, false), (5, false), (6, false), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (18, true), (7, true), (19, false), (2, true), (12, false), (4, false), (5, false), (15, false), (9, true), (17, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (7, false), (18, false)]), (1, [(6, false), (7, false), (8, false), (16, true), (10, false), (11, false), (12, false), (13, false), (14, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (9, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (17, true), (18, false), (3, true), (12, false), (5, false), (14, false), (8, true), (16, false)]), (1, [(0, false), (11, false), (2, true), (17, true), (18, false), (4, false), (5, false), (14, false), (8, true), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(6, false), (7, false), (15, true), (9, false), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, true), (6, true), (5, true), (13, true), (3, false), (19, true), (8, false), (9, false), (10, false)]), (1, [(2, false), (12, true), (11, true), (17, true), (16, true), (15, true), (14, true), (4, true), (19, true), (7, true), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, true), (10, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (14, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (18, true), (7, true), (19, false), (3, true), (13, false), (5, false), (15, false), (9, true), (17, false)]), (1, [(0, false), (12, false), (2, true), (18, true), (7, true), (19, false), (4, false), (5, false), (15, false), (9, true), (17, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(6, false), (7, false), (8, false), (16, true), (10, false), (11, false), (12, false), (13, false), (14, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (4, false), (17, true), (18, false), (8, false), (14, true), (6, false), (16, false)]), (1, [(0, false), (11, false), (3, false), (13, false), (5, true), (17, true), (18, false), (7, true), (15, true), (9, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (5, true), (4, true), (3, true), (19, false), (8, true), (7, true), (15, false), (10, false)]), (1, [(2, false), (19, false), (9, false), (16, false), (17, false), (11, false), (12, false), (13, false), (14, false), (6, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (12, false), (4, false), (5, false), (18, true), (2, true), (19, false), (9, false), (15, true), (7, false), (17, false)]), (1, [(0, false), (12, false), (4, false), (14, false), (6, true), (18, true), (2, true), (19, false), (8, true), (16, true), (10, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (5, false), (15, true), (7, true), (17, true), (18, false), (9, false)]), (1, [(6, false), (17, true), (18, false), (8, true), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (8, false), (9, false), (19, true), (3, false), (4, false), (5, false), (6, false), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (7, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (9, true), (8, true), (18, true), (3, false), (4, false), (5, false), (6, false), (17, false)]), (1, [(2, false), (18, false), (7, true), (16, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (14, false), (8, true), (7, true), (16, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (17, true), (18, false), (3, true), (12, false), (5, false), (6, false), (15, true), (9, false)]), (1, [(0, false), (11, false), (2, true), (17, true), (18, false), (4, false), (5, false), (6, false), (15, true), (9, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(7, false), (8, false), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, true), (7, true), (6, true), (5, true), (13, true), (3, false), (19, true), (9, false), (10, false)]), (1, [(2, false), (12, true), (11, true), (17, true), (16, true), (15, true), (14, true), (4, true), (19, true), (8, true), (18, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, true), (8, true), (19, false), (3, true), (13, false), (5, false), (6, false), (16, true), (10, false)]), (1, [(2, false), (12, true), (11, true), (17, true), (7, false), (19, false), (4, false), (14, false), (15, false), (9, true), (18, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (7, true), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (11, true), (3, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (6, false), (7, false), (13, true), (4, true), (3, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (11, false), (3, true), (16, false), (5, true), (13, false), (7, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, false), (16, true), (5, false), (6, false), (7, false)]), (1, [(3, false), (4, false), (16, false), (13, false), (6, true), (15, false), (8, false), (9, false), (10, false)])]⟩
]

private def proofTree_19 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 4), (0, 9), (0, 10), (0, 11), (1, 3), (1, 4), (1, 5), (1, 6), (1, 10), (1, 11), (1, 12), (1, 13), (2, 4), (2, 5), (2, 6), (2, 7), (2, 11), (2, 12), (2, 13), (3, 6), (3, 7), (3, 8), (3, 13), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (6, 10), (7, 9), (7, 10), (7, 11), (8, 10), (8, 11), (8, 12), (8, 13), (9, 11), (9, 12), (9, 13), (10, 13)]
  [(0, 1, 0), (0, 5, 1), (0, 6, 2), (1, 2, 3), (4, 5, 4), (4, 6, 5), (4, 11, 6), (4, 13, 7)]
  [(0, 1, 0, 1, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 12, 0, 5, [.swapPar 5 5]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 2, 1, 2, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 2, [.swapPar 2 2]), (2, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 8, 1, 2, [.swapPar 1 1]), (2, 10, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 4, 0, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (3, 5, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (3, 9, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (3, 11, 0, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 12, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (4, 5, 4, 5, []), (4, 6, 4, 6, []), (4, 10, 0, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 11, 4, 11, []), (4, 12, 4, 5, [.swapPar 5 5]), (4, 13, 4, 13, []), (5, 6, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 10, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (5, 11, 4, 5, [.swapCD, .swapPar 5 5]), (5, 13, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 11, 4, 13, [.swapCD]), (6, 12, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (6, 13, 4, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (7, 8, 0, 1, [.swapCD]), (7, 12, 0, 5, [.swapCD]), (7, 13, 0, 6, [.swapCD]), (8, 9, 1, 2, [.swapCD]), (9, 10, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (10, 11, 0, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (10, 12, 0, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (11, 12, 4, 5, [.swapCD]), (11, 13, 4, 6, [.swapCD]), (12, 13, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  [(0, 2, 8), (0, 3, 8), (0, 4, 8), (1, 4, 8), (1, 5, 8), (1, 6, 8)]
  [(0, 9, 0, 2, [.swapPar 2 2]), (0, 10, 0, 3, [.swapPar 3 3]), (0, 11, 0, 4, [.swapCD, .swapPar 0 0]), (1, 10, 0, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (1, 11, 1, 4, [.swapCD, .swapPar 1 1]), (1, 12, 1, 5, [.swapPar 5 5]), (1, 13, 1, 6, [.swapCD, .swapPar 1 1]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 11, 1, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 12, 1, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (2, 13, 1, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (3, 13, 0, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 1, 4, [.swapPar 1 1]), (4, 9, 1, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (5, 8, 1, 5, [.swapPar 1 1]), (5, 9, 1, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (6, 8, 1, 6, [.swapPar 1 1]), (6, 9, 1, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (6, 10, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0])]
  [(0, 2, 3, 9, 10, 11), (0, 3, 4, 12, 13, 14), (1, 3, 4, 15, 16, 17), (1, 3, 5, 36, 37, 38), (1, 4, 5, 18, 19, 20), (1, 4, 6, 21, 22, 23), (1, 4, 11, 24, 25, 26), (1, 4, 13, 27, 28, 29), (1, 5, 6, 39, 40, 41), (4, 0, 1, 30, 31, 32), (4, 1, 2, 33, 34, 35), (5, 1, 2, 42, 43, 44)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 10, 0, 2, 3, [.swapPar 3 3]), (0, 3, 4, 0, 3, 4, []), (0, 3, 9, 0, 2, 3, [.swapPar 2 2]), (0, 3, 11, 0, 3, 4, [.swapCD, .swapPar 0 0, .swapPar 3 3]), (0, 4, 10, 0, 3, 4, [.swapPar 3 3]), (0, 9, 10, 0, 2, 3, [.swapPar 2 2, .swapPar 3 3]), (0, 10, 11, 0, 3, 4, [.swapCD, .swapPar 0 0]), (1, 3, 4, 1, 3, 4, []), (1, 3, 5, 1, 3, 5, []), (1, 3, 11, 1, 3, 4, [.swapCD, .swapPar 1 1, .swapPar 3 3]), (1, 3, 12, 1, 3, 5, [.swapPar 5 5]), (1, 4, 5, 1, 4, 5, []), (1, 4, 6, 1, 4, 6, []), (1, 4, 10, 1, 3, 4, [.swapPar 3 3]), (1, 4, 11, 1, 4, 11, []), (1, 4, 12, 1, 4, 5, [.swapPar 5 5]), (1, 4, 13, 1, 4, 13, []), (1, 5, 6, 1, 5, 6, []), (1, 5, 10, 1, 3, 5, [.swapPar 3 3]), (1, 5, 11, 1, 4, 5, [.swapCD, .swapPar 1 1, .swapPar 5 5]), (1, 5, 13, 1, 5, 6, [.swapCD, .swapPar 1 1, .swapPar 5 5]), (1, 6, 11, 1, 4, 13, [.swapCD, .swapPar 1 1]), (1, 6, 12, 1, 5, 6, [.swapPar 5 5]), (1, 10, 11, 1, 3, 4, [.swapCD, .swapPar 1 1]), (1, 10, 12, 1, 3, 5, [.swapPar 3 3, .swapPar 5 5]), (1, 11, 12, 1, 4, 5, [.swapCD, .swapPar 1 1]), (1, 11, 13, 1, 4, 6, [.swapCD, .swapPar 1 1]), (1, 12, 13, 1, 5, 6, [.swapCD, .swapPar 1 1]), (2, 0, 5, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 0, 6, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 0, 12, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (2, 0, 13, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 3 3]), (2, 4, 5, 1, 5, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 4, 6, 1, 4, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 4, 12, 1, 5, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (2, 4, 13, 1, 4, 13, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 5, 6, 1, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 5, 7, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (2, 5, 11, 1, 5, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 5 5]), (2, 5, 13, 1, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 5 5]), (2, 6, 7, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (2, 6, 11, 1, 4, 13, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 6, 12, 1, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (2, 6, 13, 1, 4, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (2, 7, 12, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3, .swapPar 5 5]), (2, 7, 13, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 11, 12, 1, 5, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 11, 13, 1, 4, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (2, 12, 13, 1, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (3, 0, 1, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (3, 0, 6, 0, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (3, 0, 8, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (3, 0, 13, 0, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (3, 1, 7, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (3, 6, 7, 0, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (3, 7, 8, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3, .swapPar 2 2]), (3, 7, 13, 0, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 0, 1, 4, 0, 1, []), (4, 0, 8, 4, 0, 1, [.swapPar 1 1]), (4, 1, 2, 4, 1, 2, []), (4, 1, 7, 4, 0, 1, [.swapPar 0 0]), (4, 1, 9, 4, 1, 2, [.swapPar 2 2]), (4, 2, 8, 4, 1, 2, [.swapPar 1 1]), (4, 7, 8, 4, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (4, 8, 9, 4, 1, 2, [.swapPar 1 1, .swapPar 2 2]), (5, 1, 2, 5, 1, 2, []), (5, 1, 9, 5, 1, 2, [.swapPar 2 2]), (5, 2, 8, 5, 1, 2, [.swapPar 1 1]), (5, 8, 9, 5, 1, 2, [.swapPar 1 1, .swapPar 2 2]), (6, 1, 2, 4, 1, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (6, 1, 9, 4, 1, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (6, 2, 3, 4, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (6, 2, 8, 4, 1, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (6, 2, 10, 4, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (6, 3, 9, 4, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (6, 8, 9, 4, 1, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2, .swapPar 1 1]), (6, 9, 10, 4, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 0 0]), (7, 2, 3, 0, 2, 3, [.swapPar 0 0]), (7, 2, 10, 0, 2, 3, [.swapPar 0 0, .swapPar 3 3]), (7, 3, 4, 0, 3, 4, [.swapPar 0 0]), (7, 3, 9, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (7, 3, 11, 0, 3, 4, [.swapCD, .swapPar 3 3]), (7, 4, 10, 0, 3, 4, [.swapPar 0 0, .swapPar 3 3]), (7, 9, 10, 0, 2, 3, [.swapCD]), (7, 10, 11, 0, 3, 4, [.swapCD]), (8, 3, 4, 1, 3, 4, [.swapPar 1 1]), (8, 3, 5, 1, 3, 5, [.swapPar 1 1]), (8, 3, 11, 1, 3, 4, [.swapCD, .swapPar 3 3]), (8, 3, 12, 1, 3, 5, [.swapPar 1 1, .swapPar 5 5]), (8, 4, 5, 1, 4, 5, [.swapPar 1 1]), (8, 4, 6, 1, 4, 6, [.swapPar 1 1]), (8, 4, 10, 1, 3, 4, [.swapPar 1 1, .swapPar 3 3]), (8, 4, 11, 1, 4, 11, [.swapPar 1 1]), (8, 4, 12, 1, 4, 5, [.swapPar 1 1, .swapPar 5 5]), (8, 4, 13, 1, 4, 13, [.swapPar 1 1]), (8, 5, 6, 1, 5, 6, [.swapPar 1 1]), (8, 5, 10, 1, 3, 5, [.swapPar 1 1, .swapPar 3 3]), (8, 5, 11, 1, 4, 5, [.swapCD, .swapPar 5 5]), (8, 5, 13, 1, 5, 6, [.swapCD, .swapPar 5 5]), (8, 6, 11, 1, 4, 13, [.swapCD]), (8, 6, 12, 1, 5, 6, [.swapPar 1 1, .swapPar 5 5]), (8, 10, 11, 1, 3, 4, [.swapCD]), (8, 10, 12, 1, 3, 5, [.swapCD]), (8, 11, 12, 1, 4, 5, [.swapCD]), (8, 11, 13, 1, 4, 6, [.swapCD]), (8, 12, 13, 1, 5, 6, [.swapCD]), (9, 0, 5, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 0, 6, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 0, 12, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 5 5]), (9, 0, 13, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (9, 4, 5, 1, 5, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 4, 6, 1, 4, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 4, 12, 1, 5, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 5 5]), (9, 4, 13, 1, 4, 13, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 5, 6, 1, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 5, 7, 1, 3, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 3 3]), (9, 5, 11, 1, 5, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (9, 5, 13, 1, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 5 5]), (9, 6, 7, 1, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 3 3]), (9, 6, 11, 1, 4, 13, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 6, 12, 1, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 5 5]), (9, 6, 13, 1, 4, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (9, 7, 12, 1, 3, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 7, 13, 1, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 11, 12, 1, 5, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 11, 13, 1, 4, 6, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (9, 12, 13, 1, 4, 5, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (10, 0, 1, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (10, 0, 6, 0, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (10, 0, 8, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 2 2]), (10, 0, 13, 0, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 3 3]), (10, 1, 7, 0, 2, 3, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (10, 6, 7, 0, 3, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0, .swapPar 3 3]), (10, 7, 8, 0, 2, 3, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (10, 7, 13, 0, 3, 4, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (11, 0, 1, 4, 0, 1, [.swapCD, .swapPar 0 0, .swapPar 1 1]), (11, 0, 8, 4, 0, 1, [.swapCD, .swapPar 0 0]), (11, 1, 2, 4, 1, 2, [.swapCD, .swapPar 1 1, .swapPar 2 2]), (11, 1, 7, 4, 0, 1, [.swapCD, .swapPar 1 1]), (11, 1, 9, 4, 1, 2, [.swapCD, .swapPar 1 1]), (11, 2, 8, 4, 1, 2, [.swapCD, .swapPar 2 2]), (11, 7, 8, 4, 0, 1, [.swapCD]), (11, 8, 9, 4, 1, 2, [.swapCD]), (12, 1, 2, 5, 1, 2, [.swapPar 5 5]), (12, 1, 9, 5, 1, 2, [.swapPar 5 5, .swapPar 2 2]), (12, 2, 8, 5, 1, 2, [.swapPar 5 5, .swapPar 1 1]), (12, 8, 9, 5, 1, 2, [.swapCD]), (13, 1, 2, 4, 1, 2, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2, .swapPar 1 1]), (13, 1, 9, 4, 1, 2, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 2 2]), (13, 2, 3, 4, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1, .swapPar 0 0]), (13, 2, 8, 4, 1, 2, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (13, 2, 10, 4, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 1 1]), (13, 3, 9, 4, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (13, 8, 9, 4, 1, 2, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD]), (13, 9, 10, 4, 0, 1, [.swapCD, .revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])]
  [(0, 3), (0, 10), (1, 4), (1, 5), (1, 11), (1, 12), (2, 5), (2, 6), (2, 12), (2, 13), (3, 7), (4, 8), (5, 8), (5, 9), (6, 9), (7, 10), (8, 11), (8, 12), (9, 12), (9, 13)]
  [([0, 2, 4, 7, 9, 11], some (0, [])), ([1, 3, 6, 8, 10, 13], some (0, [.revC, .rotC 3, .swapCD, .revC, .rotC 3, .swapCD])), ([5], none), ([12], none)]
  [([0, 2, 4, 7, 9, 11], .splitComps [([0, 2, 4], none), ([7, 9, 11], none)]
    [(0, 2, 45), (0, 4, 46), (2, 4, 47), (4, 11, 48)]
    [(0, 9, 0, 2, [.swapPar 2 2]), (0, 11, 0, 4, [.swapCD, .swapPar 0 0]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 11, 2, 4, [.swapCD, .swapPar 2 2]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 2, 4, [.swapPar 2 2]), (4, 11, 4, 11, [])]
    [])]

private lemma check_case_19 :
    checkProofNode certTable_19 7 [0, 1, 2, 3, 4, 6, 5] (List.range 14) proofTree_19 = true := by
  decide

private def certTable_20 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, false), (7, false), (14, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (8, false), (15, true), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (13, false), (14, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (5, true), (15, false), (8, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (11, false), (12, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (10, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (3, true), (9, true), (8, true)]), (1, [(0, false), (16, false), (14, true), (13, true), (6, true), (11, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (4, false), (5, false), (12, false), (7, false), (15, true), (16, true)]), (2, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (14, true), (8, false)]), (1, [(4, false), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, true), (6, true), (5, true), (15, false)]), (1, [(4, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (16, true), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (3, false), (16, false), (12, false), (13, false), (14, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (16, true), (4, false), (15, false)]), (1, [(3, false), (16, false), (14, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (4, true), (16, false), (15, false)]), (1, [(2, false), (3, false), (16, false), (14, true), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (13, false), (8, false)]), (1, [(5, false), (12, true), (11, true), (10, true), (9, true), (15, true), (14, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (6, true), (5, true), (16, false), (8, false)]), (1, [(4, false), (16, false), (7, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (16, false), (12, false), (13, false), (7, false)]), (1, [(2, false), (11, false), (16, true), (5, false), (6, false), (14, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (14, true), (16, true), (5, false), (12, false), (7, false)]), (1, [(2, false), (11, false), (6, false), (13, false), (16, true), (4, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, true), (16, false), (8, false)]), (1, [(5, false), (16, false), (7, true), (14, false), (15, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (14, true), (5, true), (12, true), (16, true), (7, false)]), (1, [(2, false), (11, false), (16, true), (6, true), (13, true), (4, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨0, [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (12, false), (5, true), (14, true), (7, false)])]⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (17, true), (18, false), (5, true), (13, false), (8, false), (15, false), (16, false), (10, false)]), (1, [(4, false), (12, true), (11, true), (10, true), (9, true), (14, true), (7, true), (6, true), (18, true), (17, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (6, true), (14, false), (9, false), (16, false), (17, false)]), (1, [(1, false), (19, false), (7, false), (8, false), (15, false), (10, false), (11, false), (12, false), (13, false), (5, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (15, false), (10, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (18, false), (4, true), (3, true), (11, true), (17, true), (16, true), (9, true), (14, true), (6, false), (19, true)]), (1, [(1, false), (18, false), (5, false), (13, true), (3, true), (11, true), (10, true), (9, true), (8, true), (7, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (13, false), (7, false), (15, false), (16, false)]), (1, [(2, false), (11, false), (4, true), (17, true), (18, false), (13, false), (7, false), (15, false), (16, false), (9, false)]), (1, [(3, false), (17, true), (18, false), (12, true), (5, false), (6, false), (14, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (5, false), (6, false), (14, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (13, true), (6, false), (7, false), (15, false), (9, false)]), (1, [(1, false), (19, false), (14, false), (8, false), (16, false), (17, false), (10, false), (11, false), (12, false), (5, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (14, false), (8, false), (16, false), (17, false)]), (1, [(1, false), (18, false), (4, true), (3, true), (10, true), (9, true), (15, true), (7, true), (6, true), (13, false), (19, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (6, false), (7, false), (15, false), (9, false)]), (1, [(1, false), (18, false), (5, false), (12, true), (11, true), (10, true), (17, true), (16, true), (8, true), (14, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(5, false), (6, false), (14, false), (8, false), (9, false), (10, false), (11, false), (12, false), (18, true), (17, false)]), (1, [(2, false), (3, false), (4, false), (17, true), (18, false), (13, false), (7, false), (15, false), (16, false), (9, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (5, true), (12, true), (3, true), (2, true), (19, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (19, false), (13, true), (4, true), (11, true), (10, true), (9, true), (8, true), (7, true), (6, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (19, false), (13, true), (4, true), (3, true), (2, true), (18, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (18, false), (5, true), (12, true), (11, true), (10, true), (17, true), (16, true), (15, true), (14, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (17, true), (18, false), (2, true), (11, false), (4, false), (13, false), (8, false), (15, false), (16, false)]), (1, [(1, false), (10, true), (16, true), (15, true), (14, true), (13, true), (12, true), (3, true), (18, true), (17, false)]), (1, [(5, false), (6, false), (7, false), (14, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (5, true), (4, true), (12, true), (2, false), (19, true), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (6, true), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (15, false), (10, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (18, true), (6, true), (19, false), (2, true), (12, false), (4, false), (14, false), (9, false), (16, false), (17, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (9, true), (14, true), (4, true), (3, true), (19, true), (6, false), (18, false)]), (1, [(5, false), (6, false), (7, false), (8, false), (15, false), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (17, true), (18, false), (6, true), (15, true), (8, true), (13, true), (3, true), (2, true), (10, true)]), (1, [(4, false), (18, false), (7, false), (14, false), (15, false), (16, false), (10, false), (11, false), (12, false)]), (1, [(1, false), (11, false), (12, false), (13, false), (14, false), (9, false), (16, true), (5, true), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (18, true), (5, false), (19, false), (7, true), (16, true), (9, true), (14, true), (3, true), (2, true), (11, true)]), (1, [(4, false), (5, false), (19, false), (8, false), (15, false), (16, false), (17, false), (11, false), (12, false), (13, false)]), (1, [(1, false), (12, false), (13, false), (14, false), (15, false), (10, false), (17, true), (6, true), (5, true), (18, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (6, false), (16, true), (9, true), (8, true), (19, true), (4, true), (3, true), (2, true), (11, true)]), (1, [(1, false), (12, false), (13, false), (14, false), (15, false), (10, false), (17, true), (7, false), (19, true), (5, false), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (14, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (17, true), (18, false), (3, true), (12, false), (13, false), (7, false), (15, false), (16, false)]), (1, [(0, false), (11, false), (2, true), (17, true), (18, false), (4, false), (13, false), (7, false), (15, false), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(5, false), (6, false), (14, false), (8, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, true), (8, true), (7, true), (6, true), (5, true), (13, true), (3, false), (19, true), (10, false)]), (1, [(2, false), (12, true), (11, true), (17, true), (16, true), (15, true), (14, true), (4, true), (19, true), (9, true), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (15, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (18, true), (9, true), (19, false), (3, true), (13, false), (14, false), (7, false), (16, false), (17, false)]), (1, [(0, false), (12, false), (2, true), (18, true), (9, true), (19, false), (4, false), (14, false), (7, false), (16, false), (17, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(5, false), (6, false), (15, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (17, true), (18, false), (7, true), (6, true), (15, true), (9, false)]), (1, [(5, false), (16, false), (10, false), (11, false), (12, false), (13, false), (14, false), (8, true), (18, true), (17, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (5, true), (4, true), (3, true), (19, false), (8, true), (7, true), (16, true), (10, false)]), (1, [(2, false), (19, false), (9, false), (15, true), (14, true), (13, true), (12, true), (11, true), (17, true), (6, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (8, true), (14, true), (4, true), (3, true), (18, false), (6, false), (16, true), (10, false)]), (1, [(2, false), (18, false), (5, true), (13, true), (12, true), (11, true), (17, true), (7, false), (15, false), (9, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (4, false), (5, false), (17, true), (18, false), (7, true), (14, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (13, false), (6, true), (17, true), (18, false), (8, false), (15, false), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (8, true), (15, false), (10, false)]), (1, [(2, false), (19, false), (9, false), (16, false), (17, false), (11, false), (12, false), (13, false), (14, false), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (8, true), (7, true), (18, true), (3, false), (4, false), (5, false), (16, true), (10, false)]), (1, [(2, false), (18, false), (6, true), (17, false), (11, false), (12, false), (13, false), (14, false), (15, false), (9, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (4, false), (5, false), (14, false), (7, true), (17, true), (18, false), (9, false)]), (1, [(0, false), (11, false), (3, false), (13, false), (6, false), (17, true), (18, false), (8, true), (15, false), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (8, false), (15, true), (6, true), (5, true), (4, true), (3, true), (19, false), (10, false)]), (1, [(2, false), (19, false), (9, true), (16, false), (17, false), (11, false), (12, false), (13, false), (14, false), (7, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (19, false), (9, true), (8, true), (18, true), (3, false), (4, false), (14, false), (6, true), (17, false)]), (1, [(0, false), (12, false), (4, false), (5, false), (16, true), (15, true), (7, false), (18, true), (2, true), (19, false), (10, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (17, true), (18, false), (8, true), (7, true), (6, true), (16, false)]), (1, [(5, false), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (18, true), (17, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (5, true), (4, true), (3, true), (19, false), (9, true), (8, true), (7, true), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (6, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (12, false), (4, false), (5, false), (18, true), (2, true), (19, false), (9, true), (8, true), (7, true), (17, false)]), (1, [(2, false), (18, false), (6, false), (16, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (19, true)]), (1, [(1, false), (2, false), (3, false), (13, false), (14, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, false), (4, false), (15, true), (7, true), (6, true), (17, true), (18, false), (9, false)]), (1, [(5, false), (17, true), (18, false), (8, true), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true)]), (1, [(1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (7, false), (8, false), (9, false), (19, true), (3, false), (4, false), (5, false), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (6, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (9, true), (8, true), (7, true), (18, true), (3, false), (4, false), (5, false), (17, false)]), (1, [(2, false), (18, false), (6, true), (16, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, false), (4, false), (15, true), (14, true), (13, true), (18, true), (17, false), (8, false)]), (1, [(5, false), (6, false), (7, false), (17, true), (18, false), (12, true), (11, true), (10, true), (9, true), (16, true)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (12, false), (5, false), (16, true), (7, true), (14, true), (19, true), (2, true), (18, false), (9, false)]), (1, [(2, false), (19, false), (13, true), (4, true), (11, true), (10, true), (17, true), (6, false), (15, false), (8, false), (18, true)]), (1, [(1, false), (2, false), (3, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (13, true), (12, true), (3, true), (18, false), (8, true), (15, true), (6, true), (17, false)]), (1, [(2, false), (18, false), (9, false), (10, false), (11, false), (4, false), (5, false), (16, true), (7, true), (14, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, false), (4, false), (5, false), (17, true), (18, false), (13, false), (7, false), (8, false)]), (1, [(6, false), (14, false), (15, false), (16, false), (9, false), (10, false), (11, false), (12, false), (18, true), (17, false)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (14, false), (8, false), (9, false)]), (1, [(2, false), (19, false), (13, true), (12, true), (11, true), (10, true), (17, true), (16, true), (15, true), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, false), (12, false), (5, false), (6, false), (18, true), (2, true), (19, false), (14, false), (8, false), (9, false)]), (1, [(1, false), (19, false), (13, true), (4, true), (3, true), (18, false), (7, false), (15, false), (16, false), (17, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, false), (4, false), (17, true), (18, false), (13, false), (7, false), (15, false), (16, false)]), (1, [(5, false), (6, false), (14, false), (8, false), (9, false), (10, false), (11, false), (12, false), (18, true), (17, false)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (5, true), (4, true), (3, true), (19, false), (14, false), (8, false), (16, false), (17, false)]), (1, [(2, false), (19, false), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true), (7, true), (6, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (13, true), (12, true), (3, true), (18, false), (6, false), (7, false), (15, false), (9, false)]), (1, [(2, false), (18, false), (5, true), (4, true), (11, true), (10, true), (17, true), (16, true), (8, true), (14, true), (19, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, false), (6, true), (5, true), (14, true), (8, false)]), (1, [(1, false), (16, false), (6, false), (7, false), (8, false), (15, true), (4, true), (3, true), (10, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (2, true), (16, false), (4, true), (12, false), (7, false), (14, false), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (16, true), (4, false), (15, false)]), (1, [(0, false), (9, false), (2, false), (3, false), (16, false), (14, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (14, true), (5, false), (6, false), (7, false)]), (1, [(0, false), (9, false), (10, false), (11, false), (6, false), (13, false), (4, true), (16, false), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (14, true), (16, true), (5, false), (12, false), (7, false)]), (1, [(0, false), (9, false), (2, false), (11, false), (12, false), (13, false), (16, true), (4, true), (15, false)])]⟩
]

private def proofTree_20 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 9), (0, 10), (1, 3), (1, 4), (1, 5), (1, 6), (1, 10), (1, 11), (1, 12), (1, 13), (2, 6), (2, 7), (2, 13), (3, 4), (3, 7), (3, 8), (4, 8), (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (8, 10), (8, 11), (8, 12), (8, 13), (9, 13), (12, 13)]
  [(0, 1, 0), (0, 4, 1), (0, 5, 2), (0, 6, 3), (0, 12, 4), (0, 13, 5), (3, 5, 6), (3, 6, 7), (3, 10, 8), (3, 12, 9), (3, 13, 10), (4, 5, 11), (4, 6, 12), (4, 10, 13), (4, 12, 14), (5, 6, 15), (6, 10, 16)]
  [(0, 1, 0, 1, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 11, 0, 5, [.swapPar 5 4]), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 2, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (2, 3, 0, 13, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 4, 0, 12, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 5, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 5 4]), (2, 8, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 10, 0, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 11, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 12, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 5, 3, 5, []), (3, 6, 3, 6, []), (3, 9, 0, 13, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (3, 10, 3, 10, []), (3, 11, 3, 5, [.swapPar 5 4]), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 5, 4, 5, []), (4, 6, 4, 6, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 0, 12, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (4, 10, 4, 10, []), (4, 11, 4, 5, [.swapPar 5 4]), (4, 12, 4, 12, []), (4, 13, 3, 12, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (5, 6, 5, 6, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 9, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (5, 10, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (5, 12, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (5, 13, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 10, 6, 10, []), (6, 11, 5, 6, [.swapPar 5 4]), (6, 12, 4, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (6, 13, 3, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (7, 8, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 11, 0, 5, [.swapPar 0 0, .swapPar 5 4]), (7, 12, 0, 12, [.swapPar 0 0]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 10, 0, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 11, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 12, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 11, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 12, 4, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 13, 3, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (11, 12, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (11, 13, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [(0, 2, 17), (0, 3, 17), (0, 10, 18), (1, 3, 17), (1, 4, 17), (1, 5, 17), (1, 6, 17)]
  [(0, 9, 0, 2, [.swapPar 2 2]), (0, 10, 0, 10, []), (1, 10, 1, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 11, 1, 5, [.swapPar 5 4]), (1, 12, 1, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 13, 1, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 13, 0, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 1, 3, [.swapPar 1 1]), (4, 8, 1, 4, [.swapPar 1 1]), (5, 8, 1, 5, [.swapPar 1 1]), (6, 8, 1, 6, [.swapPar 1 1]), (6, 9, 0, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [(0, 2, 3, 19, 20, 21), (0, 2, 10, 22, 23, 24), (0, 3, 10, 25, 26, 27), (1, 3, 5, 37, 38, 39), (1, 3, 6, 46, 47, 48), (1, 3, 10, 58, 59, 60), (1, 4, 5, 40, 41, 42), (1, 4, 6, 49, 50, 51), (1, 4, 10, 55, 56, 57), (1, 5, 6, 43, 44, 45), (1, 6, 10, 52, 53, 54), (3, 0, 1, 28, 29, 30), (3, 0, 4, 31, 32, 33), (6, 1, 2, 34, 35, 36)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 10, 0, 2, 10, []), (0, 3, 9, 0, 2, 3, [.swapPar 2 2]), (0, 3, 10, 0, 3, 10, []), (0, 9, 10, 0, 2, 10, [.swapPar 2 2]), (1, 3, 5, 1, 3, 5, []), (1, 3, 6, 1, 3, 6, []), (1, 3, 10, 1, 3, 10, []), (1, 3, 11, 1, 3, 5, [.swapPar 5 4]), (1, 4, 5, 1, 4, 5, []), (1, 4, 6, 1, 4, 6, []), (1, 4, 10, 1, 4, 10, []), (1, 4, 11, 1, 4, 5, [.swapPar 5 4]), (1, 5, 6, 1, 5, 6, []), (1, 5, 10, 1, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 5 4]), (1, 5, 12, 1, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 5 4]), (1, 5, 13, 1, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 5 4]), (1, 6, 10, 1, 6, 10, []), (1, 6, 11, 1, 5, 6, [.swapPar 5 4]), (1, 6, 12, 1, 4, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 6, 13, 1, 3, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 10, 11, 1, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 10, 12, 1, 4, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 10, 13, 1, 3, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 11, 12, 1, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 11, 13, 1, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (2, 0, 6, 0, 2, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (2, 0, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (2, 6, 7, 0, 2, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 6, 13, 0, 3, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 7, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 0, 1, 3, 0, 1, []), (3, 0, 4, 3, 0, 4, []), (3, 0, 8, 3, 0, 1, [.swapPar 1 1]), (3, 1, 7, 3, 0, 1, [.swapPar 0 0]), (3, 4, 7, 3, 0, 4, [.swapPar 0 0]), (3, 7, 8, 3, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (6, 1, 2, 6, 1, 2, []), (6, 1, 9, 6, 1, 2, [.swapPar 2 2]), (6, 2, 8, 6, 1, 2, [.swapPar 1 1]), (6, 8, 9, 6, 1, 2, [.swapPar 1 1, .swapPar 2 2]), (7, 2, 3, 0, 2, 3, [.swapPar 0 0]), (7, 2, 10, 0, 2, 10, [.swapPar 0 0]), (7, 3, 9, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (7, 3, 10, 0, 3, 10, [.swapPar 0 0]), (7, 9, 10, 0, 2, 10, [.swapPar 0 0, .swapPar 2 2]), (8, 3, 5, 1, 3, 5, [.swapPar 1 1]), (8, 3, 6, 1, 3, 6, [.swapPar 1 1]), (8, 3, 10, 1, 3, 10, [.swapPar 1 1]), (8, 3, 11, 1, 3, 5, [.swapPar 1 1, .swapPar 5 4]), (8, 4, 5, 1, 4, 5, [.swapPar 1 1]), (8, 4, 6, 1, 4, 6, [.swapPar 1 1]), (8, 4, 10, 1, 4, 10, [.swapPar 1 1]), (8, 4, 11, 1, 4, 5, [.swapPar 1 1, .swapPar 5 4]), (8, 5, 6, 1, 5, 6, [.swapPar 1 1]), (8, 5, 10, 1, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (8, 5, 12, 1, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (8, 5, 13, 1, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (8, 6, 10, 1, 6, 10, [.swapPar 1 1]), (8, 6, 11, 1, 5, 6, [.swapPar 1 1, .swapPar 5 4]), (8, 6, 12, 1, 4, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 6, 13, 1, 3, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 10, 11, 1, 5, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 10, 12, 1, 4, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 10, 13, 1, 3, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 11, 12, 1, 4, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 11, 13, 1, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 0, 6, 0, 2, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (9, 0, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (9, 6, 7, 0, 2, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 6, 13, 0, 3, 10, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 7, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 0, 1, 6, 1, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2, .swapPar 1 1]), (10, 0, 8, 6, 1, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (10, 1, 7, 6, 1, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (10, 7, 8, 6, 1, 2, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (13, 1, 2, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 0 0]), (13, 1, 9, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (13, 2, 8, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (13, 2, 12, 3, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (13, 8, 9, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (13, 9, 12, 3, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [(0, 2), (0, 3), (0, 9), (0, 10), (1, 5), (1, 6), (1, 10), (1, 11), (2, 6), (2, 7), (2, 13), (3, 7), (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (8, 10), (8, 11), (9, 13)]
  [([0], none), ([1, 3, 4, 8, 12, 13], some (0, [])), ([2], none), ([5], none), ([6], none), ([7], none), ([9], none), ([10], none), ([11], none)]
  [([1, 3, 4, 8, 12, 13], .splitComps [([1, 3, 4], none), ([8, 12, 13], none)]
    [(1, 3, 62), (1, 4, 61), (3, 12, 63), (3, 13, 64), (4, 12, 65)]
    [(1, 12, 1, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (1, 13, 1, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (3, 8, 1, 3, [.swapPar 1 1]), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 8, 1, 4, [.swapPar 1 1]), (4, 12, 4, 12, []), (4, 13, 3, 12, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
    [])]

private lemma check_case_20 :
    checkProofNode certTable_20 7 [0, 1, 2, 3, 5, 6, 4] (List.range 14) proofTree_20 = true := by
  decide

private def certTable_21 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(1, false), (9, true), (15, true), (14, true), (7, false), (12, true), (4, true), (3, true), (16, true)]), (1, [(0, false), (16, false), (2, true), (10, false), (11, false), (5, false), (6, false), (13, true), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (14, true), (7, false), (12, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (4, false), (15, false), (8, true), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (14, false), (4, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (3, false), (12, false), (13, false), (5, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (14, true), (7, false), (8, false)]), (1, [(4, false), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, true), (6, true), (5, true), (15, false)]), (1, [(4, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (16, true), (4, false), (14, true), (13, true), (7, false)]), (1, [(3, false), (16, false), (12, false), (6, true), (5, true), (15, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (4, true), (16, false), (15, false)]), (1, [(3, false), (16, false), (14, true), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (13, true), (8, false)]), (1, [(5, false), (14, false), (15, false), (9, false), (10, false), (11, false), (12, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-2 : Int), [(1, [(2, false), (12, false), (4, true), (17, true), (18, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(3, false), (17, true), (18, false), (5, true), (13, false), (14, false), (15, false), (16, false), (10, false), (11, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (19, false), (7, false), (8, false), (9, false), (10, false), (11, false), (3, false), (13, false), (5, true), (18, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (19, false), (6, true), (14, false), (15, false), (16, false), (17, false), (11, false), (12, false), (4, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (18, false), (4, true), (3, true), (11, true), (17, true), (8, false), (9, false), (14, true), (6, false), (19, true)]), (1, [(1, false), (18, false), (5, false), (13, true), (12, true), (11, true), (10, true), (15, false), (16, false), (7, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(4, false), (17, true), (18, false), (13, false), (14, false), (6, true), (16, false), (9, false), (10, false), (11, false)]), (1, [(3, false), (12, false), (18, true), (17, false), (5, false), (15, true), (14, true), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (7, true), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (19, false), (13, true), (4, true), (11, true), (10, true), (9, true), (15, false), (7, true), (6, true), (18, true)]), (1, [(0, false), (18, false), (5, true), (12, true), (3, true), (2, true), (19, false), (14, false), (8, true), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (18, false), (5, true), (4, true), (11, true), (10, true), (17, true), (7, false), (15, true), (14, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (18, false), (6, false), (16, true), (8, false), (9, false), (10, false), (3, false), (12, false), (13, false), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(0, false), (17, true), (18, false), (2, true), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(1, false), (10, true), (16, true), (15, true), (14, true), (13, true), (12, true), (3, true), (18, true), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false)]), (1, [(0, false), (18, true), (6, false), (19, false), (2, true), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (6, true), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (18, true), (6, true), (19, false), (2, true), (12, false), (4, false), (14, false), (9, true), (8, true), (17, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (6, false), (18, false)]), (1, [(5, false), (6, false), (7, false), (16, true), (15, true), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (18, false), (8, false), (14, false), (6, true), (16, false)]), (1, [(0, false), (17, true), (5, false), (6, false), (7, false), (8, false), (13, true), (3, true), (2, true), (10, true)]), (1, [(4, false), (5, false), (15, true), (14, true), (9, false), (10, false), (11, false), (12, false)]), (1, [(1, false), (11, false), (12, false), (13, false), (9, false), (16, true), (15, true), (7, false), (18, true), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (19, false), (9, false), (15, false), (7, true), (17, false)]), (1, [(0, false), (18, true), (5, false), (6, false), (7, false), (8, false), (9, false), (14, true), (3, true), (2, true), (11, true)]), (1, [(4, false), (5, false), (6, false), (16, true), (15, true), (10, false), (11, false), (12, false), (13, false)]), (1, [(1, false), (12, false), (13, false), (14, false), (10, false), (17, true), (16, true), (8, false), (19, true), (5, true), (18, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (6, false), (7, false), (15, true), (9, true), (19, true), (4, true), (3, true), (2, true), (11, true)]), (1, [(1, false), (12, false), (13, false), (14, false), (10, false), (17, true), (16, true), (8, false), (19, true), (5, false), (18, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, false), (13, false), (5, true), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (16, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (6, true), (13, false), (4, true), (16, false), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (14, true), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (16, false), (4, true), (12, false), (7, true), (6, true), (15, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (2, true), (16, false), (6, false), (7, false), (12, true), (4, false), (15, false)]), (1, [(2, false), (10, true), (9, true), (8, true), (13, false), (14, false), (5, false), (16, true)]), (1, [(1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (14, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (7, true), (6, true), (16, true), (4, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (14, true), (5, true), (16, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (12, false), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩
]

private def proofTree_21 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 9), (0, 10), (1, 3), (1, 4), (1, 5), (1, 6), (1, 10), (1, 11), (1, 12), (1, 13), (2, 6), (2, 7), (2, 13), (3, 5), (3, 7), (3, 8), (3, 11), (4, 6), (4, 8), (4, 10), (5, 8), (5, 13), (6, 8), (6, 9), (6, 12), (7, 9), (7, 10), (8, 10), (8, 11), (8, 12), (8, 13), (9, 13), (10, 12), (11, 13)]
  [(0, 1, 0), (0, 4, 1), (0, 6, 2), (3, 4, 3), (3, 6, 4), (3, 10, 5), (3, 13, 6), (4, 5, 7)]
  [(0, 1, 0, 1, []), (0, 4, 0, 4, []), (0, 5, 0, 4, [.swapCD, .swapPar 0 0, .swapPar 4 5]), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 11, 0, 4, [.swapCD, .swapPar 0 0]), (0, 12, 0, 4, [.swapPar 4 5]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 2, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 3, 0, 6, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 4, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 4 5]), (2, 5, 0, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 8, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (2, 10, 0, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 11, 0, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (2, 12, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 4, 3, 4, []), (3, 6, 3, 6, []), (3, 9, 0, 6, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 10, 3, 10, []), (3, 12, 3, 4, [.swapPar 4 5]), (3, 13, 3, 13, []), (4, 5, 4, 5, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (4, 11, 4, 5, [.swapPar 5 4]), (4, 13, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (5, 6, 3, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (5, 7, 0, 4, [.swapCD, .swapPar 4 5]), (5, 9, 0, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (5, 10, 3, 4, [.swapCD, .swapPar 4 5]), (5, 12, 4, 5, [.swapPar 4 5]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 10, 3, 13, [.swapCD]), (6, 11, 3, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (6, 13, 3, 10, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (7, 8, 0, 1, [.swapCD]), (7, 11, 0, 4, [.swapCD]), (7, 12, 0, 4, [.swapPar 0 0, .swapPar 4 5]), (7, 13, 0, 6, [.swapCD]), (8, 9, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 10, 0, 6, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (9, 11, 0, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 4 5]), (9, 12, 0, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 11, 3, 4, [.swapCD]), (10, 13, 3, 6, [.swapCD]), (11, 12, 4, 5, [.swapCD]), (12, 13, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [(0, 2, 8), (0, 3, 8), (1, 3, 8), (1, 4, 8), (3, 5, 8)]
  [(0, 9, 0, 2, [.swapPar 2 2]), (0, 10, 0, 3, [.swapCD, .swapPar 0 0]), (1, 10, 1, 3, [.swapCD, .swapPar 1 1]), (1, 11, 1, 4, [.swapCD, .swapPar 1 1]), (1, 12, 1, 4, [.swapPar 4 5]), (1, 13, 1, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 13, 0, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 1, 3, [.swapPar 1 1]), (3, 11, 3, 5, [.swapPar 5 4]), (4, 8, 1, 4, [.swapPar 1 1]), (4, 10, 3, 5, [.swapCD, .swapPar 5 4]), (5, 8, 1, 4, [.swapCD, .swapPar 4 5]), (5, 13, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (6, 8, 1, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (6, 9, 0, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (6, 12, 3, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4])]
  [(0, 2, 3, 9, 10, 11), (0, 3, 10, 12, 13, 14), (3, 0, 1, 15, 16, 17), (3, 0, 5, 18, 19, 20)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 10, 0, 2, 3, [.swapCD, .swapPar 0 0, .swapPar 2 2]), (0, 3, 9, 0, 2, 3, [.swapPar 2 2]), (0, 3, 10, 0, 3, 10, []), (0, 9, 10, 0, 2, 3, [.swapCD, .swapPar 0 0]), (2, 0, 6, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 0, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (2, 6, 7, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (2, 6, 13, 0, 3, 10, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (2, 7, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (3, 0, 1, 3, 0, 1, []), (3, 0, 5, 3, 0, 5, []), (3, 0, 8, 3, 0, 1, [.swapPar 1 1]), (3, 0, 11, 3, 0, 5, [.swapPar 5 4]), (3, 1, 7, 3, 0, 1, [.swapPar 0 0]), (3, 5, 7, 3, 0, 5, [.swapPar 0 0]), (3, 7, 8, 3, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (3, 7, 11, 3, 0, 5, [.swapPar 0 0, .swapPar 5 4]), (6, 1, 2, 3, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (6, 1, 9, 3, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (6, 2, 4, 3, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (6, 2, 8, 3, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (6, 2, 12, 3, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (6, 4, 9, 3, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (6, 8, 9, 3, 0, 1, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 0 0]), (6, 9, 12, 3, 0, 5, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 5 4]), (7, 2, 3, 0, 2, 3, [.swapPar 0 0]), (7, 2, 10, 0, 2, 3, [.swapCD, .swapPar 2 2]), (7, 3, 9, 0, 2, 3, [.swapPar 0 0, .swapPar 2 2]), (7, 3, 10, 0, 3, 10, [.swapPar 0 0]), (7, 9, 10, 0, 2, 3, [.swapCD]), (9, 0, 6, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (9, 0, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 2 2]), (9, 6, 7, 0, 2, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 2 2]), (9, 6, 13, 0, 3, 10, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (9, 7, 13, 0, 2, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 0, 1, 3, 0, 1, [.swapCD, .swapPar 0 0, .swapPar 1 1]), (10, 0, 4, 3, 0, 5, [.swapCD, .swapPar 0 0, .swapPar 5 4]), (10, 0, 8, 3, 0, 1, [.swapCD, .swapPar 0 0]), (10, 0, 12, 3, 0, 5, [.swapCD, .swapPar 0 0]), (10, 1, 7, 3, 0, 1, [.swapCD, .swapPar 1 1]), (10, 4, 7, 3, 0, 5, [.swapCD, .swapPar 5 4]), (10, 7, 8, 3, 0, 1, [.swapCD]), (10, 7, 12, 3, 0, 5, [.swapCD]), (13, 1, 2, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1, .swapPar 0 0]), (13, 1, 9, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (13, 2, 5, 3, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0, .swapPar 5 4]), (13, 2, 8, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (13, 2, 11, 3, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (13, 5, 9, 3, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4]), (13, 8, 9, 3, 0, 1, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (13, 9, 11, 3, 0, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
  [(0, 2), (0, 3), (0, 9), (0, 10), (2, 6), (2, 7), (2, 13), (3, 7), (6, 9), (7, 9), (7, 10), (9, 13)]
  [([0], none), ([1, 3, 4, 5, 6, 8, 10, 11, 12, 13], some (0, [])), ([2], none), ([7], none), ([9], none)]
  [([1, 3, 4, 5, 6, 8, 10, 11, 12, 13], .splitComps [([1], none), ([3, 5, 11, 13], some (0, [])), ([4, 6, 10, 12], some (0, [.swapCD])), ([8], none)]
    [(1, 3, 23), (1, 4, 24), (3, 4, 25), (3, 6, 4), (3, 10, 5), (4, 5, 26)]
    [(1, 3, 1, 3, []), (1, 4, 1, 4, []), (1, 5, 1, 4, [.swapCD, .swapPar 1 1, .swapPar 4 5]), (1, 6, 1, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (1, 10, 1, 3, [.swapCD, .swapPar 1 1]), (1, 11, 1, 4, [.swapCD, .swapPar 1 1]), (1, 12, 1, 4, [.swapPar 4 5]), (1, 13, 1, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (3, 4, 3, 4, []), (3, 6, 3, 6, []), (3, 8, 1, 3, [.swapPar 1 1]), (3, 10, 3, 10, []), (3, 12, 3, 4, [.swapPar 4 5]), (4, 5, 4, 5, []), (4, 8, 1, 4, [.swapPar 1 1]), (4, 11, 4, 5, [.swapPar 5 4]), (4, 13, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (5, 6, 3, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (5, 8, 1, 4, [.swapCD, .swapPar 4 5]), (5, 10, 3, 4, [.swapCD, .swapPar 4 5]), (5, 12, 4, 5, [.swapPar 4 5]), (6, 8, 1, 3, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 1 1]), (6, 11, 3, 4, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 4 5]), (6, 13, 3, 10, [.revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (8, 10, 1, 3, [.swapCD]), (8, 11, 1, 4, [.swapCD]), (8, 12, 1, 4, [.swapPar 1 1, .swapPar 4 5]), (8, 13, 1, 3, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD]), (10, 11, 3, 4, [.swapCD]), (10, 13, 3, 6, [.swapCD]), (11, 12, 4, 5, [.swapCD]), (12, 13, 3, 4, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD])]
    [([3, 5, 11, 13], .splitComps [([3, 5], none), ([11, 13], none)]
      [(3, 5, 21), (3, 13, 22)]
      [(3, 11, 3, 5, [.swapPar 5 4]), (3, 13, 3, 13, []), (5, 13, 3, 5, [.swapCD, .revC, .rotC 4, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 5 4])]
      [])])]

private lemma check_case_21 :
    checkProofNode certTable_21 7 [0, 1, 2, 3, 6, 5, 4] (List.range 14) proofTree_21 = true := by
  decide

private def certTable_22 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, false), (14, false), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (8, false), (15, true), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (4, true), (12, true), (6, false), (7, false), (8, false)]), (1, [(3, false), (13, false), (14, false), (15, false), (9, false), (10, false), (11, false), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (5, true), (4, true), (13, false), (7, true), (15, false)]), (1, [(3, false), (12, true), (11, true), (10, true), (9, true), (8, true), (14, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, true), (5, true), (4, true), (13, false), (8, false)]), (1, [(3, false), (12, true), (11, true), (10, true), (9, true), (15, true), (14, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (12, true), (5, false), (14, true), (7, false)]), (1, [(2, false), (16, false), (11, false), (4, true), (13, false), (6, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (3, true), (16, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (16, false), (12, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (4, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(3, false), (16, false), (5, true), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (13, false), (7, true), (16, true), (4, false), (5, false), (15, false)]), (1, [(3, false), (16, false), (6, true), (14, true), (8, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, true), (12, false), (16, true), (5, false), (14, true), (7, false)]), (1, [(2, false), (11, true), (4, false), (16, false), (13, false), (6, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, false), (16, false), (14, true), (5, true), (11, false), (12, false), (7, false)]), (1, [(0, false), (9, false), (10, false), (5, false), (6, false), (12, true), (3, true), (16, false), (15, false)])]⟩,
  ⟨(-2 : Int), [(1, [(2, false), (12, false), (6, true), (18, true), (17, false), (4, false), (14, false), (8, true), (16, false), (10, false)]), (1, [(3, false), (17, true), (18, false), (5, true), (13, true), (7, false), (15, true), (9, false), (10, false), (11, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (6, true), (14, true), (8, false), (9, false), (10, false)]), (1, [(1, false), (19, false), (7, false), (13, true), (12, true), (11, true), (17, true), (16, true), (15, true), (5, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (19, false), (6, true), (5, true), (18, true), (2, false), (3, false), (13, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (18, false), (4, true), (12, true), (11, true), (17, true), (16, true), (15, true), (14, true), (7, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (13, true), (5, true), (17, true), (18, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(4, false), (17, true), (18, false), (6, true), (12, true), (11, true), (10, true), (16, true), (15, true), (14, true)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (6, false), (7, false), (19, true), (2, false), (3, false), (4, false), (15, false), (9, true), (17, false)]), (1, [(1, false), (19, false), (8, false), (16, true), (10, false), (11, false), (12, false), (13, false), (14, false), (5, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (19, false), (7, true), (6, true), (18, true), (2, false), (3, false), (4, false), (15, false), (9, true), (17, false)]), (1, [(1, false), (18, false), (5, true), (14, true), (13, true), (12, true), (11, true), (10, true), (16, false), (8, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(3, false), (17, true), (18, false), (6, true), (5, true), (14, false), (8, true), (16, false), (10, false), (11, false)]), (1, [(2, false), (12, false), (13, false), (4, true), (17, true), (18, false), (7, false), (15, true), (9, false), (10, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (7, true), (6, true), (15, false), (9, true), (17, false)]), (1, [(1, false), (19, false), (8, false), (16, true), (10, false), (11, false), (12, false), (13, false), (14, false), (5, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (18, false), (4, true), (12, true), (11, true), (17, true), (9, false), (15, true), (6, false), (7, false), (19, true)]), (1, [(1, false), (18, false), (5, false), (14, true), (13, true), (3, true), (11, true), (10, true), (16, false), (8, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(4, false), (12, true), (11, true), (10, true), (9, true), (16, true), (15, true), (14, true), (18, true), (17, false)]), (1, [(2, false), (3, false), (17, true), (18, false), (13, true), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (18, false), (4, true), (3, true), (2, true), (19, false), (14, true), (13, true), (7, false), (16, true), (9, false)]), (1, [(0, false), (18, false), (5, false), (6, false), (12, true), (3, true), (2, true), (19, false), (15, false), (8, true), (17, false)]), (1, [(1, false), (19, false), (15, false), (16, false), (17, false), (10, false), (11, false), (12, false), (13, false), (5, true), (18, true)]), (1, [(1, false), (19, false), (14, true), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false), (4, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (18, false), (4, true), (3, true), (10, true), (9, true), (8, true), (7, true), (6, true), (14, false), (19, true)]), (1, [(1, false), (18, false), (5, false), (13, true), (12, true), (11, true), (10, true), (17, true), (16, true), (15, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(2, false), (3, false), (4, false), (5, false), (17, true), (18, false), (14, false), (15, false), (16, false), (9, false)]), (1, [(6, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (18, true), (17, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (6, true), (5, true), (4, true), (3, true), (2, true), (19, false), (15, false), (8, true), (17, false)]), (1, [(1, false), (19, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (16, false), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (19, false), (14, true), (5, false), (12, true), (3, true), (2, true), (18, false), (7, false), (8, false), (9, false)]), (1, [(1, false), (18, false), (6, true), (13, false), (4, true), (11, true), (10, true), (17, true), (16, true), (15, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (17, true), (18, false), (2, true), (11, false), (12, false), (5, true), (14, false), (8, true), (16, false)]), (1, [(4, false), (13, true), (6, false), (7, false), (15, true), (9, false), (10, false), (11, false)]), (1, [(1, false), (10, true), (16, true), (15, true), (14, true), (13, true), (12, true), (3, true), (18, true), (17, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (6, true), (5, true), (4, true), (12, true), (2, false), (19, true), (8, false), (9, false), (10, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (7, true), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (18, true), (7, true), (19, false), (2, true), (12, false), (13, false), (5, true), (15, false), (9, true), (17, false)]), (1, [(1, false), (11, true), (17, true), (16, true), (15, true), (14, true), (13, true), (3, true), (19, true), (7, false), (18, false)]), (1, [(4, false), (14, true), (6, false), (7, false), (8, false), (16, true), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (5, true), (13, false), (7, true), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (4, false), (13, false), (7, true), (6, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (6, false), (15, false), (8, true), (13, true), (4, true), (16, true)]), (1, [(3, false), (4, false), (13, false), (14, false), (15, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (4, true), (13, false), (6, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (4, true), (13, false), (6, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (5, false), (6, false), (12, true), (3, true), (16, false), (15, false)]), (1, [(2, false), (16, false), (14, true), (5, true), (4, true), (12, false), (7, false), (8, false), (9, false)])]⟩
]

private def proofTree_22 : ProofNode :=
  .cherryPrune [(0, 2), (0, 3), (0, 4), (0, 9), (0, 10), (0, 11), (1, 4), (1, 5), (1, 6), (1, 11), (1, 12), (1, 13), (2, 6), (2, 7), (2, 13), (3, 7), (4, 7), (4, 8), (5, 8), (6, 8), (6, 9), (7, 9), (7, 10), (7, 11), (8, 11), (8, 12), (8, 13), (9, 13)]
  [(0, 1, 0), (0, 5, 1), (0, 6, 2), (2, 3, 3), (2, 4, 4), (2, 5, 5), (2, 9, 6), (2, 11, 7), (3, 4, 8), (3, 5, 9), (4, 11, 10)]
  [(0, 1, 0, 1, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 12, 0, 5, [.swapPar 5 5]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 2, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 3, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 10, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 5]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 5, 2, 5, []), (2, 8, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 9, 2, 9, []), (2, 10, 2, 3, [.swapPar 3 3]), (2, 11, 2, 11, []), (2, 12, 2, 5, [.swapPar 5 5]), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 6, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 8, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (3, 9, 2, 3, [.swapCD, .swapPar 3 3]), (3, 11, 3, 4, [.swapCD, .swapPar 3 3]), (3, 12, 3, 5, [.swapPar 5 5]), (3, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 5]), (4, 5, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 6, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 9, 2, 11, [.swapCD]), (4, 10, 3, 4, [.swapPar 3 3]), (4, 11, 4, 11, []), (4, 12, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (4, 13, 2, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 6, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 9, 2, 5, [.swapCD, .swapPar 5 5]), (5, 10, 3, 5, [.swapPar 3 3]), (5, 11, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (5, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 10, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 5]), (6, 11, 2, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 12, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (6, 13, 2, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 0, 1, [.swapCD]), (7, 12, 0, 5, [.swapCD]), (7, 13, 0, 6, [.swapCD]), (8, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 10, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 2, 3, [.swapCD]), (9, 11, 2, 4, [.swapCD]), (9, 12, 2, 5, [.swapCD]), (10, 11, 3, 4, [.swapCD]), (10, 12, 3, 5, [.swapCD]), (10, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 12, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 13, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (12, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [(0, 2, 11), (0, 3, 11), (0, 4, 11), (2, 13, 12)]
  [(0, 9, 0, 2, [.swapCD, .swapPar 0 0]), (0, 10, 0, 3, [.swapPar 3 3]), (0, 11, 0, 4, [.swapCD, .swapPar 0 0]), (1, 11, 0, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 12, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (1, 13, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 8, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (6, 8, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (6, 9, 2, 13, [.swapCD])]
  [(0, 2, 3, 13, 14, 15), (0, 2, 4, 19, 20, 21), (0, 2, 11, 22, 23, 24), (0, 3, 4, 16, 17, 18), (0, 4, 11, 25, 26, 27), (4, 0, 1, 28, 29, 30)]
  [(0, 2, 3, 0, 2, 3, []), (0, 2, 4, 0, 2, 4, []), (0, 2, 10, 0, 2, 3, [.swapPar 3 3]), (0, 2, 11, 0, 2, 11, []), (0, 3, 4, 0, 3, 4, []), (0, 3, 9, 0, 2, 3, [.swapCD, .swapPar 0 0, .swapPar 3 3]), (0, 3, 11, 0, 3, 4, [.swapCD, .swapPar 0 0, .swapPar 3 3]), (0, 4, 9, 0, 2, 11, [.swapCD, .swapPar 0 0]), (0, 4, 10, 0, 3, 4, [.swapPar 3 3]), (0, 4, 11, 0, 4, 11, []), (0, 9, 10, 0, 2, 3, [.swapCD, .swapPar 0 0]), (0, 9, 11, 0, 2, 4, [.swapCD, .swapPar 0 0]), (0, 10, 11, 0, 3, 4, [.swapCD, .swapPar 0 0]), (1, 4, 5, 0, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 4, 6, 0, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 4, 11, 0, 4, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 4, 12, 0, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (1, 4, 13, 0, 2, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 5, 6, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 5, 11, 0, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (1, 5, 13, 0, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (1, 6, 11, 0, 2, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 6, 12, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (1, 11, 12, 0, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 11, 13, 0, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 12, 13, 0, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 0, 1, 4, 0, 1, []), (4, 0, 8, 4, 0, 1, [.swapPar 1 1]), (4, 1, 7, 4, 0, 1, [.swapPar 0 0]), (4, 7, 8, 4, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 2, 3, 0, 2, 3, [.swapPar 0 0]), (7, 2, 4, 0, 2, 4, [.swapPar 0 0]), (7, 2, 10, 0, 2, 3, [.swapPar 0 0, .swapPar 3 3]), (7, 2, 11, 0, 2, 11, [.swapPar 0 0]), (7, 3, 4, 0, 3, 4, [.swapPar 0 0]), (7, 3, 9, 0, 2, 3, [.swapCD, .swapPar 3 3]), (7, 3, 11, 0, 3, 4, [.swapCD, .swapPar 3 3]), (7, 4, 9, 0, 2, 11, [.swapCD]), (7, 4, 10, 0, 3, 4, [.swapPar 0 0, .swapPar 3 3]), (7, 4, 11, 0, 4, 11, [.swapPar 0 0]), (7, 9, 10, 0, 2, 3, [.swapCD]), (7, 9, 11, 0, 2, 4, [.swapCD]), (7, 10, 11, 0, 3, 4, [.swapCD]), (8, 4, 5, 0, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 4, 6, 0, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 4, 11, 0, 4, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 4, 12, 0, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (8, 4, 13, 0, 2, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 5, 6, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 5, 11, 0, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (8, 5, 13, 0, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 3]), (8, 6, 11, 0, 2, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 6, 12, 0, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 3]), (8, 11, 12, 0, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 11, 13, 0, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 12, 13, 0, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 0, 1, 4, 0, 1, [.swapCD, .swapPar 0 0, .swapPar 1 1]), (11, 0, 8, 4, 0, 1, [.swapCD, .swapPar 0 0]), (11, 1, 7, 4, 0, 1, [.swapCD, .swapPar 1 1]), (11, 7, 8, 4, 0, 1, [.swapCD])]
  [(0, 3), (0, 4), (0, 10), (0, 11), (1, 4), (1, 5), (1, 11), (1, 12), (3, 7), (4, 7), (4, 8), (5, 8), (7, 10), (7, 11), (8, 11), (8, 12)]
  [([0, 1, 2, 6, 7, 8, 9, 13], some (0, [])), ([3], none), ([4], none), ([5], none), ([10], none), ([11], none), ([12], none)]
  [([0, 1, 2, 6, 7, 8, 9, 13], .splitComps [([0, 1, 2, 6], none), ([7, 8, 9, 13], none)]
    [(0, 1, 31), (0, 2, 32), (0, 6, 33), (2, 9, 34), (2, 13, 35)]
    [(0, 8, 0, 1, [.swapPar 1 1]), (0, 9, 0, 2, [.swapCD, .swapPar 0 0]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 13, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 9, 2, 9, []), (2, 13, 2, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (6, 9, 2, 13, [.swapCD]), (6, 13, 2, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
    [])]

private lemma check_case_22 :
    checkProofNode certTable_22 7 [0, 1, 2, 4, 3, 6, 5] (List.range 14) proofTree_22 = true := by
  decide

private def certTable_23 : List FarkasCert := [
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (11, false), (12, false), (6, false), (14, false), (3, true), (9, true), (8, true)]), (2, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (10, false), (16, true)]), (1, [(0, false), (16, false), (10, true), (3, false), (4, false), (12, false), (13, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (7, false), (13, true), (5, true), (4, true), (3, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (16, false), (4, false), (14, true), (7, true), (6, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (13, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (5, false), (6, false), (14, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (16, false), (4, true), (14, true), (7, true), (6, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (12, false), (7, false), (14, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (4, true), (15, false), (8, true), (13, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (5, true), (4, true), (3, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (10, false), (11, false), (6, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (5, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (6, false), (13, false), (16, true), (3, false), (15, false)]), (1, [(2, false), (16, false), (14, false), (4, false), (5, false), (12, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (3, true), (16, false), (15, false)]), (1, [(2, false), (16, false), (14, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (6, true), (13, true), (12, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (5, true), (4, true), (11, true), (16, true), (7, false), (8, false), (9, false)])]⟩
]

private def proofTree_23 : ProofNode :=
  .splitComps [([0, 2, 3, 5, 7, 9, 11], some (0, [])), ([1, 4, 6, 8, 10, 12, 13], some (0, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]))]
  [(0, 1, 5), (0, 4, 6), (0, 6, 7), (0, 12, 8), (0, 13, 9), (2, 6, 10), (2, 12, 11), (2, 13, 12), (6, 9, 13)]
  [(0, 1, 0, 1, []), (0, 4, 0, 4, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 10, 0, 4, [.swapPar 4 3]), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 2, 0, 13, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 3, 0, 12, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 5, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 11, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (2, 4, 0, 12, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (2, 6, 2, 6, []), (2, 8, 0, 13, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (2, 10, 0, 12, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 4, 0, 13, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (3, 6, 2, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (3, 8, 0, 12, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 10, 0, 13, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (3, 12, 2, 13, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (3, 13, 2, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (4, 5, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 0, 6, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (4, 11, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD, .swapPar 0 0]), (5, 6, 0, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (5, 8, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 4 3]), (5, 10, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD, .swapPar 1 1]), (5, 12, 0, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (5, 13, 0, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 6, 9, []), (6, 11, 0, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (7, 8, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 10, 0, 4, [.swapPar 0 0, .swapPar 4 3]), (7, 12, 0, 12, [.swapPar 0 0]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 11, 0, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 0, 6, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (9, 12, 2, 6, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (9, 13, 2, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (10, 11, 0, 1, [.swapCD, .rotC 3, .swapCD, .rotC 4, .swapCD]), (11, 12, 0, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (11, 13, 0, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0])]
  [([0, 2, 3, 5, 7, 9, 11], .splitComps [([0, 2, 3, 5], none), ([7, 9, 11], none)]
    [(0, 2, 2), (0, 3, 4), (0, 5, 1), (0, 9, 0), (2, 9, 3)]
    [(0, 9, 0, 9, []), (0, 11, 0, 5, [.swapPar 5 4]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, []), (2, 11, 0, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 9, 2, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD]), (3, 11, 0, 2, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 9, 0, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 2, .swapCD])]
    [])]

private lemma check_case_23 :
    checkProofNode certTable_23 7 [0, 1, 2, 4, 5, 6, 3] (List.range 14) proofTree_23 = true := by
  decide

private def certTable_24 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (11, false), (12, false), (6, true), (14, true), (3, true), (9, true), (8, true)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, false), (13, true), (7, true), (6, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (4, true), (14, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (6, false), (7, false), (13, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (8, false), (15, true), (14, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (12, false), (7, true), (14, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (4, true), (13, true), (8, false), (15, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (5, true), (12, false), (13, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (4, true), (14, false), (15, false), (8, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, false), (6, true), (14, true), (4, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (13, true), (7, false), (15, true), (5, true), (11, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (11, false), (7, false), (15, true), (14, true), (13, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (6, true), (5, true), (10, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (14, false), (6, false), (11, true), (4, true), (3, true), (9, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (5, false), (15, false), (7, true), (12, false), (13, false), (16, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (11, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (10, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (14, true), (6, false), (11, true), (4, true), (3, true), (9, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (5, false), (13, true), (12, true), (7, false), (15, true), (16, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (4, true), (14, false), (6, true), (12, false), (8, false)]), (1, [(3, false), (13, true), (7, true), (15, false), (9, false), (10, false), (11, false), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (5, true), (4, true), (14, false), (7, false), (8, false)]), (1, [(3, false), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, true), (5, true), (4, true), (13, true), (8, false)]), (1, [(3, false), (14, false), (15, false), (9, false), (10, false), (11, false), (12, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, true), (13, false), (4, false), (5, false), (15, false)]), (1, [(3, false), (14, false), (6, false), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (12, false), (13, false), (4, false), (5, false), (15, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (16, true), (3, false), (13, true), (6, true), (15, false)]), (1, [(3, false), (14, false), (5, true), (10, true), (9, true), (8, true), (7, true), (12, true), (16, true)]), (1, [(2, false), (16, false), (11, true), (4, true), (14, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-3 : Int), [(2, [(0, false), (1, false), (10, false), (11, false), (12, false), (16, true), (3, false), (14, false), (15, false)]), (1, [(0, false), (9, false), (2, false), (16, false), (13, false), (14, false), (5, true), (11, false), (7, false)]), (1, [(0, false), (9, false), (10, false), (4, true), (3, true), (16, false), (12, true), (6, true), (15, false)]), (1, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (2, [(1, false), (2, false), (16, false), (13, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (3, true), (16, false), (14, false), (15, false)]), (1, [(2, false), (16, false), (13, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (6, true), (13, true), (3, true), (16, false), (15, false)]), (1, [(2, false), (16, false), (14, true), (5, true), (4, true), (12, true), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (12, false), (7, true), (15, false)]), (1, [(4, false), (11, true), (10, true), (9, true), (8, true), (13, false), (14, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (12, false), (8, false)]), (1, [(4, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (4, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (16, false), (11, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (4, true), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (16, false), (11, true), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (16, true), (3, true), (14, false), (15, false)]), (1, [(2, false), (13, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (4, true), (16, false), (13, true), (12, true), (6, true), (15, false)]), (1, [(2, false), (3, false), (16, false), (14, false), (5, true), (11, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (14, true), (5, true), (11, false), (7, false)]), (1, [(0, false), (1, false), (2, false), (13, false), (14, false), (16, true), (4, false), (11, false), (7, false)]), (1, [(0, false), (1, false), (10, false), (5, false), (14, false), (16, true), (3, true), (12, true), (7, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (6, true), (13, true), (3, false), (16, false), (15, false)]), (1, [(3, false), (4, false), (10, true), (9, true), (8, true), (7, true), (6, true), (13, true)]), (2, [(2, false), (12, true), (6, true), (5, true), (4, true), (16, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (4, true), (12, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (11, true), (16, true), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (16, true), (5, false), (14, true), (13, true), (7, false)]), (1, [(2, false), (3, false), (4, false), (16, false), (12, false), (6, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (12, false), (16, true), (5, false), (15, false)]), (1, [(4, false), (16, false), (13, false), (14, false), (6, false), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-6 : Int), [(1, [(0, false), (1, false), (2, false), (13, true), (12, true), (16, true), (10, false), (4, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (11, true), (3, true), (14, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (11, true), (3, true), (13, true), (5, true), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (11, true), (4, false), (14, true), (13, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (8, false), (2, false), (13, true), (12, true), (16, true), (10, false), (4, false), (15, false)]), (1, [(0, false), (8, false), (9, false), (16, false), (11, true), (3, true), (13, true), (5, true), (15, false)]), (1, [(2, false), (14, false), (4, true), (10, true), (16, false), (12, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (10, true), (16, false), (12, false), (5, true), (15, false), (7, false), (8, false)]), (2, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, false), (16, false), (11, true), (3, true), (14, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (14, false), (4, true), (10, true), (16, false), (12, false), (6, false), (7, false)])]⟩,
  ⟨(-7 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, true), (16, false), (12, true), (5, true), (15, false)]), (1, [(0, false), (1, false), (2, false), (14, false), (4, true), (10, true), (16, false), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (3, true), (13, true), (12, true), (5, true), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (12, true), (11, true), (3, true), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (13, false), (14, false), (4, true), (11, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(3, false), (11, false), (12, false), (16, true), (9, true), (8, true), (7, true), (15, true), (14, true)]), (1, [(3, false), (11, false), (5, true), (15, false), (7, false), (8, false), (9, false), (16, false), (13, false)]), (1, [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (16, false), (13, false)]), (1, [(2, false), (13, true), (16, true), (10, false), (11, false), (5, true), (15, false), (7, false), (8, false)]), (1, [(2, false), (14, false), (4, true), (11, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (14, false), (4, true), (10, true), (16, false), (12, true), (6, false), (7, false), (8, false)]), (1, [(2, false), (13, true), (16, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-7 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, true), (16, false), (14, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (12, true), (11, true), (10, true), (16, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (14, false), (4, true), (3, true), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (3, true), (13, false), (14, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (13, true), (12, true), (11, true), (4, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(3, false), (11, false), (5, true), (15, false), (7, false), (8, false), (9, false), (16, false), (13, true)]), (1, [(3, false), (4, false), (14, true), (16, true), (9, true), (8, true), (7, true), (6, true), (12, false)]), (1, [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (16, false), (13, true)]), (1, [(2, false), (12, true), (11, true), (10, true), (16, false), (14, false), (15, false), (7, false), (8, false)]), (1, [(2, false), (13, false), (16, true), (10, false), (11, false), (5, true), (15, false), (7, false), (8, false)]), (1, [(2, false), (12, true), (11, true), (4, false), (15, false), (7, false), (8, false)]), (1, [(2, false), (13, false), (16, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-6 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (5, true), (4, true), (10, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (13, false), (5, false), (11, true), (10, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (14, true), (4, true), (3, true), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (14, true), (13, true), (3, false), (11, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (8, false), (2, false), (12, true), (5, true), (4, true), (10, true), (16, false), (15, false)]), (1, [(3, false), (11, false), (6, false), (7, false), (8, false), (9, false), (16, false), (14, true), (13, true)]), (1, [(3, false), (4, false), (14, false), (16, true), (9, true), (8, true), (7, true), (6, true), (12, false)]), (1, [(2, false), (13, false), (5, false), (11, true), (10, true), (16, false), (15, false), (7, false), (8, false)]), (1, [(2, false), (12, true), (5, true), (4, true), (10, true), (16, false), (15, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, false), (16, false), (14, true), (13, true), (3, false), (11, false), (6, false), (7, false)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, false), (16, false), (12, true), (5, true), (15, false)]), (1, [(0, false), (1, false), (2, false), (14, false), (4, true), (10, false), (16, false), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (3, true), (13, true), (16, true), (11, false), (5, true), (15, false)]), (1, [(4, false), (14, true), (13, true), (16, true), (11, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(3, false), (9, true), (8, true), (7, true), (15, true), (5, false), (11, true), (16, false), (13, false)]), (1, [(2, false), (14, false), (4, true), (10, false), (16, false), (12, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-7 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (14, true), (16, true), (11, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (13, false), (16, true), (10, true), (4, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (13, false), (14, false), (4, true), (10, false), (11, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (3, true), (12, true), (11, true), (16, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (16, false), (13, true), (12, true), (5, true), (15, false)]), (1, [(0, false), (8, false), (2, false), (13, false), (16, true), (10, true), (4, false), (5, false), (6, false)]), (1, [(0, false), (8, false), (9, false), (3, true), (12, true), (11, true), (16, false), (14, false), (15, false)]), (1, [(5, false), (12, false), (13, false), (16, true), (10, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(3, false), (9, true), (8, true), (7, true), (15, true), (14, true), (16, true), (11, false), (12, false)]), (1, [(2, false), (13, false), (16, true), (10, true), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (4, false), (14, true), (16, true), (11, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, false), (10, false), (16, false), (13, true), (12, true), (5, true), (15, false), (7, false)]), (1, [(1, false), (9, false), (3, true), (12, true), (11, true), (16, false), (14, false), (15, false), (7, false)])]⟩
]

private def proofTree_24 : ProofNode :=
  .splitComps [([0, 2, 7, 9], some (0, [])), ([1, 6, 8, 13], some (0, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])), ([3], none), ([4], none), ([5], none), ([10], none), ([11], none), ([12], none)]
  [(0, 1, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 10, 8), (0, 11, 9), (0, 12, 10), (0, 13, 11), (2, 3, 12), (2, 4, 13), (2, 5, 14), (2, 6, 15), (2, 10, 16), (2, 11, 17), (2, 12, 18), (2, 13, 19), (3, 4, 20), (3, 5, 21), (3, 9, 22), (3, 10, 23), (3, 11, 24), (3, 12, 25), (3, 13, 26), (4, 9, 27), (4, 10, 28), (4, 11, 29), (9, 10, 30), (9, 11, 31), (9, 12, 32), (9, 13, 33), (10, 11, 34), (10, 12, 35)]
  [(0, 1, 0, 1, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 2, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 3, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 4, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 5, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 13, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 10, 0, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 11, 0, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 12, 0, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 5, 2, 5, []), (2, 6, 2, 6, []), (2, 8, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 6, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 5, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 6, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 9, 4, 9, []), (4, 10, 4, 10, []), (4, 11, 4, 11, []), (4, 12, 4, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 13, 4, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 6, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 9, 3, 13, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 10, 3, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 11, 3, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 12, 3, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 13, 3, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 2, 13, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 10, 2, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 11, 2, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 12, 2, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 10, 0, 10, [.swapPar 0 0]), (7, 11, 0, 11, [.swapPar 0 0]), (7, 12, 0, 12, [.swapPar 0 0]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 0, 13, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 10, 0, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 11, 0, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (8, 12, 0, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (9, 10, 9, 10, []), (9, 11, 9, 11, []), (9, 12, 9, 12, []), (9, 13, 9, 13, []), (10, 11, 10, 11, []), (10, 12, 10, 12, []), (10, 13, 9, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 12, 10, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 13, 9, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (12, 13, 9, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [([0, 2, 7, 9], .splitComps [([0, 2], none), ([7, 9], none)]
    [(0, 2, 1), (0, 9, 0), (2, 9, 2)]
    [(0, 9, 0, 9, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, [])]
    [])]

private lemma check_case_24 :
    checkProofNode certTable_24 7 [0, 1, 2, 4, 6, 3, 5] (List.range 14) proofTree_24 = true := by
  decide

private def certTable_25 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (12, false), (13, false), (14, false), (3, true), (9, true), (8, true)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, false), (13, false), (14, false), (4, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (15, false), (7, true), (6, true), (5, true), (11, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, false), (14, true), (7, false), (12, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (3, false), (14, true), (5, true), (12, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (11, false), (4, true), (14, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (16, true), (3, false), (14, true), (6, false), (7, false)]), (1, [(2, false), (16, false), (12, false), (6, true), (5, true), (4, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (14, true), (7, false), (12, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (4, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (11, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (16, true), (3, true), (14, true), (6, false), (7, false)]), (1, [(2, false), (14, true), (5, true), (4, true), (16, false), (12, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (12, false), (7, true), (14, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (4, true), (15, false), (8, true), (7, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, false), (14, true), (5, true), (16, false), (11, false), (12, false), (7, false)]), (1, [(3, false), (4, false), (16, false), (10, true), (9, true), (8, true), (7, true), (6, true), (14, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (3, true), (14, true), (5, true), (16, false), (12, false), (7, false)]), (1, [(1, false), (2, false), (14, true), (5, true), (4, true), (11, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨0, [(1, [(0, false), (1, false), (2, false), (12, true), (4, true), (10, false), (6, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (16, false), (14, true), (13, true), (5, true), (11, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, false)]), (1, [(1, false), (16, false), (15, false), (7, true), (6, true), (13, false), (4, false), (10, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, false), (2, true), (16, false), (7, true), (6, true), (5, true), (4, true), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (16, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (11, false), (12, false), (7, true), (14, false), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (4, true), (14, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (13, false), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (15, false), (8, true), (12, true), (5, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (11, true), (4, true), (3, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (10, false), (5, false), (6, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (6, false), (11, true), (10, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (3, false), (4, false), (5, false), (12, true), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (16, false), (3, true), (11, false), (12, false), (7, true), (14, false), (15, false)]), (1, [(0, false), (10, false), (2, true), (16, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (16, false), (4, true), (3, true), (11, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (16, false), (5, false), (12, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (16, false), (6, false), (7, false), (12, true), (11, true), (3, false), (15, false)]), (1, [(0, false), (10, false), (2, true), (16, false), (5, true), (4, true), (14, true), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (6, true), (14, false), (3, true), (11, false), (12, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (16, false), (7, false), (13, false), (5, true), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (10, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (9, true), (8, true), (15, true), (14, true), (13, true), (12, true), (11, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (11, true), (10, true), (3, false), (14, true), (13, true), (7, false)]), (1, [(2, false), (9, true), (8, true), (15, true), (4, false), (5, false), (6, false), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, true), (14, false), (4, false), (12, false), (8, false)]), (1, [(3, false), (15, false), (9, false), (10, false), (11, false), (5, false), (13, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (16, true), (3, false), (15, false)]), (1, [(2, false), (16, false), (14, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, false), (16, false), (14, true), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (3, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (12, false), (8, false)]), (1, [(4, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, true), (6, false), (12, true), (4, true), (16, false), (8, false)]), (1, [(3, false), (16, false), (7, true), (13, false), (5, true), (11, true), (10, true), (9, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (16, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (3, false), (16, false), (15, false)]), (1, [(2, false), (14, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (13, true), (8, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (7, true), (16, true), (5, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, false), (6, true), (5, true), (16, false), (8, false)]), (1, [(4, false), (16, false), (7, true), (13, false), (14, false), (15, false), (9, false), (10, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (5, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (16, false), (13, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (4, false), (16, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(2, false), (3, false), (11, false), (6, true), (5, true), (16, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, true), (6, true), (16, false), (8, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (7, false), (16, true), (5, true), (14, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (6, false), (13, false), (4, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (5, false), (16, false), (11, false), (12, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (6, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (16, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (5, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (13, false), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (3, true), (13, true), (12, true), (6, true), (16, false), (15, false)]), (1, [(1, false), (2, false), (14, false), (16, true), (5, true), (4, true), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (6, true), (13, false), (4, true), (3, true), (15, false)]), (1, [(1, false), (2, false), (14, true), (5, false), (12, true), (11, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (6, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (1, false), (2, false), (14, true), (16, true), (10, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (14, true), (16, true), (10, false), (4, false), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (13, true), (5, false), (11, true), (3, true), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (13, true), (12, true), (11, true), (3, true), (15, false)]), (1, [(3, false), (11, false), (12, false), (13, false), (16, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(3, false), (11, false), (5, true), (13, false), (16, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(2, false), (14, true), (16, true), (10, false), (4, false), (12, true), (6, false), (7, false), (8, false)]), (1, [(2, false), (14, true), (16, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-6 : Int), [(1, [(0, false), (1, false), (2, false), (13, true), (5, false), (11, true), (10, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (13, true), (12, true), (11, true), (10, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (14, true), (3, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (9, false), (16, false), (14, true), (3, false), (4, false), (12, true), (6, false)]), (1, [(0, false), (8, false), (9, false), (16, false), (14, true), (3, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (8, false), (9, false), (16, false), (14, true), (3, false), (4, false), (12, true), (6, false)]), (1, [(2, false), (13, true), (12, true), (11, true), (10, true), (16, false), (15, false), (7, false), (8, false)]), (1, [(2, false), (13, true), (5, false), (11, true), (10, true), (16, false), (15, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (13, true), (12, true), (11, true), (10, true), (16, false), (15, false), (7, false)]), (1, [(1, false), (2, false), (13, true), (5, false), (11, true), (10, true), (16, false), (15, false), (7, false)]), (1, [(3, false), (4, false), (12, true), (6, false), (7, false), (8, false), (9, false), (16, false), (14, true)]), (1, [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (16, false), (14, true)])]⟩,
  ⟨(-7 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (10, false), (16, false), (13, true), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (10, false), (16, false), (13, true), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (4, false), (5, false), (11, true), (16, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (4, false), (12, true), (11, true), (16, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (5, true), (13, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (8, false), (2, false), (3, false), (10, false), (16, false), (13, true), (12, true), (6, false)]), (1, [(4, false), (12, true), (11, true), (16, false), (14, false), (15, false), (7, false), (8, false), (9, false)]), (1, [(4, false), (5, false), (11, true), (16, false), (14, false), (15, false), (7, false), (8, false), (9, false)]), (1, [(2, false), (3, false), (10, false), (16, false), (13, true), (12, true), (6, false), (7, false), (8, false)]), (1, [(2, false), (3, false), (10, false), (16, false), (13, true), (5, false), (6, false), (7, false), (8, false)]), (2, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, false), (4, false), (12, true), (11, true), (16, false), (14, false), (15, false), (7, false)])]⟩,
  ⟨(-5 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (11, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, true), (11, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (14, false), (16, true), (10, true), (4, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (14, false), (16, true), (10, true), (4, false), (12, true), (6, false)]), (1, [(0, false), (1, false), (9, false), (3, true), (13, true), (5, false), (11, true), (16, false), (15, false)]), (1, [(6, false), (7, false), (8, false), (9, false), (10, false), (16, false), (14, true), (13, true), (12, true)]), (1, [(5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (16, false), (14, true), (13, true)]), (1, [(3, false), (9, true), (8, true), (7, true), (15, true), (16, true), (11, false), (12, false), (13, false)]), (1, [(3, false), (9, true), (8, true), (7, true), (15, true), (16, true), (11, false), (5, true), (13, false)]), (1, [(2, false), (14, false), (16, true), (10, true), (4, false), (12, true), (6, false), (7, false), (8, false)])]⟩
]

private def proofTree_25 : ProofNode :=
  .splitComps [([0, 2, 3, 4, 7, 9, 10], some (0, [])), ([1, 6, 8, 12, 13], some (1, [])), ([5], none), ([11], none)]
  [(0, 1, 15), (0, 5, 16), (0, 6, 17), (0, 12, 18), (0, 13, 19), (1, 2, 20), (1, 3, 21), (1, 4, 22), (1, 5, 23), (1, 9, 24), (1, 10, 25), (2, 5, 26), (2, 6, 27), (2, 12, 28), (2, 13, 29), (3, 5, 30), (3, 6, 31), (3, 12, 32), (3, 13, 33), (4, 5, 34), (4, 6, 35), (4, 12, 36), (4, 13, 37), (5, 6, 38), (5, 9, 39), (5, 10, 40), (5, 12, 41), (5, 13, 42), (6, 9, 43), (6, 10, 44), (9, 12, 45), (9, 13, 46), (10, 12, 47), (10, 13, 48)]
  [(0, 1, 0, 1, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 11, 0, 5, [.swapPar 5 4]), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 2, 1, 2, []), (1, 3, 1, 3, []), (1, 4, 1, 4, []), (1, 5, 1, 5, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 5, [.swapPar 5 4]), (2, 5, 2, 5, []), (2, 6, 2, 6, []), (2, 8, 1, 2, [.swapPar 1 1]), (2, 11, 2, 5, [.swapPar 5 4]), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 5, 3, 5, []), (3, 6, 3, 6, []), (3, 8, 1, 3, [.swapPar 1 1]), (3, 11, 3, 5, [.swapPar 5 4]), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 5, 4, 5, []), (4, 6, 4, 6, []), (4, 8, 1, 4, [.swapPar 1 1]), (4, 11, 4, 5, [.swapPar 5 4]), (4, 12, 4, 12, []), (4, 13, 4, 13, []), (5, 6, 5, 6, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 1, 5, [.swapPar 1 1]), (5, 9, 5, 9, []), (5, 10, 5, 10, []), (5, 12, 5, 12, []), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 6, 9, []), (6, 10, 6, 10, []), (6, 11, 5, 6, [.swapPar 5 4]), (7, 8, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 11, 0, 5, [.swapPar 0 0, .swapPar 5 4]), (7, 12, 0, 12, [.swapPar 0 0]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 1, 9, [.swapPar 1 1]), (8, 10, 1, 10, [.swapPar 1 1]), (8, 11, 1, 5, [.swapPar 1 1, .swapPar 5 4]), (9, 11, 5, 9, [.swapPar 5 4]), (9, 12, 9, 12, []), (9, 13, 9, 13, []), (10, 11, 5, 10, [.swapPar 5 4]), (10, 12, 10, 12, []), (10, 13, 10, 13, []), (11, 12, 5, 12, [.swapPar 5 4]), (11, 13, 5, 13, [.swapPar 5 4])]
  [([0, 2, 3, 4, 7, 9, 10], .splitComps [([0, 2, 3, 4], none), ([7, 9, 10], none)]
    [(0, 2, 2), (0, 3, 5), (0, 4, 8), (0, 9, 0), (0, 10, 1), (2, 9, 3), (2, 10, 4), (3, 9, 6), (3, 10, 7), (4, 9, 9), (4, 10, 10)]
    [(0, 9, 0, 9, []), (0, 10, 0, 10, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 4, 9, []), (4, 10, 4, 10, [])]
    []),
   ([1, 6, 8, 12, 13], .baseShort [(12, 11)] [(12, 12, [])]
    (.splitComps [([1, 6], none), ([8, 13], none)]
      [(1, 6, 13), (1, 13, 12), (6, 13, 14)]
      [(1, 13, 1, 13, []), (6, 8, 1, 6, [.swapPar 1 1]), (6, 13, 6, 13, [])]
      []))]

private lemma check_case_25 :
    checkProofNode certTable_25 7 [0, 1, 2, 4, 6, 5, 3] (List.range 14) proofTree_25 = true := by
  decide

private def certTable_26 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (5, true), (4, true), (13, false)]), (1, [(0, false), (1, false), (9, false), (4, true), (3, true), (11, true), (6, false)]), (1, [(0, false), (8, false), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (3, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (2, false), (11, false), (7, false), (8, false), (15, true), (5, true), (4, true), (16, true)]), (1, [(3, false), (4, false), (13, true), (12, true), (6, true), (15, false), (9, false), (10, false)]), (1, [(0, false), (16, false), (4, false), (13, true), (12, true), (11, true), (10, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (12, false), (13, false), (4, false), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, true), (6, true), (5, true), (14, false), (15, false)]), (1, [(3, false), (12, true), (7, false), (8, false), (9, false), (10, false), (5, true), (14, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (6, false), (7, false), (13, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (8, false), (15, true), (14, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (4, true), (14, false), (6, false), (7, false), (8, false)]), (1, [(3, false), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, true), (5, true), (4, true), (13, true), (8, false)]), (1, [(3, false), (14, false), (15, false), (9, false), (10, false), (11, false), (12, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (4, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(3, false), (16, false), (5, true), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, false), (12, true), (5, true), (15, false)]), (1, [(4, false), (14, true), (13, true), (8, false), (9, false), (10, false), (11, false), (6, false), (16, true)])]⟩
]

private def proofTree_26 : ProofNode :=
  .splitComps [([0, 1, 2, 4, 6, 7, 8, 9, 11, 13], some (0, [])), ([3], none), ([5], none), ([10], none), ([12], none)]
  [(0, 3, 6), (2, 3, 7), (2, 5, 8), (3, 4, 9), (3, 5, 10)]
  [(0, 3, 0, 3, []), (0, 5, 0, 3, [.swapCD, .swapPar 0 0, .swapPar 3 5]), (0, 10, 0, 3, [.swapCD, .swapPar 0 0]), (0, 12, 0, 3, [.swapPar 3 5]), (1, 3, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 5]), (1, 5, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 10, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (1, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 3, 2, 3, []), (2, 5, 2, 5, []), (2, 10, 2, 5, [.swapPar 5 3]), (2, 12, 2, 3, [.swapPar 3 5]), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 6, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (3, 9, 2, 5, [.swapCD, .swapPar 5 3]), (3, 10, 3, 5, [.swapPar 5 3]), (3, 11, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (3, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (4, 5, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 10, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (4, 12, 3, 4, [.swapPar 3 5]), (5, 6, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 7, 0, 3, [.swapCD, .swapPar 3 5]), (5, 8, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 9, 2, 3, [.swapCD, .swapPar 3 5]), (5, 11, 3, 4, [.swapCD, .swapPar 3 5]), (5, 12, 3, 5, [.swapPar 3 5]), (5, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (6, 10, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (6, 12, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (7, 10, 0, 3, [.swapCD]), (7, 12, 0, 3, [.swapPar 0 0, .swapPar 3 5]), (8, 10, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 5]), (8, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 2, 3, [.swapCD]), (9, 12, 2, 5, [.swapCD]), (10, 11, 3, 4, [.swapCD]), (10, 12, 3, 5, [.swapCD]), (10, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 12, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (12, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [([0, 1, 2, 4, 6, 7, 8, 9, 11, 13], .baseShort [(4, 0)] [(4, 4, []), (11, 4, [.swapCD])]
    (.splitComps [([0, 1, 2, 6], none), ([7, 8, 9, 13], none)]
      [(0, 1, 1), (0, 2, 2), (0, 6, 3), (2, 9, 4), (2, 13, 5)]
      [(0, 8, 0, 1, [.swapPar 1 1]), (0, 9, 0, 2, [.swapCD, .swapPar 0 0]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 13, 0, 2, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 9, 2, 9, []), (2, 13, 2, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 0, 2, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (6, 9, 2, 13, [.swapCD]), (6, 13, 2, 9, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
      []))]

private lemma check_case_26 :
    checkProofNode certTable_26 7 [0, 1, 2, 5, 6, 3, 4] (List.range 14) proofTree_26 = true := by
  decide

private def certTable_27 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (11, false), (6, false), (13, false), (14, false), (3, true), (9, true), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, false), (5, false), (13, true), (7, true), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (6, false), (13, false), (4, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (14, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (11, false), (7, false), (13, false), (5, true), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (4, true), (14, true), (13, true), (7, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (15, false), (8, true), (7, true), (6, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (6, false), (7, false), (13, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (7, false), (8, false), (15, true), (4, false), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (6, false), (13, false), (4, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (11, true), (5, true), (14, false), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (10, false), (6, false), (7, false), (15, true), (4, false), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (6, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (4, true), (14, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (11, false), (7, false), (13, false), (5, true), (16, true), (3, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, false), (7, false), (13, false), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (8, false), (9, false), (10, false), (11, false), (6, true), (16, true)]), (1, [(5, false), (6, false), (11, true), (10, true), (9, true), (15, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (5, true), (4, true), (3, true), (16, false), (12, true), (7, false)]), (1, [(1, false), (2, false), (16, false), (12, true), (6, true), (5, true), (14, false), (15, false), (8, false)]), (1, [(0, false), (9, false), (2, false), (3, false), (4, false), (13, true), (12, true), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (6, false), (12, false), (13, false), (3, true), (16, false), (15, false)]), (1, [(2, false), (16, false), (14, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, true), (4, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (11, false), (7, false), (13, false), (5, false), (16, true), (3, true), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (11, false), (5, true), (13, true), (7, false), (16, true), (3, true), (15, false)]), (1, [(0, false), (1, false), (11, false), (6, false), (7, false), (16, true), (4, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(2, false), (14, true), (13, true), (7, false), (8, false), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(5, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (7, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (5, false), (6, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (4, false), (16, false), (11, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (6, false), (12, false), (16, true), (4, true), (14, false), (15, false)]), (1, [(2, false), (3, false), (13, true), (16, true), (5, false), (11, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (6, true), (5, true), (4, true), (14, false), (15, false)]), (1, [(2, false), (3, false), (13, true), (12, true), (11, true), (16, true), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (12, false), (13, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (5, true), (14, false), (15, false), (8, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, false), (12, true), (5, true), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (8, false), (9, false), (10, false), (11, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (13, true), (8, false)]), (1, [(4, false), (14, false), (15, false), (9, false), (10, false), (11, false), (12, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (12, false), (8, false)]), (1, [(5, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (6, true), (16, false), (8, false)]), (1, [(5, false), (16, false), (7, true), (13, false), (14, false), (15, false), (9, false), (10, false), (11, false)])]⟩
]

private def proofTree_27 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13], some (0, [])), ([5], none), ([10], none)]
  [(0, 5, 20), (2, 5, 21), (3, 5, 22), (4, 5, 23), (5, 6, 24)]
  [(0, 5, 0, 5, []), (0, 10, 0, 5, [.swapPar 5 3]), (1, 5, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 5 3]), (1, 10, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 5, 2, 5, []), (2, 10, 2, 5, [.swapPar 5 3]), (3, 5, 3, 5, []), (3, 10, 3, 5, [.swapPar 5 3]), (4, 5, 4, 5, []), (4, 10, 4, 5, [.swapPar 5 3]), (5, 6, 5, 6, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (5, 9, 5, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (5, 11, 4, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (5, 12, 3, 5, [.swapPar 3 5]), (5, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 5 3]), (6, 10, 5, 6, [.swapPar 5 3]), (7, 10, 0, 5, [.swapPar 0 0, .swapPar 5 3]), (8, 10, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 5, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (10, 11, 4, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (10, 12, 3, 5, [.swapPar 5 3, .swapPar 3 5]), (10, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [([0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13], .splitComps [([0, 2, 7, 9], some (0, [])), ([1, 6, 8, 13], some (0, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])), ([3], none), ([4], none), ([11], none), ([12], none)]
    [(0, 1, 3), (0, 3, 4), (0, 4, 5), (0, 6, 6), (0, 11, 7), (0, 13, 8), (2, 3, 9), (2, 4, 10), (2, 6, 11), (2, 11, 12), (2, 13, 13), (3, 4, 14), (3, 6, 15), (4, 6, 16), (4, 9, 17), (4, 11, 18), (6, 9, 19)]
    [(0, 1, 0, 1, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 11, 0, 11, []), (0, 12, 0, 3, [.swapPar 3 5]), (0, 13, 0, 13, []), (1, 2, 0, 13, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 3, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0, .swapPar 3 5]), (1, 4, 0, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 11, 0, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 6, 2, 6, []), (2, 8, 0, 13, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (2, 11, 2, 11, []), (2, 12, 2, 3, [.swapPar 3 5]), (2, 13, 2, 13, []), (3, 4, 3, 4, []), (3, 6, 3, 6, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (3, 9, 3, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (3, 11, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (3, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 3 5]), (4, 6, 4, 6, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 0, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 9, 4, 9, []), (4, 11, 4, 11, []), (4, 12, 3, 4, [.swapPar 3 5]), (4, 13, 2, 11, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 6, 9, []), (6, 11, 4, 9, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 12, 3, 6, [.swapPar 3 5]), (7, 8, 0, 1, [.swapPar 0 0, .swapPar 1 1]), (7, 11, 0, 11, [.swapPar 0 0]), (7, 12, 0, 3, [.swapPar 0 0, .swapPar 3 5]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 11, 0, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 11, 4, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 12, 3, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 13, 2, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 12, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 13, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (12, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
    [([0, 2, 7, 9], .splitComps [([0, 2], none), ([7, 9], none)]
      [(0, 2, 1), (0, 9, 0), (2, 9, 2)]
      [(0, 9, 0, 9, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, [])]
      [])])]

private lemma check_case_27 :
    checkProofNode certTable_27 7 [0, 1, 2, 5, 6, 4, 3] (List.range 14) proofTree_27 = true := by
  decide

private def certTable_28 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, false), (5, false), (6, false), (7, false), (11, true), (2, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (6, true), (5, true), (4, true), (15, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (14, true), (6, true), (12, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (11, false), (7, true), (6, true), (5, true), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (4, true), (14, true), (6, true), (12, true), (11, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (15, false), (8, true), (7, true), (6, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (12, false), (5, false), (14, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (8, false), (15, true), (4, false), (5, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (5, true), (12, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (11, false), (6, true), (5, true), (4, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (4, true), (14, true), (6, true), (12, true), (8, false)]), (1, [(0, false), (1, false), (11, false), (7, true), (6, true), (5, true), (16, true), (3, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, true), (14, false), (4, false), (12, true), (8, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (5, false), (6, false), (16, true), (3, false), (15, false)]), (1, [(0, false), (10, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(6, false), (7, false), (11, true), (10, true), (9, true), (15, true), (14, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(3, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (12, false), (4, true), (14, true), (6, false), (7, false)]), (1, [(0, false), (9, false), (10, false), (6, true), (13, true), (12, true), (16, true), (3, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (12, true), (11, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (16, true), (3, false), (15, false)]), (1, [(2, false), (16, false), (14, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (5, false), (13, false), (3, true), (16, false), (15, false)]), (1, [(2, false), (16, false), (14, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (12, true), (8, false)]), (1, [(4, false), (13, false), (14, false), (15, false), (9, false), (10, false), (11, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (16, true), (4, false), (5, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (16, false), (12, false), (13, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (6, true), (5, true), (4, true), (16, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (16, false), (13, true), (5, true), (11, true), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, false), (7, false), (12, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (8, false), (15, true), (14, true), (13, true), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (5, true), (4, true), (14, true), (7, false), (8, false)]), (1, [(3, false), (15, false), (9, false), (10, false), (11, false), (12, false), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (13, false), (7, false), (8, false)]), (1, [(4, false), (12, true), (11, true), (10, true), (9, true), (15, true), (14, true), (6, true), (16, true)])]⟩
]

private def proofTree_28 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], some (0, [])), ([4], none), ([11], none)]
  [(0, 4, 15), (2, 4, 16), (3, 4, 17)]
  [(0, 4, 0, 4, []), (0, 11, 0, 4, [.swapPar 4 4]), (1, 4, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 11, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (2, 4, 2, 4, []), (2, 11, 2, 4, [.swapPar 4 4]), (3, 4, 3, 4, []), (3, 11, 3, 4, [.swapPar 4 4]), (4, 5, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 6, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 0, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (4, 9, 2, 4, [.swapCD, .swapPar 4 4]), (4, 10, 3, 4, [.swapCD, .swapPar 4 4]), (4, 12, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (4, 13, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (5, 11, 3, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (6, 11, 2, 4, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 4 4]), (7, 11, 0, 4, [.swapCD]), (8, 11, 0, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 11, 2, 4, [.swapCD]), (10, 11, 3, 4, [.swapCD]), (11, 12, 3, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (11, 13, 2, 4, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
  [([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], .splitComps [([0, 2, 7, 9], some (0, [])), ([1, 6, 8, 13], some (0, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])), ([3], none), ([5], none), ([10], none), ([12], none)]
    [(0, 1, 2), (0, 3, 3), (0, 5, 4), (0, 6, 5), (2, 3, 6), (2, 5, 7), (2, 6, 8), (2, 10, 9), (2, 12, 10), (2, 13, 11), (3, 5, 12), (3, 10, 13), (3, 12, 14)]
    [(0, 1, 0, 1, []), (0, 3, 0, 3, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 1, [.swapPar 1 1]), (0, 10, 0, 3, [.swapCD, .swapPar 0 0]), (0, 12, 0, 5, [.swapCD, .swapPar 0 0]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 2, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 3, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 5, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 10, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (1, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 3, 2, 3, []), (2, 5, 2, 5, []), (2, 6, 2, 6, []), (2, 8, 0, 6, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (2, 10, 2, 10, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 5, 3, 5, []), (3, 6, 2, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 5, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (3, 9, 2, 10, [.swapCD]), (3, 10, 3, 10, []), (3, 12, 3, 12, []), (3, 13, 2, 12, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 6, 2, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 0, 3, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD, .swapPar 0 0]), (5, 9, 2, 12, [.swapCD]), (5, 10, 3, 12, [.swapCD]), (5, 12, 3, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (5, 13, 2, 10, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 2, 13, [.swapCD]), (6, 10, 2, 12, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (6, 12, 2, 10, [.revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (7, 8, 0, 1, [.swapCD]), (7, 10, 0, 3, [.swapCD]), (7, 12, 0, 5, [.swapCD]), (7, 13, 0, 6, [.swapCD]), (8, 9, 0, 6, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 10, 0, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (8, 12, 0, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (9, 10, 2, 3, [.swapCD]), (9, 12, 2, 5, [.swapCD]), (9, 13, 2, 6, [.swapCD]), (10, 12, 3, 5, [.swapCD]), (10, 13, 2, 5, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD]), (12, 13, 2, 3, [.swapCD, .revC, .rotC 5, .swapCD, .revC, .rotC 5, .swapCD])]
    [([0, 2, 7, 9], .splitComps [([0, 2], none), ([7, 9], none)]
      [(0, 2, 0), (2, 9, 1)]
      [(0, 9, 0, 2, [.swapCD, .swapPar 0 0]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, [])]
      [])])]

private lemma check_case_28 :
    checkProofNode certTable_28 7 [0, 1, 2, 6, 4, 5, 3] (List.range 14) proofTree_28 = true := by
  decide

private def certTable_29 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (4, true), (12, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (5, true), (11, false), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (3, true), (11, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (12, false), (13, false), (14, false), (15, false), (9, false), (10, false), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (4, true), (3, true), (12, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (4, false), (5, false), (14, true), (7, false)]), (1, [(1, false), (16, false), (10, false), (11, false), (12, false), (13, false), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (12, false), (5, false), (14, true), (7, false)]), (1, [(1, false), (16, false), (11, true), (10, true), (4, false), (13, false), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (11, true), (3, true), (16, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(2, false), (16, false), (4, true), (10, true), (9, true), (15, true), (14, true), (13, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (14, true), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, true), (16, false), (5, true), (13, false), (7, true), (15, false)]), (1, [(0, false), (10, false), (4, false), (12, true), (2, false), (16, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (11, true), (3, true), (16, false), (7, false), (13, true), (5, false), (15, false)]), (1, [(0, false), (10, false), (4, false), (12, true), (2, false), (16, false), (6, true), (14, true), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (14, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (13, false), (7, true), (15, false)]), (1, [(0, false), (1, false), (11, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, false), (4, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, true), (3, false), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (16, false), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (4, true), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (12, true), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), []⟩,
  ⟨0, [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (13, false), (6, true), (15, false)])]⟩,
  ⟨0, [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (6, true), (14, false), (15, false)])]⟩,
  ⟨(-2 : Int), [(1, [(3, false), (11, true), (10, true), (9, true), (8, true), (7, true), (18, true), (17, false), (5, false), (13, true)]), (1, [(2, false), (12, true), (4, false), (17, true), (18, false), (6, true), (14, false), (15, false), (16, false), (10, false)]), (1, [(0, false), (1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (6, false), (14, true), (4, false), (12, true), (2, true), (19, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (19, false), (7, true), (15, false), (16, false), (17, false), (11, false), (3, false), (13, true), (5, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(1, false), (18, false), (5, true), (4, true), (3, true), (11, true), (17, true), (9, false), (15, true), (7, false), (19, true)]), (1, [(1, false), (18, false), (6, false), (14, true), (13, true), (12, true), (11, true), (10, true), (16, false), (8, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(2, false), (3, false), (4, false), (17, true), (18, false), (13, false), (6, false), (15, true), (8, false), (9, false)]), (1, [(5, false), (14, false), (7, true), (16, false), (9, false), (10, false), (11, false), (12, false), (18, true), (17, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (5, true), (4, true), (3, true), (2, true), (19, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (19, false), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (7, true), (6, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (19, false), (13, true), (12, true), (11, true), (2, true), (18, false), (6, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (18, false), (5, true), (4, true), (3, true), (10, true), (9, true), (8, true), (7, true), (14, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(0, false), (1, false), (10, false), (11, false), (12, false), (6, false), (15, true), (8, false)]), (1, [(5, false), (12, true), (11, true), (10, true), (9, true), (16, true), (7, false), (14, true), (18, true), (17, false)]), (1, [(2, false), (3, false), (4, false), (17, true), (18, false), (13, true), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, false), (5, true), (4, true), (3, true), (2, true), (19, false), (14, true), (7, false), (8, false), (9, false)]), (1, [(1, false), (19, false), (15, false), (16, false), (17, false), (10, false), (11, false), (12, false), (13, false), (6, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(1, false), (18, false), (5, true), (12, false), (3, true), (10, true), (9, true), (8, true), (7, true), (14, false), (19, true)]), (1, [(1, false), (18, false), (6, false), (13, true), (4, false), (11, true), (10, true), (17, true), (8, false), (15, true), (19, true)]), (1, [(0, false), (1, false), (2, false), (11, false), (12, false), (13, false), (7, false), (16, true), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (17, true), (18, false), (8, true), (7, true), (6, true), (13, true), (3, false), (11, true), (10, true)]), (1, [(2, false), (12, true), (4, false), (5, false), (14, false), (15, false), (16, false), (10, false)]), (1, [(1, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (9, true), (18, true), (17, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (16, true), (9, false), (10, false)]), (1, [(0, false), (1, false), (2, false), (13, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (18, true), (5, false), (19, false), (9, true), (8, true), (7, true), (14, true), (3, false), (12, true), (11, true)]), (1, [(1, false), (12, false), (3, true), (14, false), (15, false), (8, true), (17, false), (10, true), (19, true), (5, true), (18, false)]), (1, [(2, false), (13, true), (4, false), (5, false), (6, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (6, false), (7, false), (8, false), (9, false), (19, true), (4, true), (3, true), (2, true), (11, true)]), (1, [(1, false), (12, false), (13, false), (14, false), (15, false), (16, false), (17, false), (10, true), (19, true), (5, false), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (4, false), (5, false), (13, false), (14, false), (15, false), (16, false)]), (1, [(0, false), (17, true), (18, false), (15, true), (7, false), (13, true), (12, true), (3, false), (10, true), (9, true)]), (1, [(1, false), (10, false), (3, true), (12, false), (6, false), (7, false), (8, false), (16, true), (18, true), (17, false)]), (1, [(2, false), (11, true), (4, false), (5, false), (6, false), (14, true), (8, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (4, false), (5, false), (6, false), (14, false), (15, false), (16, false), (17, false)]), (1, [(0, false), (18, true), (5, false), (19, false), (16, true), (8, false), (14, true), (13, true), (3, false), (11, true), (10, true)]), (1, [(1, false), (11, false), (3, true), (13, false), (7, false), (8, false), (9, false), (17, true), (19, true), (5, true), (18, false)]), (1, [(2, false), (12, true), (4, false), (5, false), (6, false), (7, false), (15, true), (9, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (18, true), (6, false), (14, false), (8, true), (16, false), (19, true), (4, true), (3, true), (2, true), (10, true)]), (1, [(1, false), (11, false), (12, false), (13, false), (7, false), (15, true), (9, false), (17, true), (19, true), (5, false), (18, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, true), (13, false), (5, false), (17, true), (18, false), (7, true), (15, true), (9, false)]), (1, [(0, false), (11, false), (3, true), (13, false), (14, false), (8, true), (18, true), (17, false), (6, false), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, true), (4, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (8, true), (16, true), (10, false)]), (1, [(2, false), (19, false), (9, false), (15, true), (14, true), (13, true), (12, true), (11, true), (17, true), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (8, true), (7, true), (18, true), (3, false), (4, false), (5, false), (15, false), (10, false)]), (1, [(2, false), (18, false), (6, true), (14, true), (13, true), (12, true), (11, true), (17, true), (16, true), (9, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (3, true), (13, false), (5, false), (17, true), (18, false), (8, true), (7, true), (16, false)]), (1, [(6, false), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (18, true), (17, false)]), (1, [(1, false), (2, false), (12, true), (4, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (9, true), (8, true), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (7, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (12, false), (4, true), (14, false), (6, false), (18, true), (2, true), (19, false), (9, true), (8, true), (17, false)]), (1, [(2, false), (18, false), (7, false), (16, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (19, true)]), (1, [(1, false), (2, false), (3, false), (13, true), (5, false), (15, false), (16, false), (17, false), (11, false)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (10, false), (3, true), (12, false), (5, false), (17, true), (18, false), (14, false), (7, true), (16, false)]), (1, [(0, false), (10, false), (11, false), (12, false), (5, false), (17, true), (18, false), (14, false), (15, false), (16, false)]), (2, [(6, false), (15, true), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (18, true), (17, false)]), (1, [(1, false), (2, false), (11, true), (4, false), (13, false), (14, false), (7, true), (16, false), (9, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (6, true), (5, true), (4, true), (3, true), (19, false), (15, false), (8, true), (17, false)]), (1, [(2, false), (19, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (16, false), (7, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (14, true), (5, true), (12, false), (3, true), (18, false), (7, false), (16, true), (9, false)]), (1, [(2, false), (18, false), (6, true), (13, true), (4, false), (11, true), (10, true), (17, true), (8, false), (15, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, true), (12, false), (13, false), (14, false), (6, true), (17, true), (18, false), (16, false)]), (1, [(1, false), (2, false), (11, true), (4, false), (13, false), (7, true), (15, false), (16, false), (9, false)]), (1, [(5, false), (17, true), (18, false), (15, true), (14, true), (8, false), (9, false), (10, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (7, false), (15, true), (14, true), (5, true), (12, false), (3, true), (19, false), (17, false)]), (1, [(2, false), (19, false), (16, true), (8, false), (9, false), (10, false), (11, false), (4, true), (13, false), (6, false), (18, true)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (11, false), (12, false), (13, false), (6, false), (18, true), (2, true), (19, false), (16, true), (8, false), (9, false)]), (1, [(0, false), (11, false), (12, false), (13, false), (14, false), (15, false), (7, true), (18, true), (2, true), (19, false), (17, false)]), (2, [(1, false), (2, false), (3, false), (4, false), (5, false), (14, false), (15, false), (16, false), (17, false), (10, false)]), (1, [(2, false), (18, false), (7, false), (8, false), (14, true), (13, true), (12, true), (11, true), (10, true), (17, true), (19, true)]), (1, [(2, false), (18, false), (6, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, false), (16, false), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (2, true), (12, false), (5, false), (6, false), (7, false), (17, true), (18, false), (16, false)]), (1, [(8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (18, true), (17, false)]), (1, [(1, false), (11, true), (3, false), (4, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (3, false), (18, false), (8, true), (15, false), (6, true), (5, true), (19, false), (17, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (18, true), (4, false), (19, false), (16, true), (7, false), (14, true), (13, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (19, false), (16, true), (7, false), (14, true), (5, true), (18, false), (9, false)]), (1, [(4, false), (18, false), (8, true), (15, false), (6, true), (13, true), (12, true), (11, true), (10, true), (17, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (12, true), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (3, true), (13, false), (5, false), (15, true), (7, true), (17, true), (18, false), (9, false)]), (1, [(0, false), (11, false), (3, true), (13, false), (14, false), (8, false), (18, true), (17, false), (6, true), (16, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(1, false), (2, false), (12, true), (4, false), (14, false), (15, false), (16, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (8, false), (9, false), (19, true), (3, false), (4, false), (5, false), (6, false), (17, false)]), (1, [(2, false), (19, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (16, false), (7, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, true), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false)]), (1, [(0, false), (1, false), (19, false), (9, true), (15, true), (5, true), (4, true), (3, true), (18, false), (7, true), (17, false)]), (1, [(0, false), (12, false), (4, true), (14, false), (6, false), (16, true), (8, true), (18, true), (2, true), (19, false), (10, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (4, false), (13, false), (14, false), (7, true), (6, true), (16, false)]), (1, [(0, false), (10, false), (3, true), (12, false), (5, false), (6, false), (17, true), (18, false), (14, false), (8, false)]), (1, [(3, false), (10, true), (9, true), (16, true), (15, true), (7, true), (17, true), (18, false), (13, true), (12, true)]), (1, [(1, false), (2, false), (11, true), (4, false), (5, false), (15, true), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (8, false), (15, true), (19, true), (3, false), (12, true), (5, false), (6, false), (17, false)]), (1, [(2, false), (19, false), (14, true), (13, true), (4, false), (11, true), (10, true), (9, true), (16, false), (7, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (19, false), (14, true), (5, true), (12, false), (3, true), (18, false), (8, false), (16, false), (17, false)]), (1, [(0, false), (11, false), (4, true), (13, false), (14, false), (19, true), (2, false), (18, false), (7, true), (16, true), (9, false)]), (1, [(2, false), (18, false), (7, true), (6, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true), (19, true)]), (1, [(1, false), (19, false), (15, false), (8, true), (18, true), (3, false), (4, false), (5, false), (6, false), (17, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, true), (12, false), (13, false), (14, false), (6, false), (17, true), (18, false), (16, false)]), (1, [(0, false), (10, false), (11, false), (12, false), (5, false), (15, false), (18, true), (17, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (13, false), (7, true), (6, true), (15, false), (16, false), (9, false)]), (1, [(1, false), (2, false), (11, true), (4, false), (5, false), (14, true), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (7, true), (15, true), (14, true), (5, true), (12, false), (3, true), (19, false), (17, false)]), (1, [(2, false), (19, false), (16, true), (6, true), (13, true), (4, false), (11, true), (10, true), (9, true), (8, true), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (4, true), (13, false), (6, false), (16, false), (19, true), (2, false), (18, false), (8, false), (9, false)]), (1, [(0, false), (11, false), (4, true), (13, false), (14, false), (15, false), (7, false), (18, true), (2, true), (19, false), (17, false)]), (1, [(1, false), (2, false), (3, false), (12, true), (5, false), (14, false), (8, true), (7, true), (16, false), (17, false), (10, false)]), (1, [(1, false), (2, false), (3, false), (12, true), (5, false), (6, false), (15, true), (9, false), (10, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (11, true), (4, false), (5, false), (14, true), (7, false), (17, true), (18, false), (16, false)]), (1, [(6, false), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (17, true), (18, false), (15, true)]), (1, [(2, false), (3, false), (10, true), (9, true), (16, true), (15, true), (14, true), (13, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (5, false), (6, false), (15, true), (8, false), (18, true), (3, false), (19, false), (17, false)]), (1, [(2, false), (18, false), (9, false), (10, false), (11, false), (4, true), (19, false), (16, true), (7, false), (14, true), (13, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (5, false), (14, false), (15, false), (16, false), (19, true), (3, false), (18, false), (9, false)]), (1, [(2, false), (19, false), (17, false), (10, false), (11, false), (4, true), (18, false), (8, true), (7, true), (6, true), (13, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (11, false), (12, false), (5, false), (6, false), (14, true), (18, true), (17, false), (8, false)]), (1, [(3, false), (10, true), (9, true), (16, true), (15, true), (7, false), (17, true), (18, false), (13, true), (12, true)]), (1, [(1, false), (2, false), (11, true), (4, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (11, false), (4, true), (13, false), (6, false), (7, false), (15, true), (19, true), (2, true), (18, false), (9, false)]), (1, [(1, false), (2, false), (3, false), (12, true), (5, false), (14, false), (15, false), (16, false), (17, false), (10, false)]), (1, [(2, false), (19, false), (14, true), (13, true), (12, true), (11, true), (10, true), (17, true), (16, true), (8, false), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (14, true), (5, true), (12, false), (3, true), (18, false), (8, true), (16, false), (17, false)]), (1, [(2, false), (18, false), (9, false), (10, false), (11, false), (4, true), (13, false), (6, false), (7, false), (15, true), (19, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (10, false), (3, true), (12, false), (5, false), (6, false), (7, false), (17, true), (18, false), (16, false)]), (1, [(8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (18, true), (17, false)]), (1, [(1, false), (2, false), (11, true), (4, false), (13, false), (14, false), (15, false), (16, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (8, true), (15, false), (6, true), (5, true), (12, false), (3, true), (19, false), (17, false)]), (1, [(2, false), (19, false), (16, true), (7, false), (14, true), (13, true), (4, false), (11, true), (10, true), (9, true), (18, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (19, false), (16, true), (15, true), (14, true), (5, true), (12, false), (3, true), (18, false), (9, false)]), (1, [(2, false), (18, false), (8, true), (7, true), (6, true), (13, true), (4, false), (11, true), (10, true), (17, true), (19, true)])]⟩,
  ⟨(-6 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (13, false), (6, true), (15, false), (16, false)]), (2, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, false), (13, false), (14, false), (15, false), (16, false)]), (2, [(7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (17, true), (18, false), (15, true), (14, true)]), (1, [(6, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (17, true), (18, false), (15, true)]), (2, [(5, false), (14, true), (13, true), (17, true), (18, false), (16, false), (8, false), (9, false), (10, false), (11, false)]), (1, [(5, false), (6, false), (13, true), (17, true), (18, false), (16, false), (8, false), (9, false), (10, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (18, false), (14, false), (15, false), (6, true), (5, true), (4, true), (3, true), (19, false), (17, false)]), (1, [(2, false), (19, false), (16, true), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false), (18, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, true), (5, false), (13, false), (14, false), (7, true), (16, false), (17, false)]), (1, [(2, false), (18, false), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (15, false), (16, false), (19, true)]), (1, [(2, false), (18, false), (14, false), (15, false), (6, true), (12, true), (4, false), (10, true), (9, true), (17, true), (19, true)])]⟩
]

private def proofTree_29 : ProofNode :=
  .cherryPrune [(0, 3), (0, 4), (0, 10), (0, 11), (1, 4), (1, 5), (1, 6), (1, 11), (1, 12), (1, 13), (2, 6), (2, 13), (3, 6), (3, 7), (3, 13), (4, 7), (4, 8), (5, 8), (6, 8), (6, 9), (6, 10), (7, 10), (7, 11), (8, 11), (8, 12), (8, 13), (9, 13), (10, 13)]
  [(0, 1, 0), (0, 2, 1), (1, 2, 2), (1, 3, 3), (1, 8, 4), (1, 10, 5), (2, 3, 6), (2, 4, 7), (2, 5, 8), (3, 4, 9), (3, 10, 10), (3, 11, 11)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 5, 0, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (0, 6, 0, 1, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (0, 8, 0, 1, [.swapCD, .swapPar 0 0]), (0, 9, 0, 2, [.swapPar 2 2]), (0, 12, 0, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (0, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 2, 1, 2, []), (1, 3, 1, 3, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 2, [.swapPar 2 2]), (1, 10, 1, 10, []), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 5, 2, 5, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 1, 2, [.swapCD, .swapPar 2 2]), (2, 10, 2, 3, [.swapCD, .swapPar 2 2]), (2, 11, 2, 4, [.swapCD, .swapPar 2 2]), (2, 12, 2, 5, [.swapPar 5 5]), (3, 4, 3, 4, []), (3, 5, 2, 4, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (3, 8, 1, 10, [.swapCD]), (3, 9, 2, 3, [.swapPar 2 2]), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 2, 4, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (4, 5, 2, 3, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 6, 1, 3, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 9, 2, 4, [.swapPar 2 2]), (4, 10, 3, 11, [.swapCD]), (4, 11, 3, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 12, 2, 3, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (4, 13, 1, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 6, 1, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 7, 0, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (5, 9, 2, 5, [.swapPar 2 2]), (5, 10, 2, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (5, 11, 2, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (5, 13, 1, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (6, 7, 0, 1, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (6, 11, 1, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 12, 1, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (6, 13, 1, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 8, 0, 1, [.swapCD]), (7, 9, 0, 2, [.swapCD]), (7, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 9, 1, 2, [.swapCD]), (8, 10, 1, 3, [.swapCD]), (9, 10, 2, 3, [.swapCD]), (9, 11, 2, 4, [.swapCD]), (9, 12, 2, 5, [.swapCD]), (10, 11, 3, 4, [.swapCD]), (10, 12, 2, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 12, 2, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 13, 1, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (12, 13, 1, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  [(0, 3, 12), (1, 5, 12), (1, 11, 13), (1, 13, 14)]
  [(0, 10, 0, 3, [.swapCD, .swapPar 0 0]), (0, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 11, 1, 11, []), (1, 12, 1, 5, [.swapPar 5 5]), (1, 13, 1, 13, []), (2, 13, 1, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 13, 1, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 7, 0, 3, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (4, 8, 1, 11, [.swapCD]), (5, 8, 1, 5, [.swapCD, .swapPar 5 5]), (6, 8, 1, 13, [.swapCD]), (6, 9, 1, 5, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (6, 10, 1, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  [(0, 3, 4, 15, 16, 17), (0, 3, 10, 18, 19, 20), (0, 3, 11, 21, 22, 23), (1, 4, 5, 30, 31, 32), (1, 4, 6, 33, 34, 35), (1, 4, 11, 36, 37, 38), (1, 4, 13, 39, 40, 41), (1, 5, 6, 45, 46, 47), (1, 5, 11, 48, 49, 50), (1, 5, 13, 51, 52, 53), (1, 6, 11, 57, 58, 59), (1, 6, 13, 60, 61, 62), (1, 11, 13, 63, 64, 65), (2, 6, 13, 54, 55, 56), (3, 0, 6, 24, 25, 26), (3, 0, 13, 27, 28, 29), (3, 6, 13, 42, 43, 44)]
  [(0, 3, 4, 0, 3, 4, []), (0, 3, 10, 0, 3, 10, []), (0, 3, 11, 0, 3, 11, []), (0, 4, 10, 0, 3, 11, [.swapCD, .swapPar 0 0]), (0, 4, 11, 0, 3, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (0, 10, 11, 0, 3, 4, [.swapCD, .swapPar 0 0]), (1, 4, 5, 1, 4, 5, []), (1, 4, 6, 1, 4, 6, []), (1, 4, 11, 1, 4, 11, []), (1, 4, 12, 1, 4, 5, [.swapPar 5 5]), (1, 4, 13, 1, 4, 13, []), (1, 5, 6, 1, 5, 6, []), (1, 5, 11, 1, 5, 11, []), (1, 5, 13, 1, 5, 13, []), (1, 6, 11, 1, 6, 11, []), (1, 6, 12, 1, 5, 6, [.swapPar 5 5]), (1, 6, 13, 1, 6, 13, []), (1, 11, 12, 1, 5, 11, [.swapPar 5 5]), (1, 11, 13, 1, 11, 13, []), (1, 12, 13, 1, 5, 13, [.swapPar 5 5]), (2, 6, 13, 2, 6, 13, []), (3, 0, 6, 3, 0, 6, []), (3, 0, 13, 3, 0, 13, []), (3, 6, 7, 3, 0, 6, [.swapPar 0 0]), (3, 6, 13, 3, 6, 13, []), (3, 7, 13, 3, 0, 13, [.swapPar 0 0]), (4, 0, 1, 3, 0, 6, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 0, 8, 3, 0, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 1, 7, 3, 0, 6, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (4, 1, 8, 3, 6, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 7, 8, 3, 0, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (5, 1, 8, 2, 6, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 1, 2, 1, 5, 6, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 1, 3, 1, 4, 6, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 1, 8, 1, 6, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 1, 9, 1, 5, 6, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (6, 1, 10, 1, 6, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 2, 3, 1, 4, 5, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 2, 8, 1, 5, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 2, 10, 1, 5, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 3, 8, 1, 4, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 3, 9, 1, 4, 5, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (6, 3, 10, 1, 4, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 8, 9, 1, 5, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (6, 8, 10, 1, 11, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 9, 10, 1, 5, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (7, 3, 4, 0, 3, 4, [.swapPar 0 0]), (7, 3, 10, 0, 3, 10, [.swapPar 0 0]), (7, 3, 11, 0, 3, 11, [.swapPar 0 0]), (7, 4, 10, 0, 3, 11, [.swapCD]), (7, 4, 11, 0, 3, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (7, 10, 11, 0, 3, 4, [.swapCD]), (8, 4, 5, 1, 5, 11, [.swapCD, .swapPar 5 5]), (8, 4, 6, 1, 11, 13, [.swapCD]), (8, 4, 11, 1, 4, 11, [.swapCD]), (8, 4, 12, 1, 5, 11, [.swapCD]), (8, 4, 13, 1, 6, 11, [.swapCD]), (8, 5, 6, 1, 5, 13, [.swapCD, .swapPar 5 5]), (8, 5, 11, 1, 4, 5, [.swapCD, .swapPar 5 5]), (8, 5, 13, 1, 5, 6, [.swapCD, .swapPar 5 5]), (8, 6, 11, 1, 4, 13, [.swapCD]), (8, 6, 12, 1, 5, 13, [.swapCD]), (8, 6, 13, 1, 6, 13, [.swapCD]), (8, 11, 12, 1, 4, 5, [.swapCD]), (8, 11, 13, 1, 4, 6, [.swapCD]), (8, 12, 13, 1, 5, 6, [.swapCD]), (9, 6, 13, 2, 6, 13, [.swapPar 2 2]), (10, 0, 6, 3, 0, 13, [.swapCD, .swapPar 0 0]), (10, 0, 13, 3, 0, 6, [.swapCD, .swapPar 0 0]), (10, 6, 7, 3, 0, 13, [.swapCD]), (10, 6, 13, 3, 6, 13, [.swapCD]), (10, 7, 13, 3, 0, 6, [.swapCD]), (11, 0, 1, 3, 0, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (11, 0, 8, 3, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (11, 1, 7, 3, 0, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 1, 8, 3, 6, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 7, 8, 3, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (12, 1, 8, 2, 6, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 2 2]), (13, 1, 2, 1, 5, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (13, 1, 3, 1, 11, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 1, 8, 1, 6, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 1, 9, 1, 5, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 1, 10, 1, 4, 13, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 2, 3, 1, 5, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (13, 2, 8, 1, 5, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (13, 2, 10, 1, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 5]), (13, 3, 8, 1, 6, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 3, 9, 1, 5, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 3, 10, 1, 4, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 8, 9, 1, 5, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 8, 10, 1, 4, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (13, 9, 10, 1, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  [(0, 3), (0, 4), (0, 10), (0, 11), (1, 4), (1, 5), (1, 6), (1, 11), (1, 12), (1, 13), (2, 6), (2, 13), (3, 6), (3, 7), (3, 13), (4, 7), (4, 8), (5, 8), (6, 8), (6, 9), (6, 10), (7, 10), (7, 11), (8, 11), (8, 12), (8, 13), (9, 13), (10, 13)]
  [([0], none), ([1], none), ([2], none), ([3], none), ([4], none), ([5], none), ([6], none), ([7], none), ([8], none), ([9], none), ([10], none), ([11], none), ([12], none), ([13], none)]
  []

private lemma check_case_29 :
    checkProofNode certTable_29 7 [0, 1, 3, 2, 4, 6, 5] (List.range 14) proofTree_29 = true := by
  decide

private def certTable_30 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (2, true), (10, false), (4, true), (12, true), (6, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (16, false), (12, false), (13, false), (14, false), (4, true), (10, false), (2, true), (8, true)]), (1, [(1, false), (2, false), (10, true), (4, false), (15, false), (7, true), (6, true), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (14, true), (7, true), (12, true), (3, false), (10, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (4, false), (5, false), (13, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (12, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (2, true), (10, false), (4, true), (12, true), (6, false)]), (1, [(1, false), (10, false), (5, false), (6, false), (13, true), (3, true), (8, true)])]⟩,
  ⟨0, [(1, [(1, false), (10, false), (5, false), (6, false), (13, true), (3, true), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (13, true), (6, true), (11, true), (3, false), (4, false), (15, false)]), (1, [(0, false), (9, false), (4, false), (14, true), (16, true), (2, false), (11, false), (12, false), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (11, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, true), (12, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (14, false), (5, false), (12, true), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (15, false), (8, true), (13, true), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (4, false), (5, false), (13, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (6, true), (12, true), (11, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (5, true), (4, true), (10, false), (2, true), (8, true)]), (1, [(1, false), (9, false), (3, true), (11, false), (6, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (6, true), (11, true), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (10, true), (4, false), (5, false), (12, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (3, true), (11, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (4, true), (16, true), (2, false), (12, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (4, true), (3, true), (12, false), (7, false), (14, false), (15, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (8, true), (13, true), (6, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (5, true), (4, true), (3, true), (12, false), (7, false), (8, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (15, true), (14, true), (13, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (7, false), (13, true), (12, true), (3, false), (4, false), (15, false)]), (1, [(0, false), (10, false), (3, true), (2, true), (16, false), (6, true), (5, true), (14, true), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (11, true), (10, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, true), (16, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (4, false), (16, true), (2, true), (12, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, false), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, true), (16, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (4, false), (5, false), (16, true), (2, true), (12, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (11, true), (3, true), (16, false), (6, true), (13, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (4, false), (5, false), (12, true), (2, false), (16, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, true), (16, false), (7, true), (6, true), (5, true), (15, false)]), (1, [(0, false), (10, false), (4, false), (14, true), (6, true), (12, true), (2, false), (16, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (11, false), (12, false), (6, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (4, false), (5, false), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (2, false), (16, false), (12, false), (6, false), (14, false), (15, false)]), (1, [(1, false), (11, false), (16, true), (3, false), (4, false), (5, false), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (11, false), (6, false), (13, false), (16, true), (3, false), (4, false), (15, false)]), (1, [(0, false), (1, false), (10, true), (3, true), (16, false), (14, false), (5, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (13, true), (12, true), (5, true), (15, false), (8, false), (9, false), (10, false)]), (1, [(2, false), (16, false), (14, false), (4, true), (9, true), (8, true), (7, true), (12, true), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (2, false), (16, false), (14, true), (5, false), (12, false), (7, false)]), (1, [(1, false), (11, false), (6, false), (13, false), (4, true), (3, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (13, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (11, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, false), (5, true), (4, true), (16, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (7, true), (6, true), (5, true), (15, false)]), (1, [(4, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (2, true), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (11, true), (10, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (4, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (14, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (11, false), (6, false), (13, false), (4, true), (16, false), (15, false)]), (1, [(1, false), (10, true), (3, false), (16, false), (14, true), (5, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (13, false), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, false), (5, true), (16, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (6, true), (5, true), (16, false), (8, false)]), (1, [(4, false), (16, false), (7, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (4, true), (3, true), (2, true), (12, false), (13, false), (7, false)]), (1, [(1, false), (11, true), (10, true), (16, true), (5, false), (6, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (11, false), (6, false), (13, false), (16, true), (4, true), (15, false)]), (1, [(1, false), (10, true), (3, false), (14, true), (16, true), (5, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (4, false), (16, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, false), (16, true), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, true), (16, false), (8, false)]), (1, [(0, false), (1, false), (11, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, false), (5, false), (16, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, false), (13, true), (12, true), (2, false), (3, false), (15, false)]), (1, [(1, false), (11, true), (10, true), (16, true), (5, true), (4, true), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (5, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (12, true), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (11, false), (12, false), (6, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (10, true), (3, false), (4, false), (5, false), (16, false), (13, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (5, false), (16, false), (14, true), (13, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (12, false), (6, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (11, false), (16, true), (6, true), (13, true), (4, true), (15, false)]), (1, [(1, false), (10, true), (3, false), (14, true), (5, true), (12, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-6 : Int), [(1, [(0, false), (1, false), (2, false), (9, true), (16, false), (12, false), (5, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (9, true), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (10, true), (9, true), (16, false), (12, false), (5, false), (14, false), (15, false)]), (1, [(0, false), (1, false), (10, true), (9, true), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (8, false), (16, false), (11, true), (2, false), (3, false), (4, false), (5, false), (6, false)]), (1, [(0, false), (8, false), (16, false), (11, true), (2, false), (3, false), (4, false), (13, false), (6, false)]), (1, [(3, false), (4, false), (13, false), (6, false), (7, false), (8, false), (16, false), (11, true), (10, true)]), (1, [(3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, false), (11, true), (10, true)]), (1, [(2, false), (3, false), (4, false), (13, false), (6, false), (7, false), (8, false), (16, false), (11, true)]), (1, [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (16, false), (11, true)]), (1, [(1, false), (10, true), (9, true), (16, false), (12, false), (13, false), (14, false), (15, false), (7, false)]), (1, [(1, false), (10, true), (9, true), (16, false), (12, false), (5, false), (14, false), (15, false), (7, false)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (16, true), (11, false), (5, false), (6, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (14, true), (16, true), (11, false), (12, false), (6, false)]), (1, [(0, false), (1, false), (9, true), (3, false), (14, true), (16, true), (11, false), (5, false), (6, false)]), (1, [(4, false), (12, false), (13, false), (16, true), (10, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(4, false), (5, false), (13, false), (16, true), (10, true), (9, true), (8, true), (7, true), (15, true)]), (1, [(2, false), (8, true), (7, true), (15, true), (4, false), (12, false), (13, false), (16, true), (10, true)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, true), (5, true), (11, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, true), (12, true), (11, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (9, true), (3, false), (13, true), (5, true), (11, true), (16, false), (15, false)]), (1, [(0, false), (1, false), (9, true), (3, false), (13, true), (12, true), (11, true), (16, false), (15, false)]), (1, [(4, false), (12, false), (6, false), (7, false), (8, false), (9, false), (10, false), (16, false), (14, true)]), (1, [(4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (16, false), (14, true)]), (1, [(2, false), (8, true), (7, true), (6, true), (12, true), (4, true), (14, false), (16, true), (10, true)]), (1, [(2, false), (8, true), (7, true), (6, true), (5, true), (4, true), (14, false), (16, true), (10, true)])]⟩
]

private def proofTree_30 : ProofNode :=
  .splitComps [([0, 3, 4, 7, 10], some (0, [])), ([1, 6, 8, 12, 13], some (1, [])), ([2], none), ([5], none), ([9], none), ([11], none)]
  [(0, 1, 7), (0, 2, 8), (0, 5, 9), (0, 6, 10), (0, 8, 11), (0, 12, 12), (0, 13, 13), (1, 2, 14), (1, 3, 15), (1, 4, 16), (1, 5, 17), (1, 10, 18), (2, 3, 19), (2, 4, 20), (2, 5, 21), (2, 6, 22), (2, 8, 23), (2, 10, 24), (2, 12, 25), (2, 13, 26), (3, 5, 27), (3, 6, 28), (3, 8, 29), (3, 12, 30), (3, 13, 31), (4, 5, 32), (4, 6, 33), (4, 8, 34), (4, 12, 35), (4, 13, 36), (5, 6, 37), (5, 8, 38), (5, 10, 39), (5, 12, 40), (5, 13, 41), (6, 10, 42), (8, 10, 43), (10, 12, 44), (10, 13, 45)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 8, []), (0, 9, 0, 2, [.swapPar 2 2]), (0, 11, 0, 5, [.swapPar 5 4]), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 2, 1, 2, []), (1, 3, 1, 3, []), (1, 4, 1, 4, []), (1, 5, 1, 5, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 2, [.swapPar 2 2]), (1, 10, 1, 10, []), (1, 11, 1, 5, [.swapPar 5 4]), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 5, 2, 5, []), (2, 6, 2, 6, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 10, 2, 10, []), (2, 11, 2, 5, [.swapPar 5 4]), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 5, 3, 5, []), (3, 6, 3, 6, []), (3, 8, 3, 8, []), (3, 9, 2, 3, [.swapPar 2 2]), (3, 11, 3, 5, [.swapPar 5 4]), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 5, 4, 5, []), (4, 6, 4, 6, []), (4, 8, 4, 8, []), (4, 9, 2, 4, [.swapPar 2 2]), (4, 11, 4, 5, [.swapPar 5 4]), (4, 12, 4, 12, []), (4, 13, 4, 13, []), (5, 6, 5, 6, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 2, 5, [.swapPar 2 2]), (5, 10, 5, 10, []), (5, 12, 5, 12, []), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 2, 6, [.swapPar 2 2]), (6, 10, 6, 10, []), (6, 11, 5, 6, [.swapPar 5 4]), (7, 8, 0, 8, [.swapPar 0 0]), (7, 9, 0, 2, [.swapPar 0 0, .swapPar 2 2]), (7, 11, 0, 5, [.swapPar 0 0, .swapPar 5 4]), (7, 12, 0, 12, [.swapPar 0 0]), (7, 13, 0, 13, [.swapPar 0 0]), (8, 9, 2, 8, [.swapPar 2 2]), (8, 10, 8, 10, []), (8, 11, 5, 8, [.swapPar 5 4]), (9, 10, 2, 10, [.swapPar 2 2]), (9, 11, 2, 5, [.swapPar 2 2, .swapPar 5 4]), (9, 12, 2, 12, [.swapPar 2 2]), (9, 13, 2, 13, [.swapPar 2 2]), (10, 11, 5, 10, [.swapPar 5 4]), (10, 12, 10, 12, []), (10, 13, 10, 13, []), (11, 12, 5, 12, [.swapPar 5 4]), (11, 13, 5, 13, [.swapPar 5 4])]
  [([0, 3, 4, 7, 10], .baseShort [(4, 0)] [(4, 4, [])]
    (.splitComps [([0, 3], none), ([7, 10], none)]
      [(0, 3, 2), (0, 10, 1), (3, 10, 3)]
      [(0, 10, 0, 10, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 10, 3, 10, [])]
      [])),
   ([1, 6, 8, 12, 13], .baseShort [(6, 4), (8, 5), (13, 5)] [(6, 6, []), (8, 8, []), (13, 13, [])]
    (.splitComps [([1], none), ([12], none)]
      [(1, 12, 6)]
      [(1, 12, 1, 12, [])]
      []))]

private lemma check_case_30 :
    checkProofNode certTable_30 7 [0, 1, 3, 2, 5, 6, 4] (List.range 14) proofTree_30 = true := by
  decide

private def certTable_31 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (11, false), (12, false), (6, true), (15, false)]), (1, [(1, false), (8, true), (7, true), (13, false), (14, false), (5, true), (4, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (12, false), (7, true), (14, true), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (13, true), (8, false), (15, true), (6, true), (11, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, false), (13, false), (2, true), (9, false), (4, false), (5, false), (15, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (14, true), (3, false), (10, false), (11, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, false), (2, true), (9, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (3, false), (10, false), (11, false), (12, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, false), (5, true), (10, true), (9, true), (2, false), (12, true), (7, false)]), (1, [(1, false), (8, true), (15, true), (6, false), (11, true), (4, true), (3, true), (13, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, false), (7, true), (15, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (5, false), (6, false), (14, true), (13, true), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (11, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (4, false), (12, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (11, true), (10, true), (3, true), (13, true), (6, true), (15, false)]), (1, [(2, false), (14, false), (5, true), (4, true), (9, true), (8, true), (7, true), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (5, false), (14, true), (2, true), (16, false), (12, true), (7, false)]), (1, [(1, false), (16, false), (13, false), (3, false), (4, false), (11, false), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (2, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (13, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (5, true), (4, true), (3, true), (12, true), (7, false)]), (1, [(2, false), (13, false), (6, false), (11, true), (10, true), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (4, true), (10, true), (2, false), (13, true), (7, true), (15, false)]), (1, [(1, false), (9, true), (8, true), (12, true), (11, true), (3, true), (14, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (5, true), (16, false), (10, false), (3, false), (12, false), (7, false)]), (1, [(2, false), (11, false), (4, false), (16, false), (9, true), (8, true), (15, true), (6, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (4, false), (5, false), (14, true), (13, true), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (12, false), (6, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (16, true), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (16, false), (13, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (16, true), (5, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (11, false), (12, false), (13, false), (16, true), (5, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (4, false), (16, false), (14, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (16, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (6, true), (5, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (5, true), (4, true), (10, true), (2, false), (13, true), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (3, false), (11, false), (12, false), (7, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (13, true), (6, true), (16, false), (10, false), (3, false), (4, false), (15, false)]), (1, [(0, false), (1, false), (14, false), (5, false), (16, false), (10, false), (3, false), (12, false), (7, false)]), (1, [(2, false), (11, false), (12, false), (6, true), (16, false), (9, true), (8, true), (15, true), (14, true)]), (1, [(2, false), (11, false), (4, false), (5, false), (16, false), (9, true), (8, true), (7, true), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (11, false), (16, true), (6, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (4, false), (5, false), (16, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (14, true), (13, true), (16, true), (6, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (16, true), (5, true), (15, false), (8, false)])]⟩
]

private def proofTree_31 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 8), (0, 3, 1), (0, 4, 13), (0, 5, 20), (0, 6, 15), (0, 8, 0), (0, 10, 2), (0, 11, 3), (0, 12, 4), (0, 13, 5), (1, 8, 7), (1, 10, 9), (1, 11, 10), (1, 12, 11), (1, 13, 12), (4, 8, 14), (4, 10, 16), (4, 11, 17), (4, 12, 18), (4, 13, 19), (5, 8, 21), (5, 10, 22), (5, 11, 23)]
  [(0, 8, 0, 8, []), (0, 9, 0, 3, [.swapPar 3 2]), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 0, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 1, 8, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (2, 9, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (2, 10, 1, 13, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (2, 11, 1, 12, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (2, 12, 1, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (2, 13, 1, 10, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 8, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (3, 10, 0, 13, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (3, 11, 0, 12, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (3, 12, 0, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (3, 13, 0, 10, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 4, 8, []), (4, 9, 0, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (4, 10, 4, 10, []), (4, 11, 4, 11, []), (4, 12, 4, 12, []), (4, 13, 4, 13, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (5, 10, 5, 10, []), (5, 11, 5, 11, []), (5, 12, 5, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (5, 13, 5, 10, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 4, 8, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (6, 9, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD, .swapPar 0 0]), (6, 10, 4, 13, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (6, 11, 4, 12, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (6, 12, 4, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD]), (6, 13, 4, 10, [.revC, .rotC 3, .swapCD, .revC, .rotC 4, .swapCD])]
  []

private lemma check_case_31 :
    checkProofNode certTable_31 7 [0, 1, 3, 4, 6, 2, 5] (List.range 14) proofTree_31 = true := by
  decide

private def certTable_32 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (4, false), (5, false), (12, false), (13, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (11, false), (6, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, false), (14, false), (5, false), (11, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (4, false), (15, false), (8, true), (13, true), (12, true), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, false), (7, false), (14, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (8, false), (15, true), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (14, true), (7, true), (12, false), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (13, false), (8, false), (15, true), (6, false), (11, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (7, true), (11, true), (5, false), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, true), (12, true), (6, true), (14, true), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (13, false), (6, true), (11, true), (4, false), (15, false)]), (1, [(1, false), (16, false), (10, false), (3, true), (12, true), (5, true), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (11, false), (5, true), (4, true), (3, true), (13, false), (7, false)]), (1, [(2, false), (12, true), (6, false), (14, false), (15, false), (8, false), (9, false), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (2, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (12, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (2, true), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (12, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-3 : Int), [(1, [(0, false), (1, false), (16, false), (14, false), (4, true), (3, true), (11, true), (6, false), (7, false)]), (1, [(0, false), (1, false), (16, false), (13, true), (12, true), (11, true), (10, true), (4, false), (15, false)]), (1, [(0, false), (9, false), (3, true), (2, true), (16, false), (13, true), (6, true), (5, true), (15, false)]), (1, [(2, false), (12, false), (6, true), (10, true), (9, true), (8, true), (15, true), (14, true), (16, true)]), (1, [(2, false), (11, true), (5, true), (4, true), (9, true), (8, true), (7, true), (13, false), (16, true)]), (1, [(1, false), (16, false), (14, false), (5, false), (10, true), (3, true), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (5, false), (10, true), (3, true), (12, false), (7, false)]), (1, [(2, false), (11, true), (6, false), (13, false), (4, true), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (4, false), (5, false), (12, false), (13, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (11, false), (6, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (2, true), (12, true), (5, true), (14, true), (7, false)]), (1, [(1, false), (13, false), (6, true), (11, true), (16, true), (3, false), (4, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (2, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (12, true), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (2, false), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (12, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (13, true), (6, true), (10, true), (4, false), (15, false)]), (1, [(3, false), (9, true), (8, true), (7, true), (12, true), (11, true), (5, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (2, true), (13, false), (6, true), (5, true), (15, false)]), (1, [(1, false), (12, true), (11, true), (10, true), (16, true), (4, false), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (12, false), (13, false), (6, true), (5, true), (15, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (16, true), (4, false), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (16, true), (4, false), (14, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (13, false), (6, true), (5, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (4, true), (3, true), (11, false), (12, false), (13, false), (7, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (5, false), (6, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, false), (6, true), (11, true), (16, true), (4, true), (15, false)]), (1, [(1, false), (12, true), (5, true), (16, false), (10, true), (3, false), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, false), (6, true), (11, false), (16, true), (4, true), (15, false)]), (1, [(1, false), (12, true), (16, true), (5, false), (10, true), (3, false), (14, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (5, true), (11, true), (2, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (12, true), (4, true), (3, true), (10, true), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (5, true), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (11, true), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (5, true), (12, false), (2, false), (3, false), (15, false)]), (1, [(1, false), (13, false), (14, false), (4, false), (11, true), (10, true), (16, true), (7, false), (8, false)])]⟩
]

private def proofTree_32 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 5), (0, 2, 4), (0, 3, 3), (0, 4, 2), (0, 5, 1), (0, 6, 0), (1, 8, 6), (1, 9, 7), (1, 10, 8), (1, 11, 9), (1, 12, 10), (1, 13, 11), (2, 8, 12), (2, 9, 13), (2, 10, 14), (2, 11, 15), (2, 12, 16), (3, 8, 17), (3, 9, 18), (3, 10, 19), (3, 11, 20), (4, 8, 21), (4, 9, 22), (4, 10, 23), (5, 8, 24), (5, 9, 25), (6, 8, 26)]
  [(0, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 9, 0, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 10, 0, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 1, 12, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 2, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (3, 13, 1, 11, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 4, 8, []), (4, 9, 4, 9, []), (4, 10, 4, 10, []), (4, 11, 3, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 12, 2, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 13, 1, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 5, 9, []), (5, 10, 4, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 11, 3, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 12, 2, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 13, 1, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 9, 5, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 10, 4, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 11, 3, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 12, 2, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 13, 1, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  []

private lemma check_case_32 :
    checkProofNode certTable_32 7 [0, 1, 3, 5, 2, 6, 4] (List.range 14) proofTree_32 = true := by
  decide

private def certTable_33 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (9, false), (4, true), (11, false), (6, false)]), (1, [(1, false), (13, false), (6, true), (5, true), (4, true), (3, true), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (2, false), (16, false), (10, false), (4, false), (12, true), (6, false), (7, false), (8, false)]), (1, [(1, false), (15, false), (7, true), (13, true), (5, false), (11, true), (3, true), (16, false), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (2, false), (3, false), (10, false), (11, false), (12, false), (13, false), (7, false), (8, false)]), (1, [(1, false), (15, false), (7, true), (6, true), (11, false), (12, false), (16, true), (3, false), (9, true)]), (1, [(2, false), (16, false), (13, false), (6, true), (5, true), (4, true), (9, true), (8, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, false), (13, true), (12, true), (11, true), (2, true), (15, false)]), (1, [(1, false), (15, false), (7, true), (6, true), (5, true), (12, false), (3, true), (10, true), (9, true)]), (1, [(2, false), (3, false), (4, false), (5, false), (16, false), (9, true), (8, true), (7, true), (14, false)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (2, false), (3, false), (11, true), (5, false), (16, false), (13, false), (7, false), (8, false)]), (1, [(1, false), (15, false), (7, true), (6, true), (16, false), (12, true), (4, false), (10, true), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (11, false), (6, true), (13, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false), (8, false)]), (1, [(0, false), (16, false), (5, false), (6, false), (7, false), (14, false), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (13, true), (6, false), (11, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, false), (12, false), (13, false), (14, false), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (7, true), (11, true), (4, false), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (13, true), (5, false), (11, true), (10, true), (2, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (14, false), (3, false), (4, false), (5, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (4, true), (11, false), (6, true), (13, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (3, true), (2, true), (16, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (6, false), (11, true), (4, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (3, true), (2, true), (16, false), (5, true), (12, true), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (11, false), (12, false), (13, false), (7, false)]), (1, [(1, false), (16, false), (10, true), (4, false), (5, false), (6, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (5, true), (12, false), (13, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (3, false), (4, false), (11, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (11, true), (6, false), (13, false), (2, true), (16, false), (15, false)]), (1, [(1, false), (16, false), (14, true), (3, false), (10, false), (5, true), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (12, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (16, false), (4, true), (11, false), (6, true), (13, false), (8, false)]), (1, [(0, false), (10, false), (3, true), (16, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, false), (11, true), (4, false), (13, false), (8, false)]), (1, [(0, false), (10, false), (3, true), (16, false), (5, true), (12, true), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, true), (6, true), (5, true), (4, true), (3, true), (16, false), (8, false)]), (1, [(2, false), (16, false), (7, true), (13, true), (12, true), (11, true), (10, true), (9, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (11, false), (5, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, true), (4, false), (12, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, true), (16, true), (3, false), (4, false), (11, true), (6, false), (7, false)]), (1, [(2, false), (16, false), (13, true), (12, true), (5, false), (10, true), (9, true), (8, true), (15, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (12, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (6, true), (16, true), (4, false), (13, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (12, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (16, false), (6, true), (5, true), (13, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (5, true), (4, true), (16, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (12, true), (5, false), (6, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (4, true), (16, false), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, true), (5, true), (16, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (6, false), (16, true), (4, true), (13, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (5, false), (6, false), (7, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, false), (6, false), (13, true), (4, false), (16, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (12, true), (5, true), (16, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (12, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, false), (4, true), (13, false), (6, true), (16, false), (8, false)]), (1, [(0, false), (10, false), (3, false), (4, false), (5, false), (16, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (11, true), (16, true), (6, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (16, true), (5, true), (12, false), (13, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (5, true), (12, false), (3, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (13, true), (4, false), (11, true), (10, true), (16, true), (7, false), (8, false)])]⟩
]

private def proofTree_33 : ProofNode :=
  .splitComps [([0], none), ([1, 2, 5, 8, 11], some (0, [])), ([3, 6, 9, 12, 13], some (0, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])), ([4], none), ([7], none), ([10], none)]
  [(0, 1, 5), (0, 2, 6), (0, 3, 7), (0, 4, 8), (0, 5, 9), (0, 6, 10), (1, 3, 11), (1, 4, 12), (1, 6, 13), (1, 9, 14), (1, 12, 15), (1, 13, 16), (2, 3, 17), (2, 4, 18), (2, 6, 19), (2, 9, 20), (2, 12, 21), (3, 4, 22), (3, 5, 23), (3, 8, 24), (3, 11, 25), (4, 5, 26), (4, 6, 27), (5, 6, 28), (5, 9, 29), (6, 8, 30)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 9, 0, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 10, 0, 4, [.swapPar 4 3]), (0, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 3, 1, 3, []), (1, 4, 1, 4, []), (1, 6, 1, 6, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 9, []), (1, 10, 1, 4, [.swapPar 4 3]), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 3, 2, 3, []), (2, 4, 2, 4, []), (2, 6, 2, 6, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 9, []), (2, 10, 2, 4, [.swapPar 4 3]), (2, 12, 2, 12, []), (2, 13, 1, 12, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 10, 3, 4, [.swapPar 4 3]), (3, 11, 3, 11, []), (4, 5, 4, 5, []), (4, 6, 4, 6, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 4, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 4 3]), (4, 9, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 4 3]), (4, 11, 3, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 4 3]), (4, 12, 2, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 4 3]), (4, 13, 1, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 4 3]), (5, 6, 5, 6, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 9, 5, 9, []), (5, 10, 4, 5, [.swapPar 4 3]), (5, 12, 2, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 13, 1, 9, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 10, 4, 6, [.swapPar 4 3]), (6, 11, 3, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 9, 0, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 10, 0, 4, [.swapPar 0 0, .swapPar 4 3]), (7, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 9, 5, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 10, 4, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 12, 2, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 13, 1, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (9, 10, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (9, 11, 3, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (10, 11, 3, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (10, 12, 2, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (10, 13, 1, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 12, 2, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 13, 1, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  [([1, 2, 5, 8, 11], .baseShort [(1, 0)] [(1, 1, [])]
    (.splitComps [([2, 5], none), ([8, 11], none)]
      [(2, 8, 1), (2, 11, 2), (5, 8, 3), (5, 11, 4)]
      [(2, 8, 2, 8, []), (2, 11, 2, 11, []), (5, 8, 5, 8, []), (5, 11, 5, 11, [])]
      []))]

private lemma check_case_33 :
    checkProofNode certTable_33 7 [0, 1, 3, 5, 4, 6, 2] (List.range 14) proofTree_33 = true := by
  decide

private def certTable_34 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (13, true), (12, true), (11, true), (4, false), (15, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (14, true), (3, false), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (10, true), (9, true), (2, false), (14, false), (5, false), (12, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (4, true), (3, true), (13, true), (6, true), (11, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, false), (13, false), (14, false), (5, false), (11, true), (10, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (15, false), (8, true), (12, true), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (11, true), (10, true), (9, true), (2, false), (14, false), (15, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (6, true), (5, true), (4, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (10, false), (11, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (5, false), (11, false), (12, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, false), (4, true), (10, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (12, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, true), (7, true), (11, true), (5, false), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, true), (14, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (4, false), (5, false), (12, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (11, false), (6, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (10, true), (3, true), (13, true), (12, true), (5, true), (15, false)]), (1, [(2, false), (14, false), (4, true), (9, true), (8, true), (7, true), (6, true), (11, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (4, true), (11, false), (7, false), (13, false), (2, true), (9, true)]), (1, [(1, false), (10, false), (3, true), (14, false), (15, false), (8, true), (12, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (12, true), (11, true), (5, true), (15, false)]), (1, [(1, false), (16, false), (13, false), (14, false), (4, true), (10, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (13, true), (3, false), (4, false), (5, false), (11, false), (7, false)]), (1, [(2, false), (12, true), (6, true), (10, true), (9, true), (8, true), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (13, true), (3, false), (10, false), (11, false), (7, false)]), (1, [(2, false), (12, true), (6, true), (5, true), (4, true), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (11, false), (6, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (4, false), (5, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, false), (4, true), (3, true), (16, false), (11, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (10, true), (9, true), (8, true), (15, true), (5, false), (12, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (10, true), (2, false), (13, true), (7, true), (6, true), (15, false)]), (1, [(1, false), (9, true), (8, true), (12, true), (11, true), (3, true), (14, false), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (13, false), (14, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (12, true), (11, true), (10, true), (4, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (13, true), (12, true), (6, true), (5, true), (15, false)]), (1, [(1, false), (2, false), (16, false), (14, false), (4, true), (10, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (13, false), (14, false), (16, true), (3, false), (10, false), (11, false), (7, false)]), (1, [(2, false), (16, false), (15, false), (8, false), (9, false), (4, false), (5, false), (6, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (5, true), (11, true), (2, true), (14, false), (15, false)]), (1, [(1, false), (13, true), (12, true), (4, true), (3, true), (10, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (5, false), (6, false), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (11, false), (12, false), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (12, true), (5, true), (4, true), (14, true), (16, true), (7, false)]), (1, [(1, false), (13, false), (16, true), (6, true), (11, true), (10, true), (3, false), (15, false), (8, false)])]⟩
]

private def proofTree_34 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 13), (0, 3, 16), (0, 4, 9), (0, 5, 2), (0, 6, 20), (0, 8, 0), (0, 9, 1), (0, 11, 3), (0, 12, 4), (0, 13, 5), (1, 8, 7), (1, 9, 8), (1, 11, 10), (1, 12, 11), (1, 13, 12), (2, 8, 14), (2, 9, 15), (2, 11, 17), (2, 12, 18), (2, 13, 19), (6, 8, 21), (6, 11, 22), (6, 12, 23)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 5, [.swapPar 5 3]), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 0, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 2, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 9, 2, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 10, 0, 2, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 11, 2, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 12, 2, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 13, 2, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 1, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 9, 1, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 10, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 11, 1, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 12, 1, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 13, 1, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 0, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 9, 0, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 11, 0, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 12, 0, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 13, 0, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 9, 6, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (6, 10, 0, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (6, 11, 6, 11, []), (6, 12, 6, 12, []), (6, 13, 6, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD])]
  []

private lemma check_case_34 :
    checkProofNode certTable_34 7 [0, 1, 3, 5, 6, 2, 4] (List.range 14) proofTree_34 = true := by
  decide

private def certTable_35 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (4, false), (5, false), (12, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (13, true), (6, true), (11, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (6, false), (13, false), (14, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (15, false), (7, true), (12, true), (5, true), (4, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (3, true), (14, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (12, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (13, false), (4, true), (11, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (6, true), (5, true), (14, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (15, false), (7, true), (11, true), (10, true), (4, false), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (11, true), (10, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (4, false), (5, false), (6, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (12, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (11, false), (7, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (4, false), (5, false), (12, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (11, false), (6, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (11, false), (6, false), (13, false), (4, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (5, false), (12, false), (7, false), (8, false), (9, false), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, false), (7, false), (13, false), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (8, false), (15, true), (14, true), (5, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (12, true), (6, true), (10, true), (4, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (9, true), (8, true), (7, true), (11, true), (5, true), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, false), (12, false), (13, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (3, false), (4, false), (5, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, false), (12, false), (13, false), (2, true), (16, false), (15, false)]), (1, [(1, false), (16, false), (14, true), (3, false), (4, false), (5, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (12, false), (8, false)]), (1, [(0, false), (16, false), (3, true), (14, true), (13, true), (7, true), (11, true), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (7, true), (6, true), (5, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (11, false), (6, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (4, false), (5, false), (12, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (12, false), (8, false)]), (1, [(0, false), (16, false), (5, false), (13, true), (7, true), (11, true), (10, true), (2, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (14, false), (3, false), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (12, true), (6, true), (5, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (13, false), (4, true), (10, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, false), (12, false), (13, false), (16, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (16, true), (3, false), (4, false), (5, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, false), (12, false), (13, false), (2, false), (16, false), (15, false)]), (1, [(1, false), (14, false), (16, true), (3, false), (4, false), (5, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (5, true), (4, true), (3, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (5, false), (6, false), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (11, false), (12, false), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (11, false), (6, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (5, false), (12, false), (13, false), (16, true), (7, false), (8, false)])]⟩
]

private def proofTree_35 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 13), (0, 3, 16), (0, 4, 9), (0, 5, 2), (0, 6, 20), (0, 8, 0), (0, 9, 1), (0, 11, 3), (0, 12, 4), (0, 13, 5), (1, 8, 7), (1, 9, 8), (1, 11, 10), (1, 12, 11), (1, 13, 12), (2, 8, 14), (2, 9, 15), (2, 11, 17), (2, 12, 18), (2, 13, 19), (6, 8, 21), (6, 11, 22), (6, 12, 23)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 5, [.swapPar 5 3]), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 0, 4, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 0, 3, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 2, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 9, 2, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 10, 0, 2, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (3, 11, 2, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 12, 2, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (3, 13, 2, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 1, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 9, 1, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 10, 0, 1, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (4, 11, 1, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 12, 1, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (4, 13, 1, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 0, 9, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 9, 0, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 11, 0, 13, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 12, 0, 12, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (5, 13, 0, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 9, 6, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD]), (6, 10, 0, 6, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD, .swapPar 0 0]), (6, 11, 6, 11, []), (6, 12, 6, 12, []), (6, 13, 6, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 3, .swapCD])]
  []

private lemma check_case_35 :
    checkProofNode certTable_35 7 [0, 1, 3, 5, 6, 4, 2] (List.range 14) proofTree_35 = true := by
  decide

private def certTable_36 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (13, false), (14, false), (4, true), (11, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (5, false), (6, false), (12, false), (3, false), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (10, true), (4, false), (5, false), (6, false), (12, false), (2, true), (8, true)]), (1, [(1, false), (9, false), (3, true), (13, false), (14, false), (15, false), (7, true), (11, true), (16, true)])]⟩,
  ⟨(-4 : Int), [(1, [(0, false), (16, false), (11, true), (6, true), (5, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (12, false), (2, true), (9, false), (4, false), (14, true), (6, false), (7, false)]), (1, [(0, false), (16, false), (11, true), (10, true), (4, false), (14, true), (13, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (12, false), (2, true), (9, false), (10, false), (6, true), (5, true), (15, false)]), (1, [(1, false), (8, true), (7, true), (10, true), (4, false), (14, true), (13, true), (12, true), (16, true)]), (1, [(1, false), (8, true), (15, true), (14, true), (6, false), (10, true), (3, true), (12, true), (16, true)]), (2, [(1, false), (9, false), (3, true), (13, false), (5, true), (15, false), (7, true), (11, false), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (13, false), (5, true), (4, true), (10, false), (11, false), (2, true), (8, true)]), (1, [(0, false), (16, false), (12, true), (2, true), (9, false), (4, false), (14, true), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (6, false), (10, true), (3, true), (12, false), (16, true)]), (1, [(1, false), (9, false), (3, true), (11, true), (7, false), (15, true), (5, false), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (10, false), (4, false), (5, false), (6, false), (13, true), (12, true), (8, false)]), (1, [(0, false), (16, false), (5, true), (14, true), (7, false), (11, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (15, false), (8, true), (7, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (6, false), (10, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (4, false), (5, false), (12, true), (11, true), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (14, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (13, false), (6, true), (5, true), (11, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, true), (12, true), (7, true), (6, true), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (11, false), (6, true), (5, true), (15, false)]), (1, [(1, false), (16, false), (10, false), (4, false), (14, true), (13, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (11, false), (6, true), (14, false), (15, false)]), (1, [(1, false), (16, false), (10, true), (4, false), (5, false), (13, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (11, true), (6, true), (14, false), (15, false)]), (1, [(1, false), (16, false), (12, false), (13, false), (5, true), (4, true), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (12, true), (3, false), (4, false), (14, true), (6, false), (7, false)]), (1, [(2, false), (11, true), (10, true), (9, true), (8, true), (15, true), (5, false), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (13, false), (6, true), (5, true), (4, true), (11, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (6, false), (7, false), (12, false), (3, false), (4, false), (15, false)]), (1, [(0, false), (10, false), (3, true), (2, true), (16, false), (5, true), (14, true), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (13, true), (12, true), (3, false), (10, false), (7, false)]), (1, [(2, false), (11, true), (6, true), (5, true), (4, true), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (11, false), (12, false), (13, false), (5, true), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (4, false), (14, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (13, false), (14, false), (4, true), (3, true), (16, false), (11, false), (7, false)]), (1, [(2, false), (16, false), (10, true), (9, true), (8, true), (15, true), (5, false), (6, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (2, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (12, true), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (16, true), (3, false), (10, false), (6, true), (14, false), (15, false)]), (1, [(2, false), (16, false), (13, false), (5, true), (4, true), (9, true), (8, true), (7, true), (11, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (16, false), (6, false), (14, false), (4, true), (11, false), (8, false)]), (1, [(0, false), (1, false), (12, true), (7, true), (6, true), (16, true), (3, false), (4, false), (15, false)]), (1, [(0, false), (1, false), (13, false), (14, false), (5, false), (16, true), (3, false), (11, false), (8, false)]), (1, [(0, false), (10, false), (3, true), (2, true), (12, true), (7, true), (6, true), (5, true), (15, false)]), (1, [(0, false), (10, false), (4, false), (5, false), (16, true), (2, true), (13, false), (7, false), (8, false)]), (2, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (13, false), (14, false), (16, true), (3, false), (10, false), (7, false)]), (1, [(2, false), (16, false), (15, false), (8, false), (9, false), (4, false), (5, false), (6, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (6, false), (13, true), (2, true), (10, false), (11, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (7, false), (12, false), (3, false), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (11, false), (12, false), (13, false), (5, true), (15, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (4, false), (14, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (4, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (11, false), (6, true), (5, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, false), (14, false), (4, true), (16, false), (11, true), (7, false)]), (1, [(1, false), (12, true), (16, true), (3, true), (10, false), (6, true), (5, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (12, false), (16, true), (4, false), (14, true), (6, false), (7, false)]), (1, [(1, false), (11, true), (10, true), (3, false), (16, false), (13, false), (5, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (5, true), (14, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (13, false), (6, true), (5, true), (4, true), (3, true), (11, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, true), (7, true), (6, true), (16, true), (4, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (5, true), (4, true), (16, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (14, true), (13, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (5, false), (13, true), (12, true), (11, true), (3, false), (15, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (4, true), (14, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, false), (14, false), (4, false), (16, false), (11, false), (7, false)]), (1, [(1, false), (12, true), (6, true), (5, true), (16, false), (10, true), (3, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (16, false), (12, false), (13, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (16, true), (5, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (14, true), (5, true), (16, false), (12, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (6, true), (13, true), (16, true), (4, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (14, false), (16, true), (5, false), (12, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (6, true), (13, false), (4, false), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (5, true), (4, true), (10, true), (2, false), (12, true), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (3, false), (11, false), (7, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (13, false), (4, true), (3, true), (10, true), (16, true), (6, false), (7, false)]), (1, [(0, false), (9, false), (16, true), (6, false), (11, true), (2, true), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (14, true), (5, false), (16, false), (9, true), (8, true), (7, true), (12, false)]), (1, [(1, false), (12, true), (11, true), (10, true), (16, true), (5, true), (4, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (6, false), (12, false), (13, false), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, true), (5, false), (16, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, true), (16, false), (12, false), (13, false), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, true), (5, false), (16, false), (11, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (16, true), (5, true), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, true), (13, true), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (5, true), (16, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (13, false), (6, false), (16, true), (4, true), (3, true), (11, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (12, true), (7, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (12, false), (4, true), (14, false), (16, true), (6, false), (7, false)]), (1, [(1, false), (11, true), (10, true), (3, false), (13, true), (5, false), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (14, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (10, false), (4, false), (5, false), (13, true), (12, true), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (2, false), (3, false), (11, false), (6, true), (5, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (11, true), (2, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (12, true), (5, true), (4, true), (3, true), (10, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (6, true), (12, false), (13, false), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, true), (5, false), (11, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (12, true), (16, true), (6, true), (5, true), (4, true), (15, false)]), (1, [(1, false), (13, false), (14, false), (3, true), (10, false), (11, false), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (14, true), (5, false), (11, false), (12, false), (16, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (6, false), (16, false), (13, false), (4, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (11, true), (3, false), (14, true), (5, true), (16, false), (8, false)]), (1, [(0, false), (10, false), (2, true), (13, false), (6, false), (7, false), (16, true), (4, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (4, true), (14, false), (16, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (13, true), (5, false), (6, false), (16, false), (15, false), (8, false)])]⟩
]

private def proofTree_36 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 13), (0, 3, 20), (0, 4, 4), (0, 5, 32), (0, 6, 39), (0, 8, 0), (0, 9, 1), (0, 10, 2), (0, 11, 3), (0, 13, 5), (1, 4, 11), (1, 8, 7), (1, 9, 8), (1, 10, 9), (1, 11, 10), (1, 13, 12), (2, 4, 18), (2, 8, 14), (2, 9, 15), (2, 10, 16), (2, 11, 17), (2, 13, 19), (3, 4, 25), (3, 8, 21), (3, 9, 22), (3, 10, 23), (3, 11, 24), (3, 13, 26), (4, 5, 37), (4, 6, 44), (4, 8, 27), (4, 9, 28), (4, 10, 29), (4, 11, 30), (4, 13, 31), (5, 8, 33), (5, 9, 34), (5, 10, 35), (5, 11, 36), (5, 13, 38), (6, 8, 40), (6, 9, 41), (6, 10, 42), (6, 11, 43), (6, 13, 45)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 4, [.swapPar 4 5]), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 4, [.swapPar 4 5]), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 4, [.swapPar 4 5]), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 3, 4, [.swapPar 4 5]), (3, 13, 3, 13, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 4, 8, []), (4, 9, 4, 9, []), (4, 10, 4, 10, []), (4, 11, 4, 11, []), (4, 13, 4, 13, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 5, 9, []), (5, 10, 5, 10, []), (5, 11, 5, 11, []), (5, 12, 4, 5, [.swapPar 4 5]), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 9, 6, 9, []), (6, 10, 6, 10, []), (6, 11, 6, 11, []), (6, 12, 4, 6, [.swapPar 4 5]), (6, 13, 6, 13, [])]
  []

private lemma check_case_36 :
    checkProofNode certTable_36 7 [0, 1, 3, 6, 2, 5, 4] (List.range 14) proofTree_36 = true := by
  decide

private def certTable_37 : List FarkasCert := [
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (4, false), (12, true), (6, true), (15, false)]), (1, [(0, false), (16, false), (9, true), (2, false), (14, false), (5, true), (4, true), (11, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (13, false), (3, false), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (6, true), (5, true), (13, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (14, false), (15, false), (7, true), (12, false), (4, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, false), (4, true), (10, false), (6, true), (14, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (3, true), (13, true), (5, false), (15, false), (7, true), (11, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, true), (5, true), (11, false), (7, true), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (4, true), (14, false), (6, true), (12, true), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (14, false), (5, true), (4, true), (11, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (3, true), (13, true), (12, true), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (13, false), (2, true), (16, false), (11, false), (6, true), (15, false)]), (1, [(1, false), (16, false), (10, true), (3, true), (14, false), (5, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (16, false), (11, true), (10, true), (4, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (9, false), (4, false), (12, true), (16, true), (2, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (3, false), (10, false), (11, false), (12, false), (5, false), (15, false), (8, false)]), (1, [(3, false), (9, true), (8, true), (7, true), (6, true), (5, true), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (16, true), (2, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (13, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (12, false), (2, true), (16, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (16, false), (13, true), (3, false), (10, false), (11, false), (5, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (13, true), (3, false), (4, false), (11, true), (7, false)]), (1, [(2, false), (12, true), (5, false), (6, false), (10, true), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (4, false), (13, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (11, false), (12, false), (5, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (5, false), (14, true), (2, false), (16, false), (11, true), (7, false)]), (1, [(1, false), (13, true), (12, true), (16, true), (3, false), (10, false), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (16, true), (2, true), (14, false), (15, false)]), (1, [(1, false), (13, true), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (2, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (13, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (11, true), (6, true), (13, true), (2, false), (16, false), (15, false)]), (1, [(1, false), (12, true), (5, false), (14, false), (16, true), (3, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (10, true), (2, false), (13, true), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (3, false), (11, false), (12, false), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, true), (4, true), (16, false), (11, true), (6, true), (15, false)]), (1, [(1, false), (14, false), (5, true), (12, true), (16, true), (3, true), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (2, true), (13, true), (16, true), (4, false), (11, true), (6, true), (15, false)]), (1, [(1, false), (14, false), (5, true), (12, false), (16, true), (3, true), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (13, true), (12, true), (5, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (4, true), (16, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (14, true), (13, true), (12, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (6, true), (5, true), (4, true), (16, false), (15, false), (8, false)])]⟩
]

private def proofTree_37 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 3), (0, 2, 10), (0, 3, 17), (0, 8, 0), (0, 9, 1), (0, 10, 2), (1, 8, 4), (1, 9, 5), (1, 10, 6), (1, 11, 7), (1, 12, 8), (1, 13, 9), (2, 8, 11), (2, 9, 12), (2, 10, 13), (2, 11, 14), (2, 12, 15), (2, 13, 16), (3, 8, 18), (3, 9, 19), (3, 10, 20), (3, 11, 21), (3, 12, 22), (3, 13, 23)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (0, 12, 0, 9, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (0, 13, 0, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 7, 0, 3, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (4, 8, 3, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 9, 3, 12, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 10, 3, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 11, 3, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 12, 3, 9, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (4, 13, 3, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 7, 0, 2, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (5, 8, 2, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 9, 2, 12, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 10, 2, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 11, 2, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 12, 2, 9, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 13, 2, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 7, 0, 1, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (6, 8, 1, 13, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 9, 1, 12, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 10, 1, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 11, 1, 10, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 12, 1, 9, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 13, 1, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  []

private lemma check_case_37 :
    checkProofNode certTable_37 7 [0, 1, 3, 6, 4, 2, 5] (List.range 14) proofTree_37 = true := by
  decide

private def certTable_38 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (5, true), (12, true), (11, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (12, false), (5, false), (14, false), (3, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (15, false), (7, true), (6, true), (13, true), (4, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, true), (10, true), (4, false), (5, false), (14, false), (2, true), (8, true)]), (1, [(1, false), (9, false), (3, true), (15, false), (7, true), (6, true), (13, true), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (12, true), (7, true), (14, false), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (11, true), (4, false), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (11, true), (10, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (4, false), (5, false), (6, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (12, true), (11, true), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (11, false), (12, false), (6, false), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (11, false), (12, false), (5, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (2, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(1, false), (16, false), (11, false), (6, true), (5, true), (4, true), (3, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (2, true), (16, false), (12, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (16, false), (11, true), (10, true), (4, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (2, true), (16, false), (15, false)]), (1, [(1, false), (16, false), (14, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (3, true), (14, true), (6, true), (12, true), (11, true), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (7, true), (6, true), (5, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (16, false), (11, false), (12, false), (5, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, true), (4, false), (13, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (5, false), (13, false), (16, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (16, true), (3, false), (4, false), (12, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (5, false), (13, false), (2, false), (16, false), (15, false)]), (1, [(1, false), (14, false), (16, true), (3, false), (4, false), (12, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (10, true), (2, false), (14, true), (6, true), (12, true), (8, false)]), (1, [(1, false), (9, true), (15, true), (3, false), (11, false), (7, true), (13, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, true), (11, false), (12, false), (5, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, true), (16, true), (4, false), (13, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, true), (12, true), (4, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (13, true), (5, true), (11, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (16, false), (14, true), (13, true), (5, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (10, false), (6, true), (12, true), (4, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, false), (12, false), (5, false), (14, false), (3, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (11, true), (4, false), (5, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (5, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (13, false), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (13, false), (14, false), (16, true), (6, false), (7, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (5, false), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, false), (4, false), (5, false), (6, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (11, false), (12, false), (13, false), (16, true), (7, false), (8, false)])]⟩
]

private def proofTree_38 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 12), (0, 3, 17), (0, 4, 3), (0, 5, 22), (0, 6, 21), (0, 8, 0), (0, 9, 1), (0, 10, 2), (0, 12, 4), (0, 13, 5), (1, 8, 7), (1, 9, 8), (1, 10, 9), (1, 12, 10), (1, 13, 11), (2, 8, 13), (2, 9, 14), (2, 12, 15), (2, 13, 16), (3, 8, 18), (3, 12, 19), (3, 13, 20), (5, 12, 23), (5, 13, 24), (6, 12, 25)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 4, [.swapPar 4 4]), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 0, 10, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 1, 9, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (2, 11, 0, 9, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 9, 2, 8, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (3, 10, 1, 8, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (3, 11, 0, 8, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 0, 3, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (4, 9, 0, 2, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (4, 10, 0, 1, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (4, 12, 0, 6, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (4, 13, 0, 5, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 3, 13, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (5, 9, 2, 13, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (5, 10, 1, 13, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (5, 11, 0, 13, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (5, 12, 5, 12, []), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 3, 12, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (6, 9, 2, 12, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (6, 10, 1, 12, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (6, 11, 0, 12, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD]), (6, 12, 6, 12, []), (6, 13, 5, 12, [.swapCD, .revC, .rotC 2, .swapCD, .revC, .rotC 2, .swapCD])]
  []

private lemma check_case_38 :
    checkProofNode certTable_38 7 [0, 1, 3, 6, 4, 5, 2] (List.range 14) proofTree_38 = true := by
  decide

private def certTable_39 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, true), (4, true), (3, true), (10, false), (6, false)]), (1, [(0, false), (8, false), (4, false), (5, false), (10, true), (2, true), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(0, false), (9, false), (16, true), (2, false), (3, false), (11, true), (5, false), (13, true), (7, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, false), (3, false), (10, true), (5, false), (12, true), (7, false)]), (1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (2, false), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (2, true), (16, false), (15, false)]), (1, [(1, false), (16, false), (14, true), (3, false), (4, false), (5, false), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (4, true), (3, true), (2, true), (14, true), (6, false), (7, false)]), (1, [(1, false), (15, false), (7, true), (13, false), (5, true), (11, false), (3, true), (16, false), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, true), (16, true), (3, false), (10, true), (5, false), (12, true), (7, false)]), (1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (2, true), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true), (7, false)]), (1, [(0, false), (9, false), (16, true), (6, true), (13, false), (4, true), (11, false), (2, true), (15, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (2, true), (10, false), (5, true), (12, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (13, false), (6, true), (11, false), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (14, true), (7, false), (12, true), (5, false), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (13, false), (6, true), (11, false), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (10, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (4, true), (12, false), (7, true), (14, false), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (3, true), (15, false), (8, true), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (16, false), (5, false), (11, false), (3, true), (14, true), (7, false), (8, false)]), (1, [(0, false), (10, false), (6, false), (7, false), (12, true), (4, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (7, false), (12, true), (4, false), (5, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (4, true), (3, true), (2, true), (16, false), (6, true), (13, true), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (16, false), (4, true), (11, true), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (5, true), (16, true), (3, false), (12, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (11, true), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (14, true), (5, true), (4, true), (3, true), (16, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (4, true), (12, false), (13, false), (6, false), (16, true), (2, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (13, true), (8, false)]), (1, [(0, false), (1, false), (2, false), (11, true), (4, true), (16, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (5, false), (16, true), (3, true), (12, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (14, true), (6, false), (16, true), (4, false), (11, false), (12, false), (8, false)]), (1, [(0, false), (10, false), (5, false), (13, true), (7, true), (16, true), (3, true), (2, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (13, true), (7, false), (8, false)]), (1, [(0, false), (1, false), (14, true), (6, false), (12, true), (11, true), (4, true), (16, false), (8, false)]), (1, [(0, false), (10, false), (5, false), (6, false), (7, false), (16, true), (3, true), (2, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (4, false), (11, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (10, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (3, false), (16, false), (12, false), (6, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (11, false), (16, true), (4, false), (5, false), (13, true), (7, false), (8, false)])]⟩
]

private def proofTree_39 : ProofNode :=
  .splitComps [([0], none), ([1, 2, 4, 6, 8, 10, 12, 13], some (0, [])), ([3], none), ([5], none), ([7], none), ([9], none), ([11], none)]
  [(0, 1, 7), (0, 2, 8), (0, 3, 9), (0, 4, 10), (0, 6, 11), (1, 3, 12), (1, 5, 13), (2, 3, 14), (2, 5, 15), (3, 4, 16), (3, 5, 17), (3, 6, 18), (3, 8, 19), (3, 10, 20)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 5, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0, .swapPar 3 2]), (0, 6, 0, 6, []), (0, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 9, 0, 3, [.swapPar 3 2]), (0, 10, 0, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 3, 1, 3, []), (1, 5, 1, 5, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 3, [.swapPar 3 2]), (1, 11, 1, 5, [.swapPar 5 4]), (2, 3, 2, 3, []), (2, 5, 2, 5, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 2, 3, [.swapPar 3 2]), (2, 11, 2, 5, [.swapPar 5 4]), (3, 4, 3, 4, []), (3, 5, 3, 5, []), (3, 6, 3, 6, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 10, 3, 10, []), (3, 11, 3, 5, [.swapPar 5 4]), (3, 12, 2, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 4]), (3, 13, 1, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 4]), (4, 5, 3, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 3, 4, [.swapPar 3 2]), (4, 11, 3, 10, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (5, 6, 3, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (5, 7, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (5, 8, 3, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (5, 9, 3, 5, [.swapPar 3 2]), (5, 10, 3, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (5, 12, 2, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (5, 13, 1, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 3 2]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 3, 6, [.swapPar 3 2]), (6, 11, 3, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 9, 0, 3, [.swapPar 0 0, .swapPar 3 2]), (7, 10, 0, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 11, 0, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 9, 3, 8, [.swapPar 3 2]), (8, 11, 3, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (9, 10, 3, 10, [.swapPar 3 2]), (9, 11, 3, 5, [.swapPar 3 2, .swapPar 5 4]), (9, 12, 2, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (9, 13, 1, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (10, 11, 3, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 12, 2, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (11, 13, 1, 3, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
  [([1, 2, 4, 6, 8, 10, 12, 13], .baseShort [(4, 0)] [(4, 4, []), (10, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
    (.splitComps [([1, 2, 6], none), ([8, 12, 13], none)]
      [(1, 8, 1), (1, 12, 2), (1, 13, 3), (2, 8, 4), (2, 12, 5), (6, 8, 6)]
      [(1, 8, 1, 8, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 8, 2, 8, []), (2, 12, 2, 12, []), (2, 13, 1, 12, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 8, 6, 8, []), (6, 12, 2, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (6, 13, 1, 8, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
      []))]

private lemma check_case_39 :
    checkProofNode certTable_39 7 [0, 1, 4, 3, 6, 5, 2] (List.range 14) proofTree_39 = true := by
  decide

private def certTable_40 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (7, false), (11, true), (5, true), (15, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (6, false), (14, false), (4, true), (12, true), (8, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (11, false), (7, true), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (12, false), (13, false), (6, true), (5, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (10, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (10, true), (2, false), (3, false), (14, true), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (4, false), (11, false), (12, false), (13, false), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, false), (11, true), (5, false), (14, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (4, true), (15, false), (8, true), (12, false), (13, false), (6, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (13, false), (6, false), (11, true), (4, true), (15, false)]), (1, [(1, false), (16, false), (10, false), (5, false), (14, false), (3, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (10, true), (4, true), (14, true), (13, true), (12, true), (7, false)]), (1, [(2, false), (3, false), (15, false), (8, false), (9, false), (5, false), (6, false), (11, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (2, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (16, false), (12, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (16, false), (12, true), (3, false), (14, true), (5, true), (10, false), (7, false)]), (1, [(0, false), (9, false), (10, false), (11, false), (2, true), (16, false), (13, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (4, false), (9, true), (8, true), (7, true), (6, true), (13, true), (16, true)]), (1, [(1, false), (16, false), (12, true), (11, true), (6, true), (5, true), (4, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, false), (4, false), (5, false), (12, true), (11, true), (7, false)]), (1, [(2, false), (3, false), (15, false), (8, false), (9, false), (10, false), (6, true), (13, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (3, true), (12, false), (5, true), (10, false), (7, false)]), (1, [(2, false), (11, true), (6, true), (13, false), (4, false), (9, true), (8, true), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (2, true), (12, true), (6, true), (14, false), (15, false)]), (1, [(1, false), (13, false), (5, true), (4, true), (3, true), (16, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, true), (3, true), (16, false), (12, false), (13, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (11, true), (10, true), (5, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (5, false), (6, false), (11, false), (12, false), (16, true), (3, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (13, false), (14, false), (4, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (3, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (14, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (3, true), (16, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (14, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, true), (16, false), (12, false), (2, false), (14, true), (6, false), (7, false)]), (1, [(1, false), (13, false), (5, true), (10, false), (11, false), (16, true), (3, true), (15, false), (8, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (16, false), (13, false), (5, true), (10, false), (7, false)]), (1, [(0, false), (9, false), (5, false), (6, false), (11, false), (12, false), (16, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (6, false), (7, false), (8, false), (9, false), (4, true), (16, false), (12, true)]), (1, [(1, false), (11, true), (10, true), (4, true), (16, false), (13, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (3, true), (15, false)]), (1, [(1, false), (2, false), (14, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (3, false), (16, false), (15, false)]), (1, [(1, false), (2, false), (14, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (16, true), (5, false), (14, false), (3, false), (10, false), (7, false)]), (1, [(2, false), (15, false), (8, false), (9, false), (4, false), (16, false), (13, false), (6, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (5, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (16, false), (13, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (16, false), (14, true), (13, true), (12, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (10, false), (6, true), (5, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (12, false), (13, false), (16, true), (6, false), (10, true), (3, true), (15, false)]), (1, [(2, false), (14, true), (16, true), (5, true), (4, true), (9, true), (8, true), (7, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, false), (16, true), (5, true), (4, true), (10, false), (7, false)]), (1, [(3, false), (9, true), (8, true), (15, true), (16, true), (6, false), (11, false), (12, false), (13, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (14, false), (16, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (16, false), (15, false), (8, false)])]⟩
]

private def proofTree_40 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 0), (0, 2, 1), (0, 3, 2), (0, 4, 3), (0, 5, 4), (0, 6, 5), (1, 8, 6), (1, 9, 7), (1, 10, 8), (1, 11, 9), (1, 12, 10), (1, 13, 11), (2, 9, 12), (2, 10, 13), (2, 11, 14), (2, 12, 15), (2, 13, 16), (3, 10, 17), (3, 11, 18), (3, 12, 19), (3, 13, 20), (4, 11, 21), (4, 12, 22), (4, 13, 23), (5, 12, 24), (5, 13, 25), (6, 13, 26)]
  [(0, 8, 0, 1, [.swapCD, .swapPar 0 0]), (0, 9, 0, 2, [.swapCD, .swapPar 0 0]), (0, 10, 0, 3, [.swapCD, .swapPar 0 0]), (0, 11, 0, 4, [.swapCD, .swapPar 0 0]), (0, 12, 0, 5, [.swapCD, .swapPar 0 0]), (0, 13, 0, 6, [.swapCD, .swapPar 0 0]), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 1, 9, [.swapCD]), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 1, 10, [.swapCD]), (3, 9, 2, 10, [.swapCD]), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 1, 11, [.swapCD]), (4, 9, 2, 11, [.swapCD]), (4, 10, 3, 11, [.swapCD]), (4, 11, 4, 11, []), (4, 12, 4, 12, []), (4, 13, 4, 13, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 1, 12, [.swapCD]), (5, 9, 2, 12, [.swapCD]), (5, 10, 3, 12, [.swapCD]), (5, 11, 4, 12, [.swapCD]), (5, 12, 5, 12, []), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 1, 13, [.swapCD]), (6, 9, 2, 13, [.swapCD]), (6, 10, 3, 13, [.swapCD]), (6, 11, 4, 13, [.swapCD]), (6, 12, 5, 13, [.swapCD]), (6, 13, 6, 13, [])]
  []

private lemma check_case_40 :
    checkProofNode certTable_40 7 [0, 1, 4, 6, 2, 5, 3] (List.range 14) proofTree_40 = true := by
  decide

private def certTable_41 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, true), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (14, true), (13, true), (12, true), (11, true), (10, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (12, false), (3, true), (14, true), (5, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (15, false), (7, true), (6, true), (13, true), (4, false), (10, false), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (12, false), (3, true), (2, true), (9, false), (5, false), (6, false), (7, false)]), (1, [(0, false), (16, false), (11, true), (10, true), (5, false), (13, true), (3, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (4, true), (13, false), (14, false), (15, false), (7, true), (11, false), (16, true)]), (1, [(1, false), (8, true), (15, true), (14, true), (6, false), (10, true), (4, true), (12, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (13, false), (6, false), (10, true), (4, true), (3, true), (2, true), (8, true)]), (1, [(0, false), (16, false), (12, true), (11, true), (10, true), (5, false), (14, false), (2, true), (8, true)]), (1, [(1, false), (9, false), (4, true), (11, true), (7, false), (15, true), (14, true), (13, true), (16, true)]), (1, [(1, false), (9, false), (5, false), (6, false), (7, false), (15, true), (3, false), (12, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, false), (3, false), (11, true), (6, true), (5, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (15, false), (7, true), (10, true), (4, true), (12, false), (13, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (3, false), (11, true), (6, true), (5, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, true), (12, true), (4, false), (10, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (14, true), (13, true), (5, false), (11, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (6, false), (7, false), (12, false), (4, true), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (2, false), (14, true), (13, true), (4, false), (11, false), (7, false)]), (1, [(1, false), (16, false), (10, false), (5, false), (6, false), (12, false), (3, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (2, false), (3, false), (13, false), (6, false), (7, false)]), (1, [(1, false), (16, false), (11, false), (12, false), (4, false), (5, false), (14, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (12, false), (4, false), (10, false), (6, true), (14, false), (15, false)]), (1, [(2, false), (3, false), (13, false), (5, true), (9, true), (8, true), (7, true), (11, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (12, true), (11, true), (10, true), (5, false), (14, false), (15, false)]), (1, [(2, false), (3, false), (4, false), (9, true), (8, true), (7, true), (6, true), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, true), (12, true), (3, true), (2, true), (16, false), (15, false)]), (1, [(1, false), (16, false), (14, true), (13, true), (5, true), (4, true), (11, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (2, true), (10, false), (5, true), (13, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (6, true), (11, false), (12, false), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (3, false), (4, false), (11, false), (6, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, false), (5, false), (13, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, true), (3, true), (16, false), (11, false), (6, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (16, false), (10, true), (5, false), (13, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (6, true), (13, true), (12, true), (16, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (4, true), (3, true), (16, false), (11, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (5, false), (6, false), (11, false), (12, false), (16, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (13, true), (16, true), (3, false), (4, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, true), (11, true), (6, true), (13, false), (16, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (16, true), (3, false), (12, false), (5, true), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (2, false), (16, false), (15, false)]), (1, [(1, false), (14, false), (16, true), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (4, true), (3, true), (2, true), (10, false), (6, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (5, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (4, false), (11, false), (6, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (10, true), (16, true), (3, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, true), (16, false), (11, false), (6, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (10, false), (16, true), (3, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (3, true), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (12, true), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (3, false), (16, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (12, false), (16, true), (4, false), (5, false), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (5, false), (6, false), (11, false), (3, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (16, true), (4, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (5, false), (13, false), (14, false), (16, true), (3, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (12, false), (6, false), (10, true), (4, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (6, false), (7, false), (11, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(0, false), (16, false), (5, true), (10, true), (2, false), (3, false), (13, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (5, false), (16, true)]), (1, [(1, false), (10, false), (4, true), (12, true), (8, false), (15, true), (14, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (4, true), (11, false), (6, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (16, false), (10, false), (3, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (16, false), (11, false), (6, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (16, false), (10, true), (3, true), (12, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (16, false), (11, true), (6, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (16, false), (12, false), (3, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (16, false), (13, false), (6, false), (11, false), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, true), (16, false), (12, true), (3, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (11, true), (6, true), (5, true), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (12, false), (13, false), (16, true), (4, true), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (16, false), (14, true), (13, true), (12, true), (11, true), (7, false)]), (1, [(1, false), (2, false), (3, false), (10, false), (6, true), (5, true), (16, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (6, true), (5, true), (10, true), (2, false), (3, false), (12, true), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (4, false), (11, false), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, false), (12, false), (3, false), (4, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (13, false), (5, false), (16, false), (10, false), (11, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (5, false), (16, false), (11, false), (12, false), (2, true), (15, false)]), (1, [(1, false), (14, true), (13, true), (3, false), (10, false), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (16, true), (5, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (4, true), (3, true), (12, true), (16, true), (6, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (13, true), (16, true), (6, false), (11, false), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, false), (16, false), (12, true), (3, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (13, false), (16, true), (6, false), (11, false), (2, true), (15, false)]), (1, [(1, false), (14, true), (16, true), (5, true), (12, true), (3, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (11, true), (10, true), (4, false), (5, false), (16, false), (15, false)]), (1, [(3, false), (9, true), (8, true), (7, true), (6, true), (16, false), (14, true), (13, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (14, true), (13, true), (4, false), (11, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (5, false), (6, false), (12, false), (3, true), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (16, true), (6, true), (11, true), (4, false), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (5, false), (12, false), (3, false), (10, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (16, true), (6, true), (5, true), (13, true), (2, true), (15, false)]), (1, [(1, false), (14, true), (4, true), (3, true), (12, true), (11, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (12, true), (16, true), (6, true), (5, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (13, false), (4, true), (10, false), (11, false), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (12, false), (16, true), (6, true), (5, true), (14, false), (15, false)]), (1, [(1, false), (2, false), (11, true), (10, true), (4, false), (13, true), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (3, true), (12, false), (5, false), (6, false), (16, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (11, true), (10, true), (4, false), (13, false), (16, true), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (4, false), (5, false), (11, false), (2, true), (14, false), (16, true), (7, false)]), (1, [(1, false), (13, true), (12, true), (3, false), (10, false), (6, false), (16, false), (15, false), (8, false)])]⟩
]

private def proofTree_41 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 1, 6), (0, 2, 13), (0, 3, 20), (0, 4, 27), (0, 5, 34), (0, 6, 41), (0, 8, 0), (0, 9, 1), (0, 10, 2), (0, 11, 3), (0, 12, 4), (0, 13, 5), (1, 8, 7), (1, 9, 8), (1, 10, 9), (1, 11, 10), (1, 12, 11), (1, 13, 12), (2, 8, 14), (2, 9, 15), (2, 10, 16), (2, 11, 17), (2, 12, 18), (2, 13, 19), (3, 8, 21), (3, 9, 22), (3, 10, 23), (3, 11, 24), (3, 12, 25), (3, 13, 26), (4, 8, 28), (4, 9, 29), (4, 10, 30), (4, 11, 31), (4, 12, 32), (4, 13, 33), (5, 8, 35), (5, 9, 36), (5, 10, 37), (5, 11, 38), (5, 12, 39), (5, 13, 40), (6, 8, 42), (6, 9, 43), (6, 10, 44), (6, 11, 45), (6, 12, 46), (6, 13, 47)]
  [(0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 0, 2, [.swapPar 0 0]), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 11, []), (3, 12, 3, 12, []), (3, 13, 3, 13, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 8, 4, 8, []), (4, 9, 4, 9, []), (4, 10, 4, 10, []), (4, 11, 4, 11, []), (4, 12, 4, 12, []), (4, 13, 4, 13, []), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 5, 8, []), (5, 9, 5, 9, []), (5, 10, 5, 10, []), (5, 11, 5, 11, []), (5, 12, 5, 12, []), (5, 13, 5, 13, []), (6, 7, 0, 6, [.swapPar 0 0]), (6, 8, 6, 8, []), (6, 9, 6, 9, []), (6, 10, 6, 10, []), (6, 11, 6, 11, []), (6, 12, 6, 12, []), (6, 13, 6, 13, [])]
  []

private lemma check_case_41 :
    checkProofNode certTable_41 7 [0, 1, 4, 6, 3, 5, 2] (List.range 14) proofTree_41 = true := by
  decide

private def certTable_42 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (8, false), (4, true), (12, false), (2, false), (10, true), (6, false)]), (1, [(1, false), (13, false), (6, true), (10, false), (3, false), (4, false), (8, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (9, false), (10, false), (11, false), (12, false), (13, false), (16, true), (2, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (3, false), (4, false), (5, false), (10, false), (7, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(1, false), (2, false), (14, false), (15, false), (7, true), (11, false), (12, false), (5, false), (9, true)]), (1, [(1, false), (16, false), (15, false), (7, true), (11, false), (3, true), (13, true), (5, false), (9, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (11, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (3, false), (4, false), (13, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (2, true), (10, false), (7, false), (12, false), (5, false), (14, false), (15, false)]), (1, [(1, false), (9, true), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (3, true), (14, true), (5, true), (12, true), (7, true), (10, true), (9, true)]), (1, [(1, false), (2, false), (15, false), (8, true), (11, true), (6, true), (13, true), (4, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, false), (6, false), (7, false), (12, false), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (8, false), (15, true), (14, true), (13, true), (4, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (5, true), (4, true), (3, true), (2, true), (10, false), (7, false), (8, false)]), (1, [(1, false), (9, true), (15, true), (14, true), (13, true), (12, true), (11, true), (6, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (16, false), (6, true), (11, false), (12, false), (4, false), (14, false), (2, true), (9, true)]), (1, [(1, false), (10, false), (5, true), (4, true), (3, true), (15, false), (8, true), (7, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (7, true), (6, true), (5, true), (4, true), (3, true), (2, true), (9, true)]), (1, [(1, false), (10, false), (11, false), (12, false), (13, false), (14, false), (15, false), (8, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (13, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (1, false), (16, false), (6, true), (11, false), (12, false), (4, false), (14, false), (15, false)]), (1, [(0, false), (10, false), (5, true), (4, true), (3, true), (2, true), (16, false), (7, false), (8, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (3, false), (4, false), (16, false), (6, true), (11, false), (8, false)]), (1, [(0, false), (1, false), (2, false), (13, false), (4, false), (5, false), (6, false), (7, false), (8, false)]), (1, [(0, false), (10, false), (5, true), (16, false), (7, false), (12, false), (3, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false)])]⟩
]

private def proofTree_42 : ProofNode :=
  .splitComps [([0], none), ([1, 2, 4, 6, 8, 10, 12, 13], some (0, [])), ([3], none), ([5], none), ([7], none), ([9], none), ([11], none)]
  [(0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 6), (0, 5, 7), (0, 6, 8), (1, 5, 9), (4, 5, 10)]
  [(0, 1, 0, 1, []), (0, 2, 0, 2, []), (0, 3, 0, 3, []), (0, 4, 0, 4, []), (0, 5, 0, 5, []), (0, 6, 0, 6, []), (0, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 9, 0, 5, [.swapPar 5 2]), (0, 10, 0, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 11, 0, 3, [.swapPar 3 4]), (0, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (0, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 0 0]), (1, 3, 0, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (1, 5, 1, 5, []), (1, 7, 0, 1, [.swapPar 0 0]), (1, 9, 1, 5, [.swapPar 5 2]), (1, 11, 0, 2, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (2, 3, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (2, 5, 1, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (2, 7, 0, 2, [.swapPar 0 0]), (2, 9, 1, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 5 2]), (2, 11, 0, 1, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (3, 4, 0, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (3, 5, 0, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (3, 6, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (3, 7, 0, 3, [.swapPar 0 0]), (3, 8, 0, 4, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 9, 0, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 10, 0, 6, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 12, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (3, 13, 0, 2, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 0 0]), (4, 5, 4, 5, []), (4, 7, 0, 4, [.swapPar 0 0]), (4, 9, 4, 5, [.swapPar 5 2]), (4, 11, 0, 6, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (5, 6, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (5, 7, 0, 5, [.swapPar 0 0]), (5, 8, 4, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 5 2]), (5, 10, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 2]), (5, 11, 0, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 5 2]), (5, 12, 1, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD, .swapPar 5 2]), (5, 13, 1, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD, .swapPar 5 2]), (6, 7, 0, 6, [.swapPar 0 0]), (6, 9, 4, 5, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 5 2]), (6, 11, 0, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD, .swapPar 0 0]), (7, 8, 0, 6, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 9, 0, 5, [.swapPar 0 0, .swapPar 5 2]), (7, 10, 0, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 11, 0, 3, [.swapPar 0 0, .swapPar 3 4]), (7, 12, 0, 2, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (7, 13, 0, 1, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (8, 9, 4, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (8, 11, 0, 4, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (9, 10, 4, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (9, 11, 0, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (9, 12, 1, 5, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (9, 13, 1, 5, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD]), (10, 11, 0, 6, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (11, 12, 0, 1, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (11, 13, 0, 2, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD])]
  [([1, 2, 4, 6, 8, 10, 12, 13], .baseShort [(4, 0)] [(4, 4, []), (6, 4, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD]), (8, 4, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (10, 4, [.swapCD, .revC, .rotC 6, .swapCD, .revC, .rotC 6, .swapCD])]
    (.splitComps [([1, 2], none), ([12, 13], none)]
      [(1, 12, 1), (1, 13, 2)]
      [(1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 12, 1, 13, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (2, 13, 1, 12, [.revC, .rotC 3, .swapCD, .revC, .rotC 2, .swapCD])]
      []))]

private lemma check_case_42 :
    checkProofNode certTable_42 7 [0, 1, 5, 6, 3, 4, 2] (List.range 14) proofTree_42 = true := by
  decide

private def certTable_43 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, false), (3, false), (13, true), (12, true), (11, true), (5, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (4, true), (14, false), (6, false), (7, false), (8, false), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (10, false), (11, false), (2, false), (3, false), (13, true), (6, true), (15, false)]), (1, [(0, false), (16, false), (10, false), (4, true), (14, false), (6, false), (12, true), (2, false), (8, true)]), (1, [(1, false), (11, true), (5, false), (14, true), (13, true), (7, false), (8, false), (9, false), (16, true)]), (1, [(1, false), (12, false), (7, false), (15, true), (5, true), (4, true), (3, true), (9, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (12, false), (6, true), (14, true), (4, false), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (13, true), (7, false), (15, true), (5, true), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, true), (2, false), (9, false), (5, false), (14, true), (13, true), (7, false)]), (1, [(1, false), (10, true), (4, true), (3, true), (8, true), (15, true), (6, false), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (11, true), (2, false), (3, false), (4, false), (5, false), (15, false)]), (1, [(1, false), (10, true), (9, true), (8, true), (7, true), (6, true), (14, true), (13, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (6, true), (5, true), (10, false), (2, false), (8, true)]), (1, [(0, false), (16, false), (14, false), (6, false), (11, true), (10, true), (4, true), (3, true), (8, true)]), (1, [(1, false), (11, false), (7, false), (15, true), (5, true), (9, true), (3, false), (13, false), (16, true)]), (1, [(1, false), (2, false), (9, false), (4, true), (12, true), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (5, true), (10, false), (11, false), (12, false), (3, true), (8, true)]), (1, [(1, false), (2, false), (9, false), (4, true), (13, false), (6, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (6, true), (14, true), (4, false), (10, true), (2, true), (16, false), (8, true)]), (1, [(1, false), (16, false), (9, false), (3, false), (13, true), (7, false), (15, true), (5, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (6, true), (14, true), (4, false), (10, true), (16, true), (2, false), (8, true)]), (1, [(1, false), (16, false), (9, true), (3, false), (13, true), (7, false), (15, true), (5, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, true), (16, true), (2, false), (9, false), (5, false), (14, true), (13, true), (7, false)]), (1, [(1, false), (16, false), (10, true), (4, true), (3, true), (8, true), (15, true), (6, false), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, false), (16, true), (2, false), (9, false), (5, false), (14, true), (13, true), (7, false)]), (1, [(1, false), (16, false), (12, false), (6, true), (15, false), (8, false), (3, false), (4, false), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, false), (12, false), (16, true), (2, false), (9, false), (4, true), (14, false), (15, false)]), (1, [(1, false), (16, false), (13, false), (3, true), (8, true), (7, true), (6, true), (5, true), (10, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (13, true), (12, true), (6, true), (5, true), (9, true), (8, true)]), (1, [(2, false), (3, false), (4, false), (10, false), (11, false), (7, false), (15, true), (14, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (16, false), (14, true), (6, false), (12, false), (4, false), (9, true), (8, true)]), (1, [(2, false), (3, false), (13, false), (5, true), (10, false), (11, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-2 : Int), [(1, [(0, false), (12, false), (13, false), (14, false), (5, true), (10, true), (2, false), (16, false), (8, true)]), (1, [(0, false), (11, true), (10, true), (9, true), (16, true), (3, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (2, false), (16, false), (8, true), (15, true), (6, false), (13, false), (4, false), (11, false)]), (1, [(1, false), (9, true), (16, true), (3, false), (4, false), (5, false), (15, false), (7, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (6, true), (14, true), (4, false), (10, true), (16, true), (2, true), (8, true)]), (1, [(1, false), (9, false), (16, true), (3, false), (13, true), (7, false), (15, true), (5, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (10, false), (16, true), (3, false), (14, false), (6, false), (7, false)]), (1, [(2, false), (16, false), (11, false), (12, false), (13, false), (4, false), (5, false), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, true), (9, true), (2, false), (16, false), (12, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (5, true), (4, true), (3, true), (16, false), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, true), (9, true), (2, false), (16, false), (13, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (5, true), (4, true), (3, true), (16, false), (12, true), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (9, false), (5, false), (14, true), (16, true), (3, false), (12, true), (7, false)]), (1, [(2, false), (16, false), (13, true), (4, false), (10, false), (11, false), (6, true), (15, false), (8, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, true), (9, true), (2, false), (16, false), (14, true), (13, true), (12, true), (7, false)]), (1, [(1, false), (8, true), (15, true), (16, true), (3, false), (4, false), (5, false), (6, false), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, true), (10, true), (9, true), (16, true), (3, true), (13, true), (6, true), (15, false)]), (1, [(1, false), (2, false), (14, false), (5, true), (4, true), (16, false), (8, true), (7, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, true), (4, true), (16, false), (9, true), (2, false), (14, false), (6, false), (7, false)]), (1, [(1, false), (8, true), (15, true), (5, true), (10, true), (16, true), (3, true), (13, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (6, true), (14, true), (3, false), (16, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (13, true), (7, false), (15, true), (5, true), (4, true), (16, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, false), (16, true), (4, false), (9, true), (2, false), (13, true), (6, true), (15, false)]), (1, [(1, false), (8, true), (7, true), (12, true), (16, true), (3, true), (14, false), (5, true), (10, false)])]⟩
]

private def proofTree_43 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 7, 0), (0, 8, 1), (0, 9, 2), (0, 10, 3), (0, 11, 4), (0, 12, 5), (0, 13, 6), (1, 7, 7), (1, 8, 8), (1, 9, 9), (1, 10, 10), (1, 11, 11), (1, 12, 12), (1, 13, 13), (2, 7, 14), (2, 8, 15), (2, 9, 16), (2, 10, 17), (2, 11, 18), (2, 12, 19), (2, 13, 20), (3, 7, 21), (3, 8, 22), (3, 9, 23), (3, 10, 24)]
  [(0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 1, 7, []), (1, 8, 1, 8, []), (1, 9, 1, 9, []), (1, 10, 1, 10, []), (1, 11, 1, 11, []), (1, 12, 1, 12, []), (1, 13, 1, 13, []), (2, 7, 2, 7, []), (2, 8, 2, 8, []), (2, 9, 2, 9, []), (2, 10, 2, 10, []), (2, 11, 2, 11, []), (2, 12, 2, 12, []), (2, 13, 2, 13, []), (3, 7, 3, 7, []), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 3, 9, [.revC, .swapCD, .revC, .swapCD]), (3, 12, 3, 8, [.revC, .swapCD, .revC, .swapCD]), (3, 13, 3, 7, [.revC, .swapCD, .revC, .swapCD]), (4, 7, 2, 13, [.revC, .swapCD, .revC, .swapCD]), (4, 8, 2, 12, [.revC, .swapCD, .revC, .swapCD]), (4, 9, 2, 11, [.revC, .swapCD, .revC, .swapCD]), (4, 10, 2, 10, [.revC, .swapCD, .revC, .swapCD]), (4, 11, 2, 9, [.revC, .swapCD, .revC, .swapCD]), (4, 12, 2, 8, [.revC, .swapCD, .revC, .swapCD]), (4, 13, 2, 7, [.revC, .swapCD, .revC, .swapCD]), (5, 7, 1, 13, [.revC, .swapCD, .revC, .swapCD]), (5, 8, 1, 12, [.revC, .swapCD, .revC, .swapCD]), (5, 9, 1, 11, [.revC, .swapCD, .revC, .swapCD]), (5, 10, 1, 10, [.revC, .swapCD, .revC, .swapCD]), (5, 11, 1, 9, [.revC, .swapCD, .revC, .swapCD]), (5, 12, 1, 8, [.revC, .swapCD, .revC, .swapCD]), (5, 13, 1, 7, [.revC, .swapCD, .revC, .swapCD]), (6, 7, 0, 13, [.revC, .swapCD, .revC, .swapCD]), (6, 8, 0, 12, [.revC, .swapCD, .revC, .swapCD]), (6, 9, 0, 11, [.revC, .swapCD, .revC, .swapCD]), (6, 10, 0, 10, [.revC, .swapCD, .revC, .swapCD]), (6, 11, 0, 9, [.revC, .swapCD, .revC, .swapCD]), (6, 12, 0, 8, [.revC, .swapCD, .revC, .swapCD]), (6, 13, 0, 7, [.revC, .swapCD, .revC, .swapCD])]
  []

private lemma check_case_43 :
    checkProofNode certTable_43 7 [0, 2, 4, 1, 6, 3, 5] (List.range 14) proofTree_43 = true := by
  decide

private def certTable_44 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, false), (10, false), (4, true), (13, true), (12, true), (6, true), (15, false)]), (1, [(1, false), (2, false), (3, false), (14, false), (5, true), (11, false), (7, false), (8, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (10, false), (11, false), (12, false), (2, false), (3, false), (14, false), (15, false)]), (1, [(1, false), (13, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (12, true), (11, true), (10, true), (9, true), (3, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (8, true), (7, true), (6, true), (5, true), (4, true), (13, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, true), (12, true), (2, false), (9, false), (5, false), (6, false), (7, false)]), (1, [(1, false), (11, true), (10, true), (4, true), (3, true), (8, true), (15, true), (14, true), (16, true)])]⟩
]

private def proofTree_44 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 7, 0), (0, 8, 1), (0, 11, 2), (0, 12, 3)]
  [(0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 8, [.revC, .rotC 6, .swapCD, .revC, .rotC 3, .swapCD]), (0, 10, 0, 7, [.revC, .rotC 6, .swapCD, .revC, .rotC 3, .swapCD]), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 11, [.revC, .rotC 6, .swapCD, .revC, .rotC 3, .swapCD]), (1, 7, 0, 7, [.revC, .rotC 5, .swapCD, .revC, .rotC 6, .swapCD]), (1, 8, 0, 11, [.rotC 1, .swapCD, .rotC 4, .swapCD]), (1, 9, 0, 12, [.rotC 1, .swapCD, .rotC 4, .swapCD]), (1, 10, 0, 11, [.revC, .rotC 5, .swapCD, .revC, .rotC 6, .swapCD]), (1, 11, 0, 7, [.rotC 1, .swapCD, .rotC 4, .swapCD]), (1, 12, 0, 8, [.rotC 1, .swapCD, .rotC 4, .swapCD]), (1, 13, 0, 8, [.revC, .rotC 5, .swapCD, .revC, .rotC 6, .swapCD]), (2, 7, 0, 11, [.revC, .rotC 4, .swapCD, .revC, .rotC 2, .swapCD]), (2, 8, 0, 7, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (2, 9, 0, 8, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (2, 10, 0, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 2, .swapCD]), (2, 11, 0, 7, [.revC, .rotC 4, .swapCD, .revC, .rotC 2, .swapCD]), (2, 12, 0, 11, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (2, 13, 0, 12, [.rotC 2, .swapCD, .rotC 1, .swapCD]), (3, 7, 0, 8, [.revC, .rotC 3, .swapCD, .revC, .rotC 5, .swapCD]), (3, 8, 0, 7, [.revC, .rotC 3, .swapCD, .revC, .rotC 5, .swapCD]), (3, 9, 0, 11, [.rotC 3, .swapCD, .rotC 5, .swapCD]), (3, 10, 0, 12, [.rotC 3, .swapCD, .rotC 5, .swapCD]), (3, 11, 0, 11, [.revC, .rotC 3, .swapCD, .revC, .rotC 5, .swapCD]), (3, 12, 0, 7, [.rotC 3, .swapCD, .rotC 5, .swapCD]), (3, 13, 0, 8, [.rotC 3, .swapCD, .rotC 5, .swapCD]), (4, 7, 0, 12, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 8, 0, 11, [.revC, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (4, 9, 0, 7, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 10, 0, 8, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (4, 11, 0, 8, [.revC, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (4, 12, 0, 7, [.revC, .rotC 2, .swapCD, .revC, .rotC 1, .swapCD]), (4, 13, 0, 11, [.rotC 4, .swapCD, .rotC 2, .swapCD]), (5, 7, 0, 8, [.rotC 5, .swapCD, .rotC 6, .swapCD]), (5, 8, 0, 8, [.revC, .rotC 1, .swapCD, .revC, .rotC 4, .swapCD]), (5, 9, 0, 7, [.revC, .rotC 1, .swapCD, .revC, .rotC 4, .swapCD]), (5, 10, 0, 11, [.rotC 5, .swapCD, .rotC 6, .swapCD]), (5, 11, 0, 12, [.rotC 5, .swapCD, .rotC 6, .swapCD]), (5, 12, 0, 11, [.revC, .rotC 1, .swapCD, .revC, .rotC 4, .swapCD]), (5, 13, 0, 7, [.rotC 5, .swapCD, .rotC 6, .swapCD]), (6, 7, 0, 11, [.rotC 6, .swapCD, .rotC 3, .swapCD]), (6, 8, 0, 12, [.rotC 6, .swapCD, .rotC 3, .swapCD]), (6, 9, 0, 11, [.revC, .swapCD, .revC, .swapCD]), (6, 10, 0, 7, [.rotC 6, .swapCD, .rotC 3, .swapCD]), (6, 11, 0, 8, [.rotC 6, .swapCD, .rotC 3, .swapCD]), (6, 12, 0, 8, [.revC, .swapCD, .revC, .swapCD]), (6, 13, 0, 7, [.revC, .swapCD, .revC, .swapCD])]
  []

private lemma check_case_44 :
    checkProofNode certTable_44 7 [0, 2, 4, 6, 1, 3, 5] (List.range 14) proofTree_44 = true := by
  decide

private def certTable_45 : List FarkasCert := [
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (9, false), (3, false), (12, true), (11, true), (6, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (10, false), (5, true), (4, true), (13, false), (7, false), (8, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (10, false), (11, false), (2, false), (3, false), (4, false), (14, true), (7, false)]), (1, [(1, false), (12, false), (13, false), (6, true), (5, true), (15, false), (8, false), (9, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, false), (12, false), (3, true), (9, false), (6, false), (14, false), (15, false)]), (1, [(1, false), (2, false), (8, true), (7, true), (13, true), (4, false), (5, false), (10, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (11, true), (10, true), (9, true), (3, false), (4, false), (14, true), (7, false)]), (1, [(1, false), (2, false), (8, true), (15, true), (5, false), (6, false), (13, true), (12, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (13, false), (14, false), (5, false), (10, false), (11, false), (3, true), (8, true)]), (1, [(1, false), (2, false), (9, false), (6, false), (7, false), (15, true), (4, true), (12, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, false), (4, true), (11, true), (2, false), (9, false), (6, false), (7, false)]), (1, [(1, false), (10, true), (5, true), (15, false), (8, false), (3, false), (12, false), (13, false), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (16, false), (14, true), (13, true), (6, true), (10, false), (11, false), (3, true), (8, true)]), (1, [(1, false), (2, false), (9, false), (5, true), (4, true), (12, false), (7, false), (15, true), (16, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (13, false), (14, false), (5, false), (10, true), (2, true), (16, false), (8, true)]), (1, [(1, false), (16, false), (9, false), (3, false), (4, false), (15, false), (7, true), (6, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (13, false), (14, false), (5, false), (10, true), (16, true), (2, false), (8, true)]), (1, [(1, false), (16, false), (9, true), (3, false), (4, false), (15, false), (7, true), (6, true), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, true), (6, false), (13, false), (16, true), (2, false), (3, false), (4, false), (15, false)]), (1, [(1, false), (16, false), (14, false), (5, false), (9, true), (8, true), (7, true), (12, true), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (13, false), (6, true), (10, true), (9, true), (16, true), (4, false), (15, false)]), (1, [(1, false), (2, false), (3, false), (16, false), (8, true), (7, true), (14, false), (5, false), (11, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (1, false), (2, false), (13, false), (6, true), (10, true), (16, true), (4, false), (15, false)]), (1, [(3, false), (16, false), (9, true), (8, true), (7, true), (14, false), (5, false), (11, false), (12, false)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, true), (16, true), (3, true), (2, true), (9, false), (5, true), (14, true), (7, false)]), (1, [(1, false), (8, true), (15, true), (4, true), (16, false), (10, true), (6, false), (13, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (10, true), (9, true), (2, false), (12, true), (16, true), (4, false), (14, true), (7, false)]), (1, [(1, false), (8, true), (15, true), (5, false), (6, false), (13, true), (3, false), (16, false), (11, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (11, true), (5, true), (16, false), (9, true), (2, false), (13, false), (14, false), (15, false)]), (1, [(1, false), (8, true), (7, true), (6, true), (10, true), (16, true), (4, true), (3, true), (12, true)])]⟩,
  ⟨(-1 : Int), [(1, [(0, false), (12, false), (13, false), (14, false), (4, false), (16, false), (10, true), (9, true), (8, true)]), (1, [(1, false), (2, false), (3, false), (15, false), (7, true), (6, true), (5, true), (16, false), (11, false)])]⟩
]

private def proofTree_45 : ProofNode :=
  .splitComps [([0, 1, 2, 3, 4, 5, 6], none), ([7, 8, 9, 10, 11, 12, 13], none)]
  [(0, 7, 0), (0, 8, 1), (0, 9, 2), (0, 10, 3), (0, 11, 4), (0, 12, 5), (0, 13, 6), (1, 7, 7), (1, 8, 8), (1, 12, 9), (3, 7, 10), (3, 8, 11), (3, 9, 12), (3, 10, 13), (4, 8, 14), (4, 9, 15)]
  [(0, 7, 0, 7, []), (0, 8, 0, 8, []), (0, 9, 0, 9, []), (0, 10, 0, 10, []), (0, 11, 0, 11, []), (0, 12, 0, 12, []), (0, 13, 0, 13, []), (1, 7, 1, 7, []), (1, 8, 1, 8, []), (1, 9, 1, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (1, 10, 1, 7, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (1, 11, 0, 12, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (1, 12, 1, 12, []), (1, 13, 0, 12, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (2, 7, 0, 10, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (2, 8, 0, 9, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (2, 9, 0, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (2, 10, 0, 7, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (2, 11, 0, 13, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (2, 12, 0, 12, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (2, 13, 0, 11, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (3, 7, 3, 7, []), (3, 8, 3, 8, []), (3, 9, 3, 9, []), (3, 10, 3, 10, []), (3, 11, 0, 7, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (3, 12, 1, 7, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (3, 13, 0, 10, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (4, 7, 3, 8, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (4, 8, 4, 8, []), (4, 9, 4, 9, []), (4, 10, 3, 9, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (4, 11, 0, 8, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (4, 12, 1, 8, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (4, 13, 0, 9, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 7, 3, 9, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (5, 8, 4, 9, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (5, 9, 4, 8, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 10, 3, 8, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 11, 0, 9, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (5, 12, 1, 8, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (5, 13, 0, 8, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (6, 7, 3, 10, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (6, 8, 3, 9, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (6, 9, 3, 8, [.revC, .rotC 4, .swapCD, .revC, .rotC 3, .swapCD]), (6, 10, 3, 7, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (6, 11, 0, 10, [.swapCD, .rotC 4, .swapCD, .rotC 3, .swapCD]), (6, 12, 1, 7, [.swapCD, .revC, .swapCD, .revC, .swapCD]), (6, 13, 0, 7, [.swapCD, .revC, .swapCD, .revC, .swapCD])]
  []

private lemma check_case_45 :
    checkProofNode certTable_45 7 [0, 2, 5, 1, 3, 6, 4] (List.range 14) proofTree_45 = true := by
  decide

lemma refute_canon {n t L : ℕ} {G : SimpleGraph (Fin n)} (cfg : SegConfig G t L)
    (hmem : permToList t cfg.pi ∈ canonicalPerms t) (ht7 : t ≤ 7) : False := by
  have ht2 := cfg.ht
  have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact cfg.refute_by_tree certTable_0 [0, 1] proofTree_0 hmem check_case_0
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact cfg.refute_by_tree certTable_1 [0, 1, 2] proofTree_1 hmem check_case_1
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1
    · exact cfg.refute_by_tree certTable_2 [0, 1, 2, 3] proofTree_2 h0 check_case_2
    · exact cfg.refute_by_tree certTable_3 [0, 1, 3, 2] proofTree_3 h1 check_case_3
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h2 | h3
    · exact cfg.refute_by_tree certTable_4 [0, 1, 2, 3, 4] proofTree_4 h0 check_case_4
    · exact cfg.refute_by_tree certTable_5 [0, 1, 2, 4, 3] proofTree_5 h1 check_case_5
    · exact cfg.refute_by_tree certTable_6 [0, 1, 3, 4, 2] proofTree_6 h2 check_case_6
    · exact cfg.refute_by_tree certTable_7 [0, 2, 4, 1, 3] proofTree_7 h3 check_case_7
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact cfg.refute_by_tree certTable_8 [0, 1, 2, 3, 4, 5] proofTree_8 h0 check_case_8
    · exact cfg.refute_by_tree certTable_9 [0, 1, 2, 3, 5, 4] proofTree_9 h1 check_case_9
    · exact cfg.refute_by_tree certTable_10 [0, 1, 2, 4, 5, 3] proofTree_10 h2 check_case_10
    · exact cfg.refute_by_tree certTable_11 [0, 1, 2, 5, 4, 3] proofTree_11 h3 check_case_11
    · exact cfg.refute_by_tree certTable_12 [0, 1, 3, 2, 5, 4] proofTree_12 h4 check_case_12
    · exact cfg.refute_by_tree certTable_13 [0, 1, 3, 5, 2, 4] proofTree_13 h5 check_case_13
    · exact cfg.refute_by_tree certTable_14 [0, 1, 3, 5, 4, 2] proofTree_14 h6 check_case_14
    · exact cfg.refute_by_tree certTable_15 [0, 1, 4, 5, 2, 3] proofTree_15 h7 check_case_15
    · exact cfg.refute_by_tree certTable_16 [0, 1, 5, 3, 4, 2] proofTree_16 h8 check_case_16
    · exact cfg.refute_by_tree certTable_17 [0, 2, 4, 1, 5, 3] proofTree_17 h9 check_case_17
  · simp only [canonicalPerms, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27
    · exact cfg.refute_by_tree certTable_18 [0, 1, 2, 3, 4, 5, 6] proofTree_18 h0 check_case_18
    · exact cfg.refute_by_tree certTable_19 [0, 1, 2, 3, 4, 6, 5] proofTree_19 h1 check_case_19
    · exact cfg.refute_by_tree certTable_20 [0, 1, 2, 3, 5, 6, 4] proofTree_20 h2 check_case_20
    · exact cfg.refute_by_tree certTable_21 [0, 1, 2, 3, 6, 5, 4] proofTree_21 h3 check_case_21
    · exact cfg.refute_by_tree certTable_22 [0, 1, 2, 4, 3, 6, 5] proofTree_22 h4 check_case_22
    · exact cfg.refute_by_tree certTable_23 [0, 1, 2, 4, 5, 6, 3] proofTree_23 h5 check_case_23
    · exact cfg.refute_by_tree certTable_24 [0, 1, 2, 4, 6, 3, 5] proofTree_24 h6 check_case_24
    · exact cfg.refute_by_tree certTable_25 [0, 1, 2, 4, 6, 5, 3] proofTree_25 h7 check_case_25
    · exact cfg.refute_by_tree certTable_26 [0, 1, 2, 5, 6, 3, 4] proofTree_26 h8 check_case_26
    · exact cfg.refute_by_tree certTable_27 [0, 1, 2, 5, 6, 4, 3] proofTree_27 h9 check_case_27
    · exact cfg.refute_by_tree certTable_28 [0, 1, 2, 6, 4, 5, 3] proofTree_28 h10 check_case_28
    · exact cfg.refute_by_tree certTable_29 [0, 1, 3, 2, 4, 6, 5] proofTree_29 h11 check_case_29
    · exact cfg.refute_by_tree certTable_30 [0, 1, 3, 2, 5, 6, 4] proofTree_30 h12 check_case_30
    · exact cfg.refute_by_tree certTable_31 [0, 1, 3, 4, 6, 2, 5] proofTree_31 h13 check_case_31
    · exact cfg.refute_by_tree certTable_32 [0, 1, 3, 5, 2, 6, 4] proofTree_32 h14 check_case_32
    · exact cfg.refute_by_tree certTable_33 [0, 1, 3, 5, 4, 6, 2] proofTree_33 h15 check_case_33
    · exact cfg.refute_by_tree certTable_34 [0, 1, 3, 5, 6, 2, 4] proofTree_34 h16 check_case_34
    · exact cfg.refute_by_tree certTable_35 [0, 1, 3, 5, 6, 4, 2] proofTree_35 h17 check_case_35
    · exact cfg.refute_by_tree certTable_36 [0, 1, 3, 6, 2, 5, 4] proofTree_36 h18 check_case_36
    · exact cfg.refute_by_tree certTable_37 [0, 1, 3, 6, 4, 2, 5] proofTree_37 h19 check_case_37
    · exact cfg.refute_by_tree certTable_38 [0, 1, 3, 6, 4, 5, 2] proofTree_38 h20 check_case_38
    · exact cfg.refute_by_tree certTable_39 [0, 1, 4, 3, 6, 5, 2] proofTree_39 h21 check_case_39
    · exact cfg.refute_by_tree certTable_40 [0, 1, 4, 6, 2, 5, 3] proofTree_40 h22 check_case_40
    · exact cfg.refute_by_tree certTable_41 [0, 1, 4, 6, 3, 5, 2] proofTree_41 h23 check_case_41
    · exact cfg.refute_by_tree certTable_42 [0, 1, 5, 6, 3, 4, 2] proofTree_42 h24 check_case_42
    · exact cfg.refute_by_tree certTable_43 [0, 2, 4, 1, 6, 3, 5] proofTree_43 h25 check_case_43
    · exact cfg.refute_by_tree certTable_44 [0, 2, 4, 6, 1, 3, 5] proofTree_44 h26 check_case_44
    · exact cfg.refute_by_tree certTable_45 [0, 2, 5, 1, 3, 6, 4] proofTree_45 h27 check_case_45

end SmithProof

theorem OMA.solution : OMA.R_smith_longest_cycles_conjecture_R1.H1 := by
  intro n k hk3 hk8 G hconn hdeg u v c d hc hd _ hcd_len _
  by_contra hlt
  have hlt' : (c.support.toFinset ∩ d.support.toFinset).card < k := Nat.lt_of_not_ge hlt
  have hconn2 : OMA.S_smith_longest_cycles_conjecture.IsKConnected G 2 :=
    OMA.R_smith_longest_cycles_conjecture_R1.isKConnected_mono (by omega) hconn
  have hge2 : 2 ≤ (c.support.toFinset ∩ d.support.toFinset).card :=
    OMA.R_smith_longest_cycles_conjecture_R1.case_k_eq_two hconn2 hc hd
  obtain ⟨cfg⟩ := SmithProof.mkSegConfig hk3 hconn hdeg hc hd hcd_len rfl hge2 hlt'
  obtain ⟨cfg', hcanon⟩ := cfg.canonize (by omega)
  exact SmithProof.refute_canon cfg' hcanon (by omega)
