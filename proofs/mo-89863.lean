import OMAStatements.S_mo_89863
import Mathlib.Combinatorics.SimpleGraph.Star

open OMA.S_mo_89863 SimpleGraph

-- Source: Falk Hüffner, https://mathoverflow.net/questions/89863
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b238f967f79d5f322751b4a1f806ff8193641d8/proofs/mo-89863.lean
private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    (i : ℕ) (hi : i < L.length) : L.idxOf L[i] = i := by
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hlt : L.idxOf L[i] < L.length := List.idxOf_lt_length_of_mem hmem
  have hget : L[L.idxOf L[i]] = L[i] := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.1 hL
  exact Fin.val_eq_of_eq (@hinj ⟨L.idxOf L[i], hlt⟩ ⟨i, hi⟩ hget)

-- Consecutive vertices of a simple path have consecutive indices.
private lemma idxOf_step {α : Type*} [DecidableEq α] {L : List α} {a b : α}
    (hL : L.Nodup) (h : [a, b] <:+: L) : L.idxOf b = L.idxOf a + 1 := by
  obtain ⟨s, t, hst⟩ := h
  have hi : s.length < L.length := by rw [← hst]; simp
  have hj : s.length + 1 < L.length := by rw [← hst]; simp
  have ha : L[s.length]'hi = a := by simp [← hst]
  have hb : L[s.length + 1]'hj = b := by simp [← hst]
  rw [← ha, ← hb, nodup_idxOf_getElem hL _ hi, nodup_idxOf_getElem hL _ hj]

private lemma exists_path_of_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v x y : V} {p : T.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : T.Path x y, q.val.support ⊆ p.support := by
  have hy' : y ∈ (p.takeUntil x hx).support ∨ y ∈ (p.dropUntil x hx).support := by
    rw [← Walk.mem_support_append_iff, Walk.take_spec]
    exact hy
  rcases hy' with hyL | hyR
  · let r₀ := (p.takeUntil x hx).dropUntil y hyL
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_dropUntil _ _).trans (Walk.isSubwalk_takeUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.isPath_of_isSubwalk hr₀ hp
    refine ⟨⟨r₀.reverse, hr₀p.reverse⟩, fun z hz => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₀.support_subset hz
  · let r₀ := (p.dropUntil x hx).takeUntil y hyR
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.isPath_of_isSubwalk hr₀ hp
    exact ⟨⟨r₀, hr₀p⟩, hr₀.support_subset⟩

private lemma common_vertex_of_three_aux {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {a b c : V}
    (q₁₂ : T.Walk a b) (hq₁₂ : q₁₂.IsPath)
    (q₁₃ : T.Walk a c) (hq₁₃ : q₁₃.IsPath)
    (q₂₃ : T.Walk b c) (hq₂₃ : q₂₃.IsPath) :
    ∃ x, x ∈ q₁₂.support ∧ x ∈ q₁₃.support ∧ x ∈ q₂₃.support := by
  induction q₁₂ with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, Walk.start_mem_support _, Walk.start_mem_support _⟩
  | @cons u a' b hadj rest ih =>
    by_cases ha' : a' ∈ q₁₃.support
    · have hrest : rest.IsPath := hq₁₂.of_cons
      have hdrop : (q₁₃.dropUntil a' ha').IsPath := hq₁₃.dropUntil ha'
      obtain ⟨x, hx1, hx2, hx3⟩ := ih hrest (q₁₃.dropUntil a' ha') hdrop q₂₃ hq₂₃
      exact ⟨x, List.mem_cons_of_mem _ hx1, Walk.support_dropUntil_subset_support _ _ hx2, hx3⟩
    · refine ⟨u, Walk.start_mem_support _, Walk.start_mem_support _, ?_⟩
      have hdisj : ∀ z ∈ q₁₃.support, z ∉ rest.support := by
        intro z hz1 hz2
        have hp1 : (q₁₃.takeUntil z hz1).IsPath := hq₁₃.takeUntil hz1
        have hp2 : (Walk.cons hadj (rest.takeUntil z hz2)).IsPath := by
          refine (Walk.cons_isPath_iff hadj _).2 ⟨hq₁₂.of_cons.takeUntil hz2, ?_⟩
          intro hu
          exact (Walk.cons_isPath_iff hadj rest).1 hq₁₂ |>.2
            (Walk.support_takeUntil_subset_support _ _ hu)
        have heq := Subtype.mk.inj <|
          (hT.subsingleton_path u z).elim ⟨_, hp1⟩ ⟨_, hp2⟩
        have ha'_in : a' ∈ (Walk.cons hadj (rest.takeUntil z hz2)).support := by
          simp [Walk.start_mem_support]
        rw [← heq] at ha'_in
        exact ha' (Walk.support_takeUntil_subset_support _ _ ha'_in)
      have hcomb_isPath : (q₁₃.reverse.append (Walk.cons hadj rest)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
        refine List.Nodup.append ?_ hq₁₂.support_nodup ?_
        · exact hq₁₃.reverse.support_nodup.sublist (List.dropLast_sublist _)
        · intro z hz1 hz2
          have hz1' : z ∈ q₁₃.support := by
            have := (List.dropLast_sublist _).subset hz1
            rwa [Walk.support_reverse, List.mem_reverse] at this
          rcases List.mem_cons.1 hz2 with rfl | hz2'
          · have hnodup : q₁₃.reverse.support.Nodup := hq₁₃.reverse.support_nodup
            have hlast : q₁₃.reverse.support.getLast (by simp) = z := by simp
            have hdrop_len : q₁₃.reverse.support.dropLast ++ [z] = q₁₃.reverse.support := by
              simpa [hlast] using List.dropLast_concat_getLast (by simp : q₁₃.reverse.support ≠ [])
            rw [← hdrop_len] at hnodup
            exact (List.nodup_append.1 hnodup).2.2 z hz1 z (List.mem_singleton.2 rfl) rfl
          · exact hdisj z hz1' hz2'
      have heq := Subtype.mk.inj <|
        (hT.subsingleton_path c b).elim ⟨q₂₃.reverse, hq₂₃.reverse⟩ ⟨_, hcomb_isPath⟩
      have hu_mem : u ∈ (q₁₃.reverse.append (Walk.cons hadj rest)).support := by
        simp [Walk.mem_support_append_iff]
      rw [← heq, Walk.support_reverse, List.mem_reverse] at hu_mem
      exact hu_mem

private lemma common_vertex_of_three {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    {p₁ : T.Walk u₁ v₁} (hp₁ : p₁.IsPath)
    {p₂ : T.Walk u₂ v₂} (hp₂ : p₂.IsPath)
    {p₃ : T.Walk u₃ v₃} (hp₃ : p₃.IsPath)
    {a b c : V}
    (ha₁ : a ∈ p₁.support) (ha₂ : a ∈ p₂.support)
    (hb₁ : b ∈ p₁.support) (hb₃ : b ∈ p₃.support)
    (hc₂ : c ∈ p₂.support) (hc₃ : c ∈ p₃.support) :
    ∃ x, x ∈ p₁.support ∧ x ∈ p₂.support ∧ x ∈ p₃.support := by
  obtain ⟨q₁₂, hq12⟩ := exists_path_of_mem_support hp₁ ha₁ hb₁
  obtain ⟨q₁₃, hq13⟩ := exists_path_of_mem_support hp₂ ha₂ hc₂
  obtain ⟨q₂₃, hq23⟩ := exists_path_of_mem_support hp₃ hb₃ hc₃
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    common_vertex_of_three_aux hT q₁₂.val q₁₂.isPath q₁₃.val q₁₃.isPath q₂₃.val q₂₃.isPath
  exact ⟨x, hq12 hx1, hq13 hx2, hq23 hx3⟩

private lemma common_vertex_of_four {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u : Fin 4 → V} {v : Fin 4 → V}
    (p : ∀ i : Fin 4, T.Path (u i) (v i))
    (hinter : ∀ i j : Fin 4, i ≠ j → ∃ x, x ∈ (p i).val.support ∧ x ∈ (p j).val.support) :
    ∃ x, ∀ i : Fin 4, x ∈ (p i).val.support := by
  -- Take three triple intersections on path 0. Their tree median lies
  -- in the three connecting paths, one in each of paths 1, 2 and 3.
  have triple (i j : Fin 4) (hi : 0 ≠ i) (hj : 0 ≠ j) (hij : i ≠ j) :
      ∃ x, x ∈ (p 0).val.support ∧ x ∈ (p i).val.support ∧ x ∈ (p j).val.support := by
    obtain ⟨_,a,b⟩ := hinter 0 i hi
    obtain ⟨_,c,d⟩ := hinter 0 j hj
    obtain ⟨_,e,f⟩ := hinter i j hij
    exact common_vertex_of_three hT (p 0).isPath (p i).isPath (p j).isPath a b c d e f
  obtain ⟨x,x0,x1,x2⟩ := triple 1 2 (by decide) (by decide) (by decide)
  obtain ⟨y,y0,y1,y3⟩ := triple 1 3 (by decide) (by decide) (by decide)
  obtain ⟨z,_,z2,z3⟩ := triple 2 3 (by decide) (by decide) (by decide)
  obtain ⟨a,ha⟩ := exists_path_of_mem_support (p 1).isPath x1 y1
  obtain ⟨b,hb⟩ := exists_path_of_mem_support (p 2).isPath x2 z2
  obtain ⟨c,hc⟩ := exists_path_of_mem_support (p 3).isPath y3 z3
  obtain ⟨a',ha'⟩ := exists_path_of_mem_support (p 0).isPath x0 y0
  rw [(hT.subsingleton_path x y).elim a' a] at ha'
  obtain ⟨w,r,s,t⟩ := common_vertex_of_three_aux hT a.val a.isPath b.val b.isPath c.val c.isPath
  refine ⟨w, fun i => ?_⟩
  fin_cases i
  · exact ha' r
  · exact ha r
  · exact hb s
  · exact hc t

private lemma no_common_dart_opposite_from_start {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v x₁ x₂ : V}
    {r₁ : T.Walk v x₁} (hr₁ : r₁.IsPath)
    {r₂ : T.Walk v x₂} (hr₂ : r₂.IsPath)
    {d : T.Dart} (hd1 : d ∈ r₁.darts) (hd2 : d.symm ∈ r₂.darts) : False := by
  have h1_inf : [d.fst, d.snd] <:+: r₁.support := (Walk.mem_darts_iff_infix_support d.adj).1 hd1
  have h2_inf : [d.snd, d.fst] <:+: r₂.support := (Walk.mem_darts_iff_infix_support d.adj.symm).1 hd2
  have hf1 : d.fst ∈ r₁.support := h1_inf.subset (by simp)
  have hs1 : d.snd ∈ r₁.support := h1_inf.subset (by simp)
  have hf2 : d.fst ∈ r₂.support := h2_inf.subset (by simp)
  have hs2 : d.snd ∈ r₂.support := h2_inf.subset (by simp)
  have hlen1 : (r₁.takeUntil d.snd hs1).length = (r₁.takeUntil d.fst hf1).length + 1 := by
    rw [Walk.length_takeUntil, Walk.length_takeUntil]
    exact idxOf_step hr₁.support_nodup h1_inf
  have hlen2 : (r₂.takeUntil d.fst hf2).length = (r₂.takeUntil d.snd hs2).length + 1 := by
    rw [Walk.length_takeUntil, Walk.length_takeUntil]
    exact idxOf_step hr₂.support_nodup h2_inf
  have heq_f : r₁.takeUntil d.fst hf1 = r₂.takeUntil d.fst hf2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v d.fst).elim
      ⟨_, hr₁.takeUntil hf1⟩ ⟨_, hr₂.takeUntil hf2⟩
  have heq_s : r₁.takeUntil d.snd hs1 = r₂.takeUntil d.snd hs2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v d.snd).elim
      ⟨_, hr₁.takeUntil hs1⟩ ⟨_, hr₂.takeUntil hs2⟩
  rw [heq_f] at hlen1
  rw [heq_s] at hlen1
  omega

private noncomputable def firstNbr {V : Type*} {T : SimpleGraph V} {v x : V}
    (r : T.Walk v x) : Option V := by
  classical
  exact if ¬ r.Nil then some r.snd else none

private lemma same_dart_same_firstNbr {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v x₁ x₂ : V}
    {r₁ : T.Walk v x₁} (hr₁ : r₁.IsPath)
    {r₂ : T.Walk v x₂} (hr₂ : r₂.IsPath)
    {e : T.Dart} (he1 : e ∈ r₁.darts) (he2 : e ∈ r₂.darts) :
    ∃ z, firstNbr r₁ = some z ∧ firstNbr r₂ = some z := by
  have hne1 : ¬ r₁.Nil := by cases r₁ <;> simp_all
  have hne2 : ¬ r₂.Nil := by cases r₂ <;> simp_all
  have hs1 : e.snd ∈ r₁.support := (Walk.mem_darts_iff_infix_support e.adj).1 he1 |>.subset (by simp)
  have hs2 : e.snd ∈ r₂.support := (Walk.mem_darts_iff_infix_support e.adj).1 he2 |>.subset (by simp)
  have hne_v : e.snd ≠ v := by
    intro h
    have hstep := idxOf_step hr₁.support_nodup ((Walk.mem_darts_iff_infix_support e.adj).1 he1)
    have hzero := nodup_idxOf_getElem hr₁.support_nodup 0 (by simp)
    rw [Walk.support_getElem_zero] at hzero
    rw [h, hzero] at hstep
    omega
  have heq : r₁.takeUntil e.snd hs1 = r₂.takeUntil e.snd hs2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v e.snd).elim
      ⟨_, hr₁.takeUntil hs1⟩ ⟨_, hr₂.takeUntil hs2⟩
  have hsnd1 : (r₁.takeUntil e.snd hs1).snd = r₁.snd := Walk.snd_takeUntil hne_v r₁ hs1
  have hsnd2 : (r₂.takeUntil e.snd hs2).snd = r₂.snd := Walk.snd_takeUntil hne_v r₂ hs2
  refine ⟨r₁.snd, ?_, ?_⟩
  · simp [firstNbr, hne1]
  · simp [firstNbr, hne2, ← hsnd1, ← hsnd2, heq]

private lemma inNbr_ne_outNbr {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v w : V} {p : T.Walk u w} (hp : p.IsPath) (hv : v ∈ p.support) {z : V}
    (hin : firstNbr (p.takeUntil v hv).reverse = some z)
    (hout : firstNbr (p.dropUntil v hv) = some z) : False := by
  classical
  simp only [firstNbr] at hin hout
  split_ifs at hin with h1
  split_ifs at hout with h2
  simp only [Option.some.injEq] at hin hout
  have hsp : p.support = (p.takeUntil v hv).support.dropLast ++ (p.dropUntil v hv).support := by
    have := congrArg Walk.support (p.take_spec hv)
    rw [Walk.support_append_eq_support_dropLast_append] at this
    exact this.symm
  have hnodup := hp.support_nodup
  rw [hsp] at hnodup
  have hz_in : z ∈ (p.takeUntil v hv).support.dropLast := by
    have hz := Walk.snd_mem_tail_support h1
    rw [hin, Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hz
    exact hz
  have hz_out : z ∈ (p.dropUntil v hv).support := by
    rw [← hout]
    exact List.mem_of_mem_tail (Walk.snd_mem_tail_support h2)
  exact (List.nodup_append.1 hnodup).2.2 z hz_in z hz_out rfl

-- Orient both pieces away from the shared vertex.
private lemma split_dart {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {v u w : V} {p : T.Walk u w} (hv : v ∈ p.support) {d : T.Dart} (hd : d ∈ p.darts) :
    d.symm ∈ (p.takeUntil v hv).reverse.darts ∨ d ∈ (p.dropUntil v hv).darts := by
  have h := congrArg Walk.darts (p.take_spec hv)
  rw [Walk.darts_append] at h
  rw [← h, List.mem_append] at hd
  refine hd.imp_left fun hd' => ?_
  rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]
  exact ⟨d, hd', rfl⟩

private lemma conflict_at_vertex {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v u₁ w₁ u₂ w₂ : V}
    {p : T.Walk u₁ w₁} (hp : p.IsPath) (hvp : v ∈ p.support)
    {q : T.Walk u₂ w₂} (hq : q.IsPath) (hvq : v ∈ q.support)
    {d : T.Dart} (hd1 : d ∈ p.darts) (hd2 : d.symm ∈ q.darts) :
    (∃ z, firstNbr (p.takeUntil v hvp).reverse = some z ∧
          firstNbr (q.dropUntil v hvq) = some z) ∨
    (∃ z, firstNbr (p.dropUntil v hvp) = some z ∧
          firstNbr (q.takeUntil v hvq).reverse = some z) := by
  have hq' := split_dart hvq hd2
  rw [Dart.symm_symm] at hq'
  rcases split_dart hvp hd1 with hpL | hpR <;> rcases hq' with hqL | hqR
  · exact (no_common_dart_opposite_from_start hT
      (hp.takeUntil hvp).reverse (hq.takeUntil hvq).reverse hpL (by simpa using hqL)).elim
  · exact Or.inl (same_dart_same_firstNbr hT (hp.takeUntil hvp).reverse (hq.dropUntil hvq) hpL hqR)
  · exact Or.inr (same_dart_same_firstNbr hT (hp.dropUntil hvp) (hq.takeUntil hvq).reverse hpR hqL)
  · exact (no_common_dart_opposite_from_start hT (hp.dropUntil hvp) (hq.dropUntil hvq) hpR hqR).elim

private theorem conflictGraph_cliqueFree_four (V : Type) (T : SimpleGraph V) (hT : T.IsTree)
    (P : Set (DirPath T)) : (conflictGraph T P).CliqueFree 4 := by
  classical
  intro t ht
  have ht4 : t.card = 4 := ht.card_eq
  let e : t ≃ Fin 4 := t.equivFinOfCardEq ht4
  let f : Fin 4 → DirPath T := fun i => (e.symm i).1.1
  let p : ∀ i : Fin 4, T.Path (f i).1 (f i).2.1 := fun i => (f i).2.2
  have hadj : ∀ i j : Fin 4, i ≠ j → ∃ d ∈ (p i).val.darts, d.symm ∈ (p j).val.darts := by
    intro i j hij
    have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    have hne' : (e.symm i).1 ≠ (e.symm j).1 := Subtype.coe_injective.ne hne
    exact (ht.isClique (e.symm i).2 (e.symm j).2 hne').2
  have hinter : ∀ i j : Fin 4, i ≠ j → ∃ x, x ∈ (p i).val.support ∧ x ∈ (p j).val.support := by
    intro i j hij
    obtain ⟨d, hd1, hd2⟩ := hadj i j hij
    exact ⟨d.fst, (Walk.mem_darts_iff_infix_support d.adj).1 hd1 |>.subset (by simp),
      (Walk.mem_darts_iff_infix_support d.adj.symm).1 hd2 |>.subset (by simp)⟩
  obtain ⟨v, hv⟩ := common_vertex_of_four hT.isAcyclic p hinter
  let inN : Fin 4 → Option V := fun i => firstNbr ((p i).val.takeUntil v (hv i)).reverse
  let outN : Fin 4 → Option V := fun i => firstNbr ((p i).val.dropUntil v (hv i))
  have hconf : ∀ i j : Fin 4, i ≠ j →
      (∃ z, inN i = some z ∧ outN j = some z) ∨
      (∃ z, outN i = some z ∧ inN j = some z) := by
    intro i j hij
    obtain ⟨d, hd1, hd2⟩ := hadj i j hij
    exact conflict_at_vertex hT.isAcyclic (p i).isPath (hv i) (p j).isPath (hv j) hd1 hd2
  have hne_io : ∀ i : Fin 4, ∀ z, inN i = some z → outN i = some z → False :=
    fun i z hin hout => inNbr_ne_outNbr (p i).isPath (hv i) hin hout
  -- Conflicting paths cannot agree on their incoming or outgoing neighbor.
  have distinct (i j : Fin 4) (hij : i ≠ j) : inN i ≠ inN j ∧ outN i ≠ outN j := by
    rcases hconf i j hij with ⟨z, hi, hj⟩ | ⟨z, hi, hj⟩
    · exact ⟨fun h => hne_io j z (h.symm.trans hi) hj, fun h => hne_io i z hi (h.trans hj)⟩
    · exact ⟨fun h => hne_io i z (h.trans hj) hi, fun h => hne_io j z hj (h.symm.trans hi)⟩
  -- Path 0 has only two sides, so two of its three conflicts would agree.
  have side (j : Fin 4) (hj : 0 ≠ j) : inN 0 = outN j ∨ outN 0 = inN j := by
    rcases hconf 0 j hj with ⟨z, h, h'⟩ | ⟨z, h, h'⟩
    · exact Or.inl (h.trans h'.symm)
    · exact Or.inr (h.trans h'.symm)
  have h01 := side 1 (by decide)
  have h02 := side 2 (by decide)
  have h03 := side 3 (by decide)
  have h12 := distinct 1 2 (by decide)
  have h13 := distinct 1 3 (by decide)
  have h23 := distinct 2 3 (by decide)
  grind only

private def starTwoPath {N : ℕ} (a b : Fin (N + 1)) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (starGraph (0 : Fin (N + 1))).Path a b :=
  ⟨Walk.cons (starGraph_center_adj' ha.symm) (Walk.cons (starGraph_center_adj hb.symm) Walk.nil),
    Walk.IsPath.mk' (by simp [ha, hb.symm, hab])⟩

private theorem conflictGraph_unbounded_chromatic (k : ℕ) :
    ∃ (V : Type) (T : SimpleGraph V), Finite V ∧ T.IsTree ∧
      ∃ (P : Set (DirPath T)), P.Finite ∧ ¬ (conflictGraph T P).Colorable k := by
  let M := 2 ^ k + 1
  let V := Fin (M + 1)
  let T : SimpleGraph V := starGraph 0
  let mkP : ∀ (i j : Fin M), i < j → DirPath T := fun i j hij =>
    ⟨⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩,
      starTwoPath ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_right hij 1)))⟩
  let P : Set (DirPath T) :=
    { x | ∃ (i j : Fin M) (hij : i < j), x = mkP i j hij }
  have hP_fin : P.Finite := by
    have : Finite (DirPath T) := by
      have : ∀ u v : V, Finite (T.Path u v) := fun u v => by
        have := (isTree_starGraph (0 : V)).isAcyclic.subsingleton_path u v
        exact Finite.of_subsingleton
      infer_instance
    exact Set.toFinite P
  refine ⟨V, T, inferInstance, isTree_starGraph 0, P, hP_fin, ?_⟩
  rintro ⟨C⟩
  let elem : ∀ (i j : Fin M), i < j → P := fun i j hij => ⟨mkP i j hij, i, j, hij, rfl⟩
  have hadj : ∀ {a b c : Fin M} (hab : a < b) (hbc : b < c),
      (conflictGraph T P).Adj (elem a b hab) (elem b c hbc) := by
    intro a b c hab hbc
    refine ⟨?_, ?_⟩
    · intro h
      have h1 := congrArg (fun x => x.1.1.1) h
      simp [elem, mkP] at h1
      omega
    · let d : T.Dart := ⟨(0, ⟨b.1 + 1, by omega⟩), starGraph_center_adj (Fin.ne_of_val_ne (by simp))⟩
      exact ⟨d, by simp [elem, mkP, starTwoPath, d], by simp [elem, mkP, starTwoPath, d]⟩
  -- The color of a → b belongs to S b and cannot belong to S a.
  let S : Fin M → Finset (Fin k) := fun j =>
    Finset.univ.image fun i : { i : Fin M // i < j } => C (elem i.1 j i.2)
  have sep {a b : Fin M} (hlt : a < b) : S a ≠ S b := by
    intro heq
    have hmem : C (elem a b hlt) ∈ S b :=
      Finset.mem_image.mpr ⟨⟨a, hlt⟩, Finset.mem_univ _, rfl⟩
    rw [← heq] at hmem
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem
    exact C.valid (hadj m.2 hlt) hm
  have hS_inj : Function.Injective S := by
    intro a b heq
    rcases lt_trichotomy a b with h | h | h
    · exact (sep h heq).elim
    · exact h
    · exact (sep h heq.symm).elim
  have hcard := Fintype.card_le_of_injective S hS_inj
  simp [M] at hcard

theorem OMA.solution : type_of% @OMA.S_mo_89863.main :=
  ⟨conflictGraph_cliqueFree_four, conflictGraph_unbounded_chromatic⟩
