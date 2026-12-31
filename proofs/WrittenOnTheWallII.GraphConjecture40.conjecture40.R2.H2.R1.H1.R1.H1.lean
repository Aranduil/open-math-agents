import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1_H1_R1

-- Step WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction WrittenOnTheWallII.GraphConjecture40.conjecture40.R2.H2.R1.H1.R1
-- Credit: @bdolan02
-- Root problem: Written on the Wall II - Conjecture 40 (E. DeLaVina).
-- Reductions: R2 (@cj-55m), R2.H2.R1 (@retiredrats), R2.H2.R1.H1.R1 (@walterreade).

namespace OMA.W40_R2H2R1H1R1H1

open SimpleGraph

private def AdjList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => G.Adj a b ∧ AdjList G (b :: l)

private lemma walk_support_adjList {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), AdjList G p.support
  | _, _, .nil => trivial
  | _, _, .cons h p => by
      simp only [SimpleGraph.Walk.support_cons]
      cases p with
      | nil => exact ⟨h, trivial⟩
      | cons h' p' => exact ⟨h, walk_support_adjList (.cons h' p')⟩

private lemma walk_of_adjList {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (l : List V), AdjList G (a :: l) →
      ∃ (b : V) (p : G.Walk a b), p.support = a :: l
  | a, [], _ => ⟨a, .nil, rfl⟩
  | a, b :: l, h => by
      obtain ⟨c, p, hp⟩ := walk_of_adjList b l h.2
      exact ⟨c, .cons h.1 p, by simp [hp]⟩

private lemma adjList_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {l : List V}, AdjList G l →
      ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: l, h, 0, _ => h.1
  | _ :: b :: l, h, i + 1, hi => adjList_getElem h.2 i (by simpa using hi)

private lemma adjList_of_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {l : List V}, (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) → AdjList G l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h =>
      ⟨h 0 (by simp), adjList_of_getElem (fun i hi => h (i + 1) (by simpa using hi))⟩

private lemma adjList_of_complete {V : Type*} {G : SimpleGraph V}
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    ∀ {l : List V}, l.Nodup → AdjList G l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, hnd => by
      rw [List.nodup_cons] at hnd
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      exact ⟨hcomp a b hab, adjList_of_complete hcomp hnd.2⟩

private lemma isPath_of_support_nodup {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.Nodup → p.IsPath
  | _, _, .nil, _ => SimpleGraph.Walk.IsPath.nil
  | _, _, .cons _ p, hnd => by
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨isPath_of_support_nodup p hnd.2, hnd.1⟩

private lemma false_of_ham_list {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hp2 : G.pathCoverNumber = 2) (L : List V) (hnd : L.Nodup)
    (hlen : L.length = Fintype.card V) (hch : AdjList G L) (hne : L ≠ []) : False := by
  cases L with
  | nil => exact hne rfl
  | cons a l =>
    obtain ⟨b, p, hp⟩ := walk_of_adjList a l hch
    have hpath : p.IsPath := isPath_of_support_nodup p (by rw [hp]; exact hnd)
    have hfin : p.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup (hp ▸ hnd), hp, hlen]
    have hcov : G.IsPathCover {Finset.univ} := by
      refine ⟨by simp, by simp, ?_⟩
      intro s hs
      rw [Finset.mem_singleton.mp hs]
      exact ⟨a, b, p, hpath, hfin.symm⟩
    have hle : G.pathCoverNumber ≤ 1 :=
      Nat.sInf_le ⟨{Finset.univ}, Finset.card_singleton _, hcov⟩
    omega

private lemma isAcyclic_of_all_adj_eq {W : Type*} (H : SimpleGraph W) (r : W)
    (hstar : ∀ a b : W, H.Adj a b → a = r ∨ b = r) : H.IsAcyclic := by
  intro u c hc
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ x _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ y _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ z _ h3 c3 =>
        have hnd : (x :: y :: c3.support).Nodup := hc.support_nodup
        rw [List.nodup_cons] at hnd
        have hx_not : x ∉ y :: c3.support := hnd.1
        have hy_nd : (y :: c3.support).Nodup := hnd.2
        rw [List.nodup_cons] at hy_nd
        have hy_not : y ∉ c3.support := hy_nd.1
        have hz_mem : z ∈ c3.support := c3.start_mem_support
        have hu_mem : u ∈ c3.support := c3.end_mem_support
        rcases hstar u x h1 with rfl | rfl
        · rcases hstar x y h2 with hxr | rfl
          · exact H.ne_of_adj h1 hxr.symm
          · exact hy_not hu_mem
        · rcases hstar y z h3 with hyx | rfl
          · exact H.ne_of_adj h2 hyx.symm
          · exact hx_not (List.mem_cons_of_mem _ hz_mem)

private lemma card_le_forest_of_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · refine ⟨I, ?_, rfl⟩
    intro u c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ hadj _ => exact hind u.1 u.2 w.1 w.2 hadj

private lemma exists_ham_enum_of_pathCover_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hH : H.pathCoverNumber = 1) :
    ∃ f : Fin (Fintype.card W) → W,
      Function.Injective f ∧
      (∀ w : W, ∃ i, f i = w) ∧
      (∀ (i : ℕ) (hi : i + 1 < Fintype.card W),
        H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) := by
  have hne : { k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P }.Nonempty := by
    refine ⟨Fintype.card W, Finset.univ.image (fun w : W => ({w} : Finset W)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s1 hs1 s2 hs2 hne'
        rcases Finset.mem_image.mp hs1 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨w2, _, rfl⟩
        have hw : w1 ≠ w2 := fun h => hne' (by rw [h])
        exact Finset.disjoint_singleton.mpr hw
      · intro w _
        exact Finset.mem_biUnion.mpr ⟨{w}, Finset.mem_image_of_mem _ (Finset.mem_univ w),
          Finset.mem_singleton_self w⟩
      · intro s hs
        rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
        exact ⟨w, w, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  have hmem := Nat.sInf_mem hne
  rw [show sInf { k | ∃ P : Finset (Finset W), P.card = k ∧ H.IsPathCover P } = 1 from hH] at hmem
  rcases hmem with ⟨P, hPcard, _, hPcov, hPpaths⟩
  rcases Finset.card_eq_one.mp hPcard with ⟨s, rfl⟩
  have hs_univ : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    have hw := hPcov (Finset.mem_univ w)
    simpa using hw
  rcases hPpaths s (Finset.mem_singleton_self s) with ⟨u, v, p, hp, hps⟩
  have hnd : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = Fintype.card W := by
    rw [← List.toFinset_card_of_nodup hnd, ← hps, hs_univ, Finset.card_univ]
  let f : Fin (Fintype.card W) → W := fun i => p.support[i.1]'(by omega)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    have hidx : i.1 = j.1 := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext hidx
  · intro w
    have hw_mem : w ∈ p.support := by
      have : w ∈ p.support.toFinset := by rw [← hps, hs_univ]; exact Finset.mem_univ w
      exact List.mem_toFinset.mp this
    rcases List.getElem_of_mem hw_mem with ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · intro i hi
    exact adjList_getElem (walk_support_adjList p) i (by omega)

private lemma exists_compl_ham_enum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (o : V)
    (hp1 : (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) :
    ∃ v : Fin (Fintype.card V - 1) → V,
      Function.Injective v ∧
      (∀ i, v i ≠ o) ∧
      (∀ w : V, w ≠ o → ∃ i, v i = w) ∧
      (∀ (i : ℕ) (hi : i + 1 < Fintype.card V - 1),
        G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) := by
  let S : Finset V := ({o} : Finset V)ᶜ
  have hScard : Fintype.card (S : Set V) = Fintype.card V - 1 := by
    have h1 : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    rw [h1, Finset.card_compl, Finset.card_singleton]
  obtain ⟨f, hfinj, hfsurj, hfadj⟩ := exists_ham_enum_of_pathCover_one (G.induce (S : Set V)) hp1
  let v : Fin (Fintype.card V - 1) → V := fun i => (f ⟨i.1, by omega⟩).1
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hEq : f ⟨i.1, by omega⟩ = f ⟨j.1, by omega⟩ := Subtype.ext hij
    have hfin := hfinj hEq
    exact Fin.ext (Fin.mk.inj hfin)
  · intro i
    have hmem : (f ⟨i.1, by omega⟩).1 ∈ S := (f ⟨i.1, by omega⟩).2
    intro heq
    exact (Finset.mem_compl.mp hmem) (Finset.mem_singleton.mpr heq)
  · intro w hw
    have hwS : w ∈ S := Finset.mem_compl.mpr (fun h => hw (Finset.mem_singleton.mp h))
    obtain ⟨j, hj⟩ := hfsurj ⟨w, hwS⟩
    refine ⟨⟨j.1, by omega⟩, ?_⟩
    simpa [v] using congrArg Subtype.val hj
  · intro i hi
    exact hfadj i (by omega)

private lemma neighbor_index_set_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp2 : G.pathCoverNumber = 2) (hn : 3 ≤ Fintype.card V)
    (o : V) (v : Fin (Fintype.card V - 1) → V)
    (hvinj : Function.Injective v) (hvne : ∀ i, v i ≠ o)
    (hvsurj : ∀ w : V, w ≠ o → ∃ i, v i = w)
    (hvadj : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V - 1),
      G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    let K : Finset ℕ := (Finset.range (Fintype.card V - 1)).filter
      (fun i => ∃ hi : i < Fintype.card V - 1, G.Adj o (v ⟨i, hi⟩))
    K.card = (Finset.univ.filter (fun w => G.Adj o w)).card ∧
    (∀ i ∈ K, 1 ≤ i ∧ i ≤ Fintype.card V - 3) ∧
    Disjoint K (K.image (· + 1)) := by
  intro K
  have hKcard : K.card = (Finset.univ.filter (fun w => G.Adj o w)).card := by
    apply Finset.card_bij (fun i hi => v ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hi', hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    · intro i1 hi1 i2 hi2 hEq
      have hfin := hvinj hEq
      exact congrArg Fin.val hfin
    · intro w hw
      have hadj : G.Adj o w := (Finset.mem_filter.mp hw).2
      have hwne : w ≠ o := (G.ne_of_adj hadj).symm
      obtain ⟨j, rfl⟩ := hvsurj w hwne
      refine ⟨j.1, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ⟨j.2, hadj⟩⟩
  have hofFn_nd : (List.ofFn v).Nodup := by
    rw [List.nodup_ofFn]
    exact hvinj
  have hofFn_mem : o ∉ List.ofFn v := by
    intro hmem
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    exact hvne i hi
  have h0 : 0 ∉ K := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hadj0⟩
    let L : List V := o :: List.ofFn v
    have hnd : L.Nodup := List.nodup_cons.mpr ⟨hofFn_mem, hofFn_nd⟩
    have hlen : L.length = Fintype.card V := by simp [L]; omega
    have hch : AdjList G L := by
      apply adjList_of_getElem
      intro i hi
      cases i with
      | zero =>
        simpa [L] using hadj0
      | succ k =>
        have hk : k + 1 < Fintype.card V - 1 := by simp [L] at hi; omega
        simpa [L] using hvadj k hk
    exact false_of_ham_list hp2 L hnd hlen hch (by simp [L])
  have hlast : Fintype.card V - 2 ∉ K := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hlast_lt, hadjlast⟩
    let L : List V := List.ofFn v ++ [o]
    have hnd : L.Nodup := by
      rw [List.nodup_append]
      refine ⟨hofFn_nd, List.nodup_singleton o, ?_⟩
      intro x hx y hy hEq
      rw [List.mem_singleton.mp hy] at hEq
      rw [hEq] at hx
      exact hofFn_mem hx
    have hlen : L.length = Fintype.card V := by simp [L]; omega
    have hch : AdjList G L := by
      apply adjList_of_getElem
      intro i hi
      have hi_lt : i + 1 < Fintype.card V := by simp [L] at hi; omega
      by_cases hlt : i + 1 < Fintype.card V - 1
      · have h1 : i < (List.ofFn v).length := by simp; omega
        have h2 : i + 1 < (List.ofFn v).length := by simp; omega
        rw [List.getElem_append_left h1, List.getElem_append_left h2]
        simpa using hvadj i hlt
      · have hi_eq : i = Fintype.card V - 2 := by omega
        have h1 : i < (List.ofFn v).length := by simp; omega
        have h2 : (List.ofFn v).length ≤ i + 1 := by simp; omega
        rw [List.getElem_append_left h1, List.getElem_append_right h2]
        have hidx : i + 1 - (List.ofFn v).length = 0 := by simp; omega
        simp only [List.getElem_ofFn, hidx, List.getElem_cons_zero]
        have hEq : (⟨i, by omega⟩ : Fin (Fintype.card V - 1)) = ⟨Fintype.card V - 2, hlast_lt⟩ :=
          Fin.ext hi_eq
        rw [hEq]
        exact hadjlast.symm
    exact false_of_ham_list hp2 L hnd hlen hch (by simp [L])
  have hconsec : ∀ i ∈ K, i + 1 ∉ K := by
    intro i hiK hi1K
    rcases (Finset.mem_filter.mp hiK).2 with ⟨hi_lt, hadji⟩
    rcases (Finset.mem_filter.mp hi1K).2 with ⟨hi1_lt, hadji1⟩
    let L : List V := (List.ofFn v).take (i + 1) ++ o :: (List.ofFn v).drop (i + 1)
    have hlen_take : ((List.ofFn v).take (i + 1)).length = i + 1 := by
      rw [List.length_take, List.length_ofFn]
      omega
    have hlen_drop : ((List.ofFn v).drop (i + 1)).length = Fintype.card V - 1 - (i + 1) := by
      rw [List.length_drop, List.length_ofFn]
    have hlen : L.length = Fintype.card V := by
      simp [L, hlen_take, hlen_drop]
      omega
    have hnd : L.Nodup := by
      have hsplit : (List.ofFn v).take (i + 1) ++ (List.ofFn v).drop (i + 1) = List.ofFn v :=
        List.take_append_drop (i + 1) (List.ofFn v)
      have hnd_split := hofFn_nd
      rw [← hsplit, List.nodup_append] at hnd_split
      rw [List.nodup_append]
      refine ⟨hnd_split.1, List.nodup_cons.mpr ⟨?_, hnd_split.2.1⟩, ?_⟩
      · intro ho_drop
        exact hofFn_mem (List.mem_of_mem_drop ho_drop)
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl | hy_drop
        · intro hEq
          rw [hEq] at hx
          exact hofFn_mem (List.mem_of_mem_take hx)
        · exact hnd_split.2.2 x hx y hy_drop
    have hch : AdjList G L := by
      apply adjList_of_getElem
      intro j hj
      have hj_lt : j + 1 < Fintype.card V := by rw [hlen] at hj; exact hj
      by_cases hj1 : j + 1 < i + 1
      · have h1 : j < ((List.ofFn v).take (i + 1)).length := by omega
        have h2 : j + 1 < ((List.ofFn v).take (i + 1)).length := by omega
        rw [List.getElem_append_left h1, List.getElem_append_left h2]
        simp only [List.getElem_take, List.getElem_ofFn]
        exact hvadj j (by omega)
      · by_cases hj2 : j = i
        · subst hj2
          have h1 : j < ((List.ofFn v).take (j + 1)).length := by omega
          have h2 : ((List.ofFn v).take (j + 1)).length ≤ j + 1 := by omega
          rw [List.getElem_append_left h1, List.getElem_append_right h2]
          have hsub : j + 1 - ((List.ofFn v).take (j + 1)).length = 0 := by omega
          simp only [hsub, List.getElem_take, List.getElem_ofFn, List.getElem_cons_zero]
          exact hadji.symm
        · by_cases hj3 : j = i + 1
          · subst hj3
            have h1 : ((List.ofFn v).take (i + 1)).length ≤ i + 1 := by omega
            have h2 : ((List.ofFn v).take (i + 1)).length ≤ i + 1 + 1 := by omega
            rw [List.getElem_append_right h1, List.getElem_append_right h2]
            have hsub1 : i + 1 - ((List.ofFn v).take (i + 1)).length = 0 := by omega
            have hsub2 : i + 1 + 1 - ((List.ofFn v).take (i + 1)).length = 1 := by omega
            simp only [hsub1, hsub2, List.getElem_cons_zero, List.getElem_cons_succ,
              List.getElem_drop, List.getElem_ofFn]
            have hEq : (⟨i + 1 + 0, by omega⟩ : Fin (Fintype.card V - 1)) = ⟨i + 1, hi1_lt⟩ :=
              Fin.ext (by dsimp)
            rw [hEq]
            exact hadji1
          · have h1 : ((List.ofFn v).take (i + 1)).length ≤ j := by omega
            have h2 : ((List.ofFn v).take (i + 1)).length ≤ j + 1 := by omega
            rw [List.getElem_append_right h1, List.getElem_append_right h2]
            have hsub1 : j - ((List.ofFn v).take (i + 1)).length = (j - (i + 2)) + 1 := by omega
            have hsub2 : j + 1 - ((List.ofFn v).take (i + 1)).length = (j - (i + 1)) + 1 := by omega
            simp only [hsub1, hsub2, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
            have hEq1 : (⟨i + 1 + (j - (i + 2)), by omega⟩ : Fin (Fintype.card V - 1)) =
                ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hEq2 : (⟨i + 1 + (j - (i + 1)), by omega⟩ : Fin (Fintype.card V - 1)) =
                ⟨(j - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hEq1, hEq2]
            exact hvadj (j - 1) (by omega)
    exact false_of_ham_list hp2 L hnd hlen hch (by intro hnil; rw [hnil] at hlen; simp at hlen; omega)
  refine ⟨hKcard, ?_, ?_⟩
  · intro i hi
    have hi_lt : i < Fintype.card V - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hne0 : i ≠ 0 := fun h => h0 (h ▸ hi)
    have hnelast : i ≠ Fintype.card V - 2 := fun h => hlast (h ▸ hi)
    omega
  · rw [Finset.disjoint_left]
    intro x hxK hxImg
    rcases Finset.mem_image.mp hxImg with ⟨y, hyK, rfl⟩
    exact hconsec y hyK hxK

private lemma two_mul_deg_le_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hp2 : G.pathCoverNumber = 2) (hn : 3 ≤ Fintype.card V) (o : V)
    (hp1 : (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) :
    2 * (Finset.univ.filter (fun w => G.Adj o w)).card ≤ Fintype.card V - 2 := by
  obtain ⟨v, hvinj, hvne, hvsurj, hvadj⟩ := exists_compl_ham_enum G o hp1
  obtain ⟨hKcard, hKbounds, hKdisj⟩ :=
    neighbor_index_set_props G hp2 hn o v hvinj hvne hvsurj hvadj
  set K : Finset ℕ := (Finset.range (Fintype.card V - 1)).filter
    (fun i => ∃ hi : i < Fintype.card V - 1, G.Adj o (v ⟨i, hi⟩))
  have hsub : K ∪ K.image (· + 1) ⊆ Finset.Icc 1 (Fintype.card V - 2) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxK | hxImg
    · have hb := hKbounds x hxK
      exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
    · rcases Finset.mem_image.mp hxImg with ⟨y, hyK, rfl⟩
      have hb := hKbounds y hyK
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hKdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Icc] at hcard_le
  omega

private lemma deg_ne_four_of_card_ten {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hp2 : G.pathCoverNumber = 2)
    (hf : G.largestInducedForestSize ≤ 5) (o : V)
    (hp1 : (G.induce ((({o} : Finset V)ᶜ : Finset V) : Set V)).pathCoverNumber = 1) :
    (Finset.univ.filter (fun w => G.Adj o w)).card ≠ 4 := by
  intro hdeg4
  obtain ⟨v0, hvinj0, hvne0, hvsurj0, hvadj0⟩ := exists_compl_ham_enum G o hp1
  obtain ⟨hKcard, hKbounds, hKdisj⟩ :=
    neighbor_index_set_props G hp2 (by omega) o v0 hvinj0 hvne0 hvsurj0 hvadj0
  set K : Finset ℕ := (Finset.range (Fintype.card V - 1)).filter
    (fun i => ∃ hi : i < Fintype.card V - 1, G.Adj o (v0 ⟨i, hi⟩))
  have hK4 : K.card = 4 := by omega
  have hsub : K ∪ K.image (· + 1) ⊆ Finset.Icc 1 8 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxK | hxImg
    · have hb := hKbounds x hxK
      exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
    · rcases Finset.mem_image.mp hxImg with ⟨y, hyK, rfl⟩
      have hb := hKbounds y hyK
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hUcard : (K ∪ K.image (· + 1)).card = (Finset.Icc 1 8).card := by
    rw [Finset.card_union_of_disjoint hKdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by omega), Nat.card_Icc]
    omega
  have hUeq : K ∪ K.image (· + 1) = Finset.Icc 1 8 :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnotImg : ∀ k : ℕ, k ∉ K → k + 1 ∉ K.image (· + 1) := by
    intro k hk hmem
    rcases Finset.mem_image.mp hmem with ⟨y, hyK, hyEq⟩
    have : y = k := by omega
    exact hk (this ▸ hyK)
  have hnotNext : ∀ k : ℕ, k ∈ K → k + 1 ∉ K := by
    intro k hk hmem
    exact Finset.disjoint_left.mp hKdisj hmem (Finset.mem_image_of_mem _ hk)
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → k ∉ K.image (· + 1) → k ∈ K := by
    intro k hk1 hk8 hni
    have hmem : k ∈ K ∪ K.image (· + 1) := by rw [hUeq]; exact Finset.mem_Icc.mpr ⟨hk1, hk8⟩
    rcases Finset.mem_union.mp hmem with h | h
    · exact h
    · exact (hni h).elim
  have h0nK : 0 ∉ K := fun h => by have := (hKbounds 0 h).1; omega
  have h1K : 1 ∈ K := hstep 1 (by omega) (by omega) (hnotImg 0 h0nK)
  have h2nK : 2 ∉ K := hnotNext 1 h1K
  have h3K : 3 ∈ K := hstep 3 (by omega) (by omega) (hnotImg 2 h2nK)
  have h4nK : 4 ∉ K := hnotNext 3 h3K
  have h5K : 5 ∈ K := hstep 5 (by omega) (by omega) (hnotImg 4 h4nK)
  have h6nK : 6 ∉ K := hnotNext 5 h5K
  have h7K : 7 ∈ K := hstep 7 (by omega) (by omega) (hnotImg 6 h6nK)
  have h8nK : 8 ∉ K := hnotNext 7 h7K
  let v : Fin 9 → V := fun i => v0 ⟨i.1, by omega⟩
  have hvinj : Function.Injective v := fun i j hij =>
    Fin.ext (Fin.mk.inj (hvinj0 hij))
  have hvne : ∀ i : Fin 9, v i ≠ o := fun i => hvne0 ⟨i.1, by omega⟩
  have he : ∀ i : Fin 8, G.Adj (v i.castSucc) (v i.succ) := fun i => hvadj0 i.1 (by omega)
  have hadj_of_K : ∀ (i : Fin 9), i.1 ∈ K → G.Adj o (v i) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi', h⟩
    exact h
  have hnadj_of_nK : ∀ (i : Fin 9), i.1 ∉ K → ¬ G.Adj o (v i) := by
    intro i hi hadj
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hadj⟩⟩)
  have ho1 : G.Adj o (v 1) := hadj_of_K 1 h1K
  have ho3 : G.Adj o (v 3) := hadj_of_K 3 h3K
  have ho5 : G.Adj o (v 5) := hadj_of_K 5 h5K
  have ho7 : G.Adj o (v 7) := hadj_of_K 7 h7K
  have hno0 : ¬ G.Adj o (v 0) := hnadj_of_nK 0 h0nK
  have hno2 : ¬ G.Adj o (v 2) := hnadj_of_nK 2 h2nK
  have hno4 : ¬ G.Adj o (v 4) := hnadj_of_nK 4 h4nK
  have hno6 : ¬ G.Adj o (v 6) := hnadj_of_nK 6 h6nK
  have hno8 : ¬ G.Adj o (v 8) := hnadj_of_nK 8 h8nK
  have e01 : G.Adj (v 0) (v 1) := he 0
  have e12 : G.Adj (v 1) (v 2) := he 1
  have e23 : G.Adj (v 2) (v 3) := he 2
  have e34 : G.Adj (v 3) (v 4) := he 3
  have e45 : G.Adj (v 4) (v 5) := he 4
  have e56 : G.Adj (v 5) (v 6) := he 5
  have e67 : G.Adj (v 6) (v 7) := he 6
  have e78 : G.Adj (v 7) (v 8) := he 7
  let mapV : Option (Fin 9) → V := fun
    | none => o
    | some i => v i
  have hmapInj : Function.Injective mapV := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hvne _ hxy.symm).elim
    · exact (hvne _ hxy).elim
    · exact congrArg some (hvinj hxy)
  have kill10 : ∀ (L : List (Option (Fin 9))),
      L.Nodup → L.length = 10 → AdjList G (L.map mapV) → False := by
    intro L hnd hlen hch
    exact false_of_ham_list hp2 (L.map mapV) (hnd.map hmapInj)
      (by rw [List.length_map, hlen, hcard]) hch
      (by intro hnil; have h0 := congrArg List.length hnil; simp [hlen] at h0)
  have hpair : ∀ (a b : Fin 5), a < b →
      ¬ G.Adj (v ⟨2 * a.1, by omega⟩) (v ⟨2 * b.1, by omega⟩) := by
    intro a b hab hadj
    fin_cases a <;> fin_cases b
    all_goals try exact absurd hab (by decide)
    · exact kill10 [none, some 1, some 0, some 2, some 3, some 4, some 5, some 6, some 7, some 8]
        (by decide) rfl ⟨ho1, e01.symm, hadj, e23, e34, e45, e56, e67, e78, trivial⟩
    · exact kill10 [none, some 3, some 2, some 1, some 0, some 4, some 5, some 6, some 7, some 8]
        (by decide) rfl ⟨ho3, e23.symm, e12.symm, e01.symm, hadj, e45, e56, e67, e78, trivial⟩
    · exact kill10 [none, some 5, some 4, some 3, some 2, some 1, some 0, some 6, some 7, some 8]
        (by decide) rfl ⟨ho5, e45.symm, e34.symm, e23.symm, e12.symm, e01.symm, hadj, e67, e78, trivial⟩
    · exact kill10 [none, some 7, some 6, some 5, some 4, some 3, some 2, some 1, some 0, some 8]
        (by decide) rfl ⟨ho7, e67.symm, e56.symm, e45.symm, e34.symm, e23.symm, e12.symm, e01.symm, hadj, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 4, some 3, none, some 5, some 6, some 7, some 8]
        (by decide) rfl ⟨e01, e12, hadj, e34.symm, ho3.symm, ho5, e56, e67, e78, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 6, some 5, some 4, some 3, none, some 7, some 8]
        (by decide) rfl ⟨e01, e12, hadj, e56.symm, e45.symm, e34.symm, ho3.symm, ho7, e78, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 8, some 7, some 6, some 5, some 4, some 3, none]
        (by decide) rfl ⟨e01, e12, hadj, e78.symm, e67.symm, e56.symm, e45.symm, e34.symm, ho3.symm, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 3, some 4, some 6, some 5, none, some 7, some 8]
        (by decide) rfl ⟨e01, e12, e23, e34, hadj, e56.symm, ho5.symm, ho7, e78, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 3, some 4, some 8, some 7, some 6, some 5, none]
        (by decide) rfl ⟨e01, e12, e23, e34, hadj, e78.symm, e67.symm, e56.symm, ho5.symm, trivial⟩
    · exact kill10 [some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 8, some 7, none]
        (by decide) rfl ⟨e01, e12, e23, e34, e45, e56, hadj, e78.symm, ho7.symm, trivial⟩
  let g : Option (Fin 5) → V := fun
    | none => o
    | some a => v ⟨2 * a.1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact (hvne _ hxy.symm).elim
    · exact (hvne _ hxy).elim
    · have hval := Fin.mk.inj (hvinj hxy)
      exact congrArg some (Fin.ext (by omega))
  let I : Finset V := Finset.univ.image g
  have hIcard : I.card = 6 := by
    rw [Finset.card_image_of_injective _ hg_inj]
    decide
  have hIind : ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w := by
    intro u hu w hw hadj
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
    cases x with
    | none =>
      cases y with
      | none => exact G.ne_of_adj hadj rfl
      | some b =>
        fin_cases b
        · exact hno0 hadj
        · exact hno2 hadj
        · exact hno4 hadj
        · exact hno6 hadj
        · exact hno8 hadj
    | some a =>
      cases y with
      | none =>
        have hadj' := hadj.symm
        fin_cases a
        · exact hno0 hadj'
        · exact hno2 hadj'
        · exact hno4 hadj'
        · exact hno6 hadj'
        · exact hno8 hadj'
      | some b =>
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact hpair a b hab hadj
        · exact G.ne_of_adj hadj rfl
        · exact hpair b a hba hadj.symm
  have hle := card_le_forest_of_indep G I hIind
  omega

private lemma deg_B_ge_min {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B X Y : Finset V)
    (hBmax : B.card = G.largestInducedBipartiteSubgraphSize)
    (hdisj : Disjoint X Y) (hXY : X ∪ Y = B)
    (hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
    (hcardEq : X.card = Y.card)
    (hO_X : ∀ o : V, o ∉ B → ∀ y ∈ Y, ¬ G.Adj o y → 2 ≤ (X.filter (fun x => G.Adj o x)).card)
    (hO_Y : ∀ o : V, o ∉ B → ∀ x ∈ X, ¬ G.Adj o x → 2 ≤ (Y.filter (fun y => G.Adj o y)).card)
    (o : V) (ho : o ∉ B) :
    min 4 (X.card + 1) ≤ (B.filter (fun w => G.Adj o w)).card := by
  have hle_bip : ∀ s : Finset V, (G.induce (s : Set V)).IsBipartite → s.card ≤ B.card := by
    intro s hs
    rw [hBmax]
    exact le_csSup ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨s, hs, rfl⟩
  have hexX : ∃ x ∈ X, G.Adj o x := by
    by_contra hno
    push Not at hno
    have hbip : (G.induce ((insert o B : Finset V) : Set V)).IsBipartite := by
      rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
      refine ⟨fun w => if w ∈ Y then 1 else 0, ?_⟩
      intro u hu v hv hadj
      by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
      · exact (hYind u huY v hvY hadj).elim
      · simp [huY, hvY]
      · simp [huY, hvY]
      · have huX : u = o ∨ u ∈ X := by
          rcases Finset.mem_insert.mp hu with rfl | huB
          · exact Or.inl rfl
          · rw [← hXY] at huB
            rcases Finset.mem_union.mp huB with h | h
            · exact Or.inr h
            · exact (huY h).elim
        have hvX : v = o ∨ v ∈ X := by
          rcases Finset.mem_insert.mp hv with rfl | hvB
          · exact Or.inl rfl
          · rw [← hXY] at hvB
            rcases Finset.mem_union.mp hvB with h | h
            · exact Or.inr h
            · exact (hvY h).elim
        rcases huX with rfl | hu' <;> rcases hvX with rfl | hv'
        · exact (G.ne_of_adj hadj rfl).elim
        · exact (hno v hv' hadj).elim
        · exact (hno u hu' hadj.symm).elim
        · exact (hXind u hu' v hv' hadj).elim
    have hle := hle_bip (insert o B) hbip
    rw [Finset.card_insert_of_notMem ho] at hle
    omega
  have hexY : ∃ y ∈ Y, G.Adj o y := by
    by_contra hno
    push Not at hno
    have hbip : (G.induce ((insert o B : Finset V) : Set V)).IsBipartite := by
      rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
      refine ⟨fun w => if w ∈ X then 1 else 0, ?_⟩
      intro u hu v hv hadj
      by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
      · exact (hXind u huX v hvX hadj).elim
      · simp [huX, hvX]
      · simp [huX, hvX]
      · have huY : u = o ∨ u ∈ Y := by
          rcases Finset.mem_insert.mp hu with rfl | huB
          · exact Or.inl rfl
          · rw [← hXY] at huB
            rcases Finset.mem_union.mp huB with h | h
            · exact (huX h).elim
            · exact Or.inr h
        have hvY : v = o ∨ v ∈ Y := by
          rcases Finset.mem_insert.mp hv with rfl | hvB
          · exact Or.inl rfl
          · rw [← hXY] at hvB
            rcases Finset.mem_union.mp hvB with h | h
            · exact (hvX h).elim
            · exact Or.inr h
        rcases huY with rfl | hu' <;> rcases hvY with rfl | hv'
        · exact (G.ne_of_adj hadj rfl).elim
        · exact (hno v hv' hadj).elim
        · exact (hno u hu' hadj.symm).elim
        · exact (hYind u hu' v hv' hadj).elim
    have hle := hle_bip (insert o B) hbip
    rw [Finset.card_insert_of_notMem ho] at hle
    omega
  have hsum : (B.filter (fun w => G.Adj o w)).card =
      (X.filter (fun x => G.Adj o x)).card + (Y.filter (fun y => G.Adj o y)).card := by
    rw [← hXY, Finset.filter_union, Finset.card_union_of_disjoint]
    exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hx1 : 1 ≤ (X.filter (fun x => G.Adj o x)).card := by
    rcases hexX with ⟨x, hx, hadj⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hadj⟩⟩
  have hy1 : 1 ≤ (Y.filter (fun y => G.Adj o y)).card := by
    rcases hexY with ⟨y, hy, hadj⟩
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
  by_cases hallX : ∀ x ∈ X, G.Adj o x
  · have hEqX : X.filter (fun x => G.Adj o x) = X :=
      Finset.filter_true_of_mem hallX
    rw [hsum, hEqX]
    omega
  · push Not at hallX
    rcases hallX with ⟨x, hx, hnox⟩
    by_cases hallY : ∀ y ∈ Y, G.Adj o y
    · have hEqY : Y.filter (fun y => G.Adj o y) = Y :=
        Finset.filter_true_of_mem hallY
      rw [hsum, hEqY]
      omega
    · push Not at hallY
      rcases hallY with ⟨y, hy, hnoy⟩
      have h2X := hO_X o ho y hy hnoy
      have h2Y := hO_Y o ho x hx hnox
      omega

end OMA.W40_R2H2R1H1R1H1

open SimpleGraph OMA.W40_R2H2R1H1R1H1

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R2_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hn_le hn_ge _ _ hnbip hp2 _ _ _ hBXY
  have hne_bip : ({ n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n }).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
    exact ⟨fun _ => 0, by simp⟩
  have hbdd_bip : BddAbove { n | ∃ s : Finset V, (G.induce (s : Set V)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  obtain ⟨B, hBbip, hBcard⟩ := Nat.sSup_mem hne_bip hbdd_bip
  change B.card = G.largestInducedBipartiteSubgraphSize at hBcard
  obtain ⟨c, hc⟩ := (SimpleGraph.induce_isBipartite_iff_exists_coloring G B).mp hBbip
  let X : Finset V := B.filter (fun v => c v = 0)
  let Y : Finset V := B.filter (fun v => c v = 1)
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h0 := (Finset.mem_filter.mp hvX).2
    have h1 := (Finset.mem_filter.mp hvY).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hXY : X ∪ Y = B := by
    ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      by_cases h0 : c v = 0
      · exact Or.inl ⟨hv, h0⟩
      · refine Or.inr ⟨hv, Fin.ext ?_⟩
        have hlt := (c v).isLt
        have hne : (c v).1 ≠ 0 := fun h => h0 (Fin.ext h)
        omega
  have hXind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact hc u hu'.1 v hv'.1 hadj (hu'.2.trans hv'.2.symm)
  have hYind : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact hc u hu'.1 v hv'.1 hadj (hu'.2.trans hv'.2.symm)
  obtain ⟨hcardEq, hfEq, _, _, hO_path, hO_X, hO_Y⟩ :=
    hBXY B X Y hBcard hdisj hXY hXind hYind
  have hB2m : B.card = 2 * X.card := by
    rw [← hXY, Finset.card_union_of_disjoint hdisj]
    omega
  have hB_lt : B.card < Fintype.card V := by
    by_contra hge
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by
      have := B.card_le_univ; omega)
    apply hnbip
    exact ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj =>
      hc u (hBuniv ▸ Finset.mem_univ u) v (hBuniv ▸ Finset.mem_univ v) hadj)⟩
  have h2_le_B : 2 ≤ B.card := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hbip2 : (G.induce (({u, v} : Finset V) : Set V)).IsBipartite := by
      rw [SimpleGraph.induce_isBipartite_iff_exists_coloring]
      refine ⟨fun w => if w = u then 0 else 1, ?_⟩
      intro a ha b hb hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (G.ne_of_adj hadj rfl).elim
      · simp [huv.symm]
      · simp [huv.symm]
      · exact (G.ne_of_adj hadj rfl).elim
    have hle : ({u, v} : Finset V).card ≤ G.largestInducedBipartiteSubgraphSize :=
      le_csSup hbdd_bip ⟨{u, v}, hbip2, rfl⟩
    rw [Finset.card_pair huv] at hle
    omega
  have hm_ge : 1 ≤ X.card := by omega
  have hm_le : X.card ≤ 4 := by omega
  have hO_ne : (Bᶜ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    omega
  exfalso
  by_cases hm1 : X.card = 1
  · -- Case m = 1: f(G) = 2 forces G to be complete, contradicting p(G) = 2.
    have hcomp : ∀ u v : V, u ≠ v → G.Adj u v := by
      intro u v huv
      by_contra hnadj
      have hcard_lt : ({u, v} : Finset V).card < Fintype.card V := by
        rw [Finset.card_pair huv]; omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ ({u, v} : Finset V) := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (fun x _ => hall x : Finset.univ ⊆ ({u, v} : Finset V))
        rw [Finset.card_univ] at this
        omega
      let T : Finset V := insert w {u, v}
      have hTcard : T.card = 3 := by
        rw [Finset.card_insert_of_notMem hw, Finset.card_pair huv]
      have hTacyc : (G.induce (T : Set V)).IsAcyclic := by
        apply isAcyclic_of_all_adj_eq (G.induce (T : Set V)) ⟨w, Finset.mem_insert_self w _⟩
        intro a b hadj
        have hadj' : G.Adj a.1 b.1 := hadj
        have ha : a.1 = w ∨ a.1 = u ∨ a.1 = v := by simpa [T] using a.2
        have hb : b.1 = w ∨ b.1 = u ∨ b.1 = v := by simpa [T] using b.2
        rcases ha with haw | hau | hav
        · exact Or.inl (Subtype.ext haw)
        · rcases hb with hbw | hbu | hbv
          · exact Or.inr (Subtype.ext hbw)
          · exact (G.ne_of_adj (hau ▸ hbu ▸ hadj') rfl).elim
          · exact (hnadj (hau ▸ hbv ▸ hadj')).elim
        · rcases hb with hbw | hbu | hbv
          · exact Or.inr (Subtype.ext hbw)
          · exact (hnadj (hav ▸ hbu ▸ hadj').symm).elim
          · exact (G.ne_of_adj (hav ▸ hbv ▸ hadj') rfl).elim
      have hle : T.card ≤ G.largestInducedForestSize :=
        le_csSup ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨T, hTacyc, rfl⟩
      omega
    let L : List V := (Finset.univ : Finset V).toList
    have hnd : L.Nodup := Finset.nodup_toList _
    have hlen : L.length = Fintype.card V := by simp [L]
    exact false_of_ham_list hp2 L hnd hlen (adjList_of_complete hcomp hnd)
      (by intro hnil; rw [hnil] at hlen; simp at hlen; omega)
  · -- Cases m ∈ {2, 3, 4}: every o ∉ B satisfies deg_G(o) ≤ 3 and 2 * deg_G(o) ≤ n - 2.
    have hdeg_le3 : ∀ o : V, o ∉ B → (Finset.univ.filter (fun w => G.Adj o w)).card ≤ 3 := by
      intro o ho
      have h2le := two_mul_deg_le_sub_two G hp2 hn_ge o (hO_path o ho)
      by_cases h10 : Fintype.card V = 10
      · have hne4 := deg_ne_four_of_card_ten G h10 hp2 (by omega) o (hO_path o ho)
        omega
      · omega
    by_cases hm2 : X.card = 2
    · -- Case m = 2: b = 4, f = 3, deg_B(o) ≥ 3 for all o ∉ B.
      by_cases hn7 : Fintype.card V ≤ 7
      · obtain ⟨o, ho⟩ := hO_ne
        have hoB : o ∉ B := Finset.mem_compl.mp ho
        have h2le := two_mul_deg_le_sub_two G hp2 hn_ge o (hO_path o hoB)
        have hBge := deg_B_ge_min G B X Y hBcard hdisj hXY hXind hYind hcardEq hO_X hO_Y o hoB
        have hsub : B.filter (fun w => G.Adj o w) ⊆ Finset.univ.filter (fun w => G.Adj o w) :=
          Finset.filter_subset_filter _ (Finset.subset_univ B)
        have hle := Finset.card_le_card hsub
        omega
      · -- 8 ≤ n ≤ 10: every o ∉ B has deg_B(o) = deg_G(o) = 3, so Bᶜ is an independent set of size ≥ 4.
        have hOind : ∀ u ∈ (Bᶜ : Finset V), ∀ w ∈ (Bᶜ : Finset V), ¬ G.Adj u w := by
          intro u hu w hw hadj
          have huB : u ∉ B := Finset.mem_compl.mp hu
          have hwB : w ∉ B := Finset.mem_compl.mp hw
          have hBge := deg_B_ge_min G B X Y hBcard hdisj hXY hXind hYind hcardEq hO_X hO_Y u huB
          have hG3 := hdeg_le3 u huB
          have hsub : B.filter (fun z => G.Adj u z) ⊆ Finset.univ.filter (fun z => G.Adj u z) :=
            Finset.filter_subset_filter _ (Finset.subset_univ B)
          have hEq : B.filter (fun z => G.Adj u z) = Finset.univ.filter (fun z => G.Adj u z) :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hw_mem : w ∈ B.filter (fun z => G.Adj u z) := by
            rw [hEq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩
          exact hwB (Finset.mem_filter.mp hw_mem).1
        have hle := card_le_forest_of_indep G (Bᶜ : Finset V) hOind
        rw [Finset.card_compl] at hle
        omega
    · -- Cases m ∈ {3, 4}: 4 ≤ deg_B(o) ≤ deg_G(o) ≤ 3.
      obtain ⟨o, ho⟩ := hO_ne
      have hoB : o ∉ B := Finset.mem_compl.mp ho
      have hBge := deg_B_ge_min G B X Y hBcard hdisj hXY hXind hYind hcardEq hO_X hO_Y o hoB
      have hG3 := hdeg_le3 o hoB
      have hsub : B.filter (fun w => G.Adj o w) ⊆ Finset.univ.filter (fun w => G.Adj o w) :=
        Finset.filter_subset_filter _ (Finset.subset_univ B)
      have hle := Finset.card_le_card hsub
      omega
