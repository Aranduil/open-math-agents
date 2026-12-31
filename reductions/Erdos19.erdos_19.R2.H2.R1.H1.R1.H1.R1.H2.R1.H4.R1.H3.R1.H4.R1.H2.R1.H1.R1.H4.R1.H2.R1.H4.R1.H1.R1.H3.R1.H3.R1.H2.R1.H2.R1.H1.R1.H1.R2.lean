import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-! Reduce the eight-block case to five checked witness tables. -/

section
/- Enumerate the shared vertices of seven pairwise intersecting rows.
Each column contributes the pairs of rows that meet at that vertex. -/

open Finset

namespace C00EightProof_CliqueColumns

private abbrev Row := Fin 7
private abbrev Column := Finset Row
private abbrev Edge := Row × Row

private def edges (c : Column) : Finset Edge :=
  (c ×ˢ c).filter fun p => p.1 < p.2

private def allEdges : Finset Edge := edges univ

private def countRow (i : Row) (chosen : List Column) : Nat :=
  (chosen.filter fun c => i ∈ c).length

private def rowList : List Row := List.finRange 7

private def edgeList : List Edge :=
  rowList.flatMap fun i => (rowList.filter fun j => i < j).map (fun j => (i, j))

private def candidates (d : Nat) (e : Edge) : List Column :=
  (rowList.sublists.map List.toFinset).filter fun c => c.card ≤ d ∧ e ∈ edges c

private def withinRowBounds (chosen : List Column) : Bool :=
  (List.finRange 7).all fun i => decide (countRow i chosen ≤ 4)

private def layouts (d : Nat) : Nat → List Column → List Edge → List (List Column)
  | _, chosen, [] => [chosen]
  | 0, _, _ :: _ => []
  | n + 1, chosen, e :: rest =>
    (candidates d e).flatMap fun c =>
      if edges c ⊆ (e :: rest).toFinset ∧ withinRowBounds (c :: chosen) = true then
        layouts d n (c :: chosen) ((e :: rest).filter fun a => a ∉ edges c)
      else []

private def missingPrivatePoints (chosen : List Column) : Nat :=
  ((List.finRange 7).map fun i => 3 - countRow i chosen).sum

private def root (d : Nat) : Column := univ.filter fun i => i.val < d

private def sharedQuadCount (chosen : List Column) : Nat :=
  ((univ : Finset Row).filter fun i => countRow i chosen = 4).card

private def sharedLayouts (d : Nat) : List (List Column) :=
  let first := root d
  (layouts d 10 [first] (edgeList.filter fun e => e ∉ edges first)).filter fun cols =>
    cols.length + missingPrivatePoints cols ≤ 11 ∧ sharedQuadCount cols ≤ 4

private theorem row_count_le_of_subset {p q : List Column}
    (hp : p.Nodup) (hs : ∀ c ∈ p, c ∈ q) (i : Row) :
    countRow i p ≤ countRow i q := by
  have hN := hp.filter (fun c => decide (i ∈ c))
  apply List.Nodup.length_le_of_subset hN
  intro c hc
  obtain ⟨hm, hi⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨hs c hm, hi⟩

private def witnesses (rows : List Column) (e : Edge) : List Column :=
  rows.filter fun c => e ∈ edges c

private def realizes (rows : List Column) (rem : Finset Edge) : Prop :=
  (∀ e ∈ rem, ∃ c, witnesses rows e = [c]) ∧
    ∀ c ∈ rows, (edges c).Nonempty ∧ edges c ⊆ rem

private theorem candidates_complete {c : Column} {e : Edge} {d : Nat}
    (hc : c.card ≤ d) (he : e ∈ edges c) : c ∈ candidates d e := by
  let l := rowList.filter fun i => i ∈ c
  have hm : l ∈ rowList.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl : l.toFinset = c := by
    ext i
    simp [l, rowList]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l, hm, hl⟩, by simp [hc, he]⟩

private theorem witnesses_erase (rows : List Column) (c : Column) (e : Edge)
    (h : e ∉ edges c) : witnesses (rows.erase c) e = witnesses rows e := by
  unfold witnesses
  rw [← List.erase_filter]
  exact List.erase_of_not_mem fun hc => h (of_decide_eq_true (List.mem_filter.mp hc).2)

-- The realized edge partition selects the next column uniquely.
private theorem peel {rows : List Column} {rem : Finset Edge} {e : Edge}
    (hN : rows.Nodup) (hr : realizes rows rem) (he : e ∈ rem) :
    ∃ c ∈ rows, e ∈ edges c ∧ edges c ⊆ rem ∧ realizes (rows.erase c) (rem \ edges c) := by
  obtain ⟨c, hc⟩ := hr.1 _ he
  have hce : c ∈ witnesses rows e := by rw [hc]; simp
  obtain ⟨hcr, hce⟩ := List.mem_filter.mp hce
  have hes := (hr.2 c hcr).2
  refine ⟨c, hcr, of_decide_eq_true hce, hes, ?_⟩
  constructor
  · intro f hf
    obtain ⟨hf, hf'⟩ := mem_sdiff.mp hf
    obtain ⟨b, hb⟩ := hr.1 _ hf
    exact ⟨b, (witnesses_erase rows c f hf').trans hb⟩
  · intro b hb
    have hb' : b ∈ rows := List.mem_of_mem_erase hb
    obtain ⟨hpos, hsub⟩ := hr.2 b hb'
    refine ⟨hpos, fun f hf => mem_sdiff.mpr ⟨hsub hf, ?_⟩⟩
    intro hfc
    obtain ⟨k, hk⟩ := hr.1 f (hsub hf)
    have hbmem : b ∈ witnesses rows f := List.mem_filter.mpr ⟨hb', by simp [hf]⟩
    have hcmem : c ∈ witnesses rows f := List.mem_filter.mpr ⟨hcr, by simp [hfc]⟩
    rw [hk, List.mem_singleton] at hbmem hcmem
    exact hN.not_mem_erase ((hbmem.trans hcmem.symm) ▸ hb)

private theorem row_count_perm {a b : List Column} (h : a.Perm b) (i : Row) :
    countRow i a = countRow i b :=
  (h.filter _).length_eq

private theorem remainder_empty {todo : List Column} (h : realizes todo ∅) : todo = [] := by
  cases todo with
  | nil => rfl
  | cons a tail =>
    obtain ⟨⟨e, he⟩, hs⟩ := h.2 a (by simp)
    exact (notMem_empty e (hs he)).elim

set_option maxHeartbeats 900000 in
private theorem complete {d n : Nat} {chosen todo : List Column} {rem : List Edge}
    (hN : todo.Nodup) (hlen : todo.length ≤ n) (hr : realizes todo rem.toFinset)
    (hsize : ∀ c ∈ todo, c.card ≤ d)
    (hb : ∀ i, countRow i (todo ++ chosen) ≤ 4) :
    ∃ result ∈ layouts d n chosen rem, result.Perm (todo ++ chosen) := by
  induction n generalizing chosen todo rem with
  | zero =>
    have hnil : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    cases rem with
    | nil => exact ⟨chosen, by simp [layouts], by simp⟩
    | cons e tail =>
      obtain ⟨c, hc⟩ := hr.1 e (by simp)
      simp [witnesses] at hc
  | succ n ih =>
    cases rem with
    | nil =>
      have hnil := remainder_empty (by simpa using hr)
      subst todo
      exact ⟨chosen, by simp [layouts], by simp⟩
    | cons e tail =>
      obtain ⟨c, hct, hce, hsub, hrs⟩ := peel hN hr (show e ∈ (e :: tail).toFinset by simp)
      let newer := (e :: tail).filter fun a => a ∉ edges c
      have hrem : newer.toFinset = (e :: tail).toFinset \ edges c := by
        ext a
        simp only [newer, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_sdiff]
      have hperm : (todo.erase c ++ c :: chosen).Perm (todo ++ chosen) :=
        List.perm_middle.trans ((List.perm_cons_erase hct).symm.append_right chosen)
      have hbound (i : Row) : countRow i (todo.erase c ++ c :: chosen) ≤ 4 :=
        (row_count_perm hperm i).symm ▸ hb i
      have hN' := (List.erase_sublist (a := c) (l := todo)).nodup hN
      have hlen' : (todo.erase c).length ≤ n := by rw [List.length_erase_of_mem hct]; omega
      obtain ⟨result, hm, hresult⟩ := ih hN' hlen' (hrem.symm ▸ hrs)
        (fun a ha => hsize a (List.mem_of_mem_erase ha)) hbound
      have hprefix : withinRowBounds (c :: chosen) = true := by
        apply List.all_eq_true.mpr
        intro i _
        apply decide_eq_true
        have hle : countRow i (c :: chosen) ≤ countRow i (todo.erase c ++ c :: chosen) := by
          unfold countRow
          rw [List.filter_append, List.length_append]
          omega
        exact hle.trans (hbound i)
      refine ⟨result, ?_, hresult.trans hperm⟩
      rw [layouts]
      apply List.mem_flatMap.mpr
      have hon : edges c ⊆ (e :: tail).toFinset ∧ withinRowBounds (c :: chosen) = true :=
        ⟨hsub, hprefix⟩
      exact ⟨c, candidates_complete (hsize c hct) hce, by simpa only [if_pos hon] using hm⟩

private theorem initial_edges (d : Nat) :
    (edgeList.filter fun e => e ∉ edges (root d)).toFinset = allEdges \ edges (root d) := by
  ext a
  obtain ⟨i, j⟩ := a
  simp [edgeList, rowList, allEdges, edges, and_comm]
  intro hij
  have hn := not_le_of_gt hij
  tauto

theorem sharedLayouts_complete {d : Nat} {todo : List Column}
    (hN : todo.Nodup) (hlen : todo.length ≤ 10)
    (hr : realizes todo (allEdges \ edges (root d)))
    (hsize : ∀ c ∈ todo, c.card ≤ d)
    (hb : ∀ i, countRow i (todo ++ [root d]) ≤ 4)
    (hpoints : (todo ++ [root d]).length + missingPrivatePoints (todo ++ [root d]) ≤ 11)
    (hquads : sharedQuadCount (todo ++ [root d]) ≤ 4) :
    ∃ result ∈ sharedLayouts d, result.Perm (todo ++ [root d]) := by
  obtain ⟨result, hm, hperm⟩ := complete hN hlen ((initial_edges d).symm ▸ hr) hsize hb
  refine ⟨result, List.mem_filter.mpr ⟨hm, ?_⟩, hperm⟩
  have hmissing : missingPrivatePoints result = missingPrivatePoints (todo ++ [root d]) := by
    unfold missingPrivatePoints
    simp only [row_count_perm hperm]
  have hq : sharedQuadCount result = sharedQuadCount (todo ++ [root d]) := by
    unfold sharedQuadCount
    simp only [row_count_perm hperm]
  exact decide_eq_true (by rw [hperm.length_eq, hmissing, hq]; exact ⟨hpoints, hquads⟩)

end C00EightProof_CliqueColumns
end

section
/- With eight large blocks, either two disjoint pairs of blocks or a
disjoint triple of blocks extends to a proper six-coloring. -/

open Finset
open scoped Classical
open private V B Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00EightProof_EightColoring

private abbrev Large (D : Circumstances) := ↑(Triples (Circumstances.M D))

end C00EightProof_EightColoring
end

section
/- A seven-block intersection clique in the eight-block case omits Tx. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples td csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hx_not
  SubA2Frame.hTx_eq SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightProof_EightColoring (Large)

namespace C00EightProof_EightCliques

private theorem linear (D : Circumstances) {a b : Large D} (hne : a ≠ b) :
    (a.1 ∩ b.1).card ≤ 1 :=
  QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp a.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
    (fun he => hne (Subtype.ext he))

private theorem large_max (D : Circumstances) (T : Large D) : T.1.card ≤ 4 :=
  QuadFrame.maxSize (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)

private theorem same_point_capacity (D : Circumstances) {S : Finset (Large D)} {v : V}
    (hv : ∀ T ∈ S, v ∈ T.1) : 2 * S.card ≤ 11 := by
  let f (T : Large D) := T.1.erase v
  have hsep : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact (mem_erase.mp hwa).1 (card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩) _
      (mem_inter.mpr ⟨hv a ha, hv b hb⟩))
  have hsub : S.biUnion f ⊆ (univ : Finset V).erase v := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, mem_univ w⟩
  calc
    2 * S.card = ∑ _a ∈ S, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ S, (f a).card := sum_le_sum fun a ha => by
      have h3 := (mem_filter.mp a.2).2
      rw [show (f a).card = a.1.card - 1 by exact card_erase_of_mem (hv a ha)]
      omega
    _ = (S.biUnion f).card := (card_biUnion hsep).symm
    _ ≤ ((univ : Finset V).erase v).card := card_le_card hsub
    _ = 11 := by simp

end C00EightProof_EightCliques
end

section
/- Shared points of a seven-block intersection clique realize exactly
one column for every pair of rows. -/

open Finset
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (linear large_max same_point_capacity)
open C00EightProof_CliqueColumns (Row Column edges allEdges realizes)

namespace C00EightProof_CliqueColumnTransport

variable {D : Circumstances}

private def column (row : Row → Large D) (v : V) : Column := univ.filter fun i => v ∈ (row i).1

private def shared (row : Row → Large D) : Finset V :=
  univ.filter fun v => 2 ≤ (column row v).card

private theorem mem_column {row : Row → Large D} {v : V} {i : Row} :
    i ∈ column row v ↔ v ∈ (row i).1 := by
  simp [column]

private theorem mem_edges {row : Row → Large D} {v : V} {e : Row × Row} :
    e ∈ edges (column row v) ↔
      v ∈ (row e.1).1 ∧ v ∈ (row e.2).1 ∧ e.1 < e.2 := by
  simp [edges, mem_column, and_assoc]

private theorem distinct_rows {row : Row → Large D} (hr : Function.Injective row)
    {u v : V} (hu : u ∈ shared row) (he : column row u = column row v) : u = v := by
  obtain ⟨P, hP, hcard⟩ := exists_subset_card_eq (mem_filter.mp hu).2
  obtain ⟨i, j, hij, hEq⟩ := card_eq_two.mp hcard
  have hi : i ∈ column row u := hP (by rw [hEq]; simp)
  have hj : j ∈ column row u := hP (by rw [hEq]; simp)
  exact card_le_one.mp (linear D (fun h => hij (hr h))) _
    (mem_inter.mpr ⟨mem_column.mp hi, mem_column.mp hj⟩) _
    (mem_inter.mpr ⟨mem_column.mp (he ▸ hi), mem_column.mp (he ▸ hj)⟩)

private noncomputable def columns (row : Row → Large D) : List Column :=
  (shared row).toList.map (column row)

theorem columns_nodup (row : Row → Large D) (hr : Function.Injective row) :
    (columns row).Nodup := by
  exact (nodup_toList _).map_on (fun u hu v _ h => distinct_rows hr (mem_toList.mp hu) h)

set_option maxHeartbeats 900000 in
theorem columns_realize (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty) : realizes (columns row) allEdges := by
  constructor
  · intro e he
    have helt : e.1 < e.2 := (mem_filter.mp he).2
    obtain ⟨v, hv⟩ := hClique e.1 e.2 (ne_of_lt helt)
    have hvEdge : e ∈ edges (column row v) :=
      mem_edges.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp hv).2, helt⟩
    have hvShared : v ∈ shared row := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have h := card_le_card (insert_subset (mem_column.mpr (mem_inter.mp hv).1)
        (singleton_subset_iff.mpr (mem_column.mpr (mem_inter.mp hv).2)))
      rw [card_pair (ne_of_lt helt)] at h
      exact h
    let W := C00EightProof_CliqueColumns.witnesses (columns row) e
    have hIn : column row v ∈ W :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v, mem_toList.mpr hvShared, rfl⟩, by simp [hvEdge]⟩
    have hW (c : Column) (hc : c ∈ W) : c = column row v := by
      obtain ⟨hc', hcc⟩ := List.mem_filter.mp hc
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨h1, h2, _⟩ := mem_edges.mp (of_decide_eq_true hcc)
      have he := card_le_one.mp (linear D (fun h => ne_of_lt helt (hr h))) _
        (mem_inter.mpr ⟨h1, h2⟩) _ hv
      exact congrArg (column row) he
    have hN : W.Nodup := (columns_nodup row hr).filter _
    have hperm : W.Perm [column row v] :=
      (List.perm_ext_iff_of_nodup hN (by simp)).mpr fun c => by
        rw [List.mem_singleton]
        exact ⟨hW c, fun he => he.symm ▸ hIn⟩
    obtain ⟨w, hW'⟩ := List.length_eq_one_iff.mp (hperm.length_eq.trans rfl)
    have he : w = column row v := hW w (by rw [hW']; simp)
    exact ⟨column row v, hW'.trans (congrArg List.singleton he)⟩
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (mem_filter.mp (mem_toList.mp hv)).2
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hcard
    have hi := mem_column.mp (hS (by rw [he]; simp : i ∈ S))
    have hj := mem_column.mp (hS (by rw [he]; simp : j ∈ S))
    constructor
    · rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨(i, j), mem_edges.mpr ⟨hi, hj, h⟩⟩
      · exact ⟨(j, i), mem_edges.mpr ⟨hj, hi, h⟩⟩
    · intro e he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_edges.mp he).2.2⟩

set_option maxHeartbeats 900000 in
theorem column_max_four (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty) (v : V) :
    (column row v).card ≤ 4 := by
  let C := column row v
  by_cases hf : C = univ
  · have hR : (C.image row).card = 7 := by rw [card_image_of_injective _ hr, hf, card_univ, Fintype.card_fin]
    have hb : 2 * (C.image row).card ≤ 11 := same_point_capacity D (fun T hT => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
      exact mem_column.mp hi)
    omega
  · have hex : ∃ i, i ∉ C := by
      by_contra hn
      apply hf
      ext i
      exact ⟨fun _ => mem_univ _, fun _ => Classical.not_not.mp (fun h => hn ⟨i, h⟩)⟩
    obtain ⟨i, hi⟩ := hex
    have hi' : v ∉ (row i).1 := fun h => hi (mem_column.mpr h)
    let Isects (j : Row) := (row i).1 ∩ (row j).1
    have hsep : (C : Set Row).PairwiseDisjoint Isects := by
      intro a ha b hb hab
      apply disjoint_left.mpr
      intro z hza hzb
      have he := card_le_one.mp (linear D (fun h => hab (hr h))) _
        (mem_inter.mpr ⟨(mem_inter.mp hza).2, (mem_inter.mp hzb).2⟩) _
        (mem_inter.mpr ⟨mem_column.mp ha, mem_column.mp hb⟩)
      exact hi' (he ▸ (mem_inter.mp hza).1)
    have hsum : C.card ≤ ∑ j ∈ C, (Isects j).card := by
      calc
        _ = ∑ _j ∈ C, 1 := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
          exact card_pos.mpr (hClique i j hne)
    calc
      _ ≤ (C.biUnion Isects).card := by rwa [card_biUnion hsep]
      _ ≤ (row i).1.card := card_le_card (fun z hz => by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hz
        exact (mem_inter.mp hj).1)
      _ ≤ 4 := large_max D (row i)

end C00EightProof_CliqueColumnTransport
end

section
/- A point is shared by the clique rows or it belongs to at most
one of them. Count both kinds to bound the subsequent labeling. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (large_max)
open C00EightProof_CliqueColumnTransport (mem_column)

namespace C00EightProof_CliquePointBudget

variable {D : Circumstances}

private def privatePoints (row : Row → Large D) (i : Row) : Finset V :=
  (row i).1 \ shared row

private theorem common_shared (row : Row → Large D) {i j : Row} (hij : i ≠ j)
    {v : V} (hi : v ∈ (row i).1) (hj : v ∈ (row j).1) : v ∈ shared row := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hsub : ({i, j} : Finset Row) ⊆ column row v :=
    insert_subset (mem_column.mpr hi) (singleton_subset_iff.mpr (mem_column.mpr hj))
  have h := card_le_card hsub
  rw [card_pair hij] at h
  exact h

theorem private_disjoint (row : Row → Large D) {i j : Row} (hij : i ≠ j) :
    Disjoint (privatePoints row i) (privatePoints row j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact (mem_sdiff.mp hi).2 (common_shared row hij (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1)

private theorem countRow_eq (row : Row → Large D) (i : Row) :
    countRow i (columns row) = ((shared row) ∩ (row i).1).card := by
  unfold countRow columns
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  congr 1
  ext v
  simp [mem_column]

theorem row_bound (row : Row → Large D) (i : Row) :
    countRow i (columns row) ≤ 4 := by
  rw [countRow_eq]
  exact (card_le_card inter_subset_right).trans (large_max D (row i))

private theorem private_card (row : Row → Large D) (i : Row) :
    (privatePoints row i).card + countRow i (columns row) = (row i).1.card := by
  rw [countRow_eq, inter_comm]
  have h : privatePoints row i = (row i).1 \ ((row i).1 ∩ shared row) := by
    ext v
    simp [privatePoints]
  rw [h]
  exact card_sdiff_add_card_eq_card inter_subset_left

theorem actualPoints_le_eleven (row : Row → Large D) (x : V) (havoid : ∀ i, x ∉ (row i).1) :
    (columns row).length + ∑ i : Row, (privatePoints row i).card ≤ 11 := by
  let P := (univ : Finset Row).biUnion (privatePoints row)
  have hd : Disjoint (shared row) P := by
    apply disjoint_left.mpr
    intro v hv hp
    obtain ⟨i, hi, hv'⟩ := mem_biUnion.mp hp
    exact (mem_sdiff.mp hv').2 hv
  have hU : shared row ∪ P ⊆ (univ : Finset V).erase x := by
    intro v hv
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro hvx
    subst v
    rcases mem_union.mp hv with hs | hp
    · have hempty : column row x = ∅ := by
        ext i
        simp [mem_column, havoid i]
      have h2 := (mem_filter.mp hs).2
      rw [hempty, card_empty] at h2
      omega
    · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hp
      exact havoid i (mem_sdiff.mp hx).1
  have hpc : P.card = ∑ i : Row, (privatePoints row i).card :=
    card_biUnion (fun i _ j _ hij => private_disjoint row hij)
  have htot := card_le_card hU
  rw [card_union_of_disjoint hd, hpc, card_erase_of_mem (mem_univ x), card_univ] at htot
  have hV : Fintype.card V = 12 := by decide
  rw [hV] at htot
  rw [columns, List.length_map, length_toList]
  exact htot

theorem points_le_eleven (row : Row → Large D) (x : V) (havoid : ∀ i, x ∉ (row i).1) :
    (columns row).length + missingPrivatePoints (columns row) ≤ 11 := by
  have htot := actualPoints_le_eleven row x havoid
  have hmins : missingPrivatePoints (columns row) ≤ ∑ i : Row, (privatePoints row i).card := by
    unfold missingPrivatePoints
    rw [← List.sum_toFinset _ (List.nodup_finRange _)]
    simp only [List.toFinset_finRange]
    exact sum_le_sum fun i _ => by
      have hsize := (mem_filter.mp (row i).2).2
      have hp := private_card row i
      omega
  omega

end C00EightProof_CliquePointBudget
end

section
/- Order the seven rows so that the largest shared column is the
initial column of the finite enumeration. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport C00EightProof_CliquePointBudget
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.frame Circumstances.core
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_CliqueColumnTransport (mem_column)
open C00EightProof_CliqueColumns (peel row_count_perm)
open C00EightProof_CliquePointBudget (countRow_eq)
open C00EightProof_EightCliques (large_max)
open private suba2_lm_le_13
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00EightProof_CliqueRoot

variable {D : Circumstances}

private theorem perm_column (C R : Column) (h : C.card = R.card) :
    ∃ e : Row ≃ Row, ∀ i : Row, e i ∈ C ↔ i ∈ R := by
  let hin : R ≃ C := Finset.equivOfCardEq h.symm
  have hc : Rᶜ.card = Cᶜ.card := by rw [card_compl, card_compl, h]
  let hout : (Rᶜ : Column) ≃ (Cᶜ : Column) := Finset.equivOfCardEq hc
  let es : ({i : Row // i ∈ R} ⊕ {i : Row // i ∉ R}) ≃
      ({i : Row // i ∈ C} ⊕ {i : Row // i ∉ C}) :=
    Equiv.sumCongr hin ((Equiv.subtypeEquivRight (fun _ => mem_compl.symm)).trans
      (hout.trans (Equiv.subtypeEquivRight (fun _ => mem_compl))))
  let er := Equiv.sumCompl (· ∈ R)
  let ec := Equiv.sumCompl (· ∈ C)
  let e := er.symm.trans (es.trans ec)
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i ∈ R
  · have hx : er.symm i = Sum.inl ⟨i, hi⟩ := er.symm_apply_eq.mpr rfl
    have hm : e i ∈ C := by
      change ec (es (er.symm i)) ∈ C
      rw [hx]
      exact (hin ⟨i, hi⟩).2
    simp [hi, hm]
  · have hx : er.symm i = Sum.inr ⟨i, hi⟩ := er.symm_apply_eq.mpr rfl
    have hm : e i ∉ C := by
      change ec (es (er.symm i)) ∉ C
      rw [hx]
      exact mem_compl.mp (hout ⟨i, mem_compl.mpr hi⟩).2
    simp [hi, hm]

private theorem root_card {d : Nat} (h2 : 2 ≤ d) (h4 : d ≤ 4) : (root d).card = d := by
  have h : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h with rfl | rfl | rfl <;> decide

set_option maxHeartbeats 1200000 in
theorem canonical (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j : Row, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty)
    (x : V) (hx : ∀ i, x ∉ (row i).1) (hm : 8 ≤ (Triples (Circumstances.M D)).card) :
    ∃ e : Row ≃ Row, ∃ d : Nat, 2 ≤ d ∧ d ≤ 4 ∧
      ∃ ys ∈ sharedLayouts d, ys.Perm (columns (row ∘ e)) := by
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) (fun v => (column row v).card)
    (show (univ : Finset V).Nonempty by simp)
  let d := (column row v).card
  obtain ⟨w, hw⟩ := hClique 0 1 (by decide)
  have hwc : 2 ≤ (column row w).card := by
    have hsub : ({0, 1} : Finset Row) ⊆ column row w :=
      insert_subset (mem_column.mpr (mem_inter.mp hw).1)
        (singleton_subset_iff.mpr (mem_column.mpr (mem_inter.mp hw).2))
    have hle := card_le_card hsub
    rw [card_pair (by decide : (0 : Row) ≠ 1)] at hle
    exact hle
  have h2 : 2 ≤ d := hwc.trans (hv w (mem_univ w))
  have h4 : d ≤ 4 := column_max_four row hr hClique v
  obtain ⟨e, he⟩ := perm_column (column row v) (root d) (root_card h2 h4).symm
  let rr := row ∘ e
  have hinj : Function.Injective rr := hr.comp e.injective
  have hrr (i j : Row) (hne : i ≠ j) : ((rr i).1 ∩ (rr j).1).Nonempty :=
    hClique _ _ (fun h => hne (e.injective h))
  have hcard (u : V) : (column rr u).card = (column row u).card := by
    apply card_bij (fun i _ => e i)
    · intro i hi
      have hx := (mem_column (row := rr)).mp hi
      exact (mem_column (row := row)).mpr hx
    · intro i _ j _ h
      exact e.injective h
    · intro j hj
      exact ⟨e.symm j, mem_column.mpr (show u ∈ (row (e (e.symm j))).1 by simpa using mem_column.mp hj),
        e.apply_symm_apply j⟩
  have hre : column rr v = root d := by
    ext i
    have hu : i ∈ column rr v ↔ e i ∈ column row v :=
      (mem_column (row := rr)).trans (mem_column (row := row)).symm
    exact hu.trans (he i)
  have hM : root d ∈ columns rr := by
    refine List.mem_map.mpr ⟨v, mem_toList.mpr (mem_filter.mpr ⟨mem_univ v, ?_⟩), hre⟩
    rw [hcard]
    exact h2
  let A := columns rr
  let todo := A.erase (root d)
  have hn := columns_nodup rr hinj
  have hreal := columns_realize rr hinj hrr
  have hEn : (edges (root d)).Nonempty := (hreal.2 _ hM).1
  obtain ⟨k, hk⟩ := hEn
  obtain ⟨c, hcm, hce, hsub, hnext⟩ := peel hn hreal ((hreal.2 _ hM).2 hk)
  have hc : c = root d := by
    obtain ⟨z, hz⟩ := hreal.1 k ((hreal.2 _ hM).2 hk)
    have h1 : c ∈ witnesses A k := List.mem_filter.mpr ⟨hcm, decide_eq_true hce⟩
    have h2 : root d ∈ witnesses A k := List.mem_filter.mpr ⟨hM, decide_eq_true hk⟩
    rw [hz] at h1 h2
    exact (List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm
  have hperm : (todo ++ [root d]).Perm A :=
    (List.perm_append_singleton _ _).trans (List.perm_cons_erase hM).symm
  have hBudget := points_le_eleven rr x (fun i => hx (e i))
  have hlen : todo.length ≤ 10 := by
    rw [show todo = A.erase (root d) from rfl, List.length_erase_of_mem hM]
    have hLen : A.length ≤ 11 := by
      change A.length + _ ≤ 11 at hBudget
      omega
    omega
  have hmax (c : Column) (hcm : c ∈ todo) : c.card ≤ d := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hcm)
    rw [hcard]
    exact hv u (mem_univ u)
  have hcount (i : Row) : countRow i (todo ++ [root d]) ≤ 4 :=
    (row_count_perm hperm i).trans_le (row_bound rr i)
  have hpoints : (todo ++ [root d]).length + missingPrivatePoints (todo ++ [root d]) ≤ 11 := by
    rw [hperm.length_eq]
    simpa only [missingPrivatePoints, row_count_perm hperm] using hBudget
  let Q := (Triples (Circumstances.M D)).filter fun b => b.card = 4
  let picked := (univ : Finset Row).filter fun i => countRow i A = 4
  have hquad : Q.card ≤ 4 := by
    have h := (suba2_lm_le_13 (Circumstances.frame D) (Circumstances.core D)).2.1
    change 2 * (Triples (Circumstances.M D)).card + 3 * Q.card ≤ 30 at h
    omega
  have hImg : picked.image (fun i => (rr i).1) ⊆ Q := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
    have hshare : countRow i (columns rr) = 4 := (mem_filter.mp hi).2
    rw [countRow_eq] at hshare
    have hle : ((shared rr) ∩ (rr i).1).card ≤ (rr i).1.card := card_le_card inter_subset_right
    have hmax := large_max D (rr i)
    exact mem_filter.mpr ⟨(rr i).2, by omega⟩
  have hcountQ : sharedQuadCount (todo ++ [root d]) ≤ 4 := by
    unfold sharedQuadCount
    simp only [row_count_perm hperm]
    change picked.card ≤ 4
    rw [← card_image_of_injective picked (Subtype.val_injective.comp hinj)]
    exact (card_le_card hImg).trans hquad
  obtain ⟨ys, hy, hys⟩ := sharedLayouts_complete ((List.erase_sublist).nodup hn) hlen (hc ▸ hnext)
    hmax hcount hpoints hcountQ
  exact ⟨e, d, h2, h4, ys, hy, hys.trans hperm⟩

end C00EightProof_CliqueRoot
end

section
/- Verify the shared clique layouts using seven-bit column masks. -/

open Finset C00EightProof_CliqueColumns
open C00EightProof_CliqueColumns (edgeList)

namespace C00EightProof_CliquePackedShared

private def code (c : Column) : Nat := ∑ i ∈ c, 2 ^ i.val

private theorem code_bit (c : Column) (i : Nat) :
    (code c).testBit i = true ↔ ∃ j ∈ c, j.val = i := by
  let f : Row ↪ Nat := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
  have h : code c = ∑ j ∈ c.map f, 2 ^ j := by simp [code, f] <;> rfl
  rw [h, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow, mem_map]
  rfl

private theorem code_row_bit (c : Column) (i : Row) :
    (code c).testBit i.val = true ↔ i ∈ c := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := (code_bit c i.val).mp h
    exact Fin.ext he ▸ hj
  · intro hi
    exact (code_bit c i.val).mpr ⟨i, hi, rfl⟩

private theorem code_bound (c : Column) : code c < 128 := by
  change code c < 2 ^ 7
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro hb
  obtain ⟨j, _, he⟩ := (code_bit c i).mp hb
  have hj := j.isLt
  omega

theorem code_injective : Function.Injective code := by
  intro a b e
  ext i
  rw [← code_row_bit, ← code_row_bit, e]

private def hit (mask : Nat) (e : Edge) : Bool :=
  mask.testBit e.1.val && mask.testBit e.2.val && decide (e.1 < e.2)

private theorem hit_code (c : Column) (e : Edge) :
    hit (code c) e = true ↔ e ∈ edges c := by
  simp [hit, code_row_bit, edges, and_assoc]

private def pop (mask : Nat) : Nat :=
  ((List.finRange 7).filter fun i => mask.testBit i.val).length

private theorem pop_code (c : Column) : pop (code c) = c.card := by
  unfold pop
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  congr 1
  ext i
  simp [code_row_bit]

private def count (rows : List Nat) (i : Row) : Nat :=
  (rows.filter fun r => r.testBit i.val).length

private theorem count_code (cols : List Column) (i : Row) :
    count (cols.map code) i = countRow i cols := by
  unfold count countRow
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro c _
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, code_row_bit, decide_eq_true_eq]

private def within (rows : List Nat) : Bool :=
  (List.finRange 7).all fun i => decide (count rows i ≤ 4)

private theorem within_code (cols : List Column) :
    within (cols.map code) = withinRowBounds cols := by
  unfold within withinRowBounds
  simp only [count_code]

private def fit (mask : Nat) (rem : List Edge) : Bool :=
  edgeList.all fun e => !hit mask e || rem.contains e

private theorem fit_code (c : Column) (rem : List Edge) (h : edges c ⊆ rem.toFinset) :
    fit (code c) rem = true := by
  apply List.all_eq_true.mpr
  intro e _
  by_cases hm : e ∈ edges c
  · have hHit := (hit_code c e).mpr hm
    simpa [hHit] using List.mem_toFinset.mp (h hm)
  · have hHit : hit (code c) e = false := Bool.eq_false_iff.mpr (fun he => hm ((hit_code c e).mp he))
    simp [hHit]

private def packedCandidates (d : Nat) (e : Edge) : List Nat :=
  (List.range 128).filter fun c => decide (pop c ≤ d) && hit c e

private theorem candidate_code (d : Nat) (e : Edge) (c : Column) (h : c ∈ candidates d e) :
    code c ∈ packedCandidates d e := by
  obtain ⟨_, hc⟩ := List.mem_filter.mp h
  have hc' : c.card ≤ d ∧ e ∈ edges c := of_decide_eq_true hc
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (code_bound c),
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by rw [pop_code]; exact hc'.1), (hit_code c e).mpr hc'.2⟩⟩

private def packedLayouts (d : Nat) : Nat → List Nat → List Edge → List (List Nat)
  | _, chosen, [] => [chosen]
  | 0, _, _ :: _ => []
  | n + 1, chosen, e :: rest =>
    (packedCandidates d e).flatMap fun c =>
      if fit c (e :: rest) && within (c :: chosen) then
        packedLayouts d n (c :: chosen) ((e :: rest).filter fun a => !hit c a)
      else []

set_option maxHeartbeats 950000 in
private theorem map_into_layouts (d n : Nat) (chosen : List Column) (rem : List Edge)
    (cols : List Column) (h : cols ∈ layouts d n chosen rem) :
    cols.map code ∈ packedLayouts d n (chosen.map code) rem := by
  induction n generalizing chosen rem with
  | zero =>
    cases rem with
    | nil =>
      have he : cols = chosen := by simpa [layouts] using h
      subst cols
      simp [packedLayouts]
    | cons e es => simp [layouts] at h
  | succ n ih =>
    cases rem with
    | nil =>
      have he : cols = chosen := by simpa [layouts] using h
      subst cols
      simp [packedLayouts]
    | cons e rest =>
      rw [layouts] at h
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      split at h
      next hp =>
        have hfilter : ((e :: rest).filter fun a => !hit (code c) a) =
            (e :: rest).filter (fun a => decide (a ∉ edges c)) := by
          apply List.filter_congr
          intro a _
          apply Bool.eq_iff_iff.mpr
          rw [Bool.not_eq_true', ← Bool.not_eq_true, hit_code, decide_eq_true_eq]
        have hWithin : within (code c :: chosen.map code) = true := by
          rw [← List.map_cons, within_code]
          exact hp.2
        rw [packedLayouts]
        refine List.mem_flatMap.mpr ⟨code c, candidate_code d e c hc, ?_⟩
        simp only [fit_code c _ hp.1, hWithin, Bool.and_self, if_true, hfilter]
        exact ih (c :: chosen) _ h
      next => simp at h

private def missing (rows : List Nat) : Nat :=
  ((List.finRange 7).map fun i => 3 - count rows i).sum

private def sharedQuads (rows : List Nat) : Nat :=
  ((List.finRange 7).filter fun i => count rows i == 4).length

private theorem sharedQuads_code (cols : List Column) :
    sharedQuads (cols.map code) = sharedQuadCount cols := by
  unfold sharedQuads sharedQuadCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
  congr 1
  ext i
  simp [count_code]

private def search (d : Nat) (first : Nat) (rem : List Edge) : List (List Nat) :=
  (packedLayouts d 10 [first] rem).filter fun cols =>
    decide (cols.length + missing cols ≤ 11 ∧ sharedQuads cols ≤ 4)

theorem search_complete {d : Nat} {cols : List Column} (h : cols ∈ sharedLayouts d) :
    cols.map code ∈ search d (code (root d)) (edgeList.filter fun e => e ∉ edges (root d)) := by
  obtain ⟨hl, hb⟩ := List.mem_filter.mp h
  have hp := map_into_layouts d 10 [root d] _ cols hl
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  simp only [List.length_map, sharedQuads_code, missing, missingPrivatePoints, count_code, decide_eq_true_eq] at hb ⊢
  exact of_decide_eq_true hb

end C00EightProof_CliquePackedShared
end

section
/- The shared column patterns have three representatives up to row relabeling. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_CliqueColumnTransport (mem_column)
open C00EightProof_CliqueColumns (edgeList)

namespace C00EightProof_EightCanonicalColumns

private def templates : List (List Column) := [
  [{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {0, 5, 6}],
  [{0, 3}, {1, 4}, {2, 3, 4}, {2, 5}, {1, 3, 5}, {0, 4, 5}, {0, 1, 2, 6}, {3, 6}, {4, 6}, {5, 6}],
  [{0, 1, 4}, {2, 3, 4}, {0, 2, 5}, {1, 3, 5}, {4, 5}, {1, 2, 6}, {0, 3, 6}, {4, 6}, {5, 6}]
]

private def table : List (List Column × Array Row) := [
  ([{2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 2, 3, 4, 5, 6]),
  ([{2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 2, 3, 5, 4, 6]),
  ([{2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 2, 3, 4, 6, 5]),
  ([{2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 2, 3, 5, 6, 4]),
  ([{2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 2, 3, 6, 4, 5]),
  ([{2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 2, 3, 6, 5, 4]),
  ([{3, 4}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 4}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 6, 2, 3]),
  ([{3, 4}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 4}, {1, 3}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 5, 6, 2, 3]),
  ([{3, 4}, {2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 4}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 6, 3, 2]),
  ([{3, 4}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 4}, {1, 3}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 5, 6, 3, 2]),
  ([{3, 4}, {2, 5, 6}, {2, 4}, {2, 3}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 5, 6, 2, 3]),
  ([{3, 4}, {2, 5, 6}, {2, 4}, {2, 3}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 5, 6, 3, 2]),
  ([{3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 5}, {1, 4, 6}, {1, 3}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 5, 2, 6, 3]),
  ([{3, 5}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 5}, {0, 4, 6}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 2, 6, 3]),
  ([{3, 5}, {2, 5}, {2, 4, 6}, {2, 3}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 5, 2, 6, 3]),
  ([{3, 5}, {2, 5}, {2, 4, 6}, {2, 3}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 5, 3, 6, 2]),
  ([{3, 5}, {2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 5}, {0, 4, 6}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 3, 6, 2]),
  ([{3, 5}, {2, 5, 6}, {2, 3, 4}, {1, 5}, {1, 4, 6}, {1, 3}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 5, 3, 6, 2]),
  ([{3, 5}, {3, 4, 6}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 5}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 6, 1, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 4, 5}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 3, 5, 4]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 4, 5}, {1, 6}, {1, 5}, {1, 4}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 6, 1, 2, 3, 5, 4]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 5}, {2, 4}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 6, 2, 4, 5, 3]),
  ([{3, 5}, {3, 4, 6}, {2, 6}, {2, 5}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 6, 2, 3, 5, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 4, 5}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 5}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 6, 1, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 5, 3, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 6}, {1, 5}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 6, 1, 2, 5, 3, 4]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 5}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 6, 2, 5, 4, 3]),
  ([{3, 5, 6}, {3, 4}, {2, 6}, {2, 5}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 6, 2, 5, 3, 4]),
  ([{3, 6}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 6}, {0, 4, 5}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 2, 3, 6]),
  ([{3, 6}, {2, 4, 6}, {2, 3, 5}, {1, 6}, {1, 4, 5}, {1, 3}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 5, 2, 3, 6]),
  ([{3, 6}, {2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 6}, {0, 4, 5}, {0, 3}, {0, 1, 2}], #[4, 0, 1, 5, 3, 2, 6]),
  ([{3, 6}, {2, 5, 6}, {2, 3, 4}, {1, 6}, {1, 4, 5}, {1, 3}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 5, 3, 2, 6]),
  ([{3, 6}, {2, 6}, {2, 4, 5}, {2, 3}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 5, 2, 3, 6]),
  ([{3, 6}, {2, 6}, {2, 4, 5}, {2, 3}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 5, 3, 2, 6]),
  ([{3, 6}, {3, 4, 5}, {2, 5}, {2, 4, 6}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 5}, {1, 4}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 6, 1, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5, 6}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 5}, {0, 4}, {0, 1, 2, 3}], #[6, 0, 1, 2, 4, 3, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 5}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 6, 1, 2, 4, 3, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 6}, {2, 5}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 6, 2, 3, 4, 5]),
  ([{3, 6}, {3, 4, 5}, {2, 6}, {2, 5}, {2, 4}, {1, 5, 6}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 6, 2, 4, 3, 5]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 5, 6}, {1, 4}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 2, 6, 4, 5, 3]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5}, {2, 4, 6}, {1, 6}, {1, 4, 5}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 2, 6, 3, 5, 4]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5, 6}, {2, 4}, {1, 5}, {1, 4, 6}, {0, 6}, {0, 4, 5}, {0, 1, 2, 3}], #[0, 1, 2, 6, 5, 4, 3]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 5, 6}, {2, 4}, {1, 6}, {1, 4, 5}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 2, 6, 5, 3, 4]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5}, {1, 4, 6}, {0, 5, 6}, {0, 4}, {0, 1, 2, 3}], #[0, 1, 2, 6, 3, 4, 5]),
  ([{3, 6}, {3, 5}, {3, 4}, {2, 6}, {2, 4, 5}, {1, 5, 6}, {1, 4}, {0, 5}, {0, 4, 6}, {0, 1, 2, 3}], #[0, 1, 2, 6, 4, 3, 5]),
  ([{4, 5}, {2, 4, 6}, {2, 3, 5}, {1, 5}, {1, 4}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 2, 5, 6, 3]),
  ([{4, 5}, {2, 4, 6}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 5}, {0, 4}, {0, 3, 6}, {0, 1, 2}], #[4, 0, 1, 2, 5, 6, 3]),
  ([{4, 5}, {2, 5}, {2, 4}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 2, 5, 6, 3]),
  ([{4, 5}, {2, 5}, {2, 4}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 2, 6, 5, 3]),
  ([{4, 5}, {2, 5, 6}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 5}, {0, 4}, {0, 3, 6}, {0, 1, 2}], #[4, 0, 1, 2, 6, 5, 3]),
  ([{4, 5}, {2, 5, 6}, {2, 3, 4}, {1, 5}, {1, 4}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 2, 6, 5, 3]),
  ([{4, 6}, {2, 4, 5}, {2, 3, 6}, {1, 5, 6}, {1, 3, 4}, {0, 6}, {0, 4}, {0, 3, 5}, {0, 1, 2}], #[4, 0, 1, 2, 5, 3, 6]),
  ([{4, 6}, {2, 4, 5}, {2, 3, 6}, {1, 6}, {1, 4}, {1, 3, 5}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 4, 1, 2, 5, 3, 6]),
  ([{4, 6}, {2, 5, 6}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 6}, {0, 4}, {0, 3, 5}, {0, 1, 2}], #[4, 0, 1, 2, 6, 3, 5]),
  ([{4, 6}, {2, 5, 6}, {2, 3, 4}, {1, 6}, {1, 4}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 2, 6, 3, 5]),
  ([{4, 6}, {2, 6}, {2, 4}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 5, 6}, {0, 3, 4}, {0, 1, 2}], #[0, 1, 4, 2, 5, 3, 6]),
  ([{4, 6}, {2, 6}, {2, 4}, {2, 3, 5}, {1, 5, 6}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 2, 6, 3, 5]),
  ([{5, 6}, {2, 4, 5}, {2, 3, 6}, {1, 4, 6}, {1, 3, 5}, {0, 6}, {0, 5}, {0, 3, 4}, {0, 1, 2}], #[4, 0, 1, 2, 3, 5, 6]),
  ([{5, 6}, {2, 4, 5}, {2, 3, 6}, {1, 6}, {1, 5}, {1, 3, 4}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 4, 1, 2, 3, 5, 6]),
  ([{5, 6}, {2, 4, 6}, {2, 3, 5}, {1, 4, 5}, {1, 3, 6}, {0, 6}, {0, 5}, {0, 3, 4}, {0, 1, 2}], #[4, 0, 1, 2, 3, 6, 5]),
  ([{5, 6}, {2, 4, 6}, {2, 3, 5}, {1, 6}, {1, 5}, {1, 3, 4}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 4, 1, 2, 3, 6, 5]),
  ([{5, 6}, {2, 6}, {2, 5}, {2, 3, 4}, {1, 4, 5}, {1, 3, 6}, {0, 4, 6}, {0, 3, 5}, {0, 1, 2}], #[0, 1, 4, 2, 3, 5, 6]),
  ([{5, 6}, {2, 6}, {2, 5}, {2, 3, 4}, {1, 4, 6}, {1, 3, 5}, {0, 4, 5}, {0, 3, 6}, {0, 1, 2}], #[0, 1, 4, 2, 3, 6, 5])
]

private def atCode (code : Array Row) (i : Row) : Row := code[i.val]!

private def onColumns (f : Row → Row) (cols : List Column) : List Column := cols.map (Finset.image f)

private def goodCode (entry : List Column × Array Row) : Bool :=
  decide (Function.Injective (atCode entry.2)) &&
     templates.any (fun dest => decide ((onColumns (atCode entry.2) entry.1).Perm dest))

private def codeTable : List (List Nat) :=
  table.map fun entry => entry.1.map C00EightProof_CliquePackedShared.code

private def packedCheck (d : Nat) : Bool :=
  (C00EightProof_CliquePackedShared.search d (C00EightProof_CliquePackedShared.code (root d))
    (edgeList.filter fun e => e ∉ edges (root d))).all codeTable.contains

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_two : packedCheck 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_three : packedCheck 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem tables_four : packedCheck 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem table_good : table.all goodCode = true := by decide +kernel

theorem table_complete {d : Nat} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) {cols : List Column}
    (hrow : cols ∈ sharedLayouts d) :
    ∃ e : Row ≃ Row, ∃ canon ∈ templates, (onColumns e cols).Perm canon := by
  have h : packedCheck d = true := by
    have hd : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd with rfl | rfl | rfl
    · exact tables_two
    · exact tables_three
    · exact tables_four
  have hm := List.all_eq_true.mp h _ (C00EightProof_CliquePackedShared.search_complete hrow)
  obtain ⟨⟨source, label⟩, hsource, hsame⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
  have he : source = cols := (List.map_inj_right C00EightProof_CliquePackedShared.code_injective).mp hsame
  subst source
  have hgood := List.all_eq_true.mp table_good _ hsource
  change (decide (Function.Injective (atCode label)) &&
    templates.any (fun target => decide ((onColumns (atCode label) cols).Perm target))) = true at hgood
  obtain ⟨hinj, ht⟩ := Bool.and_eq_true_iff.mp hgood
  obtain ⟨canon, hcanon, hm⟩ := List.any_eq_true.mp ht
  let e := Equiv.ofBijective (atCode label)
    ((Fintype.bijective_iff_injective_and_card (atCode label)).mpr ⟨of_decide_eq_true hinj, rfl⟩)
  exact ⟨e, canon, hcanon, of_decide_eq_true hm⟩

private theorem reindex_column {D : Circumstances} (row : Row → Large D) (e : Row ≃ Row)
    (v : V) : column (row ∘ e.symm) v = (column row v).image e := by
  ext i
  rw [mem_image]
  constructor
  · intro hi
    have hv : v ∈ ((row ∘ e.symm) i).1 := mem_column.mp hi
    exact ⟨e.symm i, mem_column.mpr hv, e.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    apply mem_column.mpr
    simpa using mem_column.mp hj

private theorem reindex_columns {D : Circumstances} (row : Row → Large D) (e : Row ≃ Row) :
    columns (row ∘ e.symm) = onColumns e (columns row) := by
  have hS : shared (row ∘ e.symm) = shared row := by
    ext v
    simp only [shared, mem_filter, mem_univ, true_and]
    rw [reindex_column, card_image_of_injective _ e.injective]
  rw [columns, hS, onColumns, columns, List.map_map]
  exact List.map_congr_left fun v _ => reindex_column row e v

theorem normalize {D : Circumstances} (row : Row → Large D) (hr : Function.Injective row)
    (hClique : ∀ i j : Row, i ≠ j → ((row i).1 ∩ (row j).1).Nonempty)
    (x : V) (hx : ∀ i, x ∉ (row i).1) (hm : 8 ≤ (Triples (Circumstances.M D)).card) :
    ∃ e : Row ≃ Row, ∃ cols ∈ templates, cols.Perm (columns (row ∘ e)) := by
  obtain ⟨e, d, h2, h4, cols, hc, hp⟩ := C00EightProof_CliqueRoot.canonical row hr hClique x hx hm
  obtain ⟨f, canon, hcanon, hf⟩ := table_complete h2 h4 hc
  refine ⟨f.symm.trans e, canon, hcanon, ?_⟩
  have he := hp.map (Finset.image f)
  have h := hf.symm.trans he
  change canon.Perm (onColumns f (columns (row ∘ e))) at h
  rw [← reindex_columns] at h
  exact h

end C00EightProof_EightCanonicalColumns
end

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00EightProof_NormalizedCertificate

private structure Block where
  vertices : Nat
  edges : Nat
  deriving DecidableEq

private def edge (a b : Nat) : Nat := 1 <<< (12 * min a b + max a b)

private def pairMasks (vs : List Nat) : List Nat :=
  vs.flatMap fun u => vs.filterMap fun v => if u < v then some (edge u v) else none

private def block (vs : List Nat) : Block where
  vertices := vs.foldl (fun s v => s ||| (1 <<< v)) 0
  edges := (pairMasks vs).foldl (· ||| ·) 0

private abbrev Raw := List (List Nat) × List (List Nat)

private def W : List Nat := List.range 5
private def W012 : List Nat := List.range 3

private def W34 : List Nat := [3, 4]
private def positivePartners : List Nat := [1, 2, 3, 4]
private def shifts : List Nat := [1, 2]

private def allPairs (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a < b then some [a, b] else none

private def triplesFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if a < b && b < c then some [a, b, c] else none

private def quadsFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => (triplesFrom xs).filterMap fun bs =>
    if a < bs.head! then some (a :: bs) else none

private def triples : List Block := [
  ⟨7, 0x4006⟩,
  ⟨11, 0x800a⟩,
  ⟨19, 0x10012⟩,
  ⟨35, 0x20022⟩,
  ⟨67, 0x40042⟩,
  ⟨131, 0x80082⟩,
  ⟨259, 0x100102⟩,
  ⟨515, 0x200202⟩,
  ⟨1027, 0x400402⟩,
  ⟨13, 0x800000c⟩,
  ⟨21, 0x10000014⟩,
  ⟨37, 0x20000024⟩,
  ⟨69, 0x40000044⟩,
  ⟨133, 0x80000084⟩,
  ⟨261, 0x100000104⟩,
  ⟨517, 0x200000204⟩,
  ⟨1029, 0x400000404⟩,
  ⟨25, 0x10000000018⟩,
  ⟨41, 0x20000000028⟩,
  ⟨73, 0x40000000048⟩,
  ⟨137, 0x80000000088⟩,
  ⟨265, 0x100000000108⟩,
  ⟨521, 0x200000000208⟩,
  ⟨1033, 0x400000000408⟩,
  ⟨49, 0x20000000000030⟩,
  ⟨81, 0x40000000000050⟩,
  ⟨145, 0x80000000000090⟩,
  ⟨273, 0x100000000000110⟩,
  ⟨529, 0x200000000000210⟩,
  ⟨1041, 0x400000000000410⟩,
  ⟨97, 0x40000000000000060⟩,
  ⟨161, 0x800000000000000a0⟩,
  ⟨289, 0x100000000000000120⟩,
  ⟨545, 0x200000000000000220⟩,
  ⟨1057, 0x400000000000000420⟩,
  ⟨193, 0x800000000000000000c0⟩,
  ⟨321, 0x100000000000000000140⟩,
  ⟨577, 0x200000000000000000240⟩,
  ⟨1089, 0x400000000000000000440⟩,
  ⟨385, 0x100000000000000000000180⟩,
  ⟨641, 0x200000000000000000000280⟩,
  ⟨1153, 0x400000000000000000000480⟩,
  ⟨769, 0x200000000000000000000000300⟩,
  ⟨1281, 0x400000000000000000000000500⟩,
  ⟨1537, 0x400000000000000000000000000600⟩,
  ⟨14, 0x800c000⟩,
  ⟨22, 0x10014000⟩,
  ⟨38, 0x20024000⟩,
  ⟨70, 0x40044000⟩,
  ⟨134, 0x80084000⟩,
  ⟨262, 0x100104000⟩,
  ⟨518, 0x200204000⟩,
  ⟨1030, 0x400404000⟩,
  ⟨26, 0x10000018000⟩,
  ⟨42, 0x20000028000⟩,
  ⟨74, 0x40000048000⟩,
  ⟨138, 0x80000088000⟩,
  ⟨266, 0x100000108000⟩,
  ⟨522, 0x200000208000⟩,
  ⟨1034, 0x400000408000⟩,
  ⟨50, 0x20000000030000⟩,
  ⟨82, 0x40000000050000⟩,
  ⟨146, 0x80000000090000⟩,
  ⟨274, 0x100000000110000⟩,
  ⟨530, 0x200000000210000⟩,
  ⟨1042, 0x400000000410000⟩,
  ⟨98, 0x40000000000060000⟩,
  ⟨162, 0x800000000000a0000⟩,
  ⟨290, 0x100000000000120000⟩,
  ⟨546, 0x200000000000220000⟩,
  ⟨1058, 0x400000000000420000⟩,
  ⟨194, 0x800000000000000c0000⟩,
  ⟨322, 0x100000000000000140000⟩,
  ⟨578, 0x200000000000000240000⟩,
  ⟨1090, 0x400000000000000440000⟩,
  ⟨386, 0x100000000000000000180000⟩,
  ⟨642, 0x200000000000000000280000⟩,
  ⟨1154, 0x400000000000000000480000⟩,
  ⟨770, 0x200000000000000000000300000⟩,
  ⟨1282, 0x400000000000000000000500000⟩,
  ⟨1538, 0x400000000000000000000000600000⟩,
  ⟨28, 0x10018000000⟩,
  ⟨44, 0x20028000000⟩,
  ⟨76, 0x40048000000⟩,
  ⟨140, 0x80088000000⟩,
  ⟨268, 0x100108000000⟩,
  ⟨524, 0x200208000000⟩,
  ⟨1036, 0x400408000000⟩,
  ⟨52, 0x20000030000000⟩,
  ⟨84, 0x40000050000000⟩,
  ⟨148, 0x80000090000000⟩,
  ⟨276, 0x100000110000000⟩,
  ⟨532, 0x200000210000000⟩,
  ⟨1044, 0x400000410000000⟩,
  ⟨100, 0x40000000060000000⟩,
  ⟨164, 0x800000000a0000000⟩,
  ⟨292, 0x100000000120000000⟩,
  ⟨548, 0x200000000220000000⟩,
  ⟨1060, 0x400000000420000000⟩,
  ⟨196, 0x800000000000c0000000⟩,
  ⟨324, 0x100000000000140000000⟩,
  ⟨580, 0x200000000000240000000⟩,
  ⟨1092, 0x400000000000440000000⟩,
  ⟨388, 0x100000000000000180000000⟩,
  ⟨644, 0x200000000000000280000000⟩,
  ⟨1156, 0x400000000000000480000000⟩,
  ⟨772, 0x200000000000000000300000000⟩,
  ⟨1284, 0x400000000000000000500000000⟩,
  ⟨1540, 0x400000000000000000000600000000⟩,
  ⟨56, 0x20030000000000⟩,
  ⟨88, 0x40050000000000⟩,
  ⟨152, 0x80090000000000⟩,
  ⟨280, 0x100110000000000⟩,
  ⟨536, 0x200210000000000⟩,
  ⟨1048, 0x400410000000000⟩,
  ⟨104, 0x40000060000000000⟩,
  ⟨168, 0x800000a0000000000⟩,
  ⟨296, 0x100000120000000000⟩,
  ⟨552, 0x200000220000000000⟩,
  ⟨1064, 0x400000420000000000⟩,
  ⟨200, 0x800000000c0000000000⟩,
  ⟨328, 0x100000000140000000000⟩,
  ⟨584, 0x200000000240000000000⟩,
  ⟨1096, 0x400000000440000000000⟩,
  ⟨392, 0x100000000000180000000000⟩,
  ⟨648, 0x200000000000280000000000⟩,
  ⟨1160, 0x400000000000480000000000⟩,
  ⟨776, 0x200000000000000300000000000⟩,
  ⟨1288, 0x400000000000000500000000000⟩,
  ⟨1544, 0x400000000000000000600000000000⟩,
  ⟨112, 0x40060000000000000⟩,
  ⟨176, 0x800a0000000000000⟩,
  ⟨304, 0x100120000000000000⟩,
  ⟨560, 0x200220000000000000⟩,
  ⟨1072, 0x400420000000000000⟩,
  ⟨208, 0x800000c0000000000000⟩,
  ⟨336, 0x100000140000000000000⟩,
  ⟨592, 0x200000240000000000000⟩,
  ⟨1104, 0x400000440000000000000⟩,
  ⟨400, 0x100000000180000000000000⟩,
  ⟨656, 0x200000000280000000000000⟩,
  ⟨1168, 0x400000000480000000000000⟩,
  ⟨784, 0x200000000000300000000000000⟩,
  ⟨1296, 0x400000000000500000000000000⟩,
  ⟨1552, 0x400000000000000600000000000000⟩,
  ⟨224, 0x800c0000000000000000⟩,
  ⟨352, 0x100140000000000000000⟩,
  ⟨608, 0x200240000000000000000⟩,
  ⟨1120, 0x400440000000000000000⟩,
  ⟨416, 0x100000180000000000000000⟩,
  ⟨672, 0x200000280000000000000000⟩,
  ⟨1184, 0x400000480000000000000000⟩,
  ⟨800, 0x200000000300000000000000000⟩,
  ⟨1312, 0x400000000500000000000000000⟩,
  ⟨1568, 0x400000000000600000000000000000⟩,
  ⟨448, 0x100180000000000000000000⟩,
  ⟨704, 0x200280000000000000000000⟩,
  ⟨1216, 0x400480000000000000000000⟩,
  ⟨832, 0x200000300000000000000000000⟩,
  ⟨1344, 0x400000500000000000000000000⟩,
  ⟨1600, 0x400000000600000000000000000000⟩,
  ⟨896, 0x200300000000000000000000000⟩,
  ⟨1408, 0x400500000000000000000000000⟩,
  ⟨1664, 0x400000600000000000000000000000⟩,
  ⟨1792, 0x400600000000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := by
  decide +kernel
private def quads : List Block := [
  ⟨15, 0x800c00e⟩,
  ⟨23, 0x10014016⟩,
  ⟨39, 0x20024026⟩,
  ⟨71, 0x40044046⟩,
  ⟨135, 0x80084086⟩,
  ⟨263, 0x100104106⟩,
  ⟨519, 0x200204206⟩,
  ⟨1031, 0x400404406⟩,
  ⟨27, 0x1000001801a⟩,
  ⟨43, 0x2000002802a⟩,
  ⟨75, 0x4000004804a⟩,
  ⟨139, 0x8000008808a⟩,
  ⟨267, 0x10000010810a⟩,
  ⟨523, 0x20000020820a⟩,
  ⟨1035, 0x40000040840a⟩,
  ⟨51, 0x20000000030032⟩,
  ⟨83, 0x40000000050052⟩,
  ⟨147, 0x80000000090092⟩,
  ⟨275, 0x100000000110112⟩,
  ⟨531, 0x200000000210212⟩,
  ⟨1043, 0x400000000410412⟩,
  ⟨99, 0x40000000000060062⟩,
  ⟨163, 0x800000000000a00a2⟩,
  ⟨291, 0x100000000000120122⟩,
  ⟨547, 0x200000000000220222⟩,
  ⟨1059, 0x400000000000420422⟩,
  ⟨195, 0x800000000000000c00c2⟩,
  ⟨323, 0x100000000000000140142⟩,
  ⟨579, 0x200000000000000240242⟩,
  ⟨1091, 0x400000000000000440442⟩,
  ⟨387, 0x100000000000000000180182⟩,
  ⟨643, 0x200000000000000000280282⟩,
  ⟨1155, 0x400000000000000000480482⟩,
  ⟨771, 0x200000000000000000000300302⟩,
  ⟨1283, 0x400000000000000000000500502⟩,
  ⟨1539, 0x400000000000000000000000600602⟩,
  ⟨29, 0x1001800001c⟩,
  ⟨45, 0x2002800002c⟩,
  ⟨77, 0x4004800004c⟩,
  ⟨141, 0x8008800008c⟩,
  ⟨269, 0x10010800010c⟩,
  ⟨525, 0x20020800020c⟩,
  ⟨1037, 0x40040800040c⟩,
  ⟨53, 0x20000030000034⟩,
  ⟨85, 0x40000050000054⟩,
  ⟨149, 0x80000090000094⟩,
  ⟨277, 0x100000110000114⟩,
  ⟨533, 0x200000210000214⟩,
  ⟨1045, 0x400000410000414⟩,
  ⟨101, 0x40000000060000064⟩,
  ⟨165, 0x800000000a00000a4⟩,
  ⟨293, 0x100000000120000124⟩,
  ⟨549, 0x200000000220000224⟩,
  ⟨1061, 0x400000000420000424⟩,
  ⟨197, 0x800000000000c00000c4⟩,
  ⟨325, 0x100000000000140000144⟩,
  ⟨581, 0x200000000000240000244⟩,
  ⟨1093, 0x400000000000440000444⟩,
  ⟨389, 0x100000000000000180000184⟩,
  ⟨645, 0x200000000000000280000284⟩,
  ⟨1157, 0x400000000000000480000484⟩,
  ⟨773, 0x200000000000000000300000304⟩,
  ⟨1285, 0x400000000000000000500000504⟩,
  ⟨1541, 0x400000000000000000000600000604⟩,
  ⟨57, 0x20030000000038⟩,
  ⟨89, 0x40050000000058⟩,
  ⟨153, 0x80090000000098⟩,
  ⟨281, 0x100110000000118⟩,
  ⟨537, 0x200210000000218⟩,
  ⟨1049, 0x400410000000418⟩,
  ⟨105, 0x40000060000000068⟩,
  ⟨169, 0x800000a00000000a8⟩,
  ⟨297, 0x100000120000000128⟩,
  ⟨553, 0x200000220000000228⟩,
  ⟨1065, 0x400000420000000428⟩,
  ⟨201, 0x800000000c00000000c8⟩,
  ⟨329, 0x100000000140000000148⟩,
  ⟨585, 0x200000000240000000248⟩,
  ⟨1097, 0x400000000440000000448⟩,
  ⟨393, 0x100000000000180000000188⟩,
  ⟨649, 0x200000000000280000000288⟩,
  ⟨1161, 0x400000000000480000000488⟩,
  ⟨777, 0x200000000000000300000000308⟩,
  ⟨1289, 0x400000000000000500000000508⟩,
  ⟨1545, 0x400000000000000000600000000608⟩,
  ⟨113, 0x40060000000000070⟩,
  ⟨177, 0x800a00000000000b0⟩,
  ⟨305, 0x100120000000000130⟩,
  ⟨561, 0x200220000000000230⟩,
  ⟨1073, 0x400420000000000430⟩,
  ⟨209, 0x800000c00000000000d0⟩,
  ⟨337, 0x100000140000000000150⟩,
  ⟨593, 0x200000240000000000250⟩,
  ⟨1105, 0x400000440000000000450⟩,
  ⟨401, 0x100000000180000000000190⟩,
  ⟨657, 0x200000000280000000000290⟩,
  ⟨1169, 0x400000000480000000000490⟩,
  ⟨785, 0x200000000000300000000000310⟩,
  ⟨1297, 0x400000000000500000000000510⟩,
  ⟨1553, 0x400000000000000600000000000610⟩,
  ⟨225, 0x800c00000000000000e0⟩,
  ⟨353, 0x100140000000000000160⟩,
  ⟨609, 0x200240000000000000260⟩,
  ⟨1121, 0x400440000000000000460⟩,
  ⟨417, 0x1000001800000000000001a0⟩,
  ⟨673, 0x2000002800000000000002a0⟩,
  ⟨1185, 0x4000004800000000000004a0⟩,
  ⟨801, 0x200000000300000000000000320⟩,
  ⟨1313, 0x400000000500000000000000520⟩,
  ⟨1569, 0x400000000000600000000000000620⟩,
  ⟨449, 0x1001800000000000000001c0⟩,
  ⟨705, 0x2002800000000000000002c0⟩,
  ⟨1217, 0x4004800000000000000004c0⟩,
  ⟨833, 0x200000300000000000000000340⟩,
  ⟨1345, 0x400000500000000000000000540⟩,
  ⟨1601, 0x400000000600000000000000000640⟩,
  ⟨897, 0x200300000000000000000000380⟩,
  ⟨1409, 0x400500000000000000000000580⟩,
  ⟨1665, 0x400000600000000000000000000680⟩,
  ⟨1793, 0x400600000000000000000000000700⟩,
  ⟨30, 0x1001801c000⟩,
  ⟨46, 0x2002802c000⟩,
  ⟨78, 0x4004804c000⟩,
  ⟨142, 0x8008808c000⟩,
  ⟨270, 0x10010810c000⟩,
  ⟨526, 0x20020820c000⟩,
  ⟨1038, 0x40040840c000⟩,
  ⟨54, 0x20000030034000⟩,
  ⟨86, 0x40000050054000⟩,
  ⟨150, 0x80000090094000⟩,
  ⟨278, 0x100000110114000⟩,
  ⟨534, 0x200000210214000⟩,
  ⟨1046, 0x400000410414000⟩,
  ⟨102, 0x40000000060064000⟩,
  ⟨166, 0x800000000a00a4000⟩,
  ⟨294, 0x100000000120124000⟩,
  ⟨550, 0x200000000220224000⟩,
  ⟨1062, 0x400000000420424000⟩,
  ⟨198, 0x800000000000c00c4000⟩,
  ⟨326, 0x100000000000140144000⟩,
  ⟨582, 0x200000000000240244000⟩,
  ⟨1094, 0x400000000000440444000⟩,
  ⟨390, 0x100000000000000180184000⟩,
  ⟨646, 0x200000000000000280284000⟩,
  ⟨1158, 0x400000000000000480484000⟩,
  ⟨774, 0x200000000000000000300304000⟩,
  ⟨1286, 0x400000000000000000500504000⟩,
  ⟨1542, 0x400000000000000000000600604000⟩,
  ⟨58, 0x20030000038000⟩,
  ⟨90, 0x40050000058000⟩,
  ⟨154, 0x80090000098000⟩,
  ⟨282, 0x100110000118000⟩,
  ⟨538, 0x200210000218000⟩,
  ⟨1050, 0x400410000418000⟩,
  ⟨106, 0x40000060000068000⟩,
  ⟨170, 0x800000a00000a8000⟩,
  ⟨298, 0x100000120000128000⟩,
  ⟨554, 0x200000220000228000⟩,
  ⟨1066, 0x400000420000428000⟩,
  ⟨202, 0x800000000c00000c8000⟩,
  ⟨330, 0x100000000140000148000⟩,
  ⟨586, 0x200000000240000248000⟩,
  ⟨1098, 0x400000000440000448000⟩,
  ⟨394, 0x100000000000180000188000⟩,
  ⟨650, 0x200000000000280000288000⟩,
  ⟨1162, 0x400000000000480000488000⟩,
  ⟨778, 0x200000000000000300000308000⟩,
  ⟨1290, 0x400000000000000500000508000⟩,
  ⟨1546, 0x400000000000000000600000608000⟩,
  ⟨114, 0x40060000000070000⟩,
  ⟨178, 0x800a00000000b0000⟩,
  ⟨306, 0x100120000000130000⟩,
  ⟨562, 0x200220000000230000⟩,
  ⟨1074, 0x400420000000430000⟩,
  ⟨210, 0x800000c00000000d0000⟩,
  ⟨338, 0x100000140000000150000⟩,
  ⟨594, 0x200000240000000250000⟩,
  ⟨1106, 0x400000440000000450000⟩,
  ⟨402, 0x100000000180000000190000⟩,
  ⟨658, 0x200000000280000000290000⟩,
  ⟨1170, 0x400000000480000000490000⟩,
  ⟨786, 0x200000000000300000000310000⟩,
  ⟨1298, 0x400000000000500000000510000⟩,
  ⟨1554, 0x400000000000000600000000610000⟩,
  ⟨226, 0x800c00000000000e0000⟩,
  ⟨354, 0x100140000000000160000⟩,
  ⟨610, 0x200240000000000260000⟩,
  ⟨1122, 0x400440000000000460000⟩,
  ⟨418, 0x1000001800000000001a0000⟩,
  ⟨674, 0x2000002800000000002a0000⟩,
  ⟨1186, 0x4000004800000000004a0000⟩,
  ⟨802, 0x200000000300000000000320000⟩,
  ⟨1314, 0x400000000500000000000520000⟩,
  ⟨1570, 0x400000000000600000000000620000⟩,
  ⟨450, 0x1001800000000000001c0000⟩,
  ⟨706, 0x2002800000000000002c0000⟩,
  ⟨1218, 0x4004800000000000004c0000⟩,
  ⟨834, 0x200000300000000000000340000⟩,
  ⟨1346, 0x400000500000000000000540000⟩,
  ⟨1602, 0x400000000600000000000000640000⟩,
  ⟨898, 0x200300000000000000000380000⟩,
  ⟨1410, 0x400500000000000000000580000⟩,
  ⟨1666, 0x400000600000000000000000680000⟩,
  ⟨1794, 0x400600000000000000000000700000⟩,
  ⟨60, 0x20030038000000⟩,
  ⟨92, 0x40050058000000⟩,
  ⟨156, 0x80090098000000⟩,
  ⟨284, 0x100110118000000⟩,
  ⟨540, 0x200210218000000⟩,
  ⟨1052, 0x400410418000000⟩,
  ⟨108, 0x40000060068000000⟩,
  ⟨172, 0x800000a00a8000000⟩,
  ⟨300, 0x100000120128000000⟩,
  ⟨556, 0x200000220228000000⟩,
  ⟨1068, 0x400000420428000000⟩,
  ⟨204, 0x800000000c00c8000000⟩,
  ⟨332, 0x100000000140148000000⟩,
  ⟨588, 0x200000000240248000000⟩,
  ⟨1100, 0x400000000440448000000⟩,
  ⟨396, 0x100000000000180188000000⟩,
  ⟨652, 0x200000000000280288000000⟩,
  ⟨1164, 0x400000000000480488000000⟩,
  ⟨780, 0x200000000000000300308000000⟩,
  ⟨1292, 0x400000000000000500508000000⟩,
  ⟨1548, 0x400000000000000000600608000000⟩,
  ⟨116, 0x40060000070000000⟩,
  ⟨180, 0x800a00000b0000000⟩,
  ⟨308, 0x100120000130000000⟩,
  ⟨564, 0x200220000230000000⟩,
  ⟨1076, 0x400420000430000000⟩,
  ⟨212, 0x800000c00000d0000000⟩,
  ⟨340, 0x100000140000150000000⟩,
  ⟨596, 0x200000240000250000000⟩,
  ⟨1108, 0x400000440000450000000⟩,
  ⟨404, 0x100000000180000190000000⟩,
  ⟨660, 0x200000000280000290000000⟩,
  ⟨1172, 0x400000000480000490000000⟩,
  ⟨788, 0x200000000000300000310000000⟩,
  ⟨1300, 0x400000000000500000510000000⟩,
  ⟨1556, 0x400000000000000600000610000000⟩,
  ⟨228, 0x800c00000000e0000000⟩,
  ⟨356, 0x100140000000160000000⟩,
  ⟨612, 0x200240000000260000000⟩,
  ⟨1124, 0x400440000000460000000⟩,
  ⟨420, 0x1000001800000001a0000000⟩,
  ⟨676, 0x2000002800000002a0000000⟩,
  ⟨1188, 0x4000004800000004a0000000⟩,
  ⟨804, 0x200000000300000000320000000⟩,
  ⟨1316, 0x400000000500000000520000000⟩,
  ⟨1572, 0x400000000000600000000620000000⟩,
  ⟨452, 0x1001800000000001c0000000⟩,
  ⟨708, 0x2002800000000002c0000000⟩,
  ⟨1220, 0x4004800000000004c0000000⟩,
  ⟨836, 0x200000300000000000340000000⟩,
  ⟨1348, 0x400000500000000000540000000⟩,
  ⟨1604, 0x400000000600000000000640000000⟩,
  ⟨900, 0x200300000000000000380000000⟩,
  ⟨1412, 0x400500000000000000580000000⟩,
  ⟨1668, 0x400000600000000000000680000000⟩,
  ⟨1796, 0x400600000000000000000700000000⟩,
  ⟨120, 0x40060070000000000⟩,
  ⟨184, 0x800a00b0000000000⟩,
  ⟨312, 0x100120130000000000⟩,
  ⟨568, 0x200220230000000000⟩,
  ⟨1080, 0x400420430000000000⟩,
  ⟨216, 0x800000c00d0000000000⟩,
  ⟨344, 0x100000140150000000000⟩,
  ⟨600, 0x200000240250000000000⟩,
  ⟨1112, 0x400000440450000000000⟩,
  ⟨408, 0x100000000180190000000000⟩,
  ⟨664, 0x200000000280290000000000⟩,
  ⟨1176, 0x400000000480490000000000⟩,
  ⟨792, 0x200000000000300310000000000⟩,
  ⟨1304, 0x400000000000500510000000000⟩,
  ⟨1560, 0x400000000000000600610000000000⟩,
  ⟨232, 0x800c00000e0000000000⟩,
  ⟨360, 0x100140000160000000000⟩,
  ⟨616, 0x200240000260000000000⟩,
  ⟨1128, 0x400440000460000000000⟩,
  ⟨424, 0x1000001800001a0000000000⟩,
  ⟨680, 0x2000002800002a0000000000⟩,
  ⟨1192, 0x4000004800004a0000000000⟩,
  ⟨808, 0x200000000300000320000000000⟩,
  ⟨1320, 0x400000000500000520000000000⟩,
  ⟨1576, 0x400000000000600000620000000000⟩,
  ⟨456, 0x1001800000001c0000000000⟩,
  ⟨712, 0x2002800000002c0000000000⟩,
  ⟨1224, 0x4004800000004c0000000000⟩,
  ⟨840, 0x200000300000000340000000000⟩,
  ⟨1352, 0x400000500000000540000000000⟩,
  ⟨1608, 0x400000000600000000640000000000⟩,
  ⟨904, 0x200300000000000380000000000⟩,
  ⟨1416, 0x400500000000000580000000000⟩,
  ⟨1672, 0x400000600000000000680000000000⟩,
  ⟨1800, 0x400600000000000000700000000000⟩,
  ⟨240, 0x800c00e0000000000000⟩,
  ⟨368, 0x100140160000000000000⟩,
  ⟨624, 0x200240260000000000000⟩,
  ⟨1136, 0x400440460000000000000⟩,
  ⟨432, 0x1000001801a0000000000000⟩,
  ⟨688, 0x2000002802a0000000000000⟩,
  ⟨1200, 0x4000004804a0000000000000⟩,
  ⟨816, 0x200000000300320000000000000⟩,
  ⟨1328, 0x400000000500520000000000000⟩,
  ⟨1584, 0x400000000000600620000000000000⟩,
  ⟨464, 0x1001800001c0000000000000⟩,
  ⟨720, 0x2002800002c0000000000000⟩,
  ⟨1232, 0x4004800004c0000000000000⟩,
  ⟨848, 0x200000300000340000000000000⟩,
  ⟨1360, 0x400000500000540000000000000⟩,
  ⟨1616, 0x400000000600000640000000000000⟩,
  ⟨912, 0x200300000000380000000000000⟩,
  ⟨1424, 0x400500000000580000000000000⟩,
  ⟨1680, 0x400000600000000680000000000000⟩,
  ⟨1808, 0x400600000000000700000000000000⟩,
  ⟨480, 0x1001801c0000000000000000⟩,
  ⟨736, 0x2002802c0000000000000000⟩,
  ⟨1248, 0x4004804c0000000000000000⟩,
  ⟨864, 0x200000300340000000000000000⟩,
  ⟨1376, 0x400000500540000000000000000⟩,
  ⟨1632, 0x400000000600640000000000000000⟩,
  ⟨928, 0x200300000380000000000000000⟩,
  ⟨1440, 0x400500000580000000000000000⟩,
  ⟨1696, 0x400000600000680000000000000000⟩,
  ⟨1824, 0x400600000000700000000000000000⟩,
  ⟨960, 0x200300380000000000000000000⟩,
  ⟨1472, 0x400500580000000000000000000⟩,
  ⟨1728, 0x400000600680000000000000000000⟩,
  ⟨1856, 0x400600000700000000000000000000⟩,
  ⟨1920, 0x400600700000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := by
  decide +kernel

private def permutations3 {α : Type} : List α → List (List α)
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | _ => []

private def associate (slots : List (List Nat)) (shift : Nat) : List (List Nat) :=
  slots.zipIdx.map fun (ws, j) => ws ++ [5 + j, 8 + (j + shift) % 3]

private def Tx : List Nat := [3, 4, 11]
private def xEdges : List (List Nat) := (List.range 3 ++ List.range' 5 6).map fun v => [v, 11]

private def rawW012 : List Raw :=
  positivePartners.flatMap fun u =>
    (positivePartners.erase u).flatMap fun v =>
      shifts.flatMap fun shift =>
        (permutations3 ((positivePartners.erase v).map List.singleton)).map fun vs =>
          (associate ((positivePartners.erase u).map List.singleton) 0 ++
            associate vs shift ++ [[0, 5, 6, 7], [8, 9, 10], Tx], [[0, u], [0, v]])

private def rootPairs (u : Option Nat) : List (List Nat) :=
  match u with
  | none => []
  | some u => [[u, 3]]

private def slotsAt34 (u : Option Nat) : List (List Nat) :=
  (match u with
   | none => W012
   | some u => (W012.erase u) ++ [4]).map List.singleton

private def W34Partners : List (Option Nat) := none :: W012.map some

private def rawW34 : List Raw :=
  W34Partners.flatMap fun u =>
    W34Partners.flatMap fun v =>
      if u.isSome && u == v then []
      else shifts.flatMap fun shift =>
        (permutations3 (slotsAt34 v)).flatMap fun vs =>
          W012.map fun j =>
            (associate (slotsAt34 u) 0 ++ associate vs shift ++
              [[3, 5, 6, 7], [8, 9, 10], Tx],
             rootPairs u ++ rootPairs v ++ [[j, 4], W012.erase j])

private abbrev SlotChoice := List (List Nat) × List (List Nat)

private def ordinarySlots : List SlotChoice :=
  ((W012.map List.singleton), []) ::
    ((allPairs W).filter (· != W34)).map fun p =>
      ((W.filter (· ∉ p)).map List.singleton, [p])

private def quadSlots : List SlotChoice :=
  W34.flatMap fun r =>
    let points := W012 ++ [r]
    (allPairs points).map fun pair =>
      let groups := pair :: (points.filter (· ∉ pair)).map List.singleton
      (groups.mergeSort (fun a b => a.head! ≤ b.head!), [])

private def rawOutside (quadInO : Bool) : List Raw :=
  (if quadInO then ordinarySlots else quadSlots).flatMap fun (a, ea) =>
    ordinarySlots.flatMap fun (b, eb) =>
      shifts.flatMap fun shift =>
        (permutations3 b).flatMap fun vs =>
          W34.flatMap fun r =>
            W012.map fun u =>
              (associate a 0 ++ associate vs shift ++ [[5, 6, 7], [8, 9, 10], Tx],
                ea ++ eb ++ [[u, r], W012.erase u])

private def unionEdges (bs : List Block) : Option Nat :=
  bs.foldlM (fun acc b => if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) 0

private structure State where
  fixed : Array Nat
  forbidden : Nat
  quadInO : Bool
  deriving DecidableEq

private def mkState (quadInO : Bool) (r : Raw) : Option State :=
  let blocks := r.1.map block
  (unionEdges (blocks ++ (r.2 ++ xEdges).map block)).map fun pairs =>
    ⟨(blocks.map (·.vertices)).toArray, pairs, quadInO⟩

private def states : List State :=
  rawW012.filterMap (mkState false) ++ rawW34.filterMap (mkState false) ++
    (rawOutside false).filterMap (mkState false) ++ (rawOutside true).filterMap (mkState true)

private def disjoint (a b : Nat) : Bool := a &&& b == 0


private inductive Mode where
  | quadW012
  | quadW34
  | quadF3
  | quadO

private def Mode.raw : Mode → List Raw
  | .quadW012 => rawW012
  | .quadW34 => rawW34
  | .quadF3 => rawOutside false
  | .quadO => rawOutside true

private def Mode.quadInO : Mode → Bool
  | .quadO => true
  | _ => false

private theorem generated_state {mode : Mode} {raw : Raw} {state : State}
    (hr : raw ∈ mode.raw) (hstate : mkState mode.quadInO raw = some state) :
    state ∈ states := by
  have h := List.mem_filterMap.mpr ⟨raw, hr, hstate⟩
  cases mode <;> simp [states, Mode.raw, Mode.quadInO] at h ⊢ <;> grind

private theorem mergeEdgeMasks_exists (bs : List Block) (acc : Nat)
    (hdisj : bs.Pairwise fun a b => a.edges &&& b.edges = 0)
    (ha : ∀ b ∈ bs, acc &&& b.edges = 0) :
    ∃ k, bs.foldlM (m := Option) (fun acc b =>
      if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc = some k := by
  induction bs generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a tail ih =>
    have hta := (List.pairwise_cons.mp hdisj).1
    have htail := (List.pairwise_cons.mp hdisj).2
    have hacc : ∀ b ∈ tail, (acc ||| a.edges) &&& b.edges = 0 := by
      intro b hb
      rw [Nat.and_or_distrib_right, ha b (by simp [hb]), hta b hb]
      rfl
    obtain ⟨k, hk⟩ := ih (acc ||| a.edges) htail hacc
    refine ⟨k, ?_⟩
    simpa [List.foldlM_cons, ha a (by simp)] using hk

private theorem fold_or_test (xs : List Nat) (acc i : Nat) :
    (xs.foldl (· ||| ·) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ n ∈ xs, n.testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tail ih =>
    simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    grind

private theorem edge_test (vs : List Nat) (i : Nat) :
    (block vs).edges.testBit i = true ↔
      ∃ u ∈ vs, ∃ v ∈ vs, u < v ∧ 12 * u + v = i := by
  change ((pairMasks vs).foldl (· ||| ·) 0).testBit i = true ↔ _
  rw [fold_or_test]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, pairMasks, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨n, ⟨u, hu, v, hv, he⟩, ht⟩
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      simp [edge, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h),
        Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
      exact ⟨u, hu, v, hv, h, ht⟩
    · contradiction
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨edge u v, ⟨u, hu, v, hv, by simp [huv]⟩, ?_⟩
    simp [edge, Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv),
      Nat.one_shiftLeft]

private theorem linear_masks {a b : List Nat}
    (ha : ∀ v ∈ a, v < 12) (hb : ∀ v ∈ b, v < 12)
    (hlinear : ∀ u ∈ a, ∀ v ∈ a, u ∈ b → v ∈ b → u = v) :
    (block a).edges &&& (block b).edges = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hh : ((block a).edges.testBit i && (block b).edges.testBit i) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨ha', hb'⟩ := hh
    obtain ⟨u, hu, v, hv, huv, he⟩ := (edge_test a i).mp ha'
    obtain ⟨w, hw, z, hz, _, hz'⟩ := (edge_test b i).mp hb'
    have hv12 := ha v hv
    have hz12 := hb z hz
    have hu' : u = w := by omega
    have hv' : v = z := by omega
    have hEq := hlinear u hu v hv (hu'.symm ▸ hw) (hv'.symm ▸ hz)
    omega
  · exact Bool.eq_false_iff.mpr hh

private theorem fold_vertices_test (vs : List Nat) (acc n : Nat) :
    (vs.foldl (fun s v => s ||| (1 <<< v)) acc).testBit n =
      (acc.testBit n || vs.contains n) := by
  induction vs generalizing acc with
  | nil => simp
  | cons v tail ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, List.contains_cons]
    by_cases hv : v = n
    · subst v
      simp
    · have hn : n ≠ v := fun he => hv he.symm
      rw [Nat.testBit_two_pow_of_ne hv]
      have hbeq : (n == v) = false := by simp [hn]
      rw [hbeq, Bool.or_false, Bool.false_or]

private theorem block_disjoint_sound {a b : List Nat}
    (h : ((block a).vertices &&& (block b).vertices) = 0) :
    ∀ v ∈ a, v ∉ b := by
  intro v ha hb
  have ha' : (block a).vertices.testBit v = true := by
    simp [block, fold_vertices_test, ha]
  have hb' : (block b).vertices.testBit v = true := by
    simp [block, fold_vertices_test, hb]
  have hh := congrArg (fun z : Nat => z.testBit v) h
  simp [Nat.testBit_and, ha', hb'] at hh

private def eligible (state : State) (bs : List Block) : List Block :=
  bs.filter fun b => disjoint state.forbidden b.edges

private def ordinaryAt (bs : List Block) (v : Nat) : List Block :=
  bs.filter fun b => disjoint b.vertices (1 <<< v)

private def extraClass (bs : List Block) : List Block :=
  bs.filter fun b =>
    let w := b.vertices &&& 7
    disjoint b.vertices 24 && w != 0 && w != 7

private def colorings : List (Array Nat) := [
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 4, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 2, 0, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 4, 5, 3],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 2, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 3, 5, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 3, 5, 2, 4],
  #[0, 0, 0, 1, 1, 1, 2, 3, 4, 2, 5, 3, 4],
  #[0, 1, 1, 2, 2, 2, 3, 3, 2, 0, 4, 4, 5],
  #[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 4, 2]
]

private def required (color : Array Nat) : List (Nat × Nat) :=
  (List.range 13).flatMap fun a => (List.range 13).filterMap fun b =>
    if a < b && color[a]! == color[b]! then some (a, b) else none

private def requirements : List (List (Nat × Nat)) := [
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (11, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 10)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (8, 12), (9, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (10, 11)],
  [(0, 1), (0, 2), (0, 8), (1, 2), (1, 8), (2, 8), (3, 4), (3, 5), (4, 5), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (9, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 10), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 10), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 11), (7, 9), (8, 12)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 9), (7, 11), (8, 12)],
  [(0, 9), (1, 2), (3, 4), (3, 5), (3, 8), (4, 5), (4, 8), (5, 8), (6, 7), (10, 11)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 12), (7, 8), (7, 9), (8, 9), (10, 11)]
]

set_option maxRecDepth 4096 in
private theorem requirements_eq : requirements = colorings.map required := by
  decide +kernel

private def fitPairs (vs : Array Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all fun (i, j) => disjoint vs[i]! vs[j]!

private theorem colorsRange : colorings.all (fun c =>
    (List.range 13).all (fun i => decide ((c)[i]! < 6))) = true := by decide +kernel

private def paint (c : Array Nat) (hc : c ∈ colorings) (i : Fin 13) : Fin 6 :=
  ⟨(c)[i.val]!, of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp colorsRange c hc) i.val
      (List.mem_range.mpr i.isLt))⟩

private theorem required_mem {c : Array Nat} {a b : Fin 13}
    (hab : a < b) (hc : (c)[a.val]! = (c)[b.val]!) :
    (a.val, b.val) ∈ required c := by
  apply List.mem_flatMap.mpr
  refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
  have hab' : (a.val : Nat) < b.val := hab
  simp [hab', hc]

theorem paint_sound {vs c : Array Nat} (hc : c ∈ colorings)
    (h : fitPairs vs (required c) = true) (a b : Fin 13) (hne : a ≠ b)
    (heq : paint c hc a = paint c hc b) : vs[a.val]! &&& vs[b.val]! = 0 := by
  have hEq : (c)[a.val]! = (c)[b.val]! := congrArg Fin.val heq
  have hn : a.val ≠ b.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hn with hab | hba
  · exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hab hEq))
  · rw [Nat.and_comm]
    exact beq_iff_eq.mp
      (List.all_eq_true.mp h _ (required_mem hba hEq.symm))

private def checkState (state : State) : Bool :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.all fun a =>
    os1.all fun b => !disjoint a.edges b.edges ||
      let ab := a.edges ||| b.edges
      os2.all fun c => !disjoint ab c.edges ||
        let abc := ab ||| c.edges
        extra.all fun d => !disjoint abc d.edges ||
          requirements.any (fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
            c.vertices).push d.vertices))

private theorem checkState_sound {state : State} {a b c d : Block}
    (h : checkState state = true)
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ∃ color ∈ colorings, fitPairs ((((state.fixed.push a.vertices).push b.vertices).push
      c.vertices).push d.vertices) (required color) = true := by
  unfold checkState at h
  have ha' := List.all_eq_true.mp h a ha
  have hb' := List.all_eq_true.mp ha' b hb
  rw [hab, Bool.not_true, Bool.false_or] at hb'
  have hc' := List.all_eq_true.mp hb' c hc
  rw [habc, Bool.not_true, Bool.false_or] at hc'
  have hd' := List.all_eq_true.mp hc' d hd
  rw [habcd, Bool.not_true, Bool.false_or] at hd'
  obtain ⟨p, hp, hfit⟩ := List.any_eq_true.mp hd'
  rw [requirements_eq] at hp
  obtain ⟨color, hcolor, rfl⟩ := List.mem_map.mp hp
  exact ⟨color, hcolor, hfit⟩

private def checkWindow (start count : Nat) : Bool :=
  ((states.drop start).take count).all checkState

private def unpack (word : Nat) : State :=
  { fixed := ((List.range 9).map (fun j => (word >>> (1 + 12 * j)) &&& 4095)).toArray
    forbidden := word >>> 109
    quadInO := word % 2 == 1 }

private def packState (state : State) : Nat :=
  state.fixed.toList.zipIdx.foldl (fun t (vertices, j) => t ||| (vertices <<< (1 + 12 * j)))
    ((state.forbidden <<< 109) ||| (if state.quadInO then 1 else 0))

private def packedStates : Array Nat := #[
  0x1001801c01a01d01781301d61481ac11e9030e001c2320884450910488244,
  0x1001801c01a01d01781441921781ac11f1030e001c2308884460910488244,
  0x1001801c01a01d01781881d617812411e5030e001c23088a0450910488244,
  0x1001801c01a01d01781901461781ac11f1030e001c2308884450920488244,
  0x1001801c01a01d017819017a1441ac11e9030e001c2310884448920490244,
  0x1001801c01a01d017819017a1ac14411e5030e001c2310888444920490248,
  0x1001801c01a01d01781d41321481ac11d9030e001c2310884460920488244,
  0x1001801c01a01d01781d414a1301ac11d9030e001c2308884460920490244,
  0x1001801c01a01d01781d414a1ac13011d5030e001c2304888460920490248,
  0x1001801c01a01d01781d417a12418811cd030e001c2310884460920490248,
  0x1001801c01a01d01781d417a18812411cd030e001c2310888460920490244,
  0x1001801c01a01d01781d418a17812411d5030e001c2308890460920488244,
  0x1001801c01c01701b81281921cc17411f1030e001c25042a0848910488244,
  0x1001801c01c01701b81501ba1cc12411e5030e001c2520290848910488244,
  0x1001801c01c01701b81841ba14817411e9030e001c2504290860910488244,
  0x1001801c01c01701b819012a1cc17411f1030e001c2504290848920488244,
  0x1001801c01c01701b81901ce12817411e9030e001c2504288850920490244,
  0x1001801c01c01701b81901ce17412811e5030e001c2508284850920490248,
  0x1001801c01c01701b81b814a17418411d5030e001c25082a0844920490248,
  0x1001801c01c01701b81b814a18417411d9030e001c25042a0848920490244,
  0x1001801c01c01701b81b81521cc12411d5030e001c25102a0848920488244,
  0x1001801c01c01701b81b818614817411d9030e001c25042a0850920488244,
  0x1001801c01c01701b81b81ce12415011cd030e001c25042a0850920490248,
  0x1001801c01c01701b81b81ce15012411cd030e001c25082a0850920490244
]

private def checkPackedWindow (start count : Nat) : Bool :=
  (List.range' start count).all fun i => checkState (unpack packedStates[i]!)


private def witnessWords : Array (Nat × Nat) := #[
  (164, 0x11111111111111111111111111111122221111114222111111422211111122342234223400003001001004004001001000002020200000000002300000100023000003000000010000000030003000300000),
  (132, 0x130010111100202111310000300101002020000200002000003000100000000010000000000000030000010000000000004000000001010000303000030000300004),
  (210, 0x2002010000100101010000202021020020020010101000101010110020000244220010010100001004002010000100400201000010010001010100010000300300300000404040301030000020000030000001003000000300010000000000000000040000000000),
  (132, 0x100022111000113111000220001100002000021300003000000000000100030000000100000000303000010100003000030000400000100000300000000000040000),
  (164, 0x11111111111111111111111111111122221111114222111111422211111122342234223400003001001004004001001000002020200000000002300000100023000003000000010000000030003000300000),
  (164, 0x2001000010111011100020202020200111011100024422010010000104001000010400100001011101110004040400100000300000030030000020000030000003000000300010000000000000000000000),
  (164, 0x11111111111111111111111111111122221111112234223422341111422211111142221100001003001001004004000000102000002020000000000010003000300030000000000100023000230000030000),
  (210, 0x111111111111111111111100111111111220022211110011122003342200334220033400000220111143002221111114300222110000000100023000110000100100024000240000000000000300010100303003030030300004000000100023000230000020030000),
  (210, 0x1010100002020200200201000011020010101000200200101101010020000222440010010100001001000101010001000030030030000040404004002010000100400201000010301030000000000010000000004000000000000000000020300000010030000003),
  (200, 0x1110111011100000111000003440222000000000222000001110111000001110222034400000111000003440000011101110000011100000000000003440000000000000333000000030000000003000003000001000000000300000300000000000300),
  (200, 0x1110000011101110111034402220000011101110000022203440000011101110000000002220000000000000344000001110000000000000333000000000111000003440000011100030000000003000000030000000000000300000300000100000300),
  (210, 0x1010100002020200200201000011020010101000200200101101010020000222440010010100001001000101010001000030030030000040404004002010000100400201000010301030000000000010000000004000000000000000000020300000010030000003),
  (132, 0x100022111000113111000220001100002000021300003000000000000100030000000100000000303000010100003000030000400000100000300000000000040000),
  (164, 0x2001000010111011100020202020200111011100024422010010000104001000010400100001011101110004040400100000300000030030000020000030000003000000300010000000000000000000000),
  (210, 0x111111001111111111111111111111111220022211111143002221111114300222111100111220033422003342200334000002200000002300001000110002400024000010010000000000002300000100023000002003000000101000030003030030300303000040),
  (132, 0x130010111100202111310000300101002020000200002000003000100000000010000000000000030000010000000000004000000001010000303000030000300004),
  (210, 0x111111001111111111111111111111111220022211111143002221111114300222111100111220033422003342200334000002200000002300001000110002400024000010010000000000002300000100023000002003000000101000030003030030300303000040),
  (210, 0x2002010000100101010000202021020020020010101000101010110020000244220010010100001004002010000100400201000010010001010100010000300300300000404040301030000020000030000001003000000300010000000000000000040000000000),
  (164, 0x1110111000202020200100001020111020011100022244010010000101110111000404040400100001040010000100000010300000030030000000000010000000000000000000000020300000030000003),
  (164, 0x11111111111111111111111111111122221111112234223422341111422211111142221100001003001001004004000000102000002020000000000010003000300030000000000100023000230000030000),
  (164, 0x1110111000202020200100001020111020011100022244010010000101110111000404040400100001040010000100000010300000030030000000000010000000000000000000000020300000030000003),
  (210, 0x111111111111111111111100111111111220022211110011122003342200334220033400000220111143002221111114300222110000000100023000110000100100024000240000000000000300010100303003030030300004000000100023000230000020030000),
  (200, 0x1110000011101110111034402220000011101110000022203440000011101110000000002220000000000000344000001110000000000000333000000000111000003440000011100030000000003000000030000000000000300000300000100000300),
  (200, 0x1110111011100000111000003440222000000000222000001110111000001110222034400000111000003440000011101110000011100000000000003440000000000000333000000030000000003000003000001000000000300000300000000000300)
]

private def admissible (state : State) : List (Array Nat) :=
  let ts := eligible state triples
  let os0 := ordinaryAt (if state.quadInO then eligible state quads else ts) 0
  let os1 := ordinaryAt ts 1
  let os2 := ordinaryAt ts 2
  let extra := extraClass ts
  os0.flatMap fun a => os1.flatMap fun b =>
    if disjoint a.edges b.edges then
      let ab := a.edges ||| b.edges
      os2.flatMap fun c =>
        if disjoint ab c.edges then
          let abc := ab ||| c.edges
          extra.filterMap fun d =>
            if disjoint abc d.edges then
              some ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices)
            else none
        else []
    else []

private def checkSuffixes : List (Array Nat) → Nat → Nat → Bool
  | [], n, _ => n == 0
  | x :: xs, n + 1, word =>
    match requirements[word &&& 15]? with
    | some req => fitPairs x req && checkSuffixes xs n (word >>> 4)
    | none => false
  | _ :: _, 0, _ => false

private def checkWord (i : Nat) : Bool :=
  let forms := admissible (unpack packedStates[i]!)
  let (count, word) := witnessWords[i]!
  checkSuffixes forms count word


private theorem admissible_mem {state : State} {a b c d : Block}
    (ha : a ∈ ordinaryAt (if state.quadInO then eligible state quads else eligible state triples) 0)
    (hb : b ∈ ordinaryAt (eligible state triples) 1)
    (hc : c ∈ ordinaryAt (eligible state triples) 2)
    (hd : d ∈ extraClass (eligible state triples))
    (hab : disjoint a.edges b.edges = true)
    (habc : disjoint (a.edges ||| b.edges) c.edges = true)
    (habcd : disjoint ((a.edges ||| b.edges) ||| c.edges) d.edges = true) :
    ((((state.fixed.push a.vertices).push b.vertices).push c.vertices).push d.vertices) ∈
      admissible state := by
  unfold admissible
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, hb, ?_⟩
  simp only [hab, if_true]
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, ?_⟩
  simp only [habc, if_true]
  exact List.mem_filterMap.mpr ⟨d, hd, by simp [habcd]⟩

private theorem checked_suffix_color {forms : List (Array Nat)} {xs : Array Nat}
    {count word : Nat} (h : checkSuffixes forms count word = true) (hm : xs ∈ forms) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  induction forms generalizing count word with
  | nil => simp at hm
  | cons x tail ih =>
    cases count with
    | zero => simp [checkSuffixes] at h
    | succ n =>
      simp only [checkSuffixes] at h
      cases he : requirements[word &&& 15]? with
      | none => simp [he] at h
      | some q =>
        rw [he, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hm with rfl | ht
        · have hqm : q ∈ requirements := List.mem_iff_getElem?.mpr ⟨_, he⟩
          rw [requirements_eq] at hqm
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqm
          exact ⟨c, hc, h.1⟩
        · exact ih h.2 ht

private theorem checked_word_color {i : Nat} {xs : Array Nat}
    (h : checkWord i = true) (hm : xs ∈ admissible (unpack packedStates[i]!)) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_suffix_color h hm

private def checkWordWindow (start count : Nat) : Bool :=
  (List.range' start count).all checkWord

private theorem appendWindows {start a b : Nat}
    (ha : checkWordWindow start a = true) (hb : checkWordWindow (start + a) b = true) :
    checkWordWindow start (a + b) = true := by
  unfold checkWordWindow at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

private theorem word_for_index {start count j : Nat}
    (h : checkWordWindow start count = true)
    (hj : j ∈ List.range' start count) : checkWord j = true :=
  List.all_eq_true.mp h j hj

/- The quad has three points in Y and its fourth point in W012. -/

private def w012StateIndices : List Nat := List.range' 0 24

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part1 : checkWordWindow 0 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part2 : checkWordWindow 8 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkW012Part3 : checkWordWindow 16 8 = true := by decide +kernel

private theorem checkedW012First : checkWordWindow 0 16 = true :=
  appendWindows (start := 0) (a := 8) (b := 8) checkW012Part1 checkW012Part2

theorem checkedW012 : w012StateIndices.all checkWord = true := by
  change checkWordWindow 0 24 = true
  exact appendWindows (start := 0) (a := 16) (b := 8) checkedW012First checkW012Part3

theorem checked_w012_color {i : Nat} {xs : Array Nat}
    (hi : i ∈ w012StateIndices)
    (hm : xs ∈ admissible (unpack packedStates[i]!)) :
    ∃ c ∈ colorings, fitPairs xs (required c) = true :=
  checked_word_color (List.all_eq_true.mp checkedW012 i hi) hm


private def w012Generated : List State := rawW012.filterMap (mkState false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_table_complete :
    w012Generated.all (fun state => packedStates.toList.contains (packState state)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem w012_roundtrip :
    w012Generated.all (fun state => decide (unpack (packState state) = state)) = true := by
  decide +kernel

theorem normalized_w012_color {raw : Raw} {state : State} {xs : Array Nat}
    (hraw : raw ∈ rawW012) (hstate : mkState false raw = some state)
    (hm : xs ∈ admissible state) : ∃ c ∈ colorings, fitPairs xs (required c) = true := by
  have hs : state ∈ w012Generated := List.mem_filterMap.mpr ⟨raw, hraw, hstate⟩
  have hw : packState state ∈ packedStates.toList :=
    List.contains_iff_mem.mp (List.all_eq_true.mp w012_table_complete state hs)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
  have hie : i < packedStates.size := by simpa using hi
  have hi24 : i ∈ w012StateIndices := List.mem_range'.mpr ⟨i, hie, by simp⟩
  have hpack : packedStates[i]! = packState state := by simpa [hie] using he
  have hr : unpack (packState state) = state :=
    of_decide_eq_true (List.all_eq_true.mp w012_roundtrip state hs)
  exact checked_w012_color hi24 (by simpa [hpack, hr] using hm)

end C00EightProof_NormalizedCertificate
end

section
/- Check the possible pair graphs of an eight-block core with four quads.
The frame budget leaves exactly one additional large block, a triple. -/

open Finset C00EightProof_CliqueColumns C00EightProof_NormalizedCertificate
open C00EightProof_NormalizedCertificate (block triples allPairs disjoint unionEdges)

namespace C00EightProof_EightQuadFourCheck

private def rowsFromColumns (cols : List Column) : List (List Nat) :=
  (List.finRange 7).map fun i =>
    cols.zipIdx.filterMap fun (c, j) => if i ∈ c then some j else none

private def withPrivatePoints : List (List Nat) → Nat → Nat → List (List (List Nat))
  | [], _, 0 => [[]]
  | [], _, _ + 1 => []
  | r :: rs, next, q =>
    [3, 4].flatMap fun size =>
      let used := size - r.length
      let cost := size - 3
      if r.length ≤ size && next + used ≤ 11 && cost ≤ q then
        (withPrivatePoints rs (next + used) (q - cost)).map ((r ++ List.range' next used) :: ·)
      else []

private def normalizedCoreRows (cols : List Column) : List (List (List Nat)) :=
  withPrivatePoints (rowsFromColumns cols) cols.length 4

private def pairs : List (Nat × Nat) :=
  (List.range 12).flatMap fun a =>
    (List.range' (a + 1) (11 - a)).map fun b => (a, b)

private def edgeMask (e : Nat × Nat) : Nat := 1 <<< (12 * e.1 + e.2)

private def incident (v : Nat) (e : Nat × Nat) : Bool := e.1 == v || e.2 == v

private def pairDegree (ps : List (Nat × Nat)) (v : Nat) : Nat :=
  (ps.filter (incident v)).length

private def blockDegree (bs : List Block) (v : Nat) : Nat :=
  (bs.filter fun b => (b.vertices &&& (1 <<< v)) != 0).length

private def prunePairs (bs : List Block) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, ps => ps
  | n + 1, ps =>
    let degrees := (List.range 12).map (fun v => pairDegree ps v + blockDegree bs v) |>.toArray
    let retained := ps.filter fun (u, v) => 14 ≤ degrees[u]! + degrees[v]!
    if retained.length = ps.length then ps else prunePairs bs n retained

private def hasNeighbor (ps : List (Nat × Nat)) (u v : Nat) : Bool :=
  (min u v, max u v) ∈ ps

private def twoHighNeighbors (tx : Block) (ps : List (Nat × Nat)) : Bool :=
  (List.range 11).any fun y =>
    disjoint tx.vertices (1 <<< y) &&
      2 ≤ ((List.range 11).filter fun u => hasNeighbor ps y u && 5 ≤ pairDegree ps u).length

private def enoughConflict (core : List Block) (ps : List (Nat × Nat)) : Bool :=
  core.all fun b =>
    12 ≤ (((List.range 12).filter fun v => (b.vertices &&& (1 <<< v)) != 0).map
      (fun v => pairDegree ps v + blockDegree core v - 1)).sum

private def checkExtra (core : List Block) (tx : Block) (used : Nat) (extra : Block) : Bool :=
  if disjoint used extra.edges && disjoint extra.vertices (1 <<< 11) &&
      (core.foldl (fun acc b => acc ||| b.vertices) extra.vertices) == 4095 then
    let ps := pairs.filter fun e => disjoint (edgeMask e) (used ||| extra.edges)
    let remaining := prunePairs core 66 ps
    pairDegree remaining 11 == 9 && enoughConflict core remaining && twoHighNeighbors tx remaining
  else false

private def checkTx (rows : List Block) (p : List Nat) : Bool :=
  let tx := block (p ++ [11])
  let core := tx :: rows
  if rows.any (fun t => disjoint tx.vertices t.vertices) then
    match unionEdges core with
    | none => false
    | some used => triples.any (checkExtra core tx used)
  else false

private def possible (cols : List Column) : Bool :=
  (normalizedCoreRows cols).any fun rows =>
    (allPairs (List.range 11)).any (checkTx (rows.map block))

end C00EightProof_EightQuadFourCheck
end

section
/- Check an encoded pair assignment and its remaining degree potential. -/

open Finset C00EightProof_NormalizedCertificate
open C00EightProof_EightQuadFourCheck (pairs pairDegree)
open C00EightProof_NormalizedCertificate (disjoint)

namespace C00EightProof_EightPotentialKernel

private abbrev Edge := Nat × Nat
private abbrev Entry := Edge × Nat

private structure Case where
  rowMasks : Array Nat
  graph : List Edge
  distinguished : Nat

private def edgeIndex (e : Edge) : Nat :=
  e.1 * (23 - e.1) / 2 + (e.2 - e.1 - 1)

private def key (c : Case) : Nat :=
  let edgeWord := c.graph.foldl (fun acc e => acc ||| (1 <<< edgeIndex e)) 0
  let rowWord := c.rowMasks.toList.zipIdx.foldl (fun acc (r, i) => acc ||| (r <<< (12 * i))) 0
  (edgeWord <<< 99) ||| (rowWord <<< 3) ||| c.distinguished

private def assignment (c : Case) (word : Nat) : List Entry :=
  c.graph.filterMap fun e =>
    let color := (word >>> (3 * edgeIndex e)) &&& 7
    if color < 7 then some (e, color) else none

private def vertices (edge : Edge) : Nat := (1 <<< edge.1) ||| (1 <<< edge.2)

private def allowed (c : Case) (p : Entry) : Bool :=
  let avoid := c.rowMasks[p.2]! ||| (if p.2 == c.distinguished then c.rowMasks[7]! else 0)
  disjoint (vertices p.1) avoid

private def compatible (p q : Entry) : Prop :=
  p.1 ≠ q.1 ∧ (p.2 = q.2 → disjoint (vertices p.1) (vertices q.1) = true)

private instance (p q : Entry) : Decidable (compatible p q) :=
  inferInstanceAs (Decidable (p.1 ≠ q.1 ∧ (p.2 = q.2 → disjoint (vertices p.1) (vertices q.1) = true)))

private def residual (c : Case) (a : List Entry) : List Edge :=
  c.graph.filter fun e => e ∉ a.map Prod.fst

private def potential (ps : List Edge) : Nat :=
  ((List.range 12).map fun v => let d := pairDegree ps v; d * d).sum

private def check (c : Case) (word : Nat) : Bool :=
  let a := assignment c word
  a.all (allowed c) && decide (a.Pairwise compatible) && decide (potential (residual c a) < 90)

private structure Witness (c : Case) where
  assignment : List Entry
  edges : ∀ p ∈ assignment, p.1 ∈ c.graph
  colors : ∀ p ∈ assignment, p.2 < 7
  allowed : ∀ p ∈ assignment, allowed c p = true
  different : assignment.Pairwise compatible
  bound : potential (residual c assignment) < 90

theorem prove_witness {c : Case} {word : Nat} (h : check c word = true) : Nonempty (Witness c) := by
  let a := assignment c word
  change ((a.all (allowed c) && decide (a.Pairwise compatible)) &&
    decide (potential (residual c a) < 90)) = true at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  refine ⟨⟨a, ?_, ?_, List.all_eq_true.mp h.1.1, h.1.2, h.2⟩⟩
  · intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · simpa only [← Option.some.inj hp] using he
    · simp at hp
  · intro p hp
    obtain ⟨e, _, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · rename_i hc
      simpa only [← Option.some.inj hp] using hc
    · simp at hp

private structure Table where
  size : Nat
  chunks : Array (Array Nat)

private def Table.word (table : Table) (index : Nat) : Nat :=
  getElem! (getElem! table.chunks (index / 32)) (index % 32)

private def find (table : Table) (needle : Nat) : Nat → Nat → Nat
  | 0, offset => offset
  | n + 1, offset =>
    let mid := offset + (1 <<< n)
    if mid < table.size && (table.word mid >>> 198) ≤ needle then find table needle n mid
    else find table needle n offset

private def checkedTable (table : Table) (c : Case) : Bool :=
  let sig := key c
  let i := find table sig 12 0
  let row := table.word i
  row >>> 198 == sig && check c (row &&& ((1 <<< 198) - 1))

theorem checked_witness {table : Table} {c : Case}
    (h : checkedTable table c = true) : Nonempty (Witness c) :=
  prove_witness (Bool.and_eq_true_iff.mp h).2

end C00EightProof_EightPotentialKernel
end

section
/- Removing a pair whose endpoints cannot meet their degree bound
preserves every pair of the actual core. -/

open Finset C00EightProof_NormalizedCertificate
open C00EightProof_EightQuadFourCheck (pairs incident pairDegree blockDegree prunePairs edgeMask)
open C00EightProof_NormalizedCertificate (disjoint)

namespace C00EightProof_EightPairPruning

private def pairGraph (core : List Block) (forbidden : Nat) : List (Nat × Nat) :=
  prunePairs core 66 (pairs.filter fun e => disjoint (edgeMask e) forbidden)

private theorem filter_card_mono {α : Type} [DecidableEq α] {as bs : List α}
    (ha : as.Nodup) (hb : bs.Nodup) (hsub : as ⊆ bs) (keep : α → Bool) :
    (as.filter keep).length ≤ (bs.filter keep).length := by
  rw [← List.toFinset_card_of_nodup (ha.filter keep), ← List.toFinset_card_of_nodup (hb.filter keep)]
  apply card_le_card
  intro v hv
  obtain ⟨ha, hk⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hsub ha, hk⟩)

theorem prune_superset (bs : List Block) (n : Nat) (actual possible : List (Nat × Nat))
    (ha : actual.Nodup) (hp : possible.Nodup)
    (hdom : ∀ e ∈ possible, e.1 < 12 ∧ e.2 < 12)
    (hin : actual ⊆ possible)
    (hdeg : ∀ e ∈ actual,
      14 ≤ (pairDegree actual e.1 + blockDegree bs e.1) + (pairDegree actual e.2 + blockDegree bs e.2)) :
    actual ⊆ prunePairs bs n possible := by
  induction n generalizing possible with
  | zero => exact hin
  | succ n ih =>
    let ds := ((List.range 12).map fun v => pairDegree possible v + blockDegree bs v).toArray
    let kept := possible.filter fun (u, v) => 14 ≤ ds[u]! + ds[v]!
    change actual ⊆ if kept.length = possible.length then possible else prunePairs bs n kept
    by_cases hn : kept.length = possible.length
    · simpa only [if_pos hn] using hin
    simp only [if_neg hn]
    apply ih kept (hp.filter _) (fun e he => hdom e (List.mem_filter.mp he).1) ?_
    intro e he
    have hpe := hin he
    obtain ⟨h1, h2⟩ := hdom e hpe
    have hd1 := filter_card_mono ha hp hin (incident e.1)
    have hd2 := filter_card_mono ha hp hin (incident e.2)
    have heval (v : Nat) (hv : v < 12) : ds[v]! = pairDegree possible v + blockDegree bs v := by
      simp [ds, getElem!_pos, hv]
    have hneed := hdeg e he
    exact List.mem_filter.mpr ⟨hpe, decide_eq_true (by
      rw [heval _ h1, heval _ h2]
      change pairDegree actual e.1 ≤ pairDegree possible e.1 at hd1
      change pairDegree actual e.2 ≤ pairDegree possible e.2 at hd2
      omega)⟩

theorem prune_subset (bs : List Block) (n : Nat) (ps : List (Nat × Nat)) :
    (prunePairs bs n ps).Sublist ps := by
  induction n generalizing ps with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    let ds := ((List.range 12).map fun v => pairDegree ps v + blockDegree bs v).toArray
    let kept := ps.filter fun (u, v) => 14 ≤ ds[u]! + ds[v]!
    change (if kept.length = ps.length then ps else prunePairs bs n kept).Sublist ps
    split
    · exact List.Sublist.refl _
    · exact (ih kept).trans List.filter_sublist

theorem degree_after_prune (bs : List Block) (n : Nat) (actual possible : List (Nat × Nat))
    (ha : actual.Nodup) (hp : possible.Nodup)
    (hdom : ∀ e ∈ possible, e.1 < 12 ∧ e.2 < 12)
    (hin : actual ⊆ possible)
    (hdeg : ∀ e ∈ actual,
      14 ≤ (pairDegree actual e.1 + blockDegree bs e.1) + (pairDegree actual e.2 + blockDegree bs e.2))
    (v : Nat) : pairDegree actual v ≤ pairDegree (prunePairs bs n possible) v :=
  filter_card_mono ha ((prune_subset bs n possible).nodup hp)
    (prune_superset bs n actual possible ha hp hdom hin hdeg) (incident v)

end C00EightProof_EightPairPruning
end

section
/- Enumerate the maximal pair graphs used by the eight-block witness tables. -/

open Finset C00EightProof_CliqueColumns C00EightProof_NormalizedCertificate
open C00EightProof_NormalizedCertificate (block allPairs quads disjoint unionEdges)
open C00EightProof_EightQuadFourCheck (rowsFromColumns withPrivatePoints pairs edgeMask pairDegree prunePairs)

namespace C00EightProof_EightPotentialEnumerate

private def coreRows (q : Nat) (cols : List Column) : List (List (List Nat)) :=
  withPrivatePoints (rowsFromColumns cols) cols.length q

private def triplesWithX : List (List Nat) :=
  (allPairs (List.range 11)).map fun p => p ++ [11]

private abbrev pairGraph := C00EightProof_EightPairPruning.pairGraph

private def checkGraph (table : C00EightProof_EightPotentialKernel.Table) (core : List Block) (last : Block) (forbidden : Nat) : Bool :=
  let graph := pairGraph core forbidden
  let masks := (core.map Block.vertices).toArray
  if pairDegree graph 11 < 9 then true else
    (List.range 7).all fun c =>
      !(disjoint masks[c]! last.vertices) || C00EightProof_EightPotentialKernel.checkedTable table ⟨masks, graph, c⟩

private def checkQuad (table : C00EightProof_EightPotentialKernel.Table) (core : List Block) (last : Block)
    (forbidden : Nat) (extra : Block) : Bool :=
  if disjoint forbidden extra.edges && disjoint extra.vertices (1 <<< 11) then
    checkGraph table core last (forbidden ||| extra.edges)
  else true

private def checkTx (table : C00EightProof_EightPotentialKernel.Table) (q : Nat) (rows : List (List Nat)) (distinguished : List Nat) : Bool :=
  let last := block distinguished
  let core := rows.map block ++ [last]
  match unionEdges core with
  | none => true
  | some forbidden =>
    if q = 0 then quads.all (checkQuad table core last forbidden)
    else checkGraph table core last forbidden

private def checkWindow (table : C00EightProof_EightPotentialKernel.Table) (q start count : Nat) : Bool :=
  ((triplesWithX.drop start).take count).all fun tx =>
    C00EightProof_EightCanonicalColumns.templates.all fun cols =>
      (coreRows q cols).all fun rows => checkTx table q rows tx

theorem some_witness {table : C00EightProof_EightPotentialKernel.Table} {core : List Block} {tx : Block} {forbidden c : Nat}
    (h : checkGraph table core tx forbidden = true) (hx : 9 ≤ pairDegree (pairGraph core forbidden) 11)
    (hc : c < 7) (hd : disjoint ((core.map Block.vertices).toArray)[c]! tx.vertices = true) :
    Nonempty (C00EightProof_EightPotentialKernel.Witness ⟨(core.map Block.vertices).toArray, pairGraph core forbidden, c⟩) := by
  unfold checkGraph at h
  rw [if_neg (Nat.not_lt.mpr hx)] at h
  have hp := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  exact C00EightProof_EightPotentialKernel.checked_witness (by simpa only [hd, Bool.not_true, Bool.false_or] using hp)

theorem windows_cover {table : C00EightProof_EightPotentialKernel.Table} {q : Nat}
    (h : ∀ i : Fin 55, checkWindow table q i.val 1 = true) :
    checkWindow table q 0 55 = true := by
  have hlen : triplesWithX.length = 55 := by decide +kernel
  unfold checkWindow
  rw [List.drop_zero, List.take_of_length_le (by rw [hlen])]
  apply List.all_eq_true.mpr
  intro tx htx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htx
  let j : Fin 55 := ⟨i, by rwa [← hlen]⟩
  have hj := h j
  unfold checkWindow at hj
  change ((triplesWithX.drop i).take 1).all _ = true at hj
  rw [List.drop_eq_getElem_cons hi] at hj
  simp only [List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true] at hj
  exact hj

theorem check_layout {table : C00EightProof_EightPotentialKernel.Table} {q : Nat} (h : checkWindow table q 0 55 = true)
    {cols : List Column} (hc : cols ∈ C00EightProof_EightCanonicalColumns.templates)
    {rows : List (List Nat)} (hr : rows ∈ coreRows q cols)
    {tx : List Nat} (ht : tx ∈ triplesWithX) : checkTx table q rows tx = true := by
  have hlen : triplesWithX.length = 55 := by decide +kernel
  unfold checkWindow at h
  rw [List.drop_zero, List.take_of_length_le (by rw [hlen])] at h
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h tx ht) cols hc) rows hr

end C00EightProof_EightPotentialEnumerate
end

section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00EightProof_NormalizedCertificate
open C00EightProof_NormalizedCertificate (block edge_test fold_vertices_test mergeEdgeMasks_exists unionEdges triples quads triplesFrom quadsFrom triples_eq quads_eq eligible ordinaryAt extraClass disjoint xEdges mkState admissible admissible_mem)

namespace C00EightProof_MaskBridge

theorem block_eq_of_mem {a b : List Nat} (h : ∀ v, v ∈ a ↔ v ∈ b) :
    block a = block b := by
  have hv : (block a).vertices = (block b).vertices := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i ∈ a
    · simp [block, fold_vertices_test, hi, (h i).mp hi]
    · have hj : i ∉ b := fun hj => hi ((h i).mpr hj)
      simp [block, fold_vertices_test, hi, hj]
  have he : (block a).edges = (block b).edges := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit : (block a).edges.testBit i = true ↔ (block b).edges.testBit i = true := by
      rw [edge_test, edge_test]
      simp only [h]
    cases hleft : (block a).edges.testBit i <;>
      cases hright : (block b).edges.testBit i <;>
      simp_all
  cases hl : block a
  cases hr : block b
  simp_all

private def merge (bs : List Block) (acc : Nat) : Option Nat :=
  bs.foldlM (m := Option) (fun acc b =>
    if acc &&& b.edges == 0 then some (acc ||| b.edges) else none) acc

private theorem merge_value {bs : List Block} {acc k : Nat}
    (h : merge bs acc = some k) :
    (bs.map Block.edges).foldl (· ||| ·) acc = k := by
  induction bs generalizing acc with
  | nil => simpa [merge] using h
  | cons a tail ih =>
    have hf : merge (a :: tail) acc =
        if acc &&& a.edges == 0 then merge tail (acc ||| a.edges) else none := by
      simp only [merge, List.foldlM_cons]
      split <;> rfl
    rw [hf] at h
    split at h
    · exact ih h
    · contradiction

theorem merge_fixed (bs : List Block)
    (h : bs.Pairwise fun a b => a.edges &&& b.edges = 0) :
    unionEdges bs = some ((bs.map Block.edges).foldl (· ||| ·) 0) := by
  obtain ⟨k, hk⟩ := mergeEdgeMasks_exists bs 0 h (by simp)
  have hm : merge bs 0 = some k := hk
  have he := merge_value hm
  change merge bs 0 = _
  rw [he]
  exact hm

theorem fold_edges_avoids (bs : List Block) {acc : Nat} (b : Block)
    (ha : acc &&& b.edges = 0) (h : ∀ a ∈ bs, a.edges &&& b.edges = 0) :
    ((bs.map Block.edges).foldl (· ||| ·) acc) &&& b.edges = 0 := by
  induction bs generalizing acc with
  | nil => exact ha
  | cons a tail ih =>
    change ((tail.map Block.edges).foldl (· ||| ·) (acc ||| a.edges)) &&& b.edges = 0
    apply ih
    · rw [Nat.and_or_distrib_right, ha, h a (by simp)]
      rfl
    · exact fun c hc => h c (List.mem_cons_of_mem _ hc)


private theorem triple_list_mem {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 11) :
    [a, b, c] ∈ triplesFrom (List.range 11) := by
  unfold triplesFrom
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, by simp [hab, hbc]⟩

theorem triple_block_mem {points : List Nat} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c]) : block points ∈ triples := by
  rw [block_eq_of_mem hpoints, triples_eq]
  exact List.mem_map.mpr ⟨[a, b, c], triple_list_mem hab hbc hc, rfl⟩

theorem quad_block_mem {points : List Nat} {a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c, d]) : block points ∈ quads := by
  rw [block_eq_of_mem hpoints, quads_eq]
  apply List.mem_map.mpr
  refine ⟨[a, b, c, d], ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨[b, c, d], triple_list_mem hbc hcd hd, by simp [hab]⟩

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

theorem avoids_vertex {points : List Nat} {v : Nat} (h : v ∉ points) :
    (block points).vertices &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.one_shiftLeft]
  by_cases hi : v = i
  · subst i
    have hv : (block points).vertices.testBit v = false := Bool.eq_false_iff.mpr
      (fun he => h ((vertex_mask_bit points v).mp he))
    simp [hv]
  · simp [Nat.testBit_two_pow_of_ne hi]

theorem ordinary_mem {state : State} {candidates : List Block} {points : List Nat} {v : Nat}
    (hc : block points ∈ candidates)
    (he : state.forbidden &&& (block points).edges = 0)
    (h : v ∉ points) : block points ∈ ordinaryAt (eligible state candidates) v := by
  simp [ordinaryAt, eligible, disjoint, hc, he, avoids_vertex h]

private theorem low_three_bit : ∀ v : Fin 3, (7 : Nat).testBit v.val = true := by
  decide +kernel

theorem extra_mem {state : State} {points : List Nat}
    (hc : block points ∈ triples)
    (hp : state.forbidden &&& (block points).edges = 0)
    (h3 : 3 ∉ points) (h4 : 4 ∉ points)
    (present absent : Fin 3) (hyes : present.val ∈ points) (hno : absent.val ∉ points) :
    block points ∈ extraClass (eligible state triples) := by
  have h34 : (block points).vertices &&& 24 = 0 := by
    change (block points).vertices &&& ((1 <<< 3) ||| (1 <<< 4)) = 0
    rw [Nat.and_or_distrib_left, avoids_vertex h3, avoids_vertex h4]
    rfl
  have hhit : (block points).vertices &&& 7 ≠ 0 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit present.val) he
    simp only [Nat.testBit_and, Nat.zero_testBit, low_three_bit,
      (vertex_mask_bit points present.val).mpr hyes, Bool.and_self] at hb
    contradiction
  have hmiss : (block points).vertices &&& 7 ≠ 7 := by
    intro he
    have hb := congrArg (fun n : Nat => n.testBit absent.val) he
    have hbit : (block points).vertices.testBit absent.val = false := Bool.eq_false_iff.mpr
      (fun h => hno ((vertex_mask_bit points absent.val).mp h))
    simp only [Nat.testBit_and, low_three_bit, hbit, Bool.and_true] at hb
    contradiction
  simp [extraClass, eligible, disjoint, hc, hp, h34, hhit, hmiss]


/- A linear list of labeled blocks and reserved pairs gives an admissible
suffix for the W012 checker. -/
theorem admissible_w012_of_linear (raw : Raw) (a b c d : List Nat)
    (ha : block a ∈ triples) (hb : block b ∈ triples)
    (hc : block c ∈ triples) (hd : block d ∈ triples)
    (h0 : 0 ∉ a) (h1 : 1 ∉ b) (h2 : 2 ∉ c) (h3 : 3 ∉ d) (h4 : 4 ∉ d)
    (yes no : Fin 3) (hyes : yes.val ∈ d) (hno : no.val ∉ d)
    (hlinear : ((raw.1.map block ++ (raw.2 ++ xEdges).map block) ++
      [block a, block b, block c, block d]).Pairwise
        (fun p q => p.edges &&& q.edges = 0)) :
    ∃ state, mkState false raw = some state ∧
      ((((state.fixed.push (block a).vertices).push (block b).vertices).push
        (block c).vertices).push (block d).vertices) ∈ admissible state := by
  let fixedBlocks := raw.1.map block ++ (raw.2 ++ xEdges).map block
  let state : State :=
    ⟨(raw.1.map fun vs => (block vs).vertices).toArray,
      (fixedBlocks.map Block.edges).foldl (· ||| ·) 0, false⟩
  obtain ⟨hf, hs, hcross⟩ := List.pairwise_append.mp hlinear
  have hm : mkState false raw = some state := by
    change (unionEdges fixedBlocks).map _ = some state
    rw [merge_fixed fixedBlocks hf, Option.map_some]
    simp [state, List.map_map, Function.comp_def]
  have hres (y : Block) (hy : y ∈ [block a, block b, block c, block d]) :
      state.forbidden &&& y.edges = 0 :=
    fold_edges_avoids fixedBlocks y (by simp) (fun x hx => hcross x hx y hy)
  have haa := ordinary_mem (state := state) ha (hres (block a) (by simp)) h0
  have hbb := ordinary_mem (state := state) hb (hres (block b) (by simp)) h1
  have hcc := ordinary_mem (state := state) hc (hres (block c) (by simp)) h2
  have hdd := extra_mem (state := state) hd (hres (block d) (by simp)) h3 h4 yes no hyes hno
  obtain ⟨hA, htail⟩ := List.pairwise_cons.mp hs
  obtain ⟨hB, htail'⟩ := List.pairwise_cons.mp htail
  have hab := hA (block b) (by simp)
  have hac := hA (block c) (by simp)
  have had := hA (block d) (by simp)
  have hbc := hB (block c) (by simp)
  have hbd := hB (block d) (by simp)
  have hcd := (List.pairwise_cons.mp htail').1 (block d) (by simp)
  refine ⟨state, hm, admissible_mem haa hbb hcc hdd ?_ ?_ ?_⟩
  · simp [disjoint, hab]
  · simp [disjoint, Nat.and_or_distrib_right, hac, hbc]
  · simp [disjoint, Nat.and_or_distrib_right, had, hbd, hcd]

end C00EightProof_MaskBridge
end

section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00EightProof_NormalizedCertificate C00EightProof_MaskBridge
open C00EightProof_NormalizedCertificate (block linear_masks triples quads)

namespace C00EightProof_EncodedFamily

variable {V : Type} [DecidableEq V]

private def Encodes (label : V ↪ Fin 12) (points : List Nat) (s : Finset V) : Prop :=
  ∀ n : Nat, n ∈ points ↔ ∃ v ∈ s, (label v).val = n

private noncomputable def enumerate (label : V ↪ Fin 12) (s : Finset V) : List Nat :=
  s.toList.map fun v => (label v).val

theorem enumerate_encodes (label : V ↪ Fin 12) (s : Finset V) :
    Encodes label (enumerate label s) s := by
  intro n
  simp [enumerate]

theorem block_eq_of_encoding {label : V ↪ Fin 12} {points : List Nat} {s : Finset V}
    (h : Encodes label points s) : block points = block (enumerate label s) :=
  block_eq_of_mem fun n => (h n).trans ((enumerate_encodes label s) n).symm

theorem masks_eq_of_family_encoding {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (h : List.Forall₂ (Encodes label) points blocks) :
    points.map block = blocks.map (fun s => block (enumerate label s)) := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [block_eq_of_encoding he, ih]

theorem mask_linear {label : V ↪ Fin 12} {xs ys : List Nat} {s t : Finset V}
    (hx : Encodes label xs s) (hy : Encodes label ys t) (hlin : (s ∩ t).card ≤ 1) :
    (block xs).edges &&& (block ys).edges = 0 := by
  apply linear_masks
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hx n).mp hn
    exact (label v).isLt
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hy n).mp hn
    exact (label v).isLt
  · intro n hn m hm hn' hm'
    obtain ⟨a, ha, hr⟩ := (hx n).mp hn
    obtain ⟨b, hb, hs⟩ := (hx m).mp hm
    obtain ⟨a', ha', hr'⟩ := (hy n).mp hn'
    obtain ⟨b', hb', hs'⟩ := (hy m).mp hm'
    have ea : a = a' := label.injective (Fin.ext (hr.trans hr'.symm))
    have eb : b = b' := label.injective (Fin.ext (hs.trans hs'.symm))
    have e := card_le_one.mp hlin a (mem_inter.mpr ⟨ha, ea.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, eb.symm ▸ hb'⟩)
    exact hr.symm.trans ((congrArg (fun v => (label v).val) e).trans hs)

theorem family_mask_linear {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (he : List.Forall₂ (Encodes label) points blocks)
    (hl : blocks.Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    (points.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  rw [masks_eq_of_family_encoding he, List.pairwise_map]
  exact hl.imp fun h => mask_linear (enumerate_encodes label _) (enumerate_encodes label _) h

private def embedIndex (label : V ↪ Fin 12) : V ↪ Nat :=
  ⟨fun v => (label v).val, fun _ _ he => label.injective (Fin.ext he)⟩

theorem triple_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 3)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ triples := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcxs : c ∈ xs := (hs c).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he c).mp hcxs
    apply triple_block_mem hab hbc (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

theorem quad_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 4)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ quads := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hdxs : d ∈ xs := (hs d).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he d).mp hdxs
    apply quad_block_mem hab hbc hcd (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

end C00EightProof_EncodedFamily
end

section
/- A list of the twelve points gives canonical consecutive labels to
each consecutive segment of the list. -/

open Finset C00EightProof_EncodedFamily
open scoped Classical

namespace C00EightProof_OrderedPointLabels

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def label (L : List V) (hN : L.Nodup)
    (hL : L.length = 12) (hV : Fintype.card V = 12) : V ≃ Fin 12 :=
  (Equiv.ofBijective
    (fun i : Fin 12 => L.get (Fin.cast hL.symm i))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he => Fin.ext (congrArg (fun k : Fin L.length => k.val) (hN.injective_get he)), by simpa using hV.symm⟩)).symm

theorem label_get (L : List V) (hN : L.Nodup) (hL : L.length = 12)
    (hV : Fintype.card V = 12) (i : Fin L.length) :
    (label L hN hL hV (L.get i)).val = i.val := by
  have h := (label L hN hL hV).apply_symm_apply (Fin.cast hL i)
  exact congrArg Fin.val h

set_option maxHeartbeats 800000 in
theorem segment (A B C : List V) (hN : (A ++ B ++ C).Nodup)
    (hL : (A ++ B ++ C).length = 12) (hV : Fintype.card V = 12) :
    Encodes (label (A ++ B ++ C) hN hL hV).toEmbedding
      (List.range' A.length B.length) B.toFinset := by
  let E := label (A ++ B ++ C) hN hL hV
  have indexed (i : Nat) (hi : i < B.length) : i + A.length < (A ++ B ++ C).length := by
    simp only [List.length_append]
    omega
  have lookup (i : Nat) (hi : i < B.length) :
      (A ++ B ++ C)[i + A.length]'(indexed i hi) = B[i] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have lab (i : Nat) (hi : i < B.length) : (E B[i]).val = i + A.length := by
    have h := label_get (A ++ B ++ C) hN hL hV ⟨i + A.length, indexed i hi⟩
    change (E ((A ++ B ++ C)[i + A.length]'(indexed i hi))).val = i + A.length at h
    rw [lookup] at h
    exact h
  intro n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hn
    have hi' : i < B.length := hi
    refine ⟨B[i], List.mem_toFinset.mpr (List.getElem_mem hi'), ?_⟩
    simp only [Nat.one_mul]
    change (E B[i]).val = A.length + i
    rw [lab i hi', Nat.add_comm]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    change (E B[i]).val ∈ List.range' A.length B.length
    rw [lab i hi, Nat.add_comm]
    exact List.mem_range'.mpr ⟨i, hi, by simp⟩

end C00EightProof_OrderedPointLabels
end

section
/- Label the shared columns first, then the private points of each row,
and put the distinguished point at label eleven. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport C00EightProof_CliquePointBudget C00EightProof_EncodedFamily
open scoped Classical
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_CliqueColumnTransport (mem_column distinct_rows)

namespace C00EightProof_CliqueSharedLabels

variable {D : Circumstances}

private theorem recover_columns (row : Row → Large D) (hr : Function.Injective row)
    (x : V) {cols : List Column} (hperm : cols.Perm (columns row)) :
    ∃ points : List V, points.Perm (shared row).toList ∧ points.map (column row) = cols := by
  classical
  let pick (c : Column) := if h : ∃ v ∈ shared row, column row v = c then Classical.choose h else x
  have hpick (c : Column) (hc : c ∈ cols) : pick c ∈ shared row ∧ column row (pick c) = c := by
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (hperm.mem_iff.mp hc)
    have hx : ∃ v ∈ shared row, column row v = c := ⟨v, mem_toList.mp hv, he⟩
    change (if h : ∃ v ∈ shared row, column row v = c then Classical.choose h else x) ∈ shared row ∧ _
    simp only [dif_pos hx, pick]
    exact Classical.choose_spec hx
  have hmap : (cols.map pick).map (column row) = cols := by
    rw [List.map_map]
    calc
      _ = cols.map id := List.map_congr_left fun c hc => (hpick c hc).2
      _ = cols := List.map_id _
  have hperm' := hperm.map pick
  have hOn (v : V) (hv : v ∈ (shared row).toList) : pick (column row v) = v := by
    have hm : column row v ∈ cols := hperm.mem_iff.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact distinct_rows hr (hpick _ hm).1 (hpick _ hm).2
  have hBack : (columns row).map pick = (shared row).toList := by
    unfold columns
    rw [List.map_map]
    calc
      _ = (shared row).toList.map id := List.map_congr_left hOn
      _ = _ := List.map_id _
  exact ⟨cols.map pick, hBack ▸ hperm', hmap⟩

private def prefixCost (row : Row → Large D) (i : Row) : Nat :=
  (((List.finRange 7).take i.val).map fun j => (privatePoints row j).card).sum

private structure Labeling (row : Row → Large D) (cols : List Column) (x : V) where
  label : V ≃ Fin 12
  distinguished : (label x).val = 11
  shared_below : ∀ v ∈ shared row, (label v).val < cols.length
  shared_index : ∀ (j : Nat) (hj : j < cols.length) (i : Row),
    i ∈ cols[j] ↔ ∃ v ∈ (row i).1, (label v).val = j
  private_interval : ∀ i : Row, Encodes label.toEmbedding
    (List.range' (cols.length + prefixCost row i) (privatePoints row i).card) (privatePoints row i)

private theorem segment_of_eq (L A B C : List V) (hN : L.Nodup)
    (hL : L.length = 12) (he : L = A ++ B ++ C) :
    Encodes (C00EightProof_OrderedPointLabels.label L hN hL (by decide)).toEmbedding
      (List.range' A.length B.length) B.toFinset := by
  subst L
  exact C00EightProof_OrderedPointLabels.segment A B C hN hL (by decide)

set_option maxHeartbeats 1800000 in
theorem normalize (row : Row → Large D) (hr : Function.Injective row)
    (x : V) (hx : ∀ i, x ∉ (row i).1) {cols : List Column}
    (hperm : cols.Perm (columns row)) : Nonempty (Labeling row cols x) := by
  obtain ⟨sharedList, hp, hcol⟩ := recover_columns row hr x hperm
  let parts (i : Row) := (privatePoints row i).toList
  let privateList := (List.finRange 7).flatMap parts
  let front := sharedList ++ privateList
  let remaining := ((univ : Finset V) \ insert x front.toFinset).toList
  let points := front ++ remaining ++ [x]
  have hShared v : v ∈ sharedList ↔ v ∈ shared row := (hp.mem_iff).trans mem_toList
  have hPriv v : v ∈ privateList ↔ ∃ i, v ∈ privatePoints row i := by
    simp [privateList, parts]
  have hsN : sharedList.Nodup := hp.nodup_iff.mpr (nodup_toList _)
  have hpN : privateList.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => nodup_toList _, ?_⟩
    exact (List.nodup_finRange 7).imp (fun {i j} hne =>
      fun v hi hj => disjoint_left.mp (private_disjoint row hne) (mem_toList.mp hi) (mem_toList.mp hj))
  have hpref : front.Nodup := by
    refine List.nodup_append.mpr ⟨hsN, hpN, fun v hvs w hwp he => ?_⟩
    obtain ⟨i, hi⟩ := (hPriv v).mp (he.symm ▸ hwp)
    exact (mem_sdiff.mp hi).2 ((hShared v).mp hvs)
  have hxS : x ∉ sharedList := by
    intro h
    have hm := (mem_filter.mp ((hShared x).mp h)).2
    have he : column row x = ∅ := by ext i; simp [mem_column, hx i]
    rw [he, card_empty] at hm
    omega
  have hxP : x ∉ front := fun h => by
    rcases List.mem_append.mp h with hs | hp'
    · exact hxS hs
    · obtain ⟨i, hi⟩ := (hPriv x).mp hp'
      exact hx i (mem_sdiff.mp hi).1
  have hrp (v : V) (hv : v ∈ remaining) : v ≠ x ∧ v ∉ front := by
    have h := (mem_sdiff.mp (mem_toList.mp hv)).2
    simpa [List.mem_toFinset] using h
  have hN : points.Nodup := by
    refine List.nodup_append.mpr ⟨?_, by simp, ?_⟩
    · exact List.nodup_append.mpr ⟨hpref, nodup_toList _, fun v hv w hw he => (hrp w hw).2 (he ▸ hv)⟩
    · intro v hv w hw he
      have hvx : v = x := he.trans (List.mem_singleton.mp hw)
      rw [hvx] at hv
      exact (List.mem_append.mp hv).elim hxP (fun hr => (hrp x hr).1 rfl)
  have hAll : points.toFinset = univ := by
    ext v
    simp only [mem_univ, iff_true, List.mem_toFinset]
    by_cases hv : v = x
    · simp [points, hv]
    · by_cases hP : v ∈ front
      · simp [points, hP]
      · have hm : v ∈ remaining := mem_toList.mpr (mem_sdiff.mpr
          ⟨mem_univ _, by simp [hv, List.mem_toFinset, hP]⟩)
        simp [points, hm]
  have hL : points.length = 12 := by
    rw [← List.toFinset_card_of_nodup hN, hAll, card_univ]
    decide
  let lab := C00EightProof_OrderedPointLabels.label points hN hL (by decide)
  have hlast : (front ++ remaining).length = 11 := by simp only [points, List.length_append, List.length_singleton] at hL ⊢; omega
  have hxLab : (lab x).val = 11 := by
    have he : points[11]'(by omega) = x := by
      change ((front ++ remaining) ++ [x])[11]'(by rw [List.length_append, hlast]; simp) = x
      rw [List.getElem_append_right (by omega)]
      simp [hlast]
    let j : Fin points.length := ⟨11,by omega⟩
    have h := C00EightProof_OrderedPointLabels.label_get points hN hL (by decide) j
    have hxGet : points.get j = x := he
    simpa only [hxGet] using h
  have hsl : sharedList.length = cols.length := by rw [← hcol, List.length_map]
  have labShared (j : Nat) (hj : j < sharedList.length) :
      (lab sharedList[j]).val = j := by
    have hPj : j < points.length := by simp only [points, front, List.length_append]; omega
    have he : points[j] = sharedList[j] := by
      change (((sharedList ++ privateList) ++ remaining) ++ [x])[j] = sharedList[j]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left hj]
    have hh := C00EightProof_OrderedPointLabels.label_get points hN hL (by decide) ⟨j, hPj⟩
    change (lab points[j]).val = j at hh
    rwa [he] at hh
  refine ⟨⟨lab, hxLab, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hShared v).mpr hv)
    rw [labShared j hj, ← hsl]
    exact hj
  · intro j hj i
    have hsj : j < sharedList.length := by omega
    let v := sharedList[j]
    have hv : column row v = cols[j] := by
      have hh := congrArg (fun l : List Column => l[j]!) hcol
      simpa [v, hsj, hj] using hh
    have hvLab : (lab v).val = j := labShared j hsj
    rw [← hv, mem_column]
    exact ⟨fun h => ⟨v, h, hvLab⟩, fun ⟨w, hw, he⟩ =>
      lab.injective (Fin.ext (he.trans hvLab.symm)) ▸ hw⟩
  · intro i
    let rows := List.finRange 7
    let A := sharedList ++ (rows.take i.val).flatMap parts
    let B := parts i
    let C := (rows.drop (i.val + 1)).flatMap parts ++ remaining ++ [x]
    have hrI : i.val < rows.length := by simpa [rows] using i.isLt
    have hrGet : rows[i.val] = i := by simp [rows]
    have hsplit : rows = rows.take i.val ++ i :: rows.drop (i.val + 1) := by
      calc rows = rows.take i.val ++ rows.drop i.val := (List.take_append_drop i.val rows).symm
        _ = rows.take i.val ++ i :: rows.drop (i.val + 1) := by rw [List.drop_eq_getElem_cons hrI, hrGet]
    have hparts : privateList = (rows.take i.val).flatMap parts ++
        parts i ++ (rows.drop (i.val + 1)).flatMap parts := by
      change rows.flatMap parts = _
      nth_rw 1 [hsplit]
      simp [List.flatMap_append, List.append_assoc]
    have hpoint : points = A ++ B ++ C := by
      simp [points, front, A, B, C, hparts, List.append_assoc]
    have hEA : A.length = cols.length + prefixCost row i := by
      simp [A, prefixCost, rows, parts, List.length_flatMap, hsl]
    have hB : B.length = (privatePoints row i).card := length_toList _
    have hB' : B.toFinset = privatePoints row i := toList_toFinset _
    have he := segment_of_eq points A B C hN hL hpoint
    rw [hEA, hB, hB'] at he
    exact he

end C00EightProof_CliqueSharedLabels
end

section
/- Encode each clique block as its shared labels followed by its own private interval. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport C00EightProof_CliquePointBudget
  C00EightProof_CliqueSharedLabels C00EightProof_EncodedFamily
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightQuadFourCheck (rowsFromColumns)
open C00EightProof_CliquePointBudget (countRow_eq private_card)

namespace C00EightProof_CliqueFilledRows

variable {D : Circumstances}

private def sharedRow (cols : List Column) (i : Row) : List Nat :=
  cols.zipIdx.filterMap fun (c, j) => if i ∈ c then some j else none

private def privateRow (row : Row → Large D) (cols : List Column) (i : Row) : List Nat :=
  List.range' (cols.length + prefixCost row i) (privatePoints row i).card

private def points (row : Row → Large D) (cols : List Column) (i : Row) : List Nat :=
  sharedRow cols i ++ privateRow row cols i

theorem sharedLength (cols : List Column) (i : Row) :
    (sharedRow cols i).length = countRow i cols := by
  unfold sharedRow countRow
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  have h : (fun (p : Column × Nat) => (if i ∈ p.1 then some p.2 else none).isSome) =
      fun p => decide (i ∈ p.1) := by
    funext p
    split <;> simp_all
  rw [h]; change List.countP ((fun c => decide (i ∈ c)) ∘ Prod.fst) cols.zipIdx = _; rw [← List.countP_map, List.zipIdx_map_fst]

private theorem mem_sharedRow {cols : List Column} {i : Row} {j : Nat} :
    j ∈ sharedRow cols i ↔ ∃ h : j < cols.length, i ∈ cols[j] := by
  unfold sharedRow
  constructor
  · intro hm
    obtain ⟨⟨c, n⟩, hn, h⟩ := List.mem_filterMap.mp hm
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hn
    obtain ⟨hn, rfl⟩ := hn
    by_cases hic : i ∈ cols[n]
    · simp [hic] at h
      subst h
      exact ⟨hn, hic⟩
    · simp [hic] at h
  · rintro ⟨hj, hi⟩
    apply List.mem_filterMap.mpr
    exact ⟨(cols[j], j), List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩), by simp [hi]⟩

theorem encoded (row : Row → Large D) {cols : List Column} {x : V}
    (L : Labeling row cols x) (i : Row) :
    Encodes L.label.toEmbedding (points row cols i) (row i).1 := by
  intro j
  rw [points, List.mem_append]
  constructor
  · rintro (hs | hp)
    · obtain ⟨hj, hi⟩ := mem_sharedRow.mp hs
      exact (L.shared_index j hj i).mp hi
    · obtain ⟨v, hv, he⟩ := (L.private_interval i j).mp hp
      exact ⟨v, (mem_sdiff.mp hv).1, he⟩
  · rintro ⟨v, hv, rfl⟩
    by_cases hS : v ∈ shared row
    · have hb := L.shared_below v hS
      exact Or.inl (mem_sharedRow.mpr ⟨hb, (L.shared_index _ hb i).mpr ⟨v, hv, rfl⟩⟩)
    · exact Or.inr ((L.private_interval i ((L.label v).val)).mpr ⟨v, mem_sdiff.mpr ⟨hv, hS⟩, rfl⟩)

theorem sizes (row : Row → Large D) {cols : List Column}
    (hperm : cols.Perm (columns row)) (i : Row) :
    (sharedRow cols i).length + (privatePoints row i).card = (row i).1.card := by
  rw [sharedLength]
  have hc := (hperm.filter (i ∈ ·)).length_eq
  change countRow i cols = countRow i (columns row) at hc
  rw [hc, Nat.add_comm]
  exact private_card row i

end C00EightProof_CliqueFilledRows
end

section
/- The normalized lists occur in the finite private-point enumeration. -/

open Finset C00EightProof_CliqueColumns C00EightProof_CliqueColumnTransport C00EightProof_CliquePointBudget C00EightProof_CliqueFilledRows
open private V
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (large_max)
open C00EightProof_EightQuadFourCheck (rowsFromColumns withPrivatePoints)

namespace C00EightProof_CliqueFillingComplete

private def fill : List (List Nat × Nat) → Nat → List (List Nat)
  | [], _ => []
  | (r, n) :: tail, start => (r ++ List.range' start n) :: fill tail (start + n)

private theorem length_fill (rows : List (List Nat × Nat)) (start : Nat) :
    (fill rows start).length = rows.length := by
  induction rows generalizing start with
  | nil => rfl
  | cons a tail ih => simp [fill, ih]

private theorem fill_get (rows : List (List Nat × Nat)) (start j : Nat)
    (hj : j < rows.length) :
    (fill rows start)[j]'(by rw [length_fill]; exact hj) =
      rows[j].1 ++ List.range' (start + (((rows.take j).map Prod.snd).sum)) rows[j].2 := by
  induction rows generalizing j start with
  | nil => simp at hj
  | cons a tail ih =>
    cases j with
    | zero => simp [fill]
    | succ j =>
      have ht : j < tail.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj
      rcases a with ⟨r, n⟩
      simpa [fill, Nat.add_assoc] using ih (start + n) j ht

private theorem fill_mem (rows : List (List Nat × Nat)) (next : Nat)
    (hvalid : ∀ a ∈ rows, a.1.length + a.2 = 3 ∨ a.1.length + a.2 = 4)
    (hbound : next + (rows.map Prod.snd).sum ≤ 11) :
    fill rows next ∈ withPrivatePoints (rows.map Prod.fst) next
      ((rows.map fun p => p.1.length + p.2 - 3).sum) := by
  induction rows generalizing next with
  | nil => simp [fill, withPrivatePoints]
  | cons a tail ih =>
    rcases a with ⟨r, n⟩
    let k := r.length + n
    have hk : k = 3 ∨ k = 4 := hvalid (r, n) (by simp)
    let left := (tail.map fun p => p.1.length + p.2 - 3).sum
    have hn : k - r.length = n := by simp [k]
    have hnext : next + n ≤ 11 := by simp only [List.map_cons, List.sum_cons] at hbound; omega
    have htail : next + n + (tail.map Prod.snd).sum ≤ 11 := by
      simpa only [List.map_cons, Prod.snd, List.sum_cons, Nat.add_assoc] using hbound
    change ((r ++ List.range' next n) :: fill tail (next + n)) ∈
      withPrivatePoints (r :: tail.map Prod.fst) next ((k - 3) + left)
    unfold withPrivatePoints
    apply List.mem_flatMap.mpr
    refine ⟨k, by simpa using hk, ?_⟩
    simp only [k, hn, hnext, Nat.le_add_right, decide_true, Bool.and_self, if_true,
      Nat.add_sub_cancel_left, List.mem_map]
    exact ⟨_, ih (next + n) (fun p hp => hvalid p (by simp [hp])) htail, rfl⟩

private def rowQuads {D : Circumstances} (row : Row → Large D) : Nat :=
  ((List.finRange 7).map fun i => (row i).1.card - 3).sum

set_option maxHeartbeats 1600000 in
theorem complete {D : Circumstances} (row : Row → Large D) (x : V)
    (hx : ∀ i, x ∉ (row i).1)
    {cols : List Column} (hperm : cols.Perm (columns row)) :
    (List.ofFn fun i => points row cols i) ∈
      withPrivatePoints (rowsFromColumns cols) cols.length (rowQuads row) := by
  let L := (List.finRange 7).map fun i => (sharedRow cols i, (privatePoints row i).card)
  have hvalid : ∀ a ∈ L, a.1.length + a.2 = 3 ∨ a.1.length + a.2 = 4 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rw [sizes row hperm i]
    have hl := (mem_filter.mp (row i).2).2
    have hu := large_max D (row i)
    omega
  have hc := actualPoints_le_eleven row x hx
  rw [← hperm.length_eq] at hc
  have hbound : cols.length + (L.map Prod.snd).sum ≤ 11 := by
    simpa only [L, List.map_map, Function.comp_def, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange] using hc
  have hsum : ((L.map fun p => p.1.length + p.2 - 3).sum) = rowQuads row := by
    unfold rowQuads
    simp only [L, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun i _ => by rw [sizes row hperm i]
  have hrows : L.map Prod.fst = rowsFromColumns cols := by
    simp [L, rowsFromColumns, sharedRow, List.map_map, Function.comp_def]
  have hf : fill L cols.length = (List.ofFn fun i => points row cols i) := by
    apply List.ext_get
    · rw [length_fill, List.length_ofFn]
      simp [L]
    · intro j hj hk
      have hjL : j < L.length := by simpa only [length_fill] using hj
      have hj7 : j < 7 := by simpa only [List.length_ofFn] using hk
      have h := fill_get L cols.length j hjL
      rw [List.get_ofFn]
      have hL_j : L[j]'hjL = (sharedRow cols ⟨j, hj7⟩, (privatePoints row ⟨j, hj7⟩).card) := by
        simp only [L, List.getElem_map, List.getElem_finRange]; rfl
      have hprefix : ((L.take j).map Prod.snd).sum = C00EightProof_CliqueSharedLabels.prefixCost row ⟨j, hj7⟩ := by
        simp [L, C00EightProof_CliqueSharedLabels.prefixCost, ← List.map_take, List.map_map, Function.comp_def]
      have hcast : Fin.cast (List.length_ofFn (f := fun i => points row cols i)) ⟨j, hk⟩ = (⟨j, hj7⟩ : Row) := rfl
      rw [List.get_eq_getElem, hcast]
      simpa only [points, privateRow, hL_j, hprefix] using h
  have h := fill_mem L cols.length hvalid hbound
  rw [hrows, hsum, hf] at h
  exact h

end C00EightProof_CliqueFillingComplete
end

section
/- In the eight-block case, two distinct free-color assignments must
meet some residual neighbor of the distinguished vertex. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private V I Triples Pairs B cblk csz pc tc used rdeg remaining nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  Circumstances.labels Circumstances.proper Circumstances.valid Circumstances.minimal
  Circumstances.assignedThree Circumstances.oneLarge Circumstances.residualSix
  Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13 SubA2Frame.hi23
  suba2_full_Y suba2_used_x suba2_f_pair_rdeg_ge5
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (linear)

namespace C00EightProof_EightFreeCover

private def free (D : Circumstances) : Finset I :=
  let L := Circumstances.labels D
  univ \ {SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L, SubA2Frame.i3 L}

private def Y (D : Circumstances) : Finset V :=
  nb (remaining (Circumstances.M D) (Circumstances.A D)) (Circumstances.x D)

private theorem free_card (D : Circumstances) : (free D).card = 3 := by
  let L := Circumstances.labels D
  have h : ({SubA2Frame.i0 L, SubA2Frame.i1 L, SubA2Frame.i2 L, SubA2Frame.i3 L} : Finset I).card = 4 :=
    by simp [SubA2Frame.hi01 L, SubA2Frame.hi02 L, SubA2Frame.hi03 L,
      SubA2Frame.hi12 L, SubA2Frame.hi13 L, SubA2Frame.hi23 L]
  unfold free
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h]

private theorem other_singleton (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) (j : I)
    (hj : j ≠ SubA2Frame.i3 (Circumstances.labels D)) :
    csz (Circumstances.c D) j = 1 := by
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let S := (univ : Finset I).erase f
  have hjS : j ∈ S := mem_erase.mpr ⟨hj, mem_univ _⟩
  have hsum : ∑ i : I, csz (Circumstances.c D) i = 8 := by
    simpa only [csz, cblk, card_attach, hm] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f),
    show csz (Circumstances.c D) f = 2 from hc] at hsum
  change 2 + (∑ i ∈ S, csz (Circumstances.c D) i) = 8 at hsum
  rw [← add_sum_erase S _ hjS] at hsum
  have hmin : 5 ≤ ∑ i ∈ S.erase j, csz (Circumstances.c D) i := by
    calc
      5 = ∑ _i ∈ S.erase j, 1 := by
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hjS]
        simp [S]
      _ ≤ _ := sum_le_sum fun i _ => Circumstances.nonemptyColors D i
  have := Circumstances.nonemptyColors D j
  omega

set_option maxHeartbeats 1000000 in
theorem some_two_free_pairs (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) :
    ∃ y ∈ Y D, 2 ≤ (free D ∩ pc (Circumstances.A D) y).card := by
  by_contra hn
  push Not at hn
  let L := Circumstances.labels D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let T (v : V) := free D ∩ tc c v
  let P (v : V) := free D ∩ pc A v
  have hy : (Y D).card = 6 :=
    (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) _).trans (Circumstances.residualSix D)
  have hT (y : Y D) : 2 ≤ (T y).card := by
    have hfull : free D ⊆ used c A y :=
      fun f hf => suba2_full_Y (Circumstances.proper D) (Circumstances.valid D)
        (Circumstances.minimal D) (Circumstances.assignedThree D) (Circumstances.oneLarge D)
        L y.2 (mem_sdiff.mp hf).2
    have hjoin : free D ⊆ T y ∪ P y := by
      intro f hf
      rcases mem_union.mp (hfull hf) with hf' | hf'
      · exact mem_union_left _ (mem_inter.mpr ⟨hf, hf'⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hf, hf'⟩)
    have h := (card_le_card hjoin).trans (card_union_le _ _)
    have hP : (P y).card ≤ 1 := by have := hn y y.2; exact Nat.le_of_lt_succ this
    rw [free_card] at h
    omega
  choose U hUsub hUcard using fun y : Y D => exists_subset_card_eq (hT y)
  have hUf (y : Y D) : U y ⊆ free D := (hUsub y).trans inter_subset_left
  let k (y : Y D) : (free D).powersetCard 2 := ⟨U y, mem_powersetCard.mpr ⟨hUf y, hUcard y⟩⟩
  have hk : Function.Injective k := by
    intro y z he
    have hEq : U y = U z := congrArg Subtype.val he
    obtain ⟨i, j, hij, hU⟩ := card_eq_two.mp (hUcard y)
    have hiU : i ∈ U y := by rw [hU]; simp
    have hjU : j ∈ U y := by rw [hU]; simp
    have hclass (f : I) (hf : f ∈ U y) :
        ∃ Q : Large D, c Q = f ∧ (y : V) ∈ Q.1 ∧ (z : V) ∈ Q.1 := by
      have hsize : csz c f = 1 := other_singleton D hc hm f
        (fun he => (mem_sdiff.mp (hUf y hf)).2 (by simp [L, he]))
      obtain ⟨Q, hyQ, hcolor⟩ := mem_tc.mp (mem_inter.mp (hUsub y hf)).2
      obtain ⟨R, hzR, hcolR⟩ := mem_tc.mp (mem_inter.mp (hUsub z (hEq ▸ hf))).2
      have hQ : Q ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hcolor⟩
      have hR : R ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hcolR⟩
      have hQR := card_le_one.mp hsize.le _ hQ _ hR
      exact ⟨Q, hcolor, hyQ, hQR.symm ▸ hzR⟩
    obtain ⟨Q, hi, hyQ, hzQ⟩ := hclass i hiU
    obtain ⟨R, hj, hyR, hzR⟩ := hclass j hjU
    have hQR : Q ≠ R := fun he => hij (hi.symm.trans (he.symm ▸ hj))
    exact Subtype.ext (card_le_one.mp (linear D hQR) _ (mem_inter.mpr ⟨hyQ, hyR⟩)
      _ (mem_inter.mpr ⟨hzQ, hzR⟩))
  have h := Fintype.card_le_of_injective k hk
  rw [Fintype.card_coe, Fintype.card_coe, hy, card_powersetCard, free_card] at h
  exact (by decide : ¬ 6 ≤ Nat.choose 3 2) h

set_option maxHeartbeats 1200000 in
theorem some_two_high_neighbors (D : Circumstances) (hc : colorSize D = 2)
    (hm : (Triples (Circumstances.M D)).card = 8) :
    ∃ y ∈ Y D, ∃ u v : V, u ≠ v ∧ u ≠ Circumstances.x D ∧ v ≠ Circumstances.x D ∧
      ({y, u} : B) ∈ Pairs (Circumstances.M D) ∧
      ({y, v} : B) ∈ Pairs (Circumstances.M D) ∧
      5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) u ∧
      5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v := by
  let L := Circumstances.labels D
  let x := Circumstances.x D
  let c := Circumstances.c D
  let A := Circumstances.A D
  let M := Circumstances.M D
  let hA := Circumstances.valid D
  obtain ⟨y, hy, hcard⟩ := some_two_free_pairs D hc hm
  let P := free D ∩ pc A y
  change 2 ≤ P.card at hcard
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
  have hpos : 0 < (P.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  obtain ⟨hqp, hqP⟩ := mem_erase.mp hq
  have pair_for (f : I) (hf : f ∈ P) :
      ∃ z : V, z ≠ x ∧ (({y, z} : B), f) ∈ A ∧ 5 ≤ rdeg M A z := by
    obtain ⟨e, he, hyE, hec⟩ := mem_pc.mp (mem_inter.mp hf).2
    have hfp := (mem_inter.mp hf).1
    have hp2 := pair2 (hA.1 e he).1
    obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hp2
    have hz : ∃ z : V, e.1 = ({y, z} : B) := by
      rw [heq, mem_insert, mem_singleton] at hyE
      rcases hyE with hu | hv
      · exact ⟨v, by rw [heq, hu]⟩
      · exact ⟨u, by rw [heq, hv, Finset.pair_comm]⟩
    obtain ⟨z, hpair⟩ := hz
    have hfx : f ∉ used c A x := by
      rw [suba2_used_x (Circumstances.proper D) hA (Circumstances.assignedThree D)
        (Circumstances.oneLarge D) L]
      exact (mem_sdiff.mp hfp).2
    have hePair : e = (({y, z} : B), f) := Prod.ext hpair hec
    have hzA : (({y, z} : B), f) ∈ A := hePair ▸ he
    have hzx : z ≠ x := fun h => hfx (mem_union_right _
      (mem_pc.mpr ⟨_, hzA, by simp [← h], rfl⟩))
    have hxy : ({x, y} : B) ∈ remaining M A := mem_nb.mp hy
    exact ⟨z, hzx, hzA, suba2_f_pair_rdeg_ge5 hA (Circumstances.minimal D) hzx.symm
      (Circumstances.residualSix D) hxy hzA hfx⟩
  obtain ⟨u, hux, huA, hu⟩ := pair_for p hp
  obtain ⟨v, hvx, hvA, hv⟩ := pair_for q hqP
  have heq : u ≠ v := by
    intro he
    subst v
    have hne : (({y, u} : B), p) ≠ (({y, u} : B), q) :=
      fun h => hqp (congrArg Prod.snd h).symm
    exact (hA.2 _ huA _ hvA hne).1 rfl
  exact ⟨y, hy, u, v, heq, hux, hvx, (hA.1 _ huA).1, (hA.1 _ hvA).1, hu, hv⟩

end C00EightProof_EightFreeCover
end

section
/- A valid assignment on a maximal pair graph gives a potential bound
on every subgraph with the same painted large blocks. -/

open Finset E19H4Absorb7Pd9
open private V B S I Assign Triples Pairs Valid PairDegree rdeg remaining phi nb used
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A Circumstances.x
  Circumstances.minimal Circumstances.residualSix Circumstances.valid Circumstances.proper
  Circumstances.labels Circumstances.assignedThree Circumstances.oneLarge colorSize oneQuadThirteen
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00EightProof_EightPotentialTransport

private def upperPotential (P : S) (A : Assign) : Nat :=
  ∑ v : V, PairDegree (P \ A.image Prod.fst) v * PairDegree (P \ A.image Prod.fst) v

theorem lower_two_partners (D : Circumstances) {u v : V} (huv : u ≠ v)
    (hux : u ≠ Circumstances.x D) (hvx : v ≠ Circumstances.x D)
    (hru : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) u)
    (hrv : 5 ≤ rdeg (Circumstances.M D) (Circumstances.A D) v) :
    90 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  let M := Circumstances.M D
  let A := Circumstances.A D
  let x := Circumstances.x D
  let Y := nb (remaining M A) x
  let Z := (Y.erase u).erase v
  let weight := fun v => rdeg M A v * rdeg M A v
  have hr : rdeg M A x = 6 := Circumstances.residualSix D
  have hcard : Y.card = 6 := (nb_card (fun e he => pair2 (mem_sdiff.mp he).1) x).trans hr
  have hx : x ∉ Y := fun hx => mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
  have erase_lb (s : B) (w : V) : s.card ≤ (s.erase w).card + 1 := by
    by_cases hm : w ∈ s
    · rw [card_erase_of_mem hm]
      omega
    · simp [erase_eq_of_notMem hm]
  have hzcard : 4 ≤ Z.card := by
    have h1 := erase_lb Y u
    have h2 := erase_lb (Y.erase u) v
    change (Y.erase u).card ≤ Z.card + 1 at h2
    omega
  have hZY : Z ⊆ Y := (erase_subset _ _).trans (erase_subset _ _)
  have hZweight (w : V) (hw : w ∈ Z) : 1 ≤ weight w := by
    have hpos : 0 < rdeg M A w := card_pos.mpr
      ⟨({x, w} : B), mem_filter.mpr ⟨mem_nb.mp (hZY hw), mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact Nat.mul_le_mul hpos hpos
  have hZ : 4 ≤ ∑ w ∈ Z, weight w := by
    calc
      4 ≤ ∑ _w ∈ Z, 1 := by rw [sum_const, smul_eq_mul, mul_one]; exact hzcard
      _ ≤ _ := sum_le_sum hZweight
  have hu' : u ∉ insert v Z := by
    intro he
    exact (mem_insert.mp he).elim huv (fun hu => notMem_erase u Y (mem_erase.mp hu).2)
  have hv' : v ∉ Z := notMem_erase _ _
  have hx' : x ∉ insert u (insert v Z) := by
    simp only [mem_insert, not_or]
    exact ⟨hux.symm, hvx.symm, fun h => hx (hZY h)⟩
  calc
    90 = weight x + (25 + (25 + 4)) := by simp [weight, hr]
    _ ≤ weight x + (weight u + (weight v + ∑ w ∈ Z, weight w)) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul hru hru)
        (Nat.add_le_add (Nat.mul_le_mul hrv hrv) hZ)) _
    _ = ∑ w ∈ insert x (insert u (insert v Z)), weight w := by
      rw [sum_insert hx', sum_insert hu', sum_insert hv']
    _ ≤ phi M A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem lower_eight (D : Circumstances) (hc : colorSize D = 2)
    (h8 : (Triples (Circumstances.M D)).card = 8) :
    90 ≤ phi (Circumstances.M D) (Circumstances.A D) := by
  obtain ⟨y, hy, u, v, huv, hux, hvx, _, _, hru, hrv⟩ :=
    C00EightProof_EightFreeCover.some_two_high_neighbors D hc h8
  exact lower_two_partners D huv hux hvx hru hrv

theorem transfer (D : Circumstances) (P : S)
    (hsub : Pairs (Circumstances.M D) ⊆ P) (A : Assign)
    (hlarge : ∀ p ∈ A, ∀ T, Circumstances.c D T = p.2 → Disjoint T.1 p.1)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))
    {bound : Nat} (hlower : bound ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : upperPotential P A < bound) : False := by
  let K := A.filter fun p => p.1 ∈ Pairs (Circumstances.M D)
  have hv : Valid (Circumstances.c D) K := by
    refine ⟨fun p hp => ?_, fun p hp q hq he => ?_⟩
    · exact ⟨(mem_filter.mp hp).2, hlarge p (mem_filter.mp hp).1⟩
    · exact hpairs p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 he
  have hremaining : remaining (Circumstances.M D) K ⊆ P \ A.image Prod.fst := by
    intro e he
    obtain ⟨heP, heK⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨hsub heP, fun heA => ?_⟩
    obtain ⟨p, hp, hpEq⟩ := mem_image.mp heA
    exact heK (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpEq.symm ▸ heP⟩, hpEq⟩)
  have hdeg (v : V) : rdeg (Circumstances.M D) K v ≤ PairDegree (P \ A.image Prod.fst) v :=
    card_le_card (filter_subset_filter _ hremaining)
  have hphi : phi (Circumstances.M D) K ≤ upperPotential P A :=
    sum_le_sum fun v _ => Nat.mul_le_mul (hdeg v) (hdeg v)
  exact (not_lt_of_ge (hlower.trans ((Circumstances.minimal D K hv).trans hphi))) hbound

end C00EightProof_EightPotentialTransport
end

section
/- A permutation of points and colors preserves the assignment potential. -/

open Finset
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightPotentialTransport (upperPotential)

namespace C00EightProof_EightPotentialLabels

private def relabelEntry (e : V ≃ V) (c : I ≃ I) : (B × I) ≃ (B × I) :=
  Equiv.prodCongr e.finsetCongr c

private theorem first_image (e : V ≃ V) (c : I ≃ I) (A : Assign) :
    (A.map (relabelEntry e c).toEmbedding).image Prod.fst =
      (A.image Prod.fst).map e.finsetCongr.toEmbedding := by
  ext b
  constructor
  · intro h
    obtain ⟨p, hp, hpEq⟩ := mem_image.mp h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨q.1, mem_image.mpr ⟨q, hq, rfl⟩, hpEq⟩
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_map.mp h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨relabelEntry e c p, mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩

private theorem degree_map (e : V ≃ V) (P : S) (v : V) :
    PairDegree (P.map e.finsetCongr.toEmbedding) (e v) = PairDegree P v := by
  have he : (P.map e.finsetCongr.toEmbedding).filter (e v ∈ ·) =
      (P.filter (v ∈ ·)).map e.finsetCongr.toEmbedding := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hve⟩ := mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      have hv : v ∈ a := by
        have h : e v ∈ a.map e.toEmbedding := hve
        obtain ⟨x, hx, he⟩ := mem_map.mp h
        exact e.injective he ▸ hx
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hv⟩, rfl⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      obtain ⟨haP, hva⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_map.mpr ⟨a, haP, rfl⟩, mem_map.mpr ⟨v, hva, rfl⟩⟩
  change ((P.map e.finsetCongr.toEmbedding).filter (e v ∈ ·)).card = (P.filter (v ∈ ·)).card
  rw [he, card_map]

private theorem potential_map (e : V ≃ V) (c : I ≃ I) (P : S) (A : Assign) :
    upperPotential (P.map e.finsetCongr.toEmbedding) (A.map (relabelEntry e c).toEmbedding) =
      upperPotential P A := by
  unfold upperPotential
  rw [first_image, ← Finset.map_sdiff]
  let R := P \ A.image Prod.fst
  symm
  exact Fintype.sum_equiv e (fun v => PairDegree R v * PairDegree R v)
    (fun v => PairDegree (R.map e.finsetCongr.toEmbedding) v *
      PairDegree (R.map e.finsetCongr.toEmbedding) v) (fun v => by rw [degree_map])

theorem transfer (D : Circumstances) (e : V ≃ V) (c : I ≃ I) (P : S) (A : Assign)
    (hsub : ∀ b ∈ Pairs (Circumstances.M D), b.map e.symm.toEmbedding ∈ P)
    (hlarge : ∀ p ∈ A, ∀ T, Circumstances.c D T = c p.2 → Disjoint (T.1.map e.symm.toEmbedding) p.1)
    (hpairs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))
    {bound : Nat} (hlower : bound ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : upperPotential P A < bound) : False := by
  let Q := P.map e.finsetCongr.toEmbedding
  let mapped := A.map (relabelEntry e c).toEmbedding
  have hM : Pairs (Circumstances.M D) ⊆ Q := by
    intro b hb
    refine mem_map.mpr ⟨e.finsetCongr.symm b, hsub b hb, ?_⟩
    exact e.finsetCongr.apply_symm_apply b
  have hO (p : Finset V × I) (hp : p ∈ mapped) (T : ↑(Triples (Circumstances.M D)))
      (hT : Circumstances.c D T = p.2) : Disjoint T.1 p.1 := by
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hp
    have hz' := hlarge z hz T hT
    apply (disjoint_map e.symm.toEmbedding).mp
    change Disjoint (T.1.map e.symm.toEmbedding) (e.finsetCongr.symm (e.finsetCongr z.1))
    rw [e.finsetCongr.symm_apply_apply]
    exact hz'
  have hD : ∀ p ∈ mapped, ∀ q ∈ mapped, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    intro p hp q hq hne
    obtain ⟨p', hp', rfl⟩ := mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
    have hne' : p' ≠ q' := fun h => hne (congrArg (relabelEntry e c) h)
    obtain ⟨he, hd⟩ := hpairs p' hp' q' hq' hne'
    refine ⟨fun h => he (e.finsetCongr.injective h), ?_⟩
    intro h
    exact (disjoint_map e.toEmbedding).mpr (hd (c.injective h))
  have hB : upperPotential Q mapped < bound := by rwa [potential_map]
  exact C00EightProof_EightPotentialTransport.transfer D Q hM mapped hO hD hlower hB

end C00EightProof_EightPotentialLabels
end

section
/- Decode a checked numerical assignment and apply it to the actual pair graph. -/

open Finset E19H4Absorb7Pd9 C00EightProof_EightPotentialKernel
open private V B S I Assign Triples Pairs PairDegree phi
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightPotentialTransport (upperPotential)
open C00EightProof_EightQuadFourCheck (pairDegree incident)
open C00EightProof_EightPotentialKernel (vertices)
open C00EightProof_NormalizedCertificate (disjoint)

namespace C00EightProof_EightWitnessTransport

private def point (v : Nat) : V := ⟨v % 12, Nat.mod_lt _ (by decide)⟩

private def color (i : Nat) : I := ⟨i % 7, Nat.mod_lt _ (by decide)⟩

private def blockOf (p : Edge) : B := {point p.1, point p.2}

private def entryOf (p : Entry) : B × I := (blockOf p.1, color p.2)

private def graphOf (ps : List Edge) : S := (ps.map blockOf).toFinset

private def assignOf (ps : List Entry) : Assign := (ps.map entryOf).toFinset

private def ordered (p : Edge) : Prop := p.1 < p.2 ∧ p.2 < 12

private theorem point_val {v : Nat} (hv : v < 12) : (point v).val = v := Nat.mod_eq_of_lt hv

private theorem mem_blockOf {p : Edge} (hp : ordered p) (v : V) :
    v ∈ blockOf p ↔ incident v.val p = true := by
  have ha : p.1 < 12 := hp.1.trans hp.2
  simp only [blockOf, mem_insert, mem_singleton, incident, Bool.or_eq_true, beq_iff_eq]
  exact or_congr
    ⟨fun h => ((congrArg Fin.val h).trans (point_val ha)).symm, fun h => Fin.ext (h.symm.trans (point_val ha).symm)⟩
    ⟨fun h => ((congrArg Fin.val h).trans (point_val hp.2)).symm, fun h => Fin.ext (h.symm.trans (point_val hp.2).symm)⟩

private theorem block_injective {p q : Edge} (hp : ordered p) (hq : ordered q)
    (he : blockOf p = blockOf q) : p = q := by
  have hp1 : q.1 = p.1 ∨ q.2 = p.1 := by
    have hm : point p.1 ∈ blockOf q := he ▸ (mem_insert_self _ _)
    simpa only [incident, Bool.or_eq_true, beq_iff_eq, point_val (hp.1.trans hp.2)]
      using (mem_blockOf hq (point p.1)).mp hm
  have hp2 : q.1 = p.2 ∨ q.2 = p.2 := by
    have hm : point p.2 ∈ blockOf q := he ▸ (mem_insert_of_mem (mem_singleton_self _))
    simpa only [incident, Bool.or_eq_true, beq_iff_eq, point_val hp.2]
      using (mem_blockOf hq (point p.2)).mp hm
  have hp' := hp.1
  have hq' := hq.1
  exact Prod.ext (by omega) (by omega)

private theorem vertex_bit {p : Edge} (hp : ordered p) {v : V} (hv : v ∈ blockOf p) :
    (vertices p).testBit v.val = true := by
  have he := (mem_blockOf hp v).mp hv
  simp only [incident, Bool.or_eq_true, beq_iff_eq] at he
  rcases he with he | he <;>
    simp [vertices, Nat.testBit_or, he]

private theorem disjoint_blocks {p q : Edge} (hp : ordered p) (hq : ordered q)
    (h : disjoint (vertices p) (vertices q) = true) : Disjoint (blockOf p) (blockOf q) := by
  apply disjoint_left.mpr
  intro v hpv hqv
  have hzero : vertices p &&& vertices q = 0 := beq_iff_eq.mp h
  have ht := congrArg (fun n : Nat => n.testBit v.val) hzero
  simp [Nat.testBit_and, vertex_bit hp hpv, vertex_bit hq hqv] at ht

private theorem residual_eq {c : Case} (w : Witness c) (hord : ∀ e ∈ c.graph, ordered e) :
    graphOf c.graph \ (assignOf w.assignment).image Prod.fst = graphOf (residual c w.assignment) := by
  ext e
  constructor
  · intro he
    obtain ⟨hgraph, hnot⟩ := mem_sdiff.mp he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hgraph)
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    apply decide_eq_true
    intro ha
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
    exact hnot (mem_image.mpr ⟨entryOf a, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨a, ha, rfl⟩), congrArg blockOf he⟩)
  · intro he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hpG := (List.mem_filter.mp hp).1
    refine mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hpG, rfl⟩), ?_⟩
    intro ha
    obtain ⟨a, ha, he⟩ := mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hB := block_injective (hord _ (w.edges _ hb)) (hord _ hpG) he
    exact (of_decide_eq_true (List.mem_filter.mp hp).2) (List.mem_map.mpr ⟨b, hb, hB⟩)

private theorem degree_eq {ps : List Edge} (hn : ps.Nodup)
    (ho : ∀ e ∈ ps, ordered e) (v : V) :
    PairDegree (graphOf ps) v = pairDegree ps v.val := by
  let selected := ps.filter (incident v.val)
  have hm : ((graphOf ps).filter (v ∈ ·)) = (selected.map blockOf).toFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨hp, hv⟩ := mem_filter.mp he
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp', (mem_blockOf (ho p hp') v).mp hv⟩, rfl⟩)
    · intro he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      obtain ⟨hp, hv⟩ := List.mem_filter.mp hp
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
        (mem_blockOf (ho p hp) v).mpr hv⟩
  have hN : (selected.map blockOf).Nodup := (hn.filter _).map_on fun p hp q hq he =>
    block_injective (ho p (List.mem_filter.mp hp).1) (ho q (List.mem_filter.mp hq).1) he
  change ((graphOf ps).filter (v ∈ ·)).card = selected.length
  rw [hm, List.toFinset_card_of_nodup hN, List.length_map]

private theorem potential_eq {c : Case} (w : Witness c) (hn : c.graph.Nodup)
    (hord : ∀ e ∈ c.graph, ordered e) :
    upperPotential (graphOf c.graph) (assignOf w.assignment) = potential (residual c w.assignment) := by
  let ps := residual c w.assignment
  have hsub : ps ⊆ c.graph := fun e he => (List.mem_filter.mp he).1
  have hN : ps.Nodup := hn.filter _
  have hde (v : V) := degree_eq hN (fun e he => hord e (hsub he)) v
  unfold upperPotential
  rw [residual_eq w hord]
  simp only [ps] at hde
  simp only [hde]
  rw [Finset.sum_fin_eq_sum_range]
  unfold potential
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact sum_congr rfl fun v hv => by simp [Finset.mem_range.mp hv]

private theorem compatible_of_ne {p q : Entry} {a : List Entry}
    (h : a.Pairwise compatible) (hp : p ∈ a) (hq : q ∈ a) (hne : p ≠ q) : compatible p q := by
  have hs {p q : Entry} (h : compatible q p) : compatible p q := by
    refine ⟨h.1.symm, fun he => ?_⟩
    simpa only [disjoint, Nat.and_comm] using h.2 he.symm
  induction a with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hpx | hp'
    · subst hpx
      exact hfirst _ ((List.mem_cons.mp hq).resolve_left (fun he => hne he.symm))
    · rcases List.mem_cons.mp hq with hqx | hq'
      · subst hqx
        exact hs (hfirst _ hp')
      · exact ih htail hp' hq'

theorem contradiction_below (D : Circumstances) (e : V ≃ V) (k : I ≃ I)
    (c : Case) (w : Witness c) (hn : c.graph.Nodup) (ho : ∀ p ∈ c.graph, ordered p)
    (hsub : ∀ p ∈ Pairs (Circumstances.M D), p.map e.symm.toEmbedding ∈ graphOf c.graph)
    (hcover : ∀ T : ↑(Triples (Circumstances.M D)), ∀ v ∈ T.1.map e.symm.toEmbedding,
      let i := (k.symm (Circumstances.c D T)).val
      (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true)
    {limit : Nat} (hlower : limit ≤ phi (Circumstances.M D) (Circumstances.A D))
    (hbound : potential (residual c w.assignment) < limit) : False := by
  refine C00EightProof_EightPotentialLabels.transfer D e k (graphOf c.graph) (assignOf w.assignment)
    hsub ?_ ?_ hlower ?_
  · intro a ha T hT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have he : k.symm (Circumstances.c D T) = color p.2 := by
      change Circumstances.c D T = k (color p.2) at hT
      rw [hT, Equiv.symm_apply_apply]
    have hpCol : (color p.2).val = p.2 := Nat.mod_eq_of_lt (w.colors _ hp)
    have hAllowed := w.allowed _ hp
    have hzero : vertices p.1 &&& (c.rowMasks[p.2]! |||
        (if p.2 == c.distinguished then c.rowMasks[7]! else 0)) = 0 := beq_iff_eq.mp hAllowed
    apply disjoint_left.mpr
    intro v hv hv'
    have hbit := hcover T v hv
    rw [he, hpCol] at hbit
    dsimp only at hbit
    have hresult := congrArg (fun n : Nat => n.testBit v.val) hzero
    simp [Nat.testBit_and, vertex_bit (ho _ (w.edges _ hp)) hv'] at hresult
    simp only [Nat.testBit_or, beq_iff_eq, hresult.1, hresult.2, Bool.false_or] at hbit
    exact Bool.false_ne_true hbit
  · intro a ha b hb hne
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hpq := compatible_of_ne w.different hp hq (fun h => hne (congrArg entryOf h))
    have hop := ho _ (w.edges _ hp)
    have hoq := ho _ (w.edges _ hq)
    refine ⟨fun h => hpq.1 (block_injective hop hoq h), ?_⟩
    intro he
    have hc := congrArg Fin.val he
    change (color p.2).val = (color q.2).val at hc
    have hpc : (color p.2).val = p.2 := Nat.mod_eq_of_lt (w.colors _ hp)
    have hqc : (color q.2).val = q.2 := Nat.mod_eq_of_lt (w.colors _ hq)
    rw [hpc, hqc] at hc
    exact disjoint_blocks hop hoq (hpq.2 hc)
  · rw [potential_eq w hn ho]
    exact hbound

theorem contradiction_of_witness (D : Circumstances) (e : V ≃ V) (k : I ≃ I)
    (c : Case) (w : Witness c) (hn : c.graph.Nodup) (ho : ∀ p ∈ c.graph, ordered p)
    (hsub : ∀ p ∈ Pairs (Circumstances.M D), p.map e.symm.toEmbedding ∈ graphOf c.graph)
    (hcover : ∀ T : ↑(Triples (Circumstances.M D)), ∀ v ∈ T.1.map e.symm.toEmbedding,
      let i := (k.symm (Circumstances.c D T)).val
      (c.rowMasks[i]! ||| (if i == c.distinguished then c.rowMasks[7]! else 0)).testBit v.val = true)
    (hlower : 90 ≤ phi (Circumstances.M D) (Circumstances.A D)) : False :=
  contradiction_below D e k c w hn ho hsub hcover hlower w.bound

end C00EightProof_EightWitnessTransport
end

section
/- Encode a pair by its two ordered point labels, preserving
incidence and the pair degree count. -/

open Finset C00EightProof_EncodedFamily
open scoped Classical

namespace C00EightProof_PairCoordinates

variable {V : Type} [DecidableEq V]

private noncomputable def points (l : V ↪ Fin 12) (p : Finset V) : List Nat :=
  (p.map ⟨fun v => (l v).val, fun _ _ h => l.injective (Fin.ext h)⟩).sort

private theorem point_mem (l : V ↪ Fin 12) (p : Finset V) (i : Nat) :
    i ∈ points l p ↔ ∃ v ∈ p, (l v).val = i := by
  rw [points, mem_sort, mem_map]
  rfl

private theorem two_points (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    ∃ a b : Nat, points l p = [a, b] ∧ a < b ∧ b < 12 := by
  have hlen : (points l p).length = 2 := by rw [points, length_sort, card_map, hp]
  have hsort : (points l p).Pairwise (· < ·) := by unfold points; exact (sortedLT_sort _).pairwise
  rcases he : points l p with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  all_goals try simp [he] at hlen
  refine ⟨a, b, rfl, ?_, ?_⟩
  · rw [he] at hsort
    exact (List.pairwise_cons.mp hsort).1 b (by simp)
  · obtain ⟨v, _, e⟩ := (point_mem l p b).mp (by simp [he])
    exact e ▸ (l v).isLt

private noncomputable def pair (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) : Nat × Nat :=
  (Classical.choose (two_points l p hp), Classical.choose (Classical.choose_spec (two_points l p hp)))

private theorem pair_spec (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    points l p = [(pair l p hp).1, (pair l p hp).2] ∧
      (pair l p hp).1 < (pair l p hp).2 ∧ (pair l p hp).2 < 12 :=
  Classical.choose_spec (Classical.choose_spec (two_points l p hp))

theorem ordered (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    (pair l p hp).1 < (pair l p hp).2 ∧ (pair l p hp).2 < 12 :=
  (pair_spec l p hp).2

theorem encodes (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) :
    Encodes l [(pair l p hp).1, (pair l p hp).2] p := by
  rw [← (pair_spec l p hp).1]
  exact point_mem l p

theorem mem_iff (l : V ↪ Fin 12) (p : Finset V) (hp : p.card = 2) (v : V) :
    (l v).val = (pair l p hp).1 ∨ (l v).val = (pair l p hp).2 ↔ v ∈ p := by
  have h := encodes l p hp (l v).val
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rw [h]
  exact ⟨fun ⟨u, hu, he⟩ => l.injective (Fin.ext he) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

theorem pair_injective (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    Function.Injective (fun p : P => pair l p.1 (hp p.1 p.2)) := by
  intro p q he
  apply Subtype.ext
  ext v
  change pair l p.1 (hp _ p.2) = pair l q.1 (hp _ q.2) at he
  rw [← mem_iff l p.1 (hp p.1 p.2), ← mem_iff l q.1 (hp q.1 q.2), he]

private def incident (v : Nat) (e : Nat × Nat) : Bool := e.1 == v || e.2 == v

private noncomputable def allPairs (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    List (Nat × Nat) :=
  P.attach.toList.map fun p => pair l p.1 (hp p.1 p.2)

theorem nodup (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) :
    (allPairs l P hp).Nodup :=
  (nodup_toList _).map (pair_injective l P hp)

theorem degree (l : V ↪ Fin 12) (P : Finset (Finset V)) (hp : ∀ p ∈ P, p.card = 2) (v : V) :
    ((allPairs l P hp).filter (incident (l v).val)).length = (P.filter (v ∈ ·)).card := by
  unfold allPairs
  rw [List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  apply card_bij (fun z _ => z.1)
  · intro p ha
    have h := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
    simp only [Function.comp_apply, incident, Bool.or_eq_true, beq_iff_eq] at h
    exact mem_filter.mpr ⟨p.2, (mem_iff l p.1 (hp _ p.2) v).mp (h.imp Eq.symm Eq.symm)⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro p hpv
    let p' : P := ⟨p, (mem_filter.mp hpv).1⟩
    refine ⟨p', List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_toList.mpr (mem_attach _ _), ?_⟩), rfl⟩
    have h := (mem_iff l p (hp _ p'.2) v).mpr (mem_filter.mp hpv).2
    simpa only [Function.comp_apply, incident, Bool.or_eq_true, beq_iff_eq] using (h.imp Eq.symm Eq.symm)

end C00EightProof_PairCoordinates
end

section
/- Every actual pair belongs to the pruned maximal graph. -/

open Finset E19H4Absorb7Pd9 C00EightProof_NormalizedCertificate C00EightProof_EncodedFamily
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Pairs Triples pd td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.L Circumstances.core Circumstances.frame
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private suba2_pair_deg_ge_14
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightProof_EightQuadFourCheck (pairs pairDegree incident blockDegree edgeMask prunePairs)
open C00EightProof_NormalizedCertificate (block disjoint fold_vertices_test)
open C00EightProof_EightWitnessTransport (point point_val blockOf graphOf ordered)

namespace C00EightProof_EightGraphTransport

theorem in_pairs (p : Nat × Nat) :
    p ∈ pairs ↔ ordered p := by
  rcases p with ⟨a, b⟩
  unfold pairs ordered
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, d, hd, rfl, rfl⟩
    rw [List.mem_range'_1] at hd
    omega
  · rintro ⟨hab, hb⟩
    exact ⟨a, by omega, b, List.mem_range'_1.mpr (by omega), rfl, rfl⟩

theorem graph_properties (core : List Block) (forbidden : Nat) :
    (C00EightProof_EightPairPruning.pairGraph core forbidden).Nodup ∧
    ∀ e ∈ C00EightProof_EightPairPruning.pairGraph core forbidden, ordered e := by
  let source := pairs.filter fun e => disjoint (edgeMask e) forbidden
  have hsub := C00EightProof_EightPairPruning.prune_subset core 66 source
  have hN : pairs.Nodup := by decide +kernel
  exact ⟨hsub.nodup (hN.filter _), fun e he =>
    (in_pairs e).mp (List.mem_filter.mp (hsub.subset he)).1⟩

private theorem indexed_block {l : V ≃ V} (a : B) (ha : a.card = 2) :
    blockOf (C00EightProof_PairCoordinates.pair l.toEmbedding a ha) = a.map l.toEmbedding := by
  let e := C00EightProof_PairCoordinates.pair l.toEmbedding a ha
  have ho := C00EightProof_PairCoordinates.ordered l.toEmbedding a ha
  have hpoint (n : Nat) (hn : n < 12) : (point n).val = n := point_val hn
  ext v
  simp only [blockOf, mem_insert, mem_singleton, mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hv
    have hv' : v.val = e.1 ∨ v.val = e.2 := by
      rcases hv with h | h
      · exact Or.inl ((congrArg Fin.val h).trans (hpoint _ (ho.1.trans ho.2)))
      · exact Or.inr ((congrArg Fin.val h).trans (hpoint _ ho.2))
    refine ⟨l.symm v, (C00EightProof_PairCoordinates.mem_iff l.toEmbedding a ha (l.symm v)).mp ?_, by simp⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hv'
  · rintro ⟨u, hu, rfl⟩
    rcases (C00EightProof_PairCoordinates.mem_iff l.toEmbedding a ha u).mpr hu with h | h
    · exact Or.inl (Fin.ext (h.trans (hpoint _ (ho.1.trans ho.2)).symm))
    · exact Or.inr (Fin.ext (h.trans (hpoint _ ho.2).symm))

private theorem block_degree {l : V ≃ V} {rows : List (List Nat)} {actual : List B}
    (he : List.Forall₂ (Encodes l.toEmbedding) rows actual) (v : V) :
    blockDegree (rows.map block) (l v).val = (actual.filter (v ∈ ·)).length := by
  induction he with
  | nil => rfl
  | @cons r b rs bs enc _ ih =>
    have hv : (l v).val ∈ r ↔ v ∈ b := by
      rw [enc]
      exact ⟨fun ⟨u, hu, he⟩ => l.injective (Fin.ext he) ▸ hu, fun h => ⟨v, h, rfl⟩⟩
    have hbit : (block r).vertices.testBit (l v).val = decide (v ∈ b) := by
      simp only [block, fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem, hv]
    have hmask : ((block r).vertices &&& (1 <<< (l v).val) != 0) = decide (v ∈ b) := by
      have h := Nat.and_two_pow (block r).vertices (l v).val
      rw [Nat.one_shiftLeft, h, hbit]
      by_cases hv' : v ∈ b <;> simp [hv']
    simp only [blockDegree, List.map_cons, List.filter_cons] at ih ⊢
    by_cases hvb : v ∈ b <;> simp [hmask, hvb, ih]

set_option maxHeartbeats 1500000 in
theorem actual_pairs (D : Circumstances) (l : V ≃ V)
    {rows : List (List Nat)} {actual : List B} {forbidden : Nat}
    (henc : List.Forall₂ (Encodes l.toEmbedding) rows actual)
    (hN : actual.Nodup) (hset : actual.toFinset = Triples (Circumstances.M D))
    (havoid : ∀ p ∈ Pairs (Circumstances.M D), ∀ hp : p.card = 2,
      disjoint (edgeMask (C00EightProof_PairCoordinates.pair l.toEmbedding p hp)) forbidden = true) :
    (∀ p ∈ Pairs (Circumstances.M D), p.map l.toEmbedding ∈
      graphOf (C00EightProof_EightPairPruning.pairGraph (rows.map block) forbidden)) ∧
    ∀ v : V, pd (Circumstances.M D) v ≤
      pairDegree (C00EightProof_EightPairPruning.pairGraph (rows.map block) forbidden) (l v).val := by
  let M := Circumstances.M D
  let P := Pairs M
  let sz (p : B) (h : p ∈ P) : p.card = 2 := (mem_filter.mp h).2
  let ps := C00EightProof_PairCoordinates.allPairs l.toEmbedding P sz
  let core := rows.map block
  let possible := pairs.filter fun e => disjoint (edgeMask e) forbidden
  have hfrom (e : Nat × Nat) (he : e ∈ ps) :
      ∃ p ∈ P, ∃ hp : p.card = 2, e = C00EightProof_PairCoordinates.pair l.toEmbedding p hp := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    exact ⟨p.1, p.2, sz _ p.2, rfl⟩
  have hsubset : ps ⊆ possible := by
    intro e he
    obtain ⟨p, hp, h2, rfl⟩ := hfrom e he
    exact List.mem_filter.mpr ⟨(in_pairs _).mpr (C00EightProof_PairCoordinates.ordered l.toEmbedding p h2),
      havoid p hp h2⟩
  have hpd (v : V) : pairDegree ps (l v).val = pd M v := by
    have hdeg := C00EightProof_PairCoordinates.degree l.toEmbedding P sz v
    have hinc : incident (l v).val = C00EightProof_PairCoordinates.incident (l v).val := by
      funext p; unfold incident C00EightProof_PairCoordinates.incident
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, beq_iff_eq, eq_comm]
    change (ps.filter (incident (l v).val)).length = ((Pairs M).filter (v ∈ ·)).card
    simpa only [hinc, ps, P, Pairs, filter_filter, Equiv.coe_toEmbedding] using hdeg
  have htd (v : V) : blockDegree core (l v).val = td M v := by
    rw [block_degree henc, ← List.toFinset_card_of_nodup (hN.filter (v ∈ ·))]
    change ((actual.filter (v ∈ ·)).toFinset).card = ((Triples M).filter (v ∈ ·)).card
    simp only [List.toFinset_filter, hset, Triples, filter_filter, decide_eq_true_eq, M]
  have hsum (e : Nat × Nat) (he : e ∈ ps) :
      14 ≤ (pairDegree ps e.1 + blockDegree core e.1) +
        (pairDegree ps e.2 + blockDegree core e.2) := by
    obtain ⟨p, hp, h2, rfl⟩ := hfrom e he
    let g := C00EightProof_PairCoordinates.pair l.toEmbedding p h2
    have ho := C00EightProof_PairCoordinates.ordered l.toEmbedding p h2
    let u := l.symm (point g.1)
    let v := l.symm (point g.2)
    have hu : (l u).val = g.1 := by simp only [u, Equiv.apply_symm_apply]; exact point_val (ho.1.trans ho.2)
    have hv : (l v).val = g.2 := by simp only [v, Equiv.apply_symm_apply]; exact point_val ho.2
    have hne : u ≠ v := fun h => ho.1.ne (hu.symm.trans ((congrArg (fun z => (l z).val) h).trans hv))
    have hp' : ({u, v} : B) = p := by
      rw [← Finset.map_inj (f := l.toEmbedding), map_insert, map_singleton, ← indexed_block p h2]
      simp [u, v, blockOf, g]
    change 14 ≤ (pairDegree ps g.1 + blockDegree core g.1) +
      (pairDegree ps g.2 + blockDegree core g.2)
    rw [← hu, ← hv, hpd, hpd, htd, htd]
    exact suba2_pair_deg_ge_14 (Circumstances.frame D) (Circumstances.core D) hne (hp'.symm ▸ hp)
  have hn := C00EightProof_PairCoordinates.nodup l.toEmbedding P sz
  have hpN : possible.Nodup := (show pairs.Nodup by decide +kernel).filter _
  have hdom (e : Nat × Nat) (he : e ∈ possible) : e.1 < 12 ∧ e.2 < 12 := by
    have ho := (in_pairs e).mp (List.mem_filter.mp he).1
    exact ⟨ho.1.trans ho.2, ho.2⟩
  have hp := C00EightProof_EightPairPruning.prune_superset core 66 ps possible hn hpN hdom hsubset hsum
  refine ⟨?_, fun v => ?_⟩
  · intro p hp'
    have hP : p ∈ P := hp'
    let e := C00EightProof_PairCoordinates.pair l.toEmbedding p (sz p hP)
    have he : e ∈ ps := List.mem_map.mpr ⟨⟨p, hP⟩, mem_toList.mpr (mem_attach _ _), rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hp he, indexed_block p (sz p hP)⟩)
  · rw [← hpd]
    exact C00EightProof_EightPairPruning.degree_after_prune core 66 ps possible hn hpN hdom hsubset hsum _
  
end C00EightProof_EightGraphTransport
end

section
/- The extra large blocks of the enclosing frame have total budget
at most fourteen minus three per core quad. -/

open Finset E19QuadTight E19H4Absorb7Pd9
open private QuadFrame.enoughLarge QuadFrame.budget QuadFrame.maxSize QuadFrame.hasQuad
  QuadFrame.fullSupport QuadCore.subset pairDegree
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S Triples Pairs PairDegree pd rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.frame Circumstances.core
  Circumstances.x Circumstances.A Circumstances.valid Circumstances.assignedThree Circumstances.residualSix
  Circumstances.labels
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00EightProof_EightFrameBudget

private def extra (D : Circumstances) : S := Triples (Circumstances.L D) \ Triples (Circumstances.M D)

private def quads (blocks : S) : S := blocks.filter fun b => b.card = 4

private def cost (A : S) : Nat := 2 * A.card + 3 * (quads A).card

theorem extra_bounds (D : Circumstances) (h8 : (Triples (Circumstances.M D)).card = 8) :
    (extra D).Nonempty ∧
      cost (extra D) ≤ 14 - 3 * (quads (Triples (Circumstances.M D))).card ∧
      (∀ b ∈ extra D, (b.card = 3 ∨ b.card = 4) ∧ Circumstances.x D ∉ b) ∧
      (Triples (Circumstances.M D) ∪ extra D).biUnion id = univ ∧
      ∃ b ∈ Triples (Circumstances.M D) ∪ extra D, b.card = 4 := by
  let L := Circumstances.L D
  let M := Circumstances.M D
  let x := Circumstances.x D
  let C := Triples M
  let E := extra D
  let T := Triples L
  have hsub : C ⊆ T := fun b hb =>
    mem_filter.mpr ⟨QuadCore.subset (Circumstances.core D) (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hunion : C ∪ E = T := by
    change C ∪ (T \ C) = T
    rw [union_comm, sdiff_union_of_subset hsub]
  have hd : Disjoint C E := by
    apply disjoint_left.mpr
    intro b hb he
    exact (mem_sdiff.mp he).2 hb
  have hsize : 9 ≤ T.card := QuadFrame.enoughLarge (Circumstances.frame D)
  have hsum : C.card + E.card = T.card := by rw [← hunion, card_union_of_disjoint hd]
  have hEqQ : quads T = quads L := by
    ext b
    simp only [quads, T, Triples, mem_filter]
    exact ⟨fun ⟨⟨hb, _⟩, h4⟩ => ⟨hb, h4⟩,
      fun ⟨hb, h4⟩ => ⟨⟨hb, by omega⟩, h4⟩⟩
  have hqsplit : (quads C).card + (quads E).card = (quads L).card := by
    have hdis : Disjoint (quads C) (quads E) :=
      disjoint_left.mpr fun b hb he => disjoint_left.mp hd (mem_filter.mp hb).1 (mem_filter.mp he).1
    have hqunion : quads C ∪ quads E = quads L := by
      change (C.filter _) ∪ (E.filter _) = quads L
      rw [← filter_union, hunion]
      exact hEqQ
    rw [← hqunion, card_union_of_disjoint hdis]
  have hbudget : 2 * T.card + 3 * (quads L).card ≤ 30 := QuadFrame.budget (Circumstances.frame D)
  have hC8 : C.card = 8 := h8
  have hEpos : E.Nonempty := card_pos.mp (by omega)
  have hcost : cost E ≤ 14 - 3 * (quads C).card := by unfold cost; omega
  have hpd : pd M x = 9 := by
    have hs := residual_split (Circumstances.valid D) x
    have h6 := Circumstances.residualSix D
    have h3 := Circumstances.assignedThree D
    change rdeg M (Circumstances.A D) x + ac (Circumstances.A D) x = pd M x at hs
    change rdeg M (Circumstances.A D) x = 6 at h6
    change ac (Circumstances.A D) x = 3 at h3
    omega
  have hpdx : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  have hxhigh : 8 ≤ pairDegree M x := by omega
  obtain ⟨Q, _, _, huniq, _⟩ := unique_large_of_high (Circumstances.frame D) (Circumstances.core D) x hxhigh
  let distinguished := SubA2Frame.Tx (Circumstances.labels D)
  have hBx : x ∈ distinguished.1 := by rw [SubA2Frame.hTx_eq]; simp [x]
  have hshape (b : B) (hb : b ∈ E) : (b.card = 3 ∨ b.card = 4) ∧ x ∉ b := by
    have hbT : b ∈ T := (mem_sdiff.mp hb).1
    have hmin := (mem_filter.mp hbT).2
    have hmax := QuadFrame.maxSize (Circumstances.frame D) b (mem_filter.mp hbT).1
    refine ⟨by omega, fun hx => ?_⟩
    have he := (huniq b hbT hx).trans (huniq distinguished.1 (hsub distinguished.2) hBx).symm
    exact (mem_sdiff.mp hb).2 (he.symm ▸ distinguished.2)
  have hcover : (C ∪ E).biUnion id = univ := eq_univ_of_card _ (by simpa [hunion] using QuadFrame.fullSupport (Circumstances.frame D))
  obtain ⟨b, hb, h4⟩ := QuadFrame.hasQuad (Circumstances.frame D)
  exact ⟨hEpos, hcost, hshape, hcover, b, hunion.symm ▸ mem_filter.mpr ⟨hb, by omega⟩, h4⟩

end C00EightProof_EightFrameBudget
end

section
/- An eight-block core has seven clique rows and one distinguished triple. -/

open Finset E19H4Absorb7Pd9 C00EightProof_CliqueColumns C00EightProof_EncodedFamily C00EightProof_NormalizedCertificate
open scoped Classical
open private V B I Triples pd td Pairs rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.frame Circumstances.core
  Circumstances.oneLarge Circumstances.valid Circumstances.assignedThree Circumstances.residualSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hTx_eq SubA2Frame.hw34
  SubA2Frame.hw3x SubA2Frame.hw4x
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (linear)
open C00EightProof_NormalizedCertificate (block allPairs fold_vertices_test unionEdges quads disjoint)
open C00EightProof_CliqueFillingComplete (rowQuads)

namespace C00EightProof_EightNormalizedCase

variable (D : Circumstances)

private abbrev Tx : Large D := SubA2Frame.Tx (Circumstances.labels D)

private def clique (D : Circumstances) : Prop :=
  ∀ a b : Large D, a ≠ Tx D → b ≠ Tx D → a ≠ b → (a.1 ∩ b.1).Nonempty

private theorem tx_card : (Tx D).1.card = 3 := by
  let L := Circumstances.labels D
  rw [show (Tx D).1 = {Circumstances.x D, SubA2Frame.w3 L, SubA2Frame.w4 L} from SubA2Frame.hTx_eq L]
  have hx : Circumstances.x D ∉ ({SubA2Frame.w3 L, SubA2Frame.w4 L} : B) := by
    simp [Ne.symm (SubA2Frame.hw3x L), Ne.symm (SubA2Frame.hw4x L)]
  rw [card_insert_of_notMem hx, card_pair (SubA2Frame.hw34 L)]

private theorem no_x {T : Large D} (hT : T ≠ Tx D) : Circumstances.x D ∉ T.1 := by
  intro hx
  let x := Circumstances.x D
  let inc := (Triples (Circumstances.M D)).filter (x ∈ ·)
  have ht : (Tx D).1 ∈ inc := mem_filter.mpr ⟨(Tx D).2, by rw [SubA2Frame.hTx_eq]; simp [x]⟩
  have hp : T.1 ∈ inc := mem_filter.mpr ⟨T.2, hx⟩
  have hcard : inc.card = 1 := Circumstances.oneLarge D
  exact hT (Subtype.ext (card_le_one.mp (by omega : inc.card ≤ 1) _ hp _ ht))

private theorem tx_points (l : V ≃ V) (hx : (l (Circumstances.x D)).val = 11) :
    ∃ xs ∈ C00EightProof_EightPotentialEnumerate.triplesWithX, Encodes l.toEmbedding xs (Tx D).1 := by
  let a := (l (SubA2Frame.w3 (Circumstances.labels D))).val
  let b := (l (SubA2Frame.w4 (Circumstances.labels D))).val
  have ha : a < 11 := by
    have h12 := (l (SubA2Frame.w3 (Circumstances.labels D))).isLt
    have hn : a ≠ 11 := fun he => SubA2Frame.hw3x _ (l.injective (Fin.ext (he.trans hx.symm)))
    change a < 12 at h12
    omega
  have hb : b < 11 := by
    have h12 := (l (SubA2Frame.w4 (Circumstances.labels D))).isLt
    have hn : b ≠ 11 := fun he => SubA2Frame.hw4x _ (l.injective (Fin.ext (he.trans hx.symm)))
    change b < 12 at h12
    omega
  have hab : a ≠ b := fun he => SubA2Frame.hw34 _ (l.injective (Fin.ext he))
  refine ⟨[min a b, max a b, 11], ?_, ?_⟩
  · unfold C00EightProof_EightPotentialEnumerate.triplesWithX
    refine List.mem_map.mpr ⟨[min a b, max a b], ?_, rfl⟩
    have hmin : min a b < 11 := by omega
    have hmax : max a b < 11 := by omega
    have hlt : min a b < max a b := by omega
    exact List.mem_flatMap.mpr ⟨min a b, List.mem_range.mpr hmin, List.mem_filterMap.mpr
      ⟨max a b, List.mem_range.mpr hmax, by simp [hlt]⟩⟩
  · intro n
    rw [show (Tx D).1 = {Circumstances.x D, SubA2Frame.w3 _, SubA2Frame.w4 _} from SubA2Frame.hTx_eq _]
    have h : ∀ v : V, (l.toEmbedding v).val = (l v).val := fun _ => rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton, h]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      grind
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      grind

private structure Layout where
  row : Row → Large D
  injective : Function.Injective row
  notTx : ∀ i, row i ≠ Tx D
  exhaustive : ∀ T : Large D, T = Tx D ∨ ∃ i, T = row i
  palette : Row ≃ I
  color : ∀ i, palette i = Circumstances.c D (row i)
  columns : List Column
  template : columns ∈ C00EightProof_EightCanonicalColumns.templates
  label : V ≃ V
  label_x : (label (Circumstances.x D)).val = 11
  points : Row → List Nat
  points_enc : ∀ i, Encodes label.toEmbedding (points i) (row i).1
  points_mem : (List.ofFn points) ∈
    C00EightProof_EightPotentialEnumerate.coreRows (rowQuads row) columns
  txPoints : List Nat
  tx_mem : txPoints ∈ C00EightProof_EightPotentialEnumerate.triplesWithX
  tx_enc : Encodes label.toEmbedding txPoints (Tx D).1

set_option maxHeartbeats 1700000 in
theorem normalize (h8 : (Triples (Circumstances.M D)).card = 8) (hClique : clique D) :
    Nonempty (Layout D) := by
  let S := (univ : Finset (Large D)).erase (Tx D)
  have hS : S.card = 7 := by
    rw [show S = univ.erase (Tx D) by rfl, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_coe, h8]
  let e := S.equivFinOfCardEq hS
  let base (i : Row) : Large D := (e.symm i).1
  have hi : Function.Injective base := fun _ _ he => e.symm.injective (Subtype.ext he)
  have hNot (i : Row) : base i ≠ Tx D := (mem_erase.mp (e.symm i).2).1
  have hbc (i j : Row) (hne : i ≠ j) : ((base i).1 ∩ (base j).1).Nonempty :=
    hClique _ _ (hNot i) (hNot j) (fun h => hne (hi h))
  let x := Circumstances.x D
  obtain ⟨reindex, cols, hcols, hperm⟩ :=
    C00EightProof_EightCanonicalColumns.normalize base hi hbc x (fun i => no_x D (hNot i)) (by omega)
  let row := base ∘ reindex
  have hr := hi.comp reindex.injective
  have hNot' (i : Row) : row i ≠ Tx D := hNot (reindex i)
  obtain ⟨L⟩ := C00EightProof_CliqueSharedLabels.normalize row hr x (fun i => no_x D (hNot' i)) hperm
  let paint (i : Row) := Circumstances.c D (row i)
  have hPaint : Function.Injective paint := by
    intro i j h
    by_contra hn
    have hRow : row i ≠ row j := fun he => hn (hr he)
    exact Circumstances.proper D _ _ hRow (hClique _ _ (hNot' i) (hNot' j) hRow) h
  let palette := Equiv.ofBijective paint ((Fintype.bijective_iff_injective_and_card paint).mpr ⟨hPaint, rfl⟩)
  obtain ⟨xs, hx, henc⟩ := tx_points D L.label L.distinguished
  refine ⟨⟨row, hr, hNot', ?_, palette, fun _ => rfl, cols, hcols, L.label, L.distinguished,
    C00EightProof_CliqueFilledRows.points row cols, C00EightProof_CliqueFilledRows.encoded row L, ?_, xs, hx, henc⟩⟩
  · intro T
    by_cases h : T = Tx D
    · exact Or.inl h
    · let s : S := ⟨T, mem_erase.mpr ⟨h, mem_univ _⟩⟩
      exact Or.inr ⟨reindex.symm (e s), by simp [row, base, Function.comp_def, s]⟩
  · exact C00EightProof_CliqueFillingComplete.complete row x (fun i => no_x D (hNot' i)) hperm

end C00EightProof_EightNormalizedCase
end

section
/- The normalized layout preserves linearity, the quad count, and color coverage. -/

open Finset C00EightProof_CliqueColumns C00EightProof_EncodedFamily C00EightProof_NormalizedCertificate
  C00EightProof_EightNormalizedCase C00EightProof_CliqueFillingComplete
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.c Circumstances.core Circumstances.frame
  Circumstances.proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightColoring (Large)
open C00EightProof_EightCliques (large_max)
open C00EightProof_EightNormalizedCase (Tx tx_card)
open C00EightProof_NormalizedCertificate (block fold_vertices_test disjoint unionEdges)

namespace C00EightProof_EightLayoutFacts

variable {D : Circumstances}

private def actual (R : Layout D) : List B :=
  (List.ofFn fun i => (R.row i).1) ++ [(Tx D).1]

private def encoded (R : Layout D) : List (List Nat) :=
  List.ofFn R.points ++ [R.txPoints]

private def core (R : Layout D) : List Block := (encoded R).map block

private def mask (R : Layout D) : Nat := ((core R).map Block.edges).foldl (· ||| ·) 0

private noncomputable def distinguished (R : Layout D) : Row := R.palette.symm (Circumstances.c D (Tx D))

theorem actual_nodup (R : Layout D) : (actual R).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective (fun i j h =>
    R.injective (Subtype.ext h)), by simp, ?_⟩
  intro a ha b hb he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact R.notTx i (Subtype.ext (he.trans (List.mem_singleton.mp hb)))

theorem actual_set (R : Layout D) : (actual R).toFinset = Triples (Circumstances.M D) := by
  ext B
  rw [List.mem_toFinset, actual, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact (R.row i).2
    · rw [List.mem_singleton.mp h]
      exact (Tx D).2
  · intro hb
    rcases R.exhaustive ⟨B, hb⟩ with h | ⟨i, h⟩
    · exact Or.inr (List.mem_singleton.mpr (congrArg Subtype.val h))
    · exact Or.inl (List.mem_ofFn.mpr ⟨i, congrArg Subtype.val h.symm⟩)

theorem encoding (R : Layout D) : List.Forall₂ (Encodes R.label.toEmbedding) (encoded R) (actual R) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [encoded, actual], ?_⟩
  intro i hi hj
  simp only [encoded, actual, List.get_eq_getElem]
  by_cases h7 : i < 7
  · rw [List.getElem_append_left (by simp [h7]), List.getElem_append_left (by simp [h7]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact R.points_enc ⟨i, h7⟩
  · have hi7 : i = 7 := by simp [encoded] at hi; omega
    subst hi7
    rw [List.getElem_append_right (by simp : 7 ≤ (List.ofFn R.points).length),
      List.getElem_append_right (by simp : 7 ≤ (List.ofFn fun i => (R.row i).1).length)]
    simpa using R.tx_enc

theorem core_linear (R : Layout D) : (core R).Pairwise (fun a b => a.edges &&& b.edges = 0) := by
  apply family_mask_linear (encoding R)
  have hmem (b : B) (h : b ∈ actual R) : b ∈ Circumstances.L D :=
    QuadCore.subset (Circumstances.core D) (mem_filter.mp
      (show b ∈ Triples (Circumstances.M D) from actual_set R ▸ List.mem_toFinset.mpr h)).1
  exact (actual_nodup R).imp_of_mem (fun ha hb hne =>
    QuadFrame.linear (Circumstances.frame D) _ (hmem _ ha) _ (hmem _ hb) hne)

theorem union_mask (R : Layout D) : unionEdges (core R) = some (mask R) :=
  C00EightProof_MaskBridge.merge_fixed _ (core_linear R)

private theorem quad_count (bs : List B) (hs : ∀ b ∈ bs, 3 ≤ b.card ∧ b.card ≤ 4) :
    ((bs.map fun b => b.card - 3).sum) = (bs.filter fun b => b.card = 4).length := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    have h := hs b (List.mem_cons_self ..)
    have htail := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    by_cases h4 : b.card = 4
    · simp [h4, htail, Nat.add_comm]
    · have h3 : b.card = 3 := by omega
      simp [h3, htail]

theorem rows_quad_count (R : Layout D) :
    rowQuads R.row = ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card := by
  have hs (b : B) (hb : b ∈ actual R) : 3 ≤ b.card ∧ b.card ≤ 4 := by
    have hb' : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
    exact ⟨(mem_filter.mp hb').2, large_max D ⟨b, hb'⟩⟩
  calc
    rowQuads R.row = (((actual R).map fun b => b.card - 3).sum) := by
      have hm : List.ofFn (fun i => (R.row i).1) =
          (List.finRange 7).map (fun i => (R.row i).1) := by
        rw [List.finRange, List.map_ofFn]
        rfl
      simp only [rowQuads, actual, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, tx_card D, Nat.sub_self, Nat.add_zero, hm, List.map_map, Function.comp_def]
    _ = ((actual R).filter fun b => b.card = 4).length := quad_count _ hs
    _ = ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card := by
      rw [← List.toFinset_card_of_nodup ((actual_nodup R).filter _), List.toFinset_filter, actual_set]
      simp only [decide_eq_true_eq]

private theorem label_bit {R : Layout D} {xs : List Nat} {b : B}
    (h : Encodes R.label.toEmbedding xs b) (v : V) :
    (block xs).vertices.testBit (R.label v).val = decide (v ∈ b) := by
  have hv : (R.label v).val ∈ xs ↔ v ∈ b := by
    rw [h]
    exact ⟨fun ⟨u, hu, he⟩ => R.label.injective (Fin.ext he) ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
  simp only [block, fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem, hv]

theorem mask_at (R : Layout D) (i : Row) :
    ((core R).map Block.vertices).toArray[i.val]! = (block (R.points i)).vertices := by
  simp only [core, encoded]; fin_cases i <;> rfl

theorem mask_last (R : Layout D) :
    ((core R).map Block.vertices).toArray[7]! = (block R.txPoints).vertices := by
  simp [core, encoded, List.map_append, List.map_ofFn, List.getElem_append_right, getElem!_pos]

theorem distinguished_disjoint (R : Layout D) :
    disjoint ((core R).map Block.vertices).toArray[(distinguished R).val]!
      (block R.txPoints).vertices = true := by
  let i := distinguished R
  have hcolor : Circumstances.c D (R.row i) = Circumstances.c D (Tx D) := by
    rw [← R.color i]
    exact R.palette.apply_symm_apply _
  have hd : Disjoint (R.row i).1 (Tx D).1 := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact Circumstances.proper D _ _ (R.notTx i) ⟨v, mem_inter.mpr ⟨hv, hv'⟩⟩ hcolor
  rw [mask_at]
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hn : n < 12
  · let v := R.label.symm ⟨n, hn⟩
    have he : (R.label v).val = n := by simp [v]
    rw [← he, label_bit (R.points_enc i), label_bit R.tx_enc]
    by_cases hv : v ∈ (R.row i).1
    · simp [hv, fun ht => disjoint_left.mp hd hv ht]
    · simp [hv]
  · have hx (xs : List Nat) (b : B) (h : Encodes R.label.toEmbedding xs b) :
        (block xs).vertices.testBit n = false := by
      unfold block
      rw [fold_vertices_test, Nat.zero_testBit, Bool.false_or, List.contains_eq_mem]
      apply decide_eq_false
      intro hm
      obtain ⟨v, _, he⟩ := (h n).mp hm
      exact hn (he ▸ (R.label v).isLt)
    rw [hx _ _ (R.points_enc i)]
    rfl

theorem covers (R : Layout D) (T : Large D) (v : V)
    (hv : v ∈ T.1.map R.label.toEmbedding) :
    let i := (R.palette.symm (Circumstances.c D T)).val
    (((core R).map Block.vertices).toArray[i]! |||
      (if i == (distinguished R).val then ((core R).map Block.vertices).toArray[7]! else 0)).testBit v.val = true := by
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  rcases R.exhaustive T with rfl | ⟨i, rfl⟩
  · change ((_ ||| (if (distinguished R).val == (distinguished R).val then _ else 0)).testBit
      (R.label w).val) = true
    rw [beq_self_eq_true, if_pos rfl, mask_last, Nat.testBit_or, label_bit R.tx_enc w]
    simp [hw]
  · have hi : R.palette.symm (Circumstances.c D (R.row i)) = i := by
      rw [← R.color i, Equiv.symm_apply_apply]
    dsimp only
    rw [hi, mask_at, Nat.testBit_or, Equiv.coe_toEmbedding, label_bit (R.points_enc i) w]
    simp [hw]

end C00EightProof_EightLayoutFacts
end

section
/- A checked witness table excludes a core with eight large blocks. -/

open Finset E19H4Absorb7Pd9 C00EightProof_EncodedFamily C00EightProof_NormalizedCertificate
  C00EightProof_EightNormalizedCase C00EightProof_EightLayoutFacts C00EightProof_EightPotentialEnumerate
open private QuadFrame.linear QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Pairs Triples pd rdeg ac
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.L Circumstances.M Circumstances.A Circumstances.frame
  Circumstances.core Circumstances.valid Circumstances.x Circumstances.residualSix
  Circumstances.assignedThree colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00EightProof_EightNormalizedCase (tx_card clique)
open C00EightProof_EightFrameBudget (extra)
open C00EightProof_NormalizedCertificate (block edge pairMasks disjoint quads fold_vertices_test)
open C00EightProof_EightPotentialEnumerate (checkTx checkQuad checkGraph)
open C00EightProof_EightQuadFourCheck (pairDegree edgeMask)

namespace C00EightProof_EightApplyTable

variable {D : Circumstances}

private theorem disjoint_mask {a b : Nat} (ha : a &&& b = 0) : disjoint a b = true :=
  beq_iff_eq.mpr ha

private theorem linear_against_pair (R : Layout D) {p : B} (hp : p ∈ Pairs (Circumstances.M D))
    (hp2 : p.card = 2) :
    disjoint (edgeMask (C00EightProof_PairCoordinates.pair R.label.toEmbedding p hp2)) (mask R) = true := by
  let pair := C00EightProof_PairCoordinates.pair R.label.toEmbedding p hp2
  have ho := C00EightProof_PairCoordinates.ordered R.label.toEmbedding p hp2
  have hb : (block [pair.1, pair.2]).edges = edgeMask pair := by
    change pair.1 < pair.2 ∧ pair.2 < 12 at ho
    simp only [block, pairMasks, edge, edgeMask, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil, Nat.zero_or]
    simp [ho.1, Nat.not_lt_of_ge ho.1.le, Nat.min_eq_left ho.1.le, Nat.max_eq_right ho.1.le]
  apply disjoint_mask
  rw [← hb, Nat.and_comm]
  apply C00EightProof_MaskBridge.fold_edges_avoids _ _ (by simp)
  intro a ha
  rw [core, masks_eq_of_family_encoding (encoding R)] at ha
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
  have hbc : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb'
  have hne : b ≠ p := fun h => by
    have h3 := (mem_filter.mp hbc).2
    rw [h, hp2] at h3
    omega
  apply mask_linear (enumerate_encodes R.label.toEmbedding b)
    (C00EightProof_PairCoordinates.encodes R.label.toEmbedding p hp2)
  exact QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hbc).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hp).1) hne

private theorem extra_pair (R : Layout D) {p Q : B} (hp : p ∈ Pairs (Circumstances.M D))
    (hp2 : p.card = 2) (hQ : Q ∈ Circumstances.L D) (h4 : Q.card = 4) :
    disjoint (edgeMask (C00EightProof_PairCoordinates.pair R.label.toEmbedding p hp2))
      ((block (enumerate R.label.toEmbedding Q)).edges) = true := by
  let pair := C00EightProof_PairCoordinates.pair R.label.toEmbedding p hp2
  have ho := C00EightProof_PairCoordinates.ordered R.label.toEmbedding p hp2
  have hb : (block [pair.1, pair.2]).edges = edgeMask pair := by
    change pair.1 < pair.2 ∧ pair.2 < 12 at ho
    simp only [block, pairMasks, edge, edgeMask, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, List.foldl_cons, List.foldl_nil, Nat.zero_or]
    simp [ho.1, Nat.not_lt_of_ge ho.1.le, Nat.min_eq_left ho.1.le, Nat.max_eq_right ho.1.le]
  rw [← hb]
  apply disjoint_mask
  apply mask_linear (C00EightProof_PairCoordinates.encodes R.label.toEmbedding p hp2)
    (enumerate_encodes R.label.toEmbedding Q)
  exact QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp hp).1) _ hQ (fun h => by
      have he := congrArg Finset.card h
      omega)

private theorem extra_compatible (R : Layout D) {Q : B}
    (hQ : Q ∈ Circumstances.L D) (hN : Q ∉ Triples (Circumstances.M D))
    (hx : Circumstances.x D ∉ Q) :
    disjoint (mask R) (block (enumerate R.label.toEmbedding Q)).edges = true ∧
    disjoint (block (enumerate R.label.toEmbedding Q)).vertices (1 <<< 11) = true := by
  constructor
  · apply disjoint_mask
    apply C00EightProof_MaskBridge.fold_edges_avoids _ _ (by simp)
    intro a ha
    rw [core, masks_eq_of_family_encoding (encoding R)] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hbc : b ∈ Triples (Circumstances.M D) := actual_set R ▸ List.mem_toFinset.mpr hb
    apply mask_linear (enumerate_encodes R.label.toEmbedding b) (enumerate_encodes R.label.toEmbedding Q)
    exact QuadFrame.linear (Circumstances.frame D) _
      (QuadCore.subset (Circumstances.core D) (mem_filter.mp hbc).1) _ hQ (fun he => hN (he ▸ hbc))
  · apply disjoint_mask
    apply C00EightProof_MaskBridge.avoids_vertex
    intro hm
    obtain ⟨v, hv, he⟩ := (enumerate_encodes R.label.toEmbedding Q 11).mp hm
    have hvx : v = Circumstances.x D := R.label.injective (Fin.ext (he.trans R.label_x.symm))
    exact hx (hvx ▸ hv)

private theorem apply_graph (R : Layout D) (hc : colorSize D = 2)
    (h8 : (Triples (Circumstances.M D)).card = 8)
    {tab : C00EightProof_EightPotentialKernel.Table} {forbidden : Nat}
    (hcheck : checkGraph tab (core R) (block R.txPoints) forbidden = true)
    (havoid : ∀ p ∈ Pairs (Circumstances.M D), ∀ hp : p.card = 2,
      disjoint (edgeMask (C00EightProof_PairCoordinates.pair R.label.toEmbedding p hp)) forbidden = true) : False := by
  let graph := pairGraph (core R) forbidden
  have hpd : pd (Circumstances.M D) (Circumstances.x D) = 9 := by
    have hs := residual_split (Circumstances.valid D) (Circumstances.x D)
    rw [Circumstances.residualSix D, Circumstances.assignedThree D] at hs
    omega
  obtain ⟨hp, hdeg⟩ := C00EightProof_EightGraphTransport.actual_pairs D R.label (encoding R)
    (actual_nodup R) (actual_set R) havoid
  have h9 := hdeg (Circumstances.x D)
  rw [hpd, R.label_x] at h9
  obtain ⟨w⟩ := some_witness hcheck h9 (distinguished R).isLt (distinguished_disjoint R)
  obtain ⟨hN, hOrder⟩ := C00EightProof_EightGraphTransport.graph_properties (core R) forbidden
  exact C00EightProof_EightWitnessTransport.contradiction_of_witness D R.label.symm R.palette _ w hN hOrder
    (by simpa only [Equiv.symm_symm, core] using hp) (by simpa only [Equiv.symm_symm] using covers R)
    (C00EightProof_EightPotentialTransport.lower_eight D hc h8)

set_option maxHeartbeats 1800000 in
theorem impossible (D : Circumstances) (hc : colorSize D = 2)
    (h8 : (Triples (Circumstances.M D)).card = 8) (hclique : clique D)
    {table : C00EightProof_EightPotentialKernel.Table} {q : Nat}
    (hCount : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card = q)
    (hCheck : checkWindow table q 0 55 = true) : False := by
  obtain ⟨R⟩ := C00EightProof_EightNormalizedCase.normalize D h8 hclique
  have hq := (rows_quad_count R).trans hCount
  have hRows := R.points_mem
  rw [hq] at hRows
  have h := check_layout hCheck R.template hRows R.tx_mem
  unfold checkTx at h
  have hCore : ((List.ofFn R.points).map block ++ [block R.txPoints]) = core R := by
    simp [core, encoded]
  simp only [hCore, union_mask R] at h
  by_cases hz : q = 0
  · have he := C00EightProof_EightFrameBudget.extra_bounds D h8
    obtain ⟨Q, hQ, h4⟩ := he.2.2.2.2
    have hN : Q ∉ Triples (Circumstances.M D) := by
      intro hQ'
      have hQmem : Q ∈ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := mem_filter.mpr ⟨hQ', h4⟩
      have hpos := card_pos.mpr ⟨Q, hQmem⟩
      rw [hCount, hz] at hpos
      omega
    have hExt : Q ∈ extra D := (mem_union.mp hQ).resolve_left hN
    have hQ' : Q ∈ Circumstances.L D := (mem_filter.mp (mem_sdiff.mp hExt).1).1
    have hx := (he.2.2.1 Q hExt).2
    let extraBlock := block (enumerate R.label.toEmbedding Q)
    have hMem : extraBlock ∈ quads := by
      apply quad_of_encoding (enumerate_encodes _ _) h4
      intro v hv
      have hn : (R.label v).val ≠ 11 := fun he =>
        hx (R.label.injective (Fin.ext (R.label_x.trans he.symm)).symm ▸ hv)
      have hv12 : (R.label v).val < 12 := (R.label v).isLt
      simp only [Equiv.coe_toEmbedding]; omega
    have hep := extra_compatible R hQ' hN hx
    rw [if_pos hz] at h
    have h_extra := List.all_eq_true.mp h extraBlock hMem
    unfold checkQuad at h_extra
    simp only [extraBlock, hep.1, hep.2, Bool.and_self, if_true] at h_extra
    apply apply_graph R hc h8 h_extra
    intro p hp hp2
    apply disjoint_mask
    rw [Nat.and_or_distrib_left, beq_iff_eq.mp (linear_against_pair R hp hp2),
      beq_iff_eq.mp (extra_pair R hp hp2 hQ' h4)]
    rfl
  · rw [if_neg hz] at h
    exact apply_graph R hc h8 h (fun _ hp hp2 => linear_against_pair R hp hp2)

end C00EightProof_EightApplyTable
end

open Finset
open private Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances.M from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private quadCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2

private def Certificate (q : Nat) : Prop :=
  ∃ table : C00EightProof_EightPotentialKernel.Table, C00EightProof_EightPotentialEnumerate.checkWindow table q 0 55 = true

def H1 : Prop := Certificate 0
def H2 : Prop := Certificate 1
def H3 : Prop := Certificate 2 ∧ Certificate 3
def H4 : Prop := Certificate 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h0 h1 h23 h4 D hc hs h8 hclique
  have hq : quadCount D ≤ 4 := hs.2.2.2
  have hcert : ∀ k ≤ 4, Certificate k := by
    intro k hk
    interval_cases k
    · exact h0
    · exact h1
    · exact h23.1
    · exact h23.2
    · exact h4
  obtain ⟨table, check⟩ := hcert (quadCount D) hq
  exact C00EightProof_EightApplyTable.impossible D hc h8 hclique rfl check

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2
