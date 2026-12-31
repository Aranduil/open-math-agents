import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Verify one quarter of the color group search on frozen lists of group data. -/

open private C00NormalizedCertificate.Block C00NormalizedCertificate.Block.mk
  C00H1QuadGeometryCheck.Row C00H1QuadGeometryCheck.Family
  C00H1QuadGeometryCheck.additions C00H1QuadGeometryCheck.compatible C00H1QuadGeometryCheck.meets
  C00H1QuadGeometryCheck.missed C00H1QuadGeometryCheck.pairsOK C00H1QuadGeometryCheck.rowEdges
  C00H1FastGeometry.eligibleSingletons C00H1FastGeometry.candidateTable C00H1FastGeometry.grouped
  C00H1CachedGeometry.entry C00H1CachedGeometry.prepare
  C00H1CachedGeometry.Entry C00H1CachedGeometry.cacheAt
  C00H1CachedGeometry.Entry.quads C00H1CachedGeometry.Entry.rows C00H1CachedGeometry.Entry.edges
  C00H1CachedGeometry.checkCached C00H1QuadGeometryCheck.checkLayout C00H1QuadGeometryCheck.vertices
  C00FinitePairings.check
  C00H1QuadGeometryCheck.c0Rows C00H1QuadGeometryCheck.quadCount
  C00H1QuadGeometryCheck.combinedEdges C00H1QuadGeometryCheck.orderedAfter
  C00H1QuadGeometryCheck.groupKey C00NormalizedCertificate.disjoint from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1FastGeometry (eligibleSingletons candidateTable grouped)
open C00H1CachedGeometry (Entry cacheAt checkCached entry prepare)
open C00H1CachedGeometry.Entry (quads rows edges)
open C00FinitePairings (check)
open C00H1QuadGeometryCheck (vertices Row Family additions compatible meets missed pairsOK rowEdges checkLayout c0Rows quadCount combinedEdges orderedAfter groupKey)
open C00NormalizedCertificate (Block disjoint)
open C00NormalizedCertificate.Block (mk)
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.checkQuarter
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.quarter from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1 (checkQuarter quarter)

namespace QuarterSearch

private structure Item where
  mask : Nat
  key : Nat
  cost : Nat
  points : List Nat
  deriving DecidableEq

private def item (e : Entry) : Item := ⟨edges e, groupKey (rows e), quads e, (rows e).map vertices⟩

private def later (q : Nat) (t h : Item) : Bool :=
  Nat.blt t.key h.key && Nat.beq (Nat.land h.mask t.mask) 0 && Nat.ble (h.cost + t.cost) q

/- The loops below use the list recursor directly, so that the kernel evaluates each step once. -/
private noncomputable def select (p : Item → Bool) (k : List Item → Bool) (xs : List Item) :
    List Item → Bool :=
  List.rec (motive := fun _ => List Item → Bool) (fun acc => k acc)
    (fun x _ next acc => Bool.rec (next acc) (next (x :: acc)) (p x)) xs

private noncomputable def every (f : Item → Bool) (xs : List Item) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ next => Bool.rec false next (f x)) xs

private noncomputable def force (n : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun m _ => k (m + 1)) n

private noncomputable def search : Nat → Nat → List Nat → List Item → Bool
  | 0, q, ps, _ => !Nat.beq q 0 || check ps.length (ps.length - 7) ps
  | d + 1, q, ps, xs => every (fun t =>
      force (q - t.cost) fun r => select (later q t) (search d r (ps ++ t.points)) xs []) xs

private noncomputable def start (part q used : Nat) (ps : List Nat) (xs : List Item) : Bool :=
  select (fun h => Nat.beq (Nat.land h.mask used) 0 && Nat.ble h.cost q)
    (fun ys => every (fun t =>
      !(Nat.beq (Nat.land t.mask used) 0 && Nat.ble t.cost q) ||
        force (q - t.cost) fun r => select (later q t) (search 3 r (ps ++ t.points)) ys [])
      (quarter part xs)) xs []

private theorem select_eq (p : Item → Bool) (k : List Item → Bool) (xs acc : List Item) :
    select p k xs acc = k ((xs.filter p).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have step : select p k (x :: xs) acc =
        Bool.rec (select p k xs acc) (select p k xs (x :: acc)) (p x) := rfl
    rw [step]
    cases h : p x <;> simp [h, ih]

private theorem every_eq (f : Item → Bool) (xs : List Item) : every f xs = xs.all f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : every f (x :: xs) = Bool.rec false (every f xs) (f x) := rfl
    rw [step]
    cases h : f x <;> simp [h, ih]

private theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by
  cases n <;> rfl

private theorem disjoint_or {a b c : Nat} (h : disjoint a (b ||| c) = true) :
    a &&& b = 0 ∧ a &&& c = 0 := by
  have h' : a &&& (b ||| c) = 0 := by simpa [disjoint] using h
  rw [Nat.and_or_distrib_left] at h'
  exact Nat.or_eq_zero_iff.mp h'

private theorem search_sound (cache : Nat → List Entry) (n : Nat) {q used k : Nat}
    {current : Family} {xs : List Item}
    (hx : ∀ e ∈ cache 2, quads e ≤ q → k < groupKey (rows e) →
      disjoint (edges e) used = true → item e ∈ xs)
    (h : search n q (current.map vertices) xs = true) :
    checkCached cache (List.replicate n 2) q used (some (2, k)) current = true := by
  induction n generalizing q used k current xs with
  | zero =>
    by_cases hq : q = 0
    · subst q
      simpa [search, checkCached, checkLayout] using h
    · simp [checkCached, hq]
  | succ n ih =>
    rw [List.replicate_succ, checkCached]
    refine List.all_eq_true.mpr fun e he => ?_
    split
    next hp =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, orderedAfter, bne_self_eq_false,
        Bool.false_or] at hp
      obtain ⟨⟨hq, hk⟩, hd⟩ := hp
      rw [search, every_eq] at h
      have ht := List.all_eq_true.mp h (item e) (hx e he hq hk hd)
      rw [force_eq, select_eq, List.append_nil] at ht
      simp only [item, ← List.map_append] at ht
      refine ih (fun f hf hfq hfk hfd => ?_) ht
      obtain ⟨hu, hm⟩ := disjoint_or hfd
      refine List.mem_reverse.mpr (List.mem_filter.mpr
        ⟨hx f hf (hfq.trans (Nat.sub_le _ _)) (hk.trans hfk) (by simp [disjoint, hu]), ?_⟩)
      have hc : quads f + quads e ≤ q := by omega
      simp [later, item, hm, hc, hfk, Nat.blt_eq]
    next => rfl

private theorem quarter_map {α β : Type} (f : α → β) (part : Nat) (xs : List α) :
    quarter part (xs.map f) = (quarter part xs).map f := by
  unfold quarter
  split <;> simp [List.map_drop, List.map_take]

private theorem quarter_sound (part : Nat) (cache : Nat → List Entry) (current : Family)
    (q used : Nat) (ps : List Nat) (xs : List Item) (hp : current.map vertices = ps)
    (hx : (cache 2).map item = xs) (h : start part q used ps xs = true) :
    ((quarter part (cache 2)).all fun e =>
      if decide ((quads e) ≤ q) && orderedAfter none 2 (rows e) && disjoint (edges e) used then
        checkCached cache [2, 2, 2] (q - (quads e)) (used ||| (edges e))
          (some (2, groupKey (rows e))) (current ++ (rows e))
      else true) = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  subst xs ps
  unfold start at h
  rw [select_eq, List.append_nil, every_eq, quarter_map] at h
  have mem (f : Entry) (hf : f ∈ cache 2) (hq : quads f ≤ q)
      (hd : edges f &&& used = 0) :
      item f ∈ (((cache 2).map item).filter fun h =>
        Nat.beq (Nat.land h.mask used) 0 && Nat.ble h.cost q).reverse := by
    refine List.mem_reverse.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem hf, ?_⟩)
    simp [item, hd, hq]
  split
  next hp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, orderedAfter, and_true] at hp
    obtain ⟨hq, hd⟩ := hp
    have hd' : edges e &&& used = 0 := by simpa [disjoint] using hd
    have ht := List.all_eq_true.mp h (item e) (List.mem_map_of_mem he)
    have hg : (Nat.beq (Nat.land (item e).mask used) 0 && Nat.ble (item e).cost q) = true := by
      simp [item, hd', hq]
    rw [hg, Bool.not_true, Bool.false_or, force_eq, select_eq, List.append_nil] at ht
    simp only [item, ← List.map_append] at ht
    refine search_sound cache 3 (fun f hf hfq hfk hfd => ?_) ht
    obtain ⟨hu, hm⟩ := disjoint_or hfd
    refine List.mem_reverse.mpr (List.mem_filter.mpr
      ⟨mem f hf (hfq.trans (Nat.sub_le _ _)) hu, ?_⟩)
    have hc : quads f + quads e ≤ q := by omega
    simp [later, item, hm, hc, hfk, Nat.blt_eq]
  next => rfl

/- A row together with its two intersection flags. -/
private structure Data where
  mask : Nat
  key : Nat
  cost : Nat
  hit : Bool
  full : Bool
  deriving DecidableEq

private def data (C S : Family) (r : Row) : Data :=
  ⟨rowEdges r, vertices r, r.2, !missed S r, C.all fun c => meets r c⟩

private def good (q : Nat) (a b : Data) : Bool :=
  Nat.beq (Nat.land a.key b.key) 0 && (Nat.blt a.key b.key && (Nat.ble (a.cost + b.cost) q &&
    ((a.hit || (b.hit && b.full)) && (b.hit || a.full))))

private def join (a b : Data) : Item :=
  ⟨Nat.lor a.mask b.mask, a.key, a.cost + b.cost, [a.key, b.key]⟩

private noncomputable def gather (p : Data → Bool) (f : Data → Item) (xs : List Data)
    (rest : List Item) : List Item :=
  List.rec (motive := fun _ => List Item) rest
    (fun x _ next => Bool.rec next (f x :: next) (p x)) xs

private noncomputable def pairs (q : Nat) (xs : List Data) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun a _ next => gather (good q a) (join a) xs next) xs

private theorem gather_eq (p : Data → Bool) (f : Data → Item) (xs : List Data)
    (rest : List Item) : gather p f xs rest = (xs.filter p).map f ++ rest := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : gather p f (x :: xs) rest =
        Bool.rec (gather p f xs rest) (f x :: gather p f xs rest) (p x) := rfl
    rw [step]
    cases h : p x <;> simp [h, ih]

private theorem pairs_eq (q : Nat) (xs : List Data) :
    pairs q xs = xs.flatMap fun a => (xs.filter (good q a)).map (join a) := by
  have main (ys : List Data) : List.rec (motive := fun _ => List Item) []
      (fun a _ next => gather (good q a) (join a) xs next) ys =
        ys.flatMap fun a => (xs.filter (good q a)).map (join a) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change gather (good q y) (join y) xs _ = _
      rw [gather_eq, ih, List.flatMap_cons]
  exact main xs

private theorem additions_two (fit : Row → Row → Bool) (xs : Family) :
    additions fit 2 xs = xs.flatMap fun a =>
      (xs.filter fun b => decide (vertices a < vertices b) && fit a b).map fun b => [a, b] := by
  simp only [additions, List.map_flatMap, List.map_cons, List.map_nil]
  exact congrArg (fun f => List.flatMap f xs) (funext fun a => List.map_eq_flatMap.symm)

private theorem meets_comm (a b : Row) : meets a b = meets b a := by
  simp [meets, disjoint, Nat.land_comm]

private theorem good_eq (C S : Family) (q : Nat) (a b : Row) :
    good q (data C S a) (data C S b) =
      ((decide (vertices a < vertices b) && !meets a b) &&
        (decide (quadCount [a, b] ≤ q) && [a, b].any (fun r => !missed S r) &&
          pairsOK C S [a, b])) := by
  have hC (r : Row) : (C.all fun c => meets r c) = C.all (meets r) := rfl
  have hq : quadCount [a, b] = a.2 + b.2 := by simp [quadCount]
  have hl : Nat.blt (vertices a) (vertices b) = decide (vertices a < vertices b) := by
    rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
  have hb : Nat.ble (a.2 + b.2) q = decide (a.2 + b.2 ≤ q) := by
    rw [Bool.eq_iff_iff]; simp
  have hm : Nat.beq (Nat.land (vertices a) (vertices b)) 0 = !meets a b := by
    rw [meets, Bool.not_not, Bool.eq_iff_iff]; simp [disjoint]
  simp only [good, data, hC, hq, hl, hb, hm, pairsOK, List.any_cons, List.any_nil, Bool.or_false]
  cases decide (vertices a < vertices b) <;> cases meets a b <;>
    cases decide (a.2 + b.2 ≤ q) <;> cases missed S a <;> cases missed S b <;>
    cases C.all (meets a) <;> cases C.all (meets b) <;> rfl

private theorem join_eq (C S : Family) (a b : Row) :
    join (data C S a) (data C S b) = item (entry [a, b]) := by
  have hm : combinedEdges [a, b] 0 = Nat.lor (rowEdges a) (rowEdges b) := by
    change (0 ||| rowEdges a) ||| rowEdges b = rowEdges a ||| rowEdges b
    rw [Nat.zero_or]
  have hq : quadCount [a, b] = a.2 + b.2 := by simp [quadCount]
  simp [join, data, item, entry, hm, hq, groupKey]

/- Replace the lazily filtered rows and the fixed blocks by evaluated lists. -/
private theorem cache_frozen {C C' S : Family} {q : Nat} {xs : List Data} {ys : List Item}
    (hC : C = C')
    (hx : ((candidateTable.filter fun a =>
      decide (a.2 ≤ q) && (C' ++ S).all (compatible a)).filter
        fun a => disjoint (rowEdges a) 0).map (data C' S) = xs)
    (h : pairs q xs = ys) : (cacheAt C S q 2).map item = ys := by
  subst C xs ys
  change (((additions (fun a b => !meets a b) 2 _).filter fun p =>
    decide (quadCount p ≤ q) && p.any (fun a => !missed S a) && pairsOK C' S p).map entry).map
      item = _
  rw [additions_two, pairs_eq, List.filter_flatMap, List.map_flatMap, List.map_flatMap,
    List.flatMap_map]
  congr 1
  funext a
  rw [List.filter_map, List.filter_filter, List.filter_map, List.map_map, List.map_map,
    List.map_map]
  congr 1
  · funext b
    exact (join_eq C' S a b).symm
  · congr 1
    funext b
    simp only [Function.comp, good_eq]
    exact Bool.and_comm _ _

private def fixed : Family := [(mk 0x7 0x4006, 0), (mk 0x38 0x20030000000000, 0), (mk 0x3c0 0x200300380000000000000000000, 1)]

private def singles : List Family := [
  [(mk 0x4a 0x40000048000, 0), (mk 0x92 0x80000000090000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x112 0x100000000110000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x212 0x200000000210000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0xa2 0x800000000000a0000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x122 0x100000000000120000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x222 0x200000000000220000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x8c 0x80088000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x10c 0x100108000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x20c 0x200208000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x54 0x40000050000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x64 0x40000000060000000, 0)]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem singles_eq : eligibleSingletons false true 1 2 = singles := by
  decide +kernel

private theorem fixed_eq : c0Rows false true = fixed := by
  decide +kernel

private def single0 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0xa2 0x800000000000a0000, 0)]

private def points0 : List Nat := [0x7, 0x38, 0x3c0, 0x4a, 0xa2]

private def rows0 : List Data := [
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, false, true⟩,
  ⟨0x200208000000, 0x20c, 0, false, true⟩,
  ⟨0x400408000000, 0x40c, 0, false, false⟩,
  ⟨0x800808000000, 0x80c, 0, false, false⟩,
  ⟨0x40000050000000, 0x54, 0, false, true⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x40000000060000000, 0x64, 0, true, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, true, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, true, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, false, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, false, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, false, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items0 : List Item := [
  ⟨0x100200208110000, 0x112, 0, [0x112, 0x20c]⟩,
  ⟨0x100400408110000, 0x112, 0, [0x112, 0x40c]⟩,
  ⟨0x100800808110000, 0x112, 0, [0x112, 0x80c]⟩,
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x400000100000440110000, 0x112, 0, [0x112, 0x444]⟩,
  ⟨0x800000100000840110000, 0x112, 0, [0x112, 0x844]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x800000000000000000100000c00110000, 0x112, 0, [0x112, 0xc04]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x200400408210000, 0x212, 0, [0x212, 0x40c]⟩,
  ⟨0x200800808210000, 0x212, 0, [0x212, 0x80c]⟩,
  ⟨0x400200000420210000, 0x212, 0, [0x212, 0x424]⟩,
  ⟨0x800200000820210000, 0x212, 0, [0x212, 0x824]⟩,
  ⟨0x400000200000440210000, 0x212, 0, [0x212, 0x444]⟩,
  ⟨0x800000200000840210000, 0x212, 0, [0x212, 0x844]⟩,
  ⟨0x400000000200000480210000, 0x212, 0, [0x212, 0x484]⟩,
  ⟨0x800000000200000880210000, 0x212, 0, [0x212, 0x884]⟩,
  ⟨0x400000000000200000500210000, 0x212, 0, [0x212, 0x504]⟩,
  ⟨0x800000000000200000900210000, 0x212, 0, [0x212, 0x904]⟩,
  ⟨0x800000000000000000200000c00210000, 0x212, 0, [0x212, 0xc04]⟩,
  ⟨0x400000000200480000210000, 0x212, 0, [0x212, 0x488]⟩,
  ⟨0x800000000200880000210000, 0x212, 0, [0x212, 0x888]⟩,
  ⟨0x400000000000200500000210000, 0x212, 0, [0x212, 0x508]⟩,
  ⟨0x800000000000200900000210000, 0x212, 0, [0x212, 0x908]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x400440200000000210000, 0x212, 0, [0x212, 0x460]⟩,
  ⟨0x800840200000000210000, 0x212, 0, [0x212, 0x860]⟩,
  ⟨0x400000000500200000000210000, 0x212, 0, [0x212, 0x520]⟩,
  ⟨0x800000000900200000000210000, 0x212, 0, [0x212, 0x920]⟩,
  ⟨0x800000000000000c00200000000210000, 0x212, 0, [0x212, 0xc20]⟩,
  ⟨0x800000000000c00000200000000210000, 0x212, 0, [0x212, 0xc40]⟩,
  ⟨0x800000000c00000000200000000210000, 0x212, 0, [0x212, 0xc80]⟩,
  ⟨0x800000c00000000000200000000210000, 0x212, 0, [0x212, 0xd00]⟩,
  ⟨0x800000000400880000410000, 0x412, 0, [0x412, 0x888]⟩,
  ⟨0x800840400000000410000, 0x412, 0, [0x412, 0x860]⟩,
  ⟨0x400800000000000880000500000, 0x502, 0, [0x502, 0x888]⟩,
  ⟨0x400000800840000000000500000, 0x502, 0, [0x502, 0x860]⟩,
  ⟨0x400000800000000000880000600000, 0x602, 0, [0x602, 0x888]⟩,
  ⟨0x400000000800840000000000600000, 0x602, 0, [0x602, 0x860]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x400000440080088000000, 0x8c, 0, [0x8c, 0x450]⟩,
  ⟨0x800000840080088000000, 0x8c, 0, [0x8c, 0x850]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x400000000000000600080088000000, 0x8c, 0, [0x8c, 0x610]⟩,
  ⟨0x800000000000000a00080088000000, 0x8c, 0, [0x8c, 0xa10]⟩,
  ⟨0x800000000000000000c00080088000000, 0x8c, 0, [0x8c, 0xc10]⟩,
  ⟨0x400440000080088000000, 0x8c, 0, [0x8c, 0x460]⟩,
  ⟨0x800840000080088000000, 0x8c, 0, [0x8c, 0x860]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x400000000000600000080088000000, 0x8c, 0, [0x8c, 0x620]⟩,
  ⟨0x800000000000a00000080088000000, 0x8c, 0, [0x8c, 0xa20]⟩,
  ⟨0x800000000000000c00000080088000000, 0x8c, 0, [0x8c, 0xc20]⟩,
  ⟨0x800000000000c00000000080088000000, 0x8c, 0, [0x8c, 0xc40]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x40100000060110000, 0x64, 0, [0x64, 0x112]⟩,
  ⟨0x40200000060210000, 0x64, 0, [0x64, 0x212]⟩,
  ⟨0x40400000060410000, 0x64, 0, [0x64, 0x412]⟩,
  ⟨0x40800000060810000, 0x64, 0, [0x64, 0x812]⟩,
  ⟨0x400000000040000000060500000, 0x64, 0, [0x64, 0x502]⟩,
  ⟨0x800000000040000000060900000, 0x64, 0, [0x64, 0x902]⟩,
  ⟨0x400000000000040000000060600000, 0x64, 0, [0x64, 0x602]⟩,
  ⟨0x800000000000040000000060a00000, 0x64, 0, [0x64, 0xa02]⟩,
  ⟨0x800000000000000040000000060c00000, 0x64, 0, [0x64, 0xc02]⟩,
  ⟨0x400000040000480060000000, 0x64, 0, [0x64, 0x488]⟩,
  ⟨0x800000040000880060000000, 0x64, 0, [0x64, 0x888]⟩,
  ⟨0x400000000040000500060000000, 0x64, 0, [0x64, 0x508]⟩,
  ⟨0x800000000040000900060000000, 0x64, 0, [0x64, 0x908]⟩,
  ⟨0x400000000000040000600060000000, 0x64, 0, [0x64, 0x608]⟩,
  ⟨0x800000000000040000a00060000000, 0x64, 0, [0x64, 0xa08]⟩,
  ⟨0x800000000000000040000c00060000000, 0x64, 0, [0x64, 0xc08]⟩,
  ⟨0x400000040480000060000000, 0x64, 0, [0x64, 0x490]⟩,
  ⟨0x800000040880000060000000, 0x64, 0, [0x64, 0x890]⟩,
  ⟨0x400000000040500000060000000, 0x64, 0, [0x64, 0x510]⟩,
  ⟨0x800000000040900000060000000, 0x64, 0, [0x64, 0x910]⟩,
  ⟨0x400000000000040600000060000000, 0x64, 0, [0x64, 0x610]⟩,
  ⟨0x800000000000040a00000060000000, 0x64, 0, [0x64, 0xa10]⟩,
  ⟨0x800000000000000040c00000060000000, 0x64, 0, [0x64, 0xc10]⟩,
  ⟨0x800000000c00000040000000060000000, 0x64, 0, [0x64, 0xc80]⟩,
  ⟨0x800000c00000000040000000060000000, 0x64, 0, [0x64, 0xd00]⟩,
  ⟨0x800c00000000000040000000060000000, 0x64, 0, [0x64, 0xe00]⟩,
  ⟨0x100200000120210000, 0x124, 0, [0x124, 0x212]⟩,
  ⟨0x400000000800480000810000, 0x488, 0, [0x488, 0x812]⟩,
  ⟨0x800400000000000480000900000, 0x488, 0, [0x488, 0x902]⟩,
  ⟨0x800000400000000000480000a00000, 0x488, 0, [0x488, 0xa02]⟩,
  ⟨0x400800840000480000000000, 0x488, 0, [0x488, 0x860]⟩,
  ⟨0x400440800000000810000, 0x460, 0, [0x460, 0x812]⟩,
  ⟨0x800000400440000000000900000, 0x460, 0, [0x460, 0x902]⟩,
  ⟨0x800000000400440000000000a00000, 0x460, 0, [0x460, 0xa02]⟩,
  ⟨0x800400440000880000000000, 0x460, 0, [0x460, 0x888]⟩]

private theorem single0_eq : (eligibleSingletons false true 1 2)[3 + 0]? = some single0 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows0_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single0).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single0)) = rows0 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs0_eq : pairs 0 rows0 = items0 := by
  decide +kernel

private theorem items0_eq :
    (cacheAt (c0Rows false true) single0 0 2).map item = items0 :=
  cache_frozen fixed_eq rows0_eq pairs0_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search0 : start 2 0 0x2003003800800200700000ec006 points0 items0 = true := by
  decide +kernel

private theorem checked0 : checkQuarter 2 0 = true := by
  unfold checkQuarter
  rw [single0_eq]
  exact quarter_sound _ _ _ 0 0x2003003800800200700000ec006 points0 _ (by decide +kernel) items0_eq search0

private def single1 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x122 0x100000000000120000, 0)]

private def points1 : List Nat := [0x7, 0x38, 0x3c0, 0x4a, 0x122]

private def rows1 : List Data := [
  ⟨0x80000000090000, 0x92, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, true, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, false, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, false, true⟩,
  ⟨0x400408000000, 0x40c, 0, false, false⟩,
  ⟨0x800808000000, 0x80c, 0, false, false⟩,
  ⟨0x40000050000000, 0x54, 0, false, true⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x40000000060000000, 0x64, 0, true, true⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, true, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, true, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, false, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, false, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, false, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items1 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x80200208090000, 0x92, 0, [0x92, 0x20c]⟩,
  ⟨0x80400408090000, 0x92, 0, [0x92, 0x40c]⟩,
  ⟨0x80800808090000, 0x92, 0, [0x92, 0x80c]⟩,
  ⟨0x200080000220090000, 0x92, 0, [0x92, 0x224]⟩,
  ⟨0x400080000420090000, 0x92, 0, [0x92, 0x424]⟩,
  ⟨0x800080000820090000, 0x92, 0, [0x92, 0x824]⟩,
  ⟨0x400000080000440090000, 0x92, 0, [0x92, 0x444]⟩,
  ⟨0x800000080000840090000, 0x92, 0, [0x92, 0x844]⟩,
  ⟨0x400000000000080000500090000, 0x92, 0, [0x92, 0x504]⟩,
  ⟨0x800000000000080000900090000, 0x92, 0, [0x92, 0x904]⟩,
  ⟨0x400000000000000080000600090000, 0x92, 0, [0x92, 0x604]⟩,
  ⟨0x800000000000000080000a00090000, 0x92, 0, [0x92, 0xa04]⟩,
  ⟨0x800000000000000000080000c00090000, 0x92, 0, [0x92, 0xc04]⟩,
  ⟨0x400000000000080500000090000, 0x92, 0, [0x92, 0x508]⟩,
  ⟨0x800000000000080900000090000, 0x92, 0, [0x92, 0x908]⟩,
  ⟨0x400000000000000080600000090000, 0x92, 0, [0x92, 0x608]⟩,
  ⟨0x800000000000000080a00000090000, 0x92, 0, [0x92, 0xa08]⟩,
  ⟨0x800000000000000000080c00000090000, 0x92, 0, [0x92, 0xc08]⟩,
  ⟨0x400440080000000090000, 0x92, 0, [0x92, 0x460]⟩,
  ⟨0x800840080000000090000, 0x92, 0, [0x92, 0x860]⟩,
  ⟨0x400000000000600080000000090000, 0x92, 0, [0x92, 0x620]⟩,
  ⟨0x800000000000a00080000000090000, 0x92, 0, [0x92, 0xa20]⟩,
  ⟨0x800000000000000c00080000000090000, 0x92, 0, [0x92, 0xc20]⟩,
  ⟨0x800000000000c00000080000000090000, 0x92, 0, [0x92, 0xc40]⟩,
  ⟨0x800000c00000000000080000000090000, 0x92, 0, [0x92, 0xd00]⟩,
  ⟨0x800c00000000000000080000000090000, 0x92, 0, [0x92, 0xe00]⟩,
  ⟨0x200400408210000, 0x212, 0, [0x212, 0x40c]⟩,
  ⟨0x200800808210000, 0x212, 0, [0x212, 0x80c]⟩,
  ⟨0x400200000420210000, 0x212, 0, [0x212, 0x424]⟩,
  ⟨0x800200000820210000, 0x212, 0, [0x212, 0x824]⟩,
  ⟨0x400000200000440210000, 0x212, 0, [0x212, 0x444]⟩,
  ⟨0x800000200000840210000, 0x212, 0, [0x212, 0x844]⟩,
  ⟨0x400000000200000480210000, 0x212, 0, [0x212, 0x484]⟩,
  ⟨0x800000000200000880210000, 0x212, 0, [0x212, 0x884]⟩,
  ⟨0x400000000000200000500210000, 0x212, 0, [0x212, 0x504]⟩,
  ⟨0x800000000000200000900210000, 0x212, 0, [0x212, 0x904]⟩,
  ⟨0x800000000000000000200000c00210000, 0x212, 0, [0x212, 0xc04]⟩,
  ⟨0x400000000200480000210000, 0x212, 0, [0x212, 0x488]⟩,
  ⟨0x800000000200880000210000, 0x212, 0, [0x212, 0x888]⟩,
  ⟨0x400000000000200500000210000, 0x212, 0, [0x212, 0x508]⟩,
  ⟨0x800000000000200900000210000, 0x212, 0, [0x212, 0x908]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x400440200000000210000, 0x212, 0, [0x212, 0x460]⟩,
  ⟨0x800840200000000210000, 0x212, 0, [0x212, 0x860]⟩,
  ⟨0x400000480200000000210000, 0x212, 0, [0x212, 0x4a0]⟩,
  ⟨0x800000880200000000210000, 0x212, 0, [0x212, 0x8a0]⟩,
  ⟨0x800000000000000c00200000000210000, 0x212, 0, [0x212, 0xc20]⟩,
  ⟨0x800000000000c00000200000000210000, 0x212, 0, [0x212, 0xc40]⟩,
  ⟨0x800000000c00000000200000000210000, 0x212, 0, [0x212, 0xc80]⟩,
  ⟨0x800000c00000000000200000000210000, 0x212, 0, [0x212, 0xd00]⟩,
  ⟨0x800000000000400900000410000, 0x412, 0, [0x412, 0x908]⟩,
  ⟨0x800840400000000410000, 0x412, 0, [0x412, 0x860]⟩,
  ⟨0x800400000000000900000480000, 0x482, 0, [0x482, 0x908]⟩,
  ⟨0x400800840000000000480000, 0x482, 0, [0x482, 0x860]⟩,
  ⟨0x400800000000000000900000600000, 0x602, 0, [0x602, 0x908]⟩,
  ⟨0x400000000800840000000000600000, 0x602, 0, [0x602, 0x860]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x400000440100108000000, 0x10c, 0, [0x10c, 0x450]⟩,
  ⟨0x800000840100108000000, 0x10c, 0, [0x10c, 0x850]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x400440000100108000000, 0x10c, 0, [0x10c, 0x460]⟩,
  ⟨0x800840000100108000000, 0x10c, 0, [0x10c, 0x860]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x800000000000c00000000100108000000, 0x10c, 0, [0x10c, 0xc40]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x40080000060090000, 0x64, 0, [0x64, 0x92]⟩,
  ⟨0x40200000060210000, 0x64, 0, [0x64, 0x212]⟩,
  ⟨0x40400000060410000, 0x64, 0, [0x64, 0x412]⟩,
  ⟨0x40800000060810000, 0x64, 0, [0x64, 0x812]⟩,
  ⟨0x400000040000000060480000, 0x64, 0, [0x64, 0x482]⟩,
  ⟨0x800000040000000060880000, 0x64, 0, [0x64, 0x882]⟩,
  ⟨0x400000000000040000000060600000, 0x64, 0, [0x64, 0x602]⟩,
  ⟨0x800000000000040000000060a00000, 0x64, 0, [0x64, 0xa02]⟩,
  ⟨0x800000000000000040000000060c00000, 0x64, 0, [0x64, 0xc02]⟩,
  ⟨0x400000040000480060000000, 0x64, 0, [0x64, 0x488]⟩,
  ⟨0x800000040000880060000000, 0x64, 0, [0x64, 0x888]⟩,
  ⟨0x400000000040000500060000000, 0x64, 0, [0x64, 0x508]⟩,
  ⟨0x800000000040000900060000000, 0x64, 0, [0x64, 0x908]⟩,
  ⟨0x400000000000040000600060000000, 0x64, 0, [0x64, 0x608]⟩,
  ⟨0x800000000000040000a00060000000, 0x64, 0, [0x64, 0xa08]⟩,
  ⟨0x800000000000000040000c00060000000, 0x64, 0, [0x64, 0xc08]⟩,
  ⟨0x400000040480000060000000, 0x64, 0, [0x64, 0x490]⟩,
  ⟨0x800000040880000060000000, 0x64, 0, [0x64, 0x890]⟩,
  ⟨0x400000000040500000060000000, 0x64, 0, [0x64, 0x510]⟩,
  ⟨0x800000000040900000060000000, 0x64, 0, [0x64, 0x910]⟩,
  ⟨0x400000000000040600000060000000, 0x64, 0, [0x64, 0x610]⟩,
  ⟨0x800000000000040a00000060000000, 0x64, 0, [0x64, 0xa10]⟩,
  ⟨0x800000000000000040c00000060000000, 0x64, 0, [0x64, 0xc10]⟩,
  ⟨0x800000000c00000040000000060000000, 0x64, 0, [0x64, 0xc80]⟩,
  ⟨0x800000c00000000040000000060000000, 0x64, 0, [0x64, 0xd00]⟩,
  ⟨0x800c00000000000040000000060000000, 0x64, 0, [0x64, 0xe00]⟩,
  ⟨0x802000000a0210000, 0xa4, 0, [0xa4, 0x212]⟩,
  ⟨0x400000000000800500000810000, 0x508, 0, [0x508, 0x812]⟩,
  ⟨0x400800000000000500000880000, 0x508, 0, [0x508, 0x882]⟩,
  ⟨0x800400000000000000500000a00000, 0x508, 0, [0x508, 0xa02]⟩,
  ⟨0x400000800840000500000000000, 0x508, 0, [0x508, 0x860]⟩,
  ⟨0x400440800000000810000, 0x460, 0, [0x460, 0x812]⟩,
  ⟨0x800400440000000000880000, 0x460, 0, [0x460, 0x882]⟩,
  ⟨0x800000000400440000000000a00000, 0x460, 0, [0x460, 0xa02]⟩,
  ⟨0x800000400440000900000000000, 0x460, 0, [0x460, 0x908]⟩]

private theorem single1_eq : (eligibleSingletons false true 1 2)[3 + 1]? = some single1 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows1_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single1).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single1)) = rows1 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs1_eq : pairs 0 rows1 = items1 := by
  decide +kernel

private theorem items1_eq :
    (cacheAt (c0Rows false true) single1 0 2).map item = items1 :=
  cache_frozen fixed_eq rows1_eq pairs1_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search1 : start 2 0 0x20030038010002007000016c006 points1 items1 = true := by
  decide +kernel

private theorem checked1 : checkQuarter 2 1 = true := by
  unfold checkQuarter
  rw [single1_eq]
  exact quarter_sound _ _ _ 0 0x20030038010002007000016c006 points1 _ (by decide +kernel) items1_eq search1

private def single2 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x222 0x200000000000220000, 0)]

private def points2 : List Nat := [0x7, 0x38, 0x3c0, 0x4a, 0x222]

private def rows2 : List Data := [
  ⟨0x80000000090000, 0x92, 0, true, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, true, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, true, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, false, true⟩,
  ⟨0x100108000000, 0x10c, 0, false, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, true⟩,
  ⟨0x400408000000, 0x40c, 0, false, false⟩,
  ⟨0x800808000000, 0x80c, 0, false, false⟩,
  ⟨0x40000050000000, 0x54, 0, false, true⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x40000000060000000, 0x64, 0, true, true⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, false, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items2 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x80200208090000, 0x92, 0, [0x92, 0x20c]⟩,
  ⟨0x80400408090000, 0x92, 0, [0x92, 0x40c]⟩,
  ⟨0x80800808090000, 0x92, 0, [0x92, 0x80c]⟩,
  ⟨0x100080000120090000, 0x92, 0, [0x92, 0x124]⟩,
  ⟨0x400080000420090000, 0x92, 0, [0x92, 0x424]⟩,
  ⟨0x800080000820090000, 0x92, 0, [0x92, 0x824]⟩,
  ⟨0x400000080000440090000, 0x92, 0, [0x92, 0x444]⟩,
  ⟨0x800000080000840090000, 0x92, 0, [0x92, 0x844]⟩,
  ⟨0x400000000000080000500090000, 0x92, 0, [0x92, 0x504]⟩,
  ⟨0x800000000000080000900090000, 0x92, 0, [0x92, 0x904]⟩,
  ⟨0x400000000000000080000600090000, 0x92, 0, [0x92, 0x604]⟩,
  ⟨0x800000000000000080000a00090000, 0x92, 0, [0x92, 0xa04]⟩,
  ⟨0x800000000000000000080000c00090000, 0x92, 0, [0x92, 0xc04]⟩,
  ⟨0x400000000000080500000090000, 0x92, 0, [0x92, 0x508]⟩,
  ⟨0x800000000000080900000090000, 0x92, 0, [0x92, 0x908]⟩,
  ⟨0x400000000000000080600000090000, 0x92, 0, [0x92, 0x608]⟩,
  ⟨0x800000000000000080a00000090000, 0x92, 0, [0x92, 0xa08]⟩,
  ⟨0x800000000000000000080c00000090000, 0x92, 0, [0x92, 0xc08]⟩,
  ⟨0x400440080000000090000, 0x92, 0, [0x92, 0x460]⟩,
  ⟨0x800840080000000090000, 0x92, 0, [0x92, 0x860]⟩,
  ⟨0x400000000500080000000090000, 0x92, 0, [0x92, 0x520]⟩,
  ⟨0x800000000900080000000090000, 0x92, 0, [0x92, 0x920]⟩,
  ⟨0x800000000000000c00080000000090000, 0x92, 0, [0x92, 0xc20]⟩,
  ⟨0x800000000000c00000080000000090000, 0x92, 0, [0x92, 0xc40]⟩,
  ⟨0x800000c00000000000080000000090000, 0x92, 0, [0x92, 0xd00]⟩,
  ⟨0x800c00000000000000080000000090000, 0x92, 0, [0x92, 0xe00]⟩,
  ⟨0x100200208110000, 0x112, 0, [0x112, 0x20c]⟩,
  ⟨0x100400408110000, 0x112, 0, [0x112, 0x40c]⟩,
  ⟨0x100800808110000, 0x112, 0, [0x112, 0x80c]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x400000100000440110000, 0x112, 0, [0x112, 0x444]⟩,
  ⟨0x800000100000840110000, 0x112, 0, [0x112, 0x844]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x800000000000000000100000c00110000, 0x112, 0, [0x112, 0xc04]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x800000000000000400a00000410000, 0x412, 0, [0x412, 0xa08]⟩,
  ⟨0x800840400000000410000, 0x412, 0, [0x412, 0x860]⟩,
  ⟨0x800000400000000000a00000480000, 0x482, 0, [0x482, 0xa08]⟩,
  ⟨0x400800840000000000480000, 0x482, 0, [0x482, 0x860]⟩,
  ⟨0x800400000000000000a00000500000, 0x502, 0, [0x502, 0xa08]⟩,
  ⟨0x400000800840000000000500000, 0x502, 0, [0x502, 0x860]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x400200208410000, 0x20c, 0, [0x20c, 0x412]⟩,
  ⟨0x800200208810000, 0x20c, 0, [0x20c, 0x812]⟩,
  ⟨0x400000000000200208480000, 0x20c, 0, [0x20c, 0x482]⟩,
  ⟨0x800000000000200208880000, 0x20c, 0, [0x20c, 0x882]⟩,
  ⟨0x400000000000000200208500000, 0x20c, 0, [0x20c, 0x502]⟩,
  ⟨0x800000000000000200208900000, 0x20c, 0, [0x20c, 0x902]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x400000440200208000000, 0x20c, 0, [0x20c, 0x450]⟩,
  ⟨0x800000840200208000000, 0x20c, 0, [0x20c, 0x850]⟩,
  ⟨0x400000000480200208000000, 0x20c, 0, [0x20c, 0x490]⟩,
  ⟨0x800000000880200208000000, 0x20c, 0, [0x20c, 0x890]⟩,
  ⟨0x400000000000500200208000000, 0x20c, 0, [0x20c, 0x510]⟩,
  ⟨0x800000000000900200208000000, 0x20c, 0, [0x20c, 0x910]⟩,
  ⟨0x800000000000000000c00200208000000, 0x20c, 0, [0x20c, 0xc10]⟩,
  ⟨0x400440000200208000000, 0x20c, 0, [0x20c, 0x460]⟩,
  ⟨0x800840000200208000000, 0x20c, 0, [0x20c, 0x860]⟩,
  ⟨0x400000480000200208000000, 0x20c, 0, [0x20c, 0x4a0]⟩,
  ⟨0x800000880000200208000000, 0x20c, 0, [0x20c, 0x8a0]⟩,
  ⟨0x400000000500000200208000000, 0x20c, 0, [0x20c, 0x520]⟩,
  ⟨0x800000000900000200208000000, 0x20c, 0, [0x20c, 0x920]⟩,
  ⟨0x800000000000000c00000200208000000, 0x20c, 0, [0x20c, 0xc20]⟩,
  ⟨0x800000000000c00000000200208000000, 0x20c, 0, [0x20c, 0xc40]⟩,
  ⟨0x800000000c00000000000200208000000, 0x20c, 0, [0x20c, 0xc80]⟩,
  ⟨0x800000c00000000000000200208000000, 0x20c, 0, [0x20c, 0xd00]⟩,
  ⟨0x40080000060090000, 0x64, 0, [0x64, 0x92]⟩,
  ⟨0x40100000060110000, 0x64, 0, [0x64, 0x112]⟩,
  ⟨0x40400000060410000, 0x64, 0, [0x64, 0x412]⟩,
  ⟨0x40800000060810000, 0x64, 0, [0x64, 0x812]⟩,
  ⟨0x400000040000000060480000, 0x64, 0, [0x64, 0x482]⟩,
  ⟨0x800000040000000060880000, 0x64, 0, [0x64, 0x882]⟩,
  ⟨0x400000000040000000060500000, 0x64, 0, [0x64, 0x502]⟩,
  ⟨0x800000000040000000060900000, 0x64, 0, [0x64, 0x902]⟩,
  ⟨0x800000000000000040000000060c00000, 0x64, 0, [0x64, 0xc02]⟩,
  ⟨0x400000040000480060000000, 0x64, 0, [0x64, 0x488]⟩,
  ⟨0x800000040000880060000000, 0x64, 0, [0x64, 0x888]⟩,
  ⟨0x400000000040000500060000000, 0x64, 0, [0x64, 0x508]⟩,
  ⟨0x800000000040000900060000000, 0x64, 0, [0x64, 0x908]⟩,
  ⟨0x400000000000040000600060000000, 0x64, 0, [0x64, 0x608]⟩,
  ⟨0x800000000000040000a00060000000, 0x64, 0, [0x64, 0xa08]⟩,
  ⟨0x800000000000000040000c00060000000, 0x64, 0, [0x64, 0xc08]⟩,
  ⟨0x400000040480000060000000, 0x64, 0, [0x64, 0x490]⟩,
  ⟨0x800000040880000060000000, 0x64, 0, [0x64, 0x890]⟩,
  ⟨0x400000000040500000060000000, 0x64, 0, [0x64, 0x510]⟩,
  ⟨0x800000000040900000060000000, 0x64, 0, [0x64, 0x910]⟩,
  ⟨0x400000000000040600000060000000, 0x64, 0, [0x64, 0x610]⟩,
  ⟨0x800000000000040a00000060000000, 0x64, 0, [0x64, 0xa10]⟩,
  ⟨0x800000000000000040c00000060000000, 0x64, 0, [0x64, 0xc10]⟩,
  ⟨0x800000000c00000040000000060000000, 0x64, 0, [0x64, 0xc80]⟩,
  ⟨0x800000c00000000040000000060000000, 0x64, 0, [0x64, 0xd00]⟩,
  ⟨0x800c00000000000040000000060000000, 0x64, 0, [0x64, 0xe00]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x400000000000000800600000810000, 0x608, 0, [0x608, 0x812]⟩,
  ⟨0x400000800000000000600000880000, 0x608, 0, [0x608, 0x882]⟩,
  ⟨0x400800000000000000600000900000, 0x608, 0, [0x608, 0x902]⟩,
  ⟨0x400000000800840000600000000000, 0x608, 0, [0x608, 0x860]⟩,
  ⟨0x400440800000000810000, 0x460, 0, [0x460, 0x812]⟩,
  ⟨0x800400440000000000880000, 0x460, 0, [0x460, 0x882]⟩,
  ⟨0x800000400440000000000900000, 0x460, 0, [0x460, 0x902]⟩,
  ⟨0x800000000400440000a00000000000, 0x460, 0, [0x460, 0xa08]⟩]

private theorem single2_eq : (eligibleSingletons false true 1 2)[3 + 2]? = some single2 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows2_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single2).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single2)) = rows2 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs2_eq : pairs 0 rows2 = items2 := by
  decide +kernel

private theorem items2_eq :
    (cacheAt (c0Rows false true) single2 0 2).map item = items2 :=
  cache_frozen fixed_eq rows2_eq pairs2_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search2 : start 2 0 0x20030038020002007000026c006 points2 items2 = true := by
  decide +kernel

private theorem checked2 : checkQuarter 2 2 = true := by
  unfold checkQuarter
  rw [single2_eq]
  exact quarter_sound _ _ _ 0 0x20030038020002007000026c006 points2 _ (by decide +kernel) items2_eq search2

private theorem quarterProof : (n : Nat) → n < 3 → checkQuarter 2 n = true
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | n + 3, h => False.elim (by omega)

end QuarterSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 :=
  fun i => QuarterSearch.quarterProof i.val i.isLt
