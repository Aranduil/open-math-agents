import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1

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
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.checkQuarter
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.quarter from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 (checkQuarter quarter)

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

private def fixed : Family := [(mk 0x7 0x4006, 0), (mk 0x38 0x20030000000000, 0), (mk 0x1c0 0x100180000000000000000000, 0)]

private def singles : List Family := [
  [(mk 0x4a 0x40000048000, 0), (mk 0x92 0x80000000090000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x112 0x100000000110000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0xa2 0x800000000000a0000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x122 0x100000000000120000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x8c 0x80088000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x10c 0x100108000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x54 0x40000050000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x64 0x40000000060000000, 0)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x292 0x200000000280000000290000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x492 0x400000000480000000490000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x892 0x800000000880000000890000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x312 0x200000000000300000000310000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x512 0x400000000000500000000510000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x912 0x800000000000900000000910000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x2a2 0x2000002800000000002a0000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x4a2 0x4000004800000000004a0000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x8a2 0x8000008800000000008a0000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x322 0x200000000300000000000320000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x522 0x400000000500000000000520000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x922 0x800000000900000000000920000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x28c 0x200000000000280288000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x48c 0x400000000000480488000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x88c 0x800000000000880888000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x30c 0x200000000000000300308000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x50c 0x400000000000000500508000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x90c 0x800000000000000900908000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x254 0x200000240000250000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x454 0x400000440000450000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x854 0x800000840000850000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x264 0x200240000000260000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x464 0x400440000000460000000, 1)],
  [(mk 0x4a 0x40000048000, 0), (mk 0x864 0x800840000000860000000, 1)]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem singles_eq : eligibleSingletons false false 1 2 = singles := by
  decide +kernel

private theorem fixed_eq : c0Rows false false = fixed := by
  decide +kernel

private def single0 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x50c 0x400000000000000500508000000, 1)]

private def points0 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x50c]

private def rows0 : List Data := [
  ⟨0x80000000090000, 0x92, 0, false, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, false, false⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, false, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, false, true⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, false⟩,
  ⟨0x400000000000420000, 0x422, 0, true, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, true, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, false, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, false, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x40000050000000, 0x54, 0, true, true⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x40000000060000000, 0x64, 0, true, true⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x200000000000240000000, 0x244, 0, true, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, true, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, true, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x200000240000000000000, 0x250, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, true, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, false, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x200240000000000000000, 0x260, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, false, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, true, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items0 : List Item := [
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x200000100000240110000, 0x112, 0, [0x112, 0x244]⟩,
  ⟨0x800000100000840110000, 0x112, 0, [0x112, 0x844]⟩,
  ⟨0x200000000100000280110000, 0x112, 0, [0x112, 0x284]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x200000000100280000110000, 0x112, 0, [0x112, 0x288]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x200240100000000110000, 0x112, 0, [0x112, 0x260]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x200000280100000000110000, 0x112, 0, [0x112, 0x2a0]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x400000000600000100000000110000, 0x112, 0, [0x112, 0x640]⟩,
  ⟨0x800000000a00000100000000110000, 0x112, 0, [0x112, 0xa40]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x400000600000000100000000110000, 0x112, 0, [0x112, 0x680]⟩,
  ⟨0x800000a00000000100000000110000, 0x112, 0, [0x112, 0xa80]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x800000400000840410000, 0x412, 0, [0x412, 0x844]⟩,
  ⟨0x800000000400880000410000, 0x412, 0, [0x412, 0x888]⟩,
  ⟨0x800000000000000400a00000410000, 0x412, 0, [0x412, 0xa08]⟩,
  ⟨0x100200000210120000, 0x122, 0, [0x122, 0x214]⟩,
  ⟨0x100800000810120000, 0x122, 0, [0x122, 0x814]⟩,
  ⟨0x200100000000240120000, 0x122, 0, [0x122, 0x244]⟩,
  ⟨0x800100000000840120000, 0x122, 0, [0x122, 0x844]⟩,
  ⟨0x200000100000000280120000, 0x122, 0, [0x122, 0x284]⟩,
  ⟨0x800000100000000880120000, 0x122, 0, [0x122, 0x884]⟩,
  ⟨0x800000000000100000000a00120000, 0x122, 0, [0x122, 0xa04]⟩,
  ⟨0x200000100000280000120000, 0x122, 0, [0x122, 0x288]⟩,
  ⟨0x800000100000880000120000, 0x122, 0, [0x122, 0x888]⟩,
  ⟨0x800000000000100000a00000120000, 0x122, 0, [0x122, 0xa08]⟩,
  ⟨0x200100240000000120000, 0x122, 0, [0x122, 0x250]⟩,
  ⟨0x400100440000000120000, 0x122, 0, [0x122, 0x450]⟩,
  ⟨0x800100840000000120000, 0x122, 0, [0x122, 0x850]⟩,
  ⟨0x200000100280000000120000, 0x122, 0, [0x122, 0x290]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x400000000600100000000000120000, 0x122, 0, [0x122, 0x640]⟩,
  ⟨0x800000000a00100000000000120000, 0x122, 0, [0x122, 0xa40]⟩,
  ⟨0x800000000000c00100000000000120000, 0x122, 0, [0x122, 0xc40]⟩,
  ⟨0x400000600000100000000000120000, 0x122, 0, [0x122, 0x680]⟩,
  ⟨0x800000a00000100000000000120000, 0x122, 0, [0x122, 0xa80]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x800400000000840420000, 0x422, 0, [0x422, 0x844]⟩,
  ⟨0x800000400000880000420000, 0x422, 0, [0x422, 0x888]⟩,
  ⟨0x800000000000400000a00000420000, 0x422, 0, [0x422, 0xa08]⟩,
  ⟨0x400800000000000840480000, 0x482, 0, [0x482, 0x844]⟩,
  ⟨0x800000400000000000a00000480000, 0x482, 0, [0x482, 0xa08]⟩,
  ⟨0x200000800000000000840300000, 0x302, 0, [0x302, 0x844]⟩,
  ⟨0x200800000000000880000300000, 0x302, 0, [0x302, 0x888]⟩,
  ⟨0x200000400000440000000300000, 0x302, 0, [0x302, 0x450]⟩,
  ⟨0x200000400440000000000300000, 0x302, 0, [0x302, 0x460]⟩,
  ⟨0x800000200000c00000000000000300000, 0x302, 0, [0x302, 0xc40]⟩,
  ⟨0x400000000800000000000840600000, 0x602, 0, [0x602, 0x844]⟩,
  ⟨0x400000800000000000880000600000, 0x602, 0, [0x602, 0x888]⟩,
  ⟨0x800400000500a0000, 0x54, 0, [0x54, 0xa2]⟩,
  ⟨0x100040000050120000, 0x54, 0, [0x54, 0x122]⟩,
  ⟨0x200040000050220000, 0x54, 0, [0x54, 0x222]⟩,
  ⟨0x400040000050420000, 0x54, 0, [0x54, 0x422]⟩,
  ⟨0x800040000050820000, 0x54, 0, [0x54, 0x822]⟩,
  ⟨0x200000000040000050280000, 0x54, 0, [0x54, 0x282]⟩,
  ⟨0x400000000040000050480000, 0x54, 0, [0x54, 0x482]⟩,
  ⟨0x800000000040000050880000, 0x54, 0, [0x54, 0x882]⟩,
  ⟨0x200000000000040000050300000, 0x54, 0, [0x54, 0x302]⟩,
  ⟨0x800000000000040000050900000, 0x54, 0, [0x54, 0x902]⟩,
  ⟨0x400000000000000040000050600000, 0x54, 0, [0x54, 0x602]⟩,
  ⟨0x800000000000000040000050a00000, 0x54, 0, [0x54, 0xa02]⟩,
  ⟨0x800000000000000000040000050c00000, 0x54, 0, [0x54, 0xc02]⟩,
  ⟨0x200000000040280050000000, 0x54, 0, [0x54, 0x288]⟩,
  ⟨0x800000000040880050000000, 0x54, 0, [0x54, 0x888]⟩,
  ⟨0x800000000000000040a00050000000, 0x54, 0, [0x54, 0xa08]⟩,
  ⟨0x200000280040000050000000, 0x54, 0, [0x54, 0x2a0]⟩,
  ⟨0x400000480040000050000000, 0x54, 0, [0x54, 0x4a0]⟩,
  ⟨0x800000880040000050000000, 0x54, 0, [0x54, 0x8a0]⟩,
  ⟨0x200000000300040000050000000, 0x54, 0, [0x54, 0x320]⟩,
  ⟨0x800000000900040000050000000, 0x54, 0, [0x54, 0x920]⟩,
  ⟨0x400000000000600040000050000000, 0x54, 0, [0x54, 0x620]⟩,
  ⟨0x800000000000a00040000050000000, 0x54, 0, [0x54, 0xa20]⟩,
  ⟨0x800000000000000c00040000050000000, 0x54, 0, [0x54, 0xc20]⟩,
  ⟨0x400000600000000040000050000000, 0x54, 0, [0x54, 0x680]⟩,
  ⟨0x800000a00000000040000050000000, 0x54, 0, [0x54, 0xa80]⟩,
  ⟨0x800000000c00000000040000050000000, 0x54, 0, [0x54, 0xc80]⟩,
  ⟨0x800a00000000000040000050000000, 0x54, 0, [0x54, 0xb00]⟩,
  ⟨0x800c00000000000000040000050000000, 0x54, 0, [0x54, 0xe00]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x40080000060090000, 0x64, 0, [0x64, 0x92]⟩,
  ⟨0x40100000060110000, 0x64, 0, [0x64, 0x112]⟩,
  ⟨0x40200000060210000, 0x64, 0, [0x64, 0x212]⟩,
  ⟨0x40400000060410000, 0x64, 0, [0x64, 0x412]⟩,
  ⟨0x40800000060810000, 0x64, 0, [0x64, 0x812]⟩,
  ⟨0x200000040000000060280000, 0x64, 0, [0x64, 0x282]⟩,
  ⟨0x400000040000000060480000, 0x64, 0, [0x64, 0x482]⟩,
  ⟨0x800000040000000060880000, 0x64, 0, [0x64, 0x882]⟩,
  ⟨0x200000000040000000060300000, 0x64, 0, [0x64, 0x302]⟩,
  ⟨0x800000000040000000060900000, 0x64, 0, [0x64, 0x902]⟩,
  ⟨0x400000000000040000000060600000, 0x64, 0, [0x64, 0x602]⟩,
  ⟨0x800000000000040000000060a00000, 0x64, 0, [0x64, 0xa02]⟩,
  ⟨0x800000000000000040000000060c00000, 0x64, 0, [0x64, 0xc02]⟩,
  ⟨0x200000040000280060000000, 0x64, 0, [0x64, 0x288]⟩,
  ⟨0x800000040000880060000000, 0x64, 0, [0x64, 0x888]⟩,
  ⟨0x800000000000040000a00060000000, 0x64, 0, [0x64, 0xa08]⟩,
  ⟨0x200000040280000060000000, 0x64, 0, [0x64, 0x290]⟩,
  ⟨0x400000040480000060000000, 0x64, 0, [0x64, 0x490]⟩,
  ⟨0x800000040880000060000000, 0x64, 0, [0x64, 0x890]⟩,
  ⟨0x200000000040300000060000000, 0x64, 0, [0x64, 0x310]⟩,
  ⟨0x800000000040900000060000000, 0x64, 0, [0x64, 0x910]⟩,
  ⟨0x400000000000040600000060000000, 0x64, 0, [0x64, 0x610]⟩,
  ⟨0x800000000000040a00000060000000, 0x64, 0, [0x64, 0xa10]⟩,
  ⟨0x800000000000000040c00000060000000, 0x64, 0, [0x64, 0xc10]⟩,
  ⟨0x400000600000040000000060000000, 0x64, 0, [0x64, 0x680]⟩,
  ⟨0x800000a00000040000000060000000, 0x64, 0, [0x64, 0xa80]⟩,
  ⟨0x800000000c00000040000000060000000, 0x64, 0, [0x64, 0xc80]⟩,
  ⟨0x800a00000000040000000060000000, 0x64, 0, [0x64, 0xb00]⟩,
  ⟨0x800c00000000000040000000060000000, 0x64, 0, [0x64, 0xe00]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x200000400000240410000, 0x244, 0, [0x244, 0x412]⟩,
  ⟨0x200400000000240420000, 0x244, 0, [0x244, 0x422]⟩,
  ⟨0x400200000000000240480000, 0x244, 0, [0x244, 0x482]⟩,
  ⟨0x800000200000000000240900000, 0x244, 0, [0x244, 0x902]⟩,
  ⟨0x800000000000200000000000240c00000, 0x244, 0, [0x244, 0xc02]⟩,
  ⟨0x800200000000880240000000, 0x244, 0, [0x244, 0x888]⟩,
  ⟨0x200000000400280000410000, 0x288, 0, [0x288, 0x412]⟩,
  ⟨0x200000400000280000420000, 0x288, 0, [0x288, 0x422]⟩,
  ⟨0x800200000000000280000900000, 0x288, 0, [0x288, 0x902]⟩,
  ⟨0x800000000200000000000280000c00000, 0x288, 0, [0x288, 0xc02]⟩,
  ⟨0x200800000000280840000000, 0x288, 0, [0x288, 0x844]⟩,
  ⟨0x200400000440280000000000, 0x288, 0, [0x288, 0x450]⟩,
  ⟨0x200400440000280000000000, 0x288, 0, [0x288, 0x460]⟩,
  ⟨0x800000000200c00000000280000000000, 0x288, 0, [0x288, 0xc40]⟩,
  ⟨0x800000400000440000000900000, 0x450, 0, [0x450, 0x902]⟩,
  ⟨0x800400000440880000000000, 0x450, 0, [0x450, 0x888]⟩,
  ⟨0x800000000400000440a00000000000, 0x450, 0, [0x450, 0xa08]⟩,
  ⟨0x800000400440000000000900000, 0x460, 0, [0x460, 0x902]⟩,
  ⟨0x800400440000880000000000, 0x460, 0, [0x460, 0x888]⟩,
  ⟨0x800000000400440000a00000000000, 0x460, 0, [0x460, 0xa08]⟩,
  ⟨0x400800000600000000000000900000, 0x640, 0, [0x640, 0x902]⟩,
  ⟨0x400000800600000000880000000000, 0x640, 0, [0x640, 0x888]⟩]

private theorem single0_eq : (eligibleSingletons false false 1 2)[24 + 0]? = some single0 := by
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
    (cacheAt (c0Rows false false) single0 0 2).map item = items0 :=
  cache_frozen fixed_eq rows0_eq pairs0_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search0 : start 1 0 0x40010018000002057050804c006 points0 items0 = true := by
  decide +kernel

private theorem checked0 : checkQuarter 1 0 = true := by
  unfold checkQuarter
  rw [single0_eq]
  exact quarter_sound _ _ _ 0 0x40010018000002057050804c006 points0 _ (by decide +kernel) items0_eq search0

private def single1 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x90c 0x800000000000000900908000000, 1)]

private def points1 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x90c]

private def rows1 : List Data := [
  ⟨0x80000000090000, 0x92, 0, false, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, false, false⟩,
  ⟨0x400000000410000, 0x412, 0, false, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, false, true⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, false⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, true, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, false, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, true, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, true, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, false, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x40000050000000, 0x54, 0, true, true⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, false⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x40000000060000000, 0x64, 0, true, true⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, false⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x200000000000240000000, 0x244, 0, true, false⟩,
  ⟨0x400000000000440000000, 0x444, 0, true, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, true, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, true, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x200000240000000000000, 0x250, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, false, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x200240000000000000000, 0x260, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, false, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, true, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items1 : List Item := [
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x200000100000240110000, 0x112, 0, [0x112, 0x244]⟩,
  ⟨0x400000100000440110000, 0x112, 0, [0x112, 0x444]⟩,
  ⟨0x200000000100000280110000, 0x112, 0, [0x112, 0x284]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x200000000100280000110000, 0x112, 0, [0x112, 0x288]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x200240100000000110000, 0x112, 0, [0x112, 0x260]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x200000280100000000110000, 0x112, 0, [0x112, 0x2a0]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x400000000600000100000000110000, 0x112, 0, [0x112, 0x640]⟩,
  ⟨0x800000000a00000100000000110000, 0x112, 0, [0x112, 0xa40]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x400000600000000100000000110000, 0x112, 0, [0x112, 0x680]⟩,
  ⟨0x800000a00000000100000000110000, 0x112, 0, [0x112, 0xa80]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x100200000210120000, 0x122, 0, [0x122, 0x214]⟩,
  ⟨0x100400000410120000, 0x122, 0, [0x122, 0x414]⟩,
  ⟨0x200100000000240120000, 0x122, 0, [0x122, 0x244]⟩,
  ⟨0x400100000000440120000, 0x122, 0, [0x122, 0x444]⟩,
  ⟨0x200000100000000280120000, 0x122, 0, [0x122, 0x284]⟩,
  ⟨0x400000100000000480120000, 0x122, 0, [0x122, 0x484]⟩,
  ⟨0x400000000000100000000600120000, 0x122, 0, [0x122, 0x604]⟩,
  ⟨0x200000100000280000120000, 0x122, 0, [0x122, 0x288]⟩,
  ⟨0x400000100000480000120000, 0x122, 0, [0x122, 0x488]⟩,
  ⟨0x400000000000100000600000120000, 0x122, 0, [0x122, 0x608]⟩,
  ⟨0x200100240000000120000, 0x122, 0, [0x122, 0x250]⟩,
  ⟨0x400100440000000120000, 0x122, 0, [0x122, 0x450]⟩,
  ⟨0x800100840000000120000, 0x122, 0, [0x122, 0x850]⟩,
  ⟨0x200000100280000000120000, 0x122, 0, [0x122, 0x290]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x400000000600100000000000120000, 0x122, 0, [0x122, 0x640]⟩,
  ⟨0x800000000a00100000000000120000, 0x122, 0, [0x122, 0xa40]⟩,
  ⟨0x800000000000c00100000000000120000, 0x122, 0, [0x122, 0xc40]⟩,
  ⟨0x400000600000100000000000120000, 0x122, 0, [0x122, 0x680]⟩,
  ⟨0x800000a00000100000000000120000, 0x122, 0, [0x122, 0xa80]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x200000400000000000440300000, 0x302, 0, [0x302, 0x444]⟩,
  ⟨0x200400000000000480000300000, 0x302, 0, [0x302, 0x488]⟩,
  ⟨0x200000800000840000000300000, 0x302, 0, [0x302, 0x850]⟩,
  ⟨0x200000800840000000000300000, 0x302, 0, [0x302, 0x860]⟩,
  ⟨0x800000200000c00000000000000300000, 0x302, 0, [0x302, 0xc40]⟩,
  ⟨0x400000800000840000000500000, 0x502, 0, [0x502, 0x850]⟩,
  ⟨0x400000800840000000000500000, 0x502, 0, [0x502, 0x860]⟩,
  ⟨0x800400000a00000000000000500000, 0x502, 0, [0x502, 0xa40]⟩,
  ⟨0x800400000500a0000, 0x54, 0, [0x54, 0xa2]⟩,
  ⟨0x100040000050120000, 0x54, 0, [0x54, 0x122]⟩,
  ⟨0x200040000050220000, 0x54, 0, [0x54, 0x222]⟩,
  ⟨0x400040000050420000, 0x54, 0, [0x54, 0x422]⟩,
  ⟨0x800040000050820000, 0x54, 0, [0x54, 0x822]⟩,
  ⟨0x200000000040000050280000, 0x54, 0, [0x54, 0x282]⟩,
  ⟨0x400000000040000050480000, 0x54, 0, [0x54, 0x482]⟩,
  ⟨0x800000000040000050880000, 0x54, 0, [0x54, 0x882]⟩,
  ⟨0x200000000000040000050300000, 0x54, 0, [0x54, 0x302]⟩,
  ⟨0x400000000000040000050500000, 0x54, 0, [0x54, 0x502]⟩,
  ⟨0x400000000000000040000050600000, 0x54, 0, [0x54, 0x602]⟩,
  ⟨0x800000000000000040000050a00000, 0x54, 0, [0x54, 0xa02]⟩,
  ⟨0x800000000000000000040000050c00000, 0x54, 0, [0x54, 0xc02]⟩,
  ⟨0x200000000040280050000000, 0x54, 0, [0x54, 0x288]⟩,
  ⟨0x400000000040480050000000, 0x54, 0, [0x54, 0x488]⟩,
  ⟨0x400000000000000040600050000000, 0x54, 0, [0x54, 0x608]⟩,
  ⟨0x200000280040000050000000, 0x54, 0, [0x54, 0x2a0]⟩,
  ⟨0x400000480040000050000000, 0x54, 0, [0x54, 0x4a0]⟩,
  ⟨0x800000880040000050000000, 0x54, 0, [0x54, 0x8a0]⟩,
  ⟨0x200000000300040000050000000, 0x54, 0, [0x54, 0x320]⟩,
  ⟨0x400000000500040000050000000, 0x54, 0, [0x54, 0x520]⟩,
  ⟨0x400000000000600040000050000000, 0x54, 0, [0x54, 0x620]⟩,
  ⟨0x800000000000a00040000050000000, 0x54, 0, [0x54, 0xa20]⟩,
  ⟨0x800000000000000c00040000050000000, 0x54, 0, [0x54, 0xc20]⟩,
  ⟨0x400000600000000040000050000000, 0x54, 0, [0x54, 0x680]⟩,
  ⟨0x800000a00000000040000050000000, 0x54, 0, [0x54, 0xa80]⟩,
  ⟨0x800000000c00000000040000050000000, 0x54, 0, [0x54, 0xc80]⟩,
  ⟨0x400600000000000040000050000000, 0x54, 0, [0x54, 0x700]⟩,
  ⟨0x800c00000000000000040000050000000, 0x54, 0, [0x54, 0xe00]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x40080000060090000, 0x64, 0, [0x64, 0x92]⟩,
  ⟨0x40100000060110000, 0x64, 0, [0x64, 0x112]⟩,
  ⟨0x40200000060210000, 0x64, 0, [0x64, 0x212]⟩,
  ⟨0x40400000060410000, 0x64, 0, [0x64, 0x412]⟩,
  ⟨0x40800000060810000, 0x64, 0, [0x64, 0x812]⟩,
  ⟨0x200000040000000060280000, 0x64, 0, [0x64, 0x282]⟩,
  ⟨0x400000040000000060480000, 0x64, 0, [0x64, 0x482]⟩,
  ⟨0x800000040000000060880000, 0x64, 0, [0x64, 0x882]⟩,
  ⟨0x200000000040000000060300000, 0x64, 0, [0x64, 0x302]⟩,
  ⟨0x400000000040000000060500000, 0x64, 0, [0x64, 0x502]⟩,
  ⟨0x400000000000040000000060600000, 0x64, 0, [0x64, 0x602]⟩,
  ⟨0x800000000000040000000060a00000, 0x64, 0, [0x64, 0xa02]⟩,
  ⟨0x800000000000000040000000060c00000, 0x64, 0, [0x64, 0xc02]⟩,
  ⟨0x200000040000280060000000, 0x64, 0, [0x64, 0x288]⟩,
  ⟨0x400000040000480060000000, 0x64, 0, [0x64, 0x488]⟩,
  ⟨0x400000000000040000600060000000, 0x64, 0, [0x64, 0x608]⟩,
  ⟨0x200000040280000060000000, 0x64, 0, [0x64, 0x290]⟩,
  ⟨0x400000040480000060000000, 0x64, 0, [0x64, 0x490]⟩,
  ⟨0x800000040880000060000000, 0x64, 0, [0x64, 0x890]⟩,
  ⟨0x200000000040300000060000000, 0x64, 0, [0x64, 0x310]⟩,
  ⟨0x400000000040500000060000000, 0x64, 0, [0x64, 0x510]⟩,
  ⟨0x400000000000040600000060000000, 0x64, 0, [0x64, 0x610]⟩,
  ⟨0x800000000000040a00000060000000, 0x64, 0, [0x64, 0xa10]⟩,
  ⟨0x800000000000000040c00000060000000, 0x64, 0, [0x64, 0xc10]⟩,
  ⟨0x400000600000040000000060000000, 0x64, 0, [0x64, 0x680]⟩,
  ⟨0x800000a00000040000000060000000, 0x64, 0, [0x64, 0xa80]⟩,
  ⟨0x800000000c00000040000000060000000, 0x64, 0, [0x64, 0xc80]⟩,
  ⟨0x400600000000040000000060000000, 0x64, 0, [0x64, 0x700]⟩,
  ⟨0x800c00000000000040000000060000000, 0x64, 0, [0x64, 0xe00]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x200000800000240810000, 0x244, 0, [0x244, 0x812]⟩,
  ⟨0x200800000000240820000, 0x244, 0, [0x244, 0x822]⟩,
  ⟨0x800200000000000240880000, 0x244, 0, [0x244, 0x882]⟩,
  ⟨0x400000200000000000240500000, 0x244, 0, [0x244, 0x502]⟩,
  ⟨0x800000000000200000000000240c00000, 0x244, 0, [0x244, 0xc02]⟩,
  ⟨0x400200000000480240000000, 0x244, 0, [0x244, 0x488]⟩,
  ⟨0x400000800000440810000, 0x444, 0, [0x444, 0x812]⟩,
  ⟨0x400800000000440820000, 0x444, 0, [0x444, 0x822]⟩,
  ⟨0x800400000000000440880000, 0x444, 0, [0x444, 0x882]⟩,
  ⟨0x800000000400000000000440a00000, 0x444, 0, [0x444, 0xa02]⟩,
  ⟨0x200000000800280000810000, 0x288, 0, [0x288, 0x812]⟩,
  ⟨0x200000800000280000820000, 0x288, 0, [0x288, 0x822]⟩,
  ⟨0x400200000000000280000500000, 0x288, 0, [0x288, 0x502]⟩,
  ⟨0x800000000200000000000280000c00000, 0x288, 0, [0x288, 0xc02]⟩,
  ⟨0x200400000000280440000000, 0x288, 0, [0x288, 0x444]⟩,
  ⟨0x200800000840280000000000, 0x288, 0, [0x288, 0x850]⟩,
  ⟨0x200800840000280000000000, 0x288, 0, [0x288, 0x860]⟩,
  ⟨0x800000000200c00000000280000000000, 0x288, 0, [0x288, 0xc40]⟩,
  ⟨0x400000000800480000810000, 0x488, 0, [0x488, 0x812]⟩,
  ⟨0x400000800000480000820000, 0x488, 0, [0x488, 0x822]⟩,
  ⟨0x800000400000000000480000a00000, 0x488, 0, [0x488, 0xa02]⟩,
  ⟨0x400800000840480000000000, 0x488, 0, [0x488, 0x850]⟩,
  ⟨0x400800840000480000000000, 0x488, 0, [0x488, 0x860]⟩,
  ⟨0x800000400a00000000480000000000, 0x488, 0, [0x488, 0xa40]⟩,
  ⟨0x400000000000000800600000810000, 0x608, 0, [0x608, 0x812]⟩,
  ⟨0x400000000000800000600000820000, 0x608, 0, [0x608, 0x822]⟩,
  ⟨0x400000800000000000600000880000, 0x608, 0, [0x608, 0x882]⟩,
  ⟨0x400000000800000840600000000000, 0x608, 0, [0x608, 0x850]⟩,
  ⟨0x400000000800840000600000000000, 0x608, 0, [0x608, 0x860]⟩]

private theorem single1_eq : (eligibleSingletons false false 1 2)[24 + 1]? = some single1 := by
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
    (cacheAt (c0Rows false false) single1 0 2).map item = items1 :=
  cache_frozen fixed_eq rows1_eq pairs1_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search1 : start 1 0 0x80010018000002097090804c006 points1 items1 = true := by
  decide +kernel

private theorem checked1 : checkQuarter 1 1 = true := by
  unfold checkQuarter
  rw [single1_eq]
  exact quarter_sound _ _ _ 0 0x80010018000002097090804c006 points1 _ (by decide +kernel) items1_eq search1

private def single2 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x254 0x200000240000250000000, 1)]

private def points2 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x254]

private def rows2 : List Data := [
  ⟨0x80000000090000, 0x92, 0, true, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, false, true⟩,
  ⟨0x100000000000120000, 0x122, 0, false, true⟩,
  ⟨0x200000000000220000, 0x222, 0, true, false⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, true, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, false, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, false, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, true, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, false, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x400408000000, 0x40c, 0, true, false⟩,
  ⟨0x800808000000, 0x80c, 0, true, false⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, true, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, true, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items2 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x80400408090000, 0x92, 0, [0x92, 0x40c]⟩,
  ⟨0x80800808090000, 0x92, 0, [0x92, 0x80c]⟩,
  ⟨0x100080000120090000, 0x92, 0, [0x92, 0x124]⟩,
  ⟨0x400080000420090000, 0x92, 0, [0x92, 0x424]⟩,
  ⟨0x800080000820090000, 0x92, 0, [0x92, 0x824]⟩,
  ⟨0x400000000000080000500090000, 0x92, 0, [0x92, 0x504]⟩,
  ⟨0x800000000000080000900090000, 0x92, 0, [0x92, 0x904]⟩,
  ⟨0x800000000000000000080000c00090000, 0x92, 0, [0x92, 0xc04]⟩,
  ⟨0x200000000000080300000090000, 0x92, 0, [0x92, 0x308]⟩,
  ⟨0x400000000000080500000090000, 0x92, 0, [0x92, 0x508]⟩,
  ⟨0x800000000000080900000090000, 0x92, 0, [0x92, 0x908]⟩,
  ⟨0x400000000000000080600000090000, 0x92, 0, [0x92, 0x608]⟩,
  ⟨0x800000000000000080a00000090000, 0x92, 0, [0x92, 0xa08]⟩,
  ⟨0x800000000000000000080c00000090000, 0x92, 0, [0x92, 0xc08]⟩,
  ⟨0x400440080000000090000, 0x92, 0, [0x92, 0x460]⟩,
  ⟨0x800840080000000090000, 0x92, 0, [0x92, 0x860]⟩,
  ⟨0x200000000300080000000090000, 0x92, 0, [0x92, 0x320]⟩,
  ⟨0x400000000500080000000090000, 0x92, 0, [0x92, 0x520]⟩,
  ⟨0x800000000900080000000090000, 0x92, 0, [0x92, 0x920]⟩,
  ⟨0x400000000000600080000000090000, 0x92, 0, [0x92, 0x620]⟩,
  ⟨0x800000000000a00080000000090000, 0x92, 0, [0x92, 0xa20]⟩,
  ⟨0x800000000000000c00080000000090000, 0x92, 0, [0x92, 0xc20]⟩,
  ⟨0x800000000000c00000080000000090000, 0x92, 0, [0x92, 0xc40]⟩,
  ⟨0x400600000000000080000000090000, 0x92, 0, [0x92, 0x700]⟩,
  ⟨0x800a00000000000080000000090000, 0x92, 0, [0x92, 0xb00]⟩,
  ⟨0x800000c00000000000080000000090000, 0x92, 0, [0x92, 0xd00]⟩,
  ⟨0x800c00000000000000080000000090000, 0x92, 0, [0x92, 0xe00]⟩,
  ⟨0x100400408110000, 0x112, 0, [0x112, 0x40c]⟩,
  ⟨0x100800808110000, 0x112, 0, [0x112, 0x80c]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x800000000000000000100000c00110000, 0x112, 0, [0x112, 0xc04]⟩,
  ⟨0x200000000100280000110000, 0x112, 0, [0x112, 0x288]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x200000280100000000110000, 0x112, 0, [0x112, 0x2a0]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x400000600000000100000000110000, 0x112, 0, [0x112, 0x680]⟩,
  ⟨0x800000a00000000100000000110000, 0x112, 0, [0x112, 0xa80]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x400800808410000, 0x412, 0, [0x412, 0x80c]⟩,
  ⟨0x800000000000000400a00000410000, 0x412, 0, [0x412, 0xa08]⟩,
  ⟨0x800840400000000410000, 0x412, 0, [0x412, 0x860]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x200000400408220000, 0x222, 0, [0x222, 0x40c]⟩,
  ⟨0x200000800808220000, 0x222, 0, [0x222, 0x80c]⟩,
  ⟨0x800000000000c00200000000000220000, 0x222, 0, [0x222, 0xc40]⟩,
  ⟨0x200000000000400408280000, 0x282, 0, [0x282, 0x40c]⟩,
  ⟨0x200000000000800808280000, 0x282, 0, [0x282, 0x80c]⟩,
  ⟨0x200400440000000000280000, 0x282, 0, [0x282, 0x460]⟩,
  ⟨0x200800840000000000280000, 0x282, 0, [0x282, 0x860]⟩,
  ⟨0x800000000200c00000000000000280000, 0x282, 0, [0x282, 0xc40]⟩,
  ⟨0x200000000000000400408300000, 0x302, 0, [0x302, 0x40c]⟩,
  ⟨0x200000000000000800808300000, 0x302, 0, [0x302, 0x80c]⟩,
  ⟨0x200000400440000000000300000, 0x302, 0, [0x302, 0x460]⟩,
  ⟨0x200000800840000000000300000, 0x302, 0, [0x302, 0x860]⟩,
  ⟨0x800000200000c00000000000000300000, 0x302, 0, [0x302, 0xc40]⟩,
  ⟨0x400000000000000000800808600000, 0x602, 0, [0x602, 0x80c]⟩,
  ⟨0x400000000800840000000000600000, 0x602, 0, [0x602, 0x860]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x200000080088220000, 0x8c, 0, [0x8c, 0x222]⟩,
  ⟨0x400000080088420000, 0x8c, 0, [0x8c, 0x422]⟩,
  ⟨0x800000080088820000, 0x8c, 0, [0x8c, 0x822]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x800000000000000000c00080088000000, 0x8c, 0, [0x8c, 0xc10]⟩,
  ⟨0x400440000080088000000, 0x8c, 0, [0x8c, 0x460]⟩,
  ⟨0x800840000080088000000, 0x8c, 0, [0x8c, 0x860]⟩,
  ⟨0x200000000300000080088000000, 0x8c, 0, [0x8c, 0x320]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x400000000000600000080088000000, 0x8c, 0, [0x8c, 0x620]⟩,
  ⟨0x800000000000a00000080088000000, 0x8c, 0, [0x8c, 0xa20]⟩,
  ⟨0x800000000000000c00000080088000000, 0x8c, 0, [0x8c, 0xc20]⟩,
  ⟨0x800000000000c00000000080088000000, 0x8c, 0, [0x8c, 0xc40]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x400440000100108000000, 0x10c, 0, [0x10c, 0x460]⟩,
  ⟨0x800840000100108000000, 0x10c, 0, [0x10c, 0x860]⟩,
  ⟨0x200000280000100108000000, 0x10c, 0, [0x10c, 0x2a0]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x800000000000c00000000100108000000, 0x10c, 0, [0x10c, 0xc40]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x800400408810000, 0x40c, 0, [0x40c, 0x812]⟩,
  ⟨0x800000000000000000400408a00000, 0x40c, 0, [0x40c, 0xa02]⟩,
  ⟨0x800840000400408000000, 0x40c, 0, [0x40c, 0x860]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x200000000400280000410000, 0x288, 0, [0x288, 0x412]⟩,
  ⟨0x200000000800280000810000, 0x288, 0, [0x288, 0x812]⟩,
  ⟨0x200400440000280000000000, 0x288, 0, [0x288, 0x460]⟩,
  ⟨0x200800840000280000000000, 0x288, 0, [0x288, 0x860]⟩,
  ⟨0x800000000200c00000000280000000000, 0x288, 0, [0x288, 0xc40]⟩,
  ⟨0x200000000000400300000410000, 0x308, 0, [0x308, 0x412]⟩,
  ⟨0x200000000000800300000810000, 0x308, 0, [0x308, 0x812]⟩,
  ⟨0x200000400440000300000000000, 0x308, 0, [0x308, 0x460]⟩,
  ⟨0x200000800840000300000000000, 0x308, 0, [0x308, 0x860]⟩,
  ⟨0x800000200000c00000000300000000000, 0x308, 0, [0x308, 0xc40]⟩,
  ⟨0x400000000000000800600000810000, 0x608, 0, [0x608, 0x812]⟩,
  ⟨0x400000000800840000600000000000, 0x608, 0, [0x608, 0x860]⟩,
  ⟨0x400440800000000810000, 0x460, 0, [0x460, 0x812]⟩,
  ⟨0x800000000400440000000000a00000, 0x460, 0, [0x460, 0xa02]⟩,
  ⟨0x400440000800808000000, 0x460, 0, [0x460, 0x80c]⟩,
  ⟨0x800000000400440000a00000000000, 0x460, 0, [0x460, 0xa08]⟩]

private theorem single2_eq : (eligibleSingletons false false 1 2)[24 + 2]? = some single2 := by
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
    (cacheAt (c0Rows false false) single2 0 2).map item = items2 :=
  cache_frozen fixed_eq rows2_eq pairs2_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search2 : start 1 0 0x10038000026007025004c006 points2 items2 = true := by
  decide +kernel

private theorem checked2 : checkQuarter 1 2 = true := by
  unfold checkQuarter
  rw [single2_eq]
  exact quarter_sound _ _ _ 0 0x10038000026007025004c006 points2 _ (by decide +kernel) items2_eq search2

private def single3 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x454 0x400000440000450000000, 1)]

private def points3 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x454]

private def rows3 : List Data := [
  ⟨0x80000000090000, 0x92, 0, true, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, false, true⟩,
  ⟨0x100000000000120000, 0x122, 0, false, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, false⟩,
  ⟨0x400000000000420000, 0x422, 0, true, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, true, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, false, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, false, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, false⟩,
  ⟨0x800808000000, 0x80c, 0, true, false⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x200000000000000000300000000, 0x304, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, true, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, true, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, false, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x200240000000000000000, 0x260, 0, true, false⟩,
  ⟨0x800840000000000000000, 0x860, 0, true, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items3 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x80200208090000, 0x92, 0, [0x92, 0x20c]⟩,
  ⟨0x80800808090000, 0x92, 0, [0x92, 0x80c]⟩,
  ⟨0x100080000120090000, 0x92, 0, [0x92, 0x124]⟩,
  ⟨0x200080000220090000, 0x92, 0, [0x92, 0x224]⟩,
  ⟨0x800080000820090000, 0x92, 0, [0x92, 0x824]⟩,
  ⟨0x200000000000080000300090000, 0x92, 0, [0x92, 0x304]⟩,
  ⟨0x800000000000080000900090000, 0x92, 0, [0x92, 0x904]⟩,
  ⟨0x800000000000000080000a00090000, 0x92, 0, [0x92, 0xa04]⟩,
  ⟨0x200000000000080300000090000, 0x92, 0, [0x92, 0x308]⟩,
  ⟨0x400000000000080500000090000, 0x92, 0, [0x92, 0x508]⟩,
  ⟨0x800000000000080900000090000, 0x92, 0, [0x92, 0x908]⟩,
  ⟨0x400000000000000080600000090000, 0x92, 0, [0x92, 0x608]⟩,
  ⟨0x800000000000000080a00000090000, 0x92, 0, [0x92, 0xa08]⟩,
  ⟨0x800000000000000000080c00000090000, 0x92, 0, [0x92, 0xc08]⟩,
  ⟨0x200240080000000090000, 0x92, 0, [0x92, 0x260]⟩,
  ⟨0x800840080000000090000, 0x92, 0, [0x92, 0x860]⟩,
  ⟨0x200000000300080000000090000, 0x92, 0, [0x92, 0x320]⟩,
  ⟨0x400000000500080000000090000, 0x92, 0, [0x92, 0x520]⟩,
  ⟨0x800000000900080000000090000, 0x92, 0, [0x92, 0x920]⟩,
  ⟨0x400000000000600080000000090000, 0x92, 0, [0x92, 0x620]⟩,
  ⟨0x800000000000a00080000000090000, 0x92, 0, [0x92, 0xa20]⟩,
  ⟨0x800000000000000c00080000000090000, 0x92, 0, [0x92, 0xc20]⟩,
  ⟨0x800000000a00000080000000090000, 0x92, 0, [0x92, 0xa40]⟩,
  ⟨0x400600000000000080000000090000, 0x92, 0, [0x92, 0x700]⟩,
  ⟨0x800a00000000000080000000090000, 0x92, 0, [0x92, 0xb00]⟩,
  ⟨0x800000c00000000000080000000090000, 0x92, 0, [0x92, 0xd00]⟩,
  ⟨0x800c00000000000000080000000090000, 0x92, 0, [0x92, 0xe00]⟩,
  ⟨0x100200208110000, 0x112, 0, [0x112, 0x20c]⟩,
  ⟨0x100800808110000, 0x112, 0, [0x112, 0x80c]⟩,
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x200000000100000280110000, 0x112, 0, [0x112, 0x284]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x200000000100280000110000, 0x112, 0, [0x112, 0x288]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x200240100000000110000, 0x112, 0, [0x112, 0x260]⟩,
  ⟨0x800840100000000110000, 0x112, 0, [0x112, 0x860]⟩,
  ⟨0x200000280100000000110000, 0x112, 0, [0x112, 0x2a0]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x800000000a00000100000000110000, 0x112, 0, [0x112, 0xa40]⟩,
  ⟨0x400000600000000100000000110000, 0x112, 0, [0x112, 0x680]⟩,
  ⟨0x800000a00000000100000000110000, 0x112, 0, [0x112, 0xa80]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x200800808210000, 0x212, 0, [0x212, 0x80c]⟩,
  ⟨0x400000000200480000210000, 0x212, 0, [0x212, 0x488]⟩,
  ⟨0x400000000000200500000210000, 0x212, 0, [0x212, 0x508]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x800840200000000210000, 0x212, 0, [0x212, 0x860]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x400000800808420000, 0x422, 0, [0x422, 0x80c]⟩,
  ⟨0x800000000a00400000000000420000, 0x422, 0, [0x422, 0xa40]⟩,
  ⟨0x400000000000800808480000, 0x482, 0, [0x482, 0x80c]⟩,
  ⟨0x400800840000000000480000, 0x482, 0, [0x482, 0x860]⟩,
  ⟨0x800000400a00000000000000480000, 0x482, 0, [0x482, 0xa40]⟩,
  ⟨0x400000000000000800808500000, 0x502, 0, [0x502, 0x80c]⟩,
  ⟨0x400000800840000000000500000, 0x502, 0, [0x502, 0x860]⟩,
  ⟨0x800400000a00000000000000500000, 0x502, 0, [0x502, 0xa40]⟩,
  ⟨0x400000000000000000800808600000, 0x602, 0, [0x602, 0x80c]⟩,
  ⟨0x400000000800840000000000600000, 0x602, 0, [0x602, 0x860]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x200000080088220000, 0x8c, 0, [0x8c, 0x222]⟩,
  ⟨0x400000080088420000, 0x8c, 0, [0x8c, 0x422]⟩,
  ⟨0x800000080088820000, 0x8c, 0, [0x8c, 0x822]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x200000000000300080088000000, 0x8c, 0, [0x8c, 0x310]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x800000000000000a00080088000000, 0x8c, 0, [0x8c, 0xa10]⟩,
  ⟨0x200240000080088000000, 0x8c, 0, [0x8c, 0x260]⟩,
  ⟨0x800840000080088000000, 0x8c, 0, [0x8c, 0x860]⟩,
  ⟨0x200000000300000080088000000, 0x8c, 0, [0x8c, 0x320]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x400000000000600000080088000000, 0x8c, 0, [0x8c, 0x620]⟩,
  ⟨0x800000000000a00000080088000000, 0x8c, 0, [0x8c, 0xa20]⟩,
  ⟨0x800000000000000c00000080088000000, 0x8c, 0, [0x8c, 0xc20]⟩,
  ⟨0x800000000a00000000080088000000, 0x8c, 0, [0x8c, 0xa40]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x200000000280100108000000, 0x10c, 0, [0x10c, 0x290]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x200240000100108000000, 0x10c, 0, [0x10c, 0x260]⟩,
  ⟨0x800840000100108000000, 0x10c, 0, [0x10c, 0x860]⟩,
  ⟨0x200000280000100108000000, 0x10c, 0, [0x10c, 0x2a0]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x800000000a00000000100108000000, 0x10c, 0, [0x10c, 0xa40]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x800200208810000, 0x20c, 0, [0x20c, 0x812]⟩,
  ⟨0x400000200208420000, 0x20c, 0, [0x20c, 0x422]⟩,
  ⟨0x400000000000200208480000, 0x20c, 0, [0x20c, 0x482]⟩,
  ⟨0x400000000000000200208500000, 0x20c, 0, [0x20c, 0x502]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x800840000200208000000, 0x20c, 0, [0x20c, 0x860]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x400000000800480000810000, 0x488, 0, [0x488, 0x812]⟩,
  ⟨0x400800840000480000000000, 0x488, 0, [0x488, 0x860]⟩,
  ⟨0x800000400a00000000480000000000, 0x488, 0, [0x488, 0xa40]⟩,
  ⟨0x400000000000800500000810000, 0x508, 0, [0x508, 0x812]⟩,
  ⟨0x400000800840000500000000000, 0x508, 0, [0x508, 0x860]⟩,
  ⟨0x800400000a00000000500000000000, 0x508, 0, [0x508, 0xa40]⟩,
  ⟨0x400000000000000800600000810000, 0x608, 0, [0x608, 0x812]⟩,
  ⟨0x400000000800840000600000000000, 0x608, 0, [0x608, 0x860]⟩,
  ⟨0x200240800000000810000, 0x260, 0, [0x260, 0x812]⟩,
  ⟨0x400200240000000000480000, 0x260, 0, [0x260, 0x482]⟩,
  ⟨0x400000200240000000000500000, 0x260, 0, [0x260, 0x502]⟩,
  ⟨0x800000000000200240000000000c00000, 0x260, 0, [0x260, 0xc02]⟩,
  ⟨0x200240000800808000000, 0x260, 0, [0x260, 0x80c]⟩,
  ⟨0x400200240000480000000000, 0x260, 0, [0x260, 0x488]⟩,
  ⟨0x400000200240000500000000000, 0x260, 0, [0x260, 0x508]⟩,
  ⟨0x800000000000200240000c00000000000, 0x260, 0, [0x260, 0xc08]⟩]

private theorem single3_eq : (eligibleSingletons false false 1 2)[24 + 3]? = some single3 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows3_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single3).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single3)) = rows3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs3_eq : pairs 0 rows3 = items3 := by
  decide +kernel

private theorem items3_eq :
    (cacheAt (c0Rows false false) single3 0 2).map item = items3 :=
  cache_frozen fixed_eq rows3_eq pairs3_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search3 : start 1 0 0x10058000046007045004c006 points3 items3 = true := by
  decide +kernel

private theorem checked3 : checkQuarter 1 3 = true := by
  unfold checkQuarter
  rw [single3_eq]
  exact quarter_sound _ _ _ 0 0x10058000046007045004c006 points3 _ (by decide +kernel) items3_eq search3

private def single4 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x854 0x800000840000850000000, 1)]

private def points4 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x854]

private def rows4 : List Data := [
  ⟨0x80000000090000, 0x92, 0, true, true⟩,
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, false⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, false, true⟩,
  ⟨0x100000000000120000, 0x122, 0, false, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, false⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, true, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, false, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, true, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, false, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, false⟩,
  ⟨0x400408000000, 0x40c, 0, true, false⟩,
  ⟨0x800000000a0000000, 0xa4, 0, false, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, false⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x200000000000000000300000000, 0x304, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, true, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, true, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, false, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x200240000000000000000, 0x260, 0, true, false⟩,
  ⟨0x400440000000000000000, 0x460, 0, true, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items4 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x80200208090000, 0x92, 0, [0x92, 0x20c]⟩,
  ⟨0x80400408090000, 0x92, 0, [0x92, 0x40c]⟩,
  ⟨0x100080000120090000, 0x92, 0, [0x92, 0x124]⟩,
  ⟨0x200080000220090000, 0x92, 0, [0x92, 0x224]⟩,
  ⟨0x400080000420090000, 0x92, 0, [0x92, 0x424]⟩,
  ⟨0x200000000000080000300090000, 0x92, 0, [0x92, 0x304]⟩,
  ⟨0x400000000000080000500090000, 0x92, 0, [0x92, 0x504]⟩,
  ⟨0x400000000000000080000600090000, 0x92, 0, [0x92, 0x604]⟩,
  ⟨0x200000000000080300000090000, 0x92, 0, [0x92, 0x308]⟩,
  ⟨0x400000000000080500000090000, 0x92, 0, [0x92, 0x508]⟩,
  ⟨0x800000000000080900000090000, 0x92, 0, [0x92, 0x908]⟩,
  ⟨0x400000000000000080600000090000, 0x92, 0, [0x92, 0x608]⟩,
  ⟨0x800000000000000080a00000090000, 0x92, 0, [0x92, 0xa08]⟩,
  ⟨0x800000000000000000080c00000090000, 0x92, 0, [0x92, 0xc08]⟩,
  ⟨0x200240080000000090000, 0x92, 0, [0x92, 0x260]⟩,
  ⟨0x400440080000000090000, 0x92, 0, [0x92, 0x460]⟩,
  ⟨0x200000000300080000000090000, 0x92, 0, [0x92, 0x320]⟩,
  ⟨0x400000000500080000000090000, 0x92, 0, [0x92, 0x520]⟩,
  ⟨0x800000000900080000000090000, 0x92, 0, [0x92, 0x920]⟩,
  ⟨0x400000000000600080000000090000, 0x92, 0, [0x92, 0x620]⟩,
  ⟨0x800000000000a00080000000090000, 0x92, 0, [0x92, 0xa20]⟩,
  ⟨0x800000000000000c00080000000090000, 0x92, 0, [0x92, 0xc20]⟩,
  ⟨0x400000000600000080000000090000, 0x92, 0, [0x92, 0x640]⟩,
  ⟨0x400600000000000080000000090000, 0x92, 0, [0x92, 0x700]⟩,
  ⟨0x800a00000000000080000000090000, 0x92, 0, [0x92, 0xb00]⟩,
  ⟨0x800000c00000000000080000000090000, 0x92, 0, [0x92, 0xd00]⟩,
  ⟨0x800c00000000000000080000000090000, 0x92, 0, [0x92, 0xe00]⟩,
  ⟨0x100200208110000, 0x112, 0, [0x112, 0x20c]⟩,
  ⟨0x100400408110000, 0x112, 0, [0x112, 0x40c]⟩,
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x200000000100000280110000, 0x112, 0, [0x112, 0x284]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x200000000100280000110000, 0x112, 0, [0x112, 0x288]⟩,
  ⟨0x400000000100480000110000, 0x112, 0, [0x112, 0x488]⟩,
  ⟨0x800000000100880000110000, 0x112, 0, [0x112, 0x888]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x200240100000000110000, 0x112, 0, [0x112, 0x260]⟩,
  ⟨0x400440100000000110000, 0x112, 0, [0x112, 0x460]⟩,
  ⟨0x200000280100000000110000, 0x112, 0, [0x112, 0x2a0]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x400000000600000100000000110000, 0x112, 0, [0x112, 0x640]⟩,
  ⟨0x400000600000000100000000110000, 0x112, 0, [0x112, 0x680]⟩,
  ⟨0x800000a00000000100000000110000, 0x112, 0, [0x112, 0xa80]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x200400408210000, 0x212, 0, [0x212, 0x40c]⟩,
  ⟨0x800000000200880000210000, 0x212, 0, [0x212, 0x888]⟩,
  ⟨0x800000000000200900000210000, 0x212, 0, [0x212, 0x908]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x400440200000000210000, 0x212, 0, [0x212, 0x460]⟩,
  ⟨0x800000000400880000410000, 0x412, 0, [0x412, 0x888]⟩,
  ⟨0x800000000000400900000410000, 0x412, 0, [0x412, 0x908]⟩,
  ⟨0x800000000000000400a00000410000, 0x412, 0, [0x412, 0xa08]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x200000080088220000, 0x8c, 0, [0x8c, 0x222]⟩,
  ⟨0x400000080088420000, 0x8c, 0, [0x8c, 0x422]⟩,
  ⟨0x800000080088820000, 0x8c, 0, [0x8c, 0x822]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x200000000000300080088000000, 0x8c, 0, [0x8c, 0x310]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x400000000000000600080088000000, 0x8c, 0, [0x8c, 0x610]⟩,
  ⟨0x200240000080088000000, 0x8c, 0, [0x8c, 0x260]⟩,
  ⟨0x400440000080088000000, 0x8c, 0, [0x8c, 0x460]⟩,
  ⟨0x200000000300000080088000000, 0x8c, 0, [0x8c, 0x320]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x400000000000600000080088000000, 0x8c, 0, [0x8c, 0x620]⟩,
  ⟨0x800000000000a00000080088000000, 0x8c, 0, [0x8c, 0xa20]⟩,
  ⟨0x800000000000000c00000080088000000, 0x8c, 0, [0x8c, 0xc20]⟩,
  ⟨0x400000000600000000080088000000, 0x8c, 0, [0x8c, 0x640]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x200000000280100108000000, 0x10c, 0, [0x10c, 0x290]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x200240000100108000000, 0x10c, 0, [0x10c, 0x260]⟩,
  ⟨0x400440000100108000000, 0x10c, 0, [0x10c, 0x460]⟩,
  ⟨0x200000280000100108000000, 0x10c, 0, [0x10c, 0x2a0]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x400000000600000000100108000000, 0x10c, 0, [0x10c, 0x640]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x400200208410000, 0x20c, 0, [0x20c, 0x412]⟩,
  ⟨0x800000200208820000, 0x20c, 0, [0x20c, 0x822]⟩,
  ⟨0x800000000000200208880000, 0x20c, 0, [0x20c, 0x882]⟩,
  ⟨0x800000000000000200208900000, 0x20c, 0, [0x20c, 0x902]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x400440000200208000000, 0x20c, 0, [0x20c, 0x460]⟩,
  ⟨0x800000400408820000, 0x40c, 0, [0x40c, 0x822]⟩,
  ⟨0x800000000000400408880000, 0x40c, 0, [0x40c, 0x882]⟩,
  ⟨0x800000000000000400408900000, 0x40c, 0, [0x40c, 0x902]⟩,
  ⟨0x800000000000000000400408a00000, 0x40c, 0, [0x40c, 0xa02]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x200240400000000410000, 0x260, 0, [0x260, 0x412]⟩,
  ⟨0x800200240000000000880000, 0x260, 0, [0x260, 0x882]⟩,
  ⟨0x800000200240000000000900000, 0x260, 0, [0x260, 0x902]⟩,
  ⟨0x800000000000200240000000000c00000, 0x260, 0, [0x260, 0xc02]⟩,
  ⟨0x200240000400408000000, 0x260, 0, [0x260, 0x40c]⟩,
  ⟨0x800200240000880000000000, 0x260, 0, [0x260, 0x888]⟩,
  ⟨0x800000200240000900000000000, 0x260, 0, [0x260, 0x908]⟩,
  ⟨0x800000000000200240000c00000000000, 0x260, 0, [0x260, 0xc08]⟩,
  ⟨0x800400440000000000880000, 0x460, 0, [0x460, 0x882]⟩,
  ⟨0x800000400440000000000900000, 0x460, 0, [0x460, 0x902]⟩,
  ⟨0x800000000400440000000000a00000, 0x460, 0, [0x460, 0xa02]⟩,
  ⟨0x800400440000880000000000, 0x460, 0, [0x460, 0x888]⟩,
  ⟨0x800000400440000900000000000, 0x460, 0, [0x460, 0x908]⟩,
  ⟨0x800000000400440000a00000000000, 0x460, 0, [0x460, 0xa08]⟩,
  ⟨0x400000000600800000000000820000, 0x640, 0, [0x640, 0x822]⟩,
  ⟨0x400000800600000000000000880000, 0x640, 0, [0x640, 0x882]⟩,
  ⟨0x400800000600000000000000900000, 0x640, 0, [0x640, 0x902]⟩,
  ⟨0x400000800600000000880000000000, 0x640, 0, [0x640, 0x888]⟩,
  ⟨0x400800000600000000900000000000, 0x640, 0, [0x640, 0x908]⟩]

private theorem single4_eq : (eligibleSingletons false false 1 2)[24 + 4]? = some single4 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows4_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single4).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single4)) = rows4 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs4_eq : pairs 0 rows4 = items4 := by
  decide +kernel

private theorem items4_eq :
    (cacheAt (c0Rows false false) single4 0 2).map item = items4 :=
  cache_frozen fixed_eq rows4_eq pairs4_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search4 : start 1 0 0x10098000086007085004c006 points4 items4 = true := by
  decide +kernel

private theorem checked4 : checkQuarter 1 4 = true := by
  unfold checkQuarter
  rw [single4_eq]
  exact quarter_sound _ _ _ 0 0x10098000086007085004c006 points4 _ (by decide +kernel) items4_eq search4

private def single5 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x264 0x200240000000260000000, 1)]

private def points5 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x264]

private def rows5 : List Data := [
  ⟨0x80000000090000, 0x92, 0, false, true⟩,
  ⟨0x100000000110000, 0x112, 0, false, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, false⟩,
  ⟨0x400000000410000, 0x412, 0, false, false⟩,
  ⟨0x800000000810000, 0x812, 0, false, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, true, true⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x400000000000420000, 0x422, 0, true, false⟩,
  ⟨0x800000000000820000, 0x822, 0, true, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, true, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, false, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, false, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, true, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, false, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x400408000000, 0x40c, 0, true, false⟩,
  ⟨0x800808000000, 0x80c, 0, true, false⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, true, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, true, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, true, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items5 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x200400408210000, 0x212, 0, [0x212, 0x40c]⟩,
  ⟨0x200800808210000, 0x212, 0, [0x212, 0x80c]⟩,
  ⟨0x800000000000c00000200000000210000, 0x212, 0, [0x212, 0xc40]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x800004004080a0000, 0xa2, 0, [0xa2, 0x40c]⟩,
  ⟨0x800008008080a0000, 0xa2, 0, [0xa2, 0x80c]⟩,
  ⟨0x801000001100a0000, 0xa2, 0, [0xa2, 0x114]⟩,
  ⟨0x804000004100a0000, 0xa2, 0, [0xa2, 0x414]⟩,
  ⟨0x808000008100a0000, 0xa2, 0, [0xa2, 0x814]⟩,
  ⟨0x4000000000800000005000a0000, 0xa2, 0, [0xa2, 0x504]⟩,
  ⟨0x8000000000800000009000a0000, 0xa2, 0, [0xa2, 0x904]⟩,
  ⟨0x800000000000000080000000c000a0000, 0xa2, 0, [0xa2, 0xc04]⟩,
  ⟨0x2000000000800003000000a0000, 0xa2, 0, [0xa2, 0x308]⟩,
  ⟨0x4000000000800005000000a0000, 0xa2, 0, [0xa2, 0x508]⟩,
  ⟨0x8000000000800009000000a0000, 0xa2, 0, [0xa2, 0x908]⟩,
  ⟨0x4000000000000800006000000a0000, 0xa2, 0, [0xa2, 0x608]⟩,
  ⟨0x800000000000080000a000000a0000, 0xa2, 0, [0xa2, 0xa08]⟩,
  ⟨0x800000000000000080000c000000a0000, 0xa2, 0, [0xa2, 0xc08]⟩,
  ⟨0x4000804400000000a0000, 0xa2, 0, [0xa2, 0x450]⟩,
  ⟨0x8000808400000000a0000, 0xa2, 0, [0xa2, 0x850]⟩,
  ⟨0x2000000000803000000000a0000, 0xa2, 0, [0xa2, 0x310]⟩,
  ⟨0x4000000000805000000000a0000, 0xa2, 0, [0xa2, 0x510]⟩,
  ⟨0x8000000000809000000000a0000, 0xa2, 0, [0xa2, 0x910]⟩,
  ⟨0x4000000000000806000000000a0000, 0xa2, 0, [0xa2, 0x610]⟩,
  ⟨0x800000000000080a000000000a0000, 0xa2, 0, [0xa2, 0xa10]⟩,
  ⟨0x800000000000000080c000000000a0000, 0xa2, 0, [0xa2, 0xc10]⟩,
  ⟨0x800000000000c000800000000000a0000, 0xa2, 0, [0xa2, 0xc40]⟩,
  ⟨0x4006000000000800000000000a0000, 0xa2, 0, [0xa2, 0x700]⟩,
  ⟨0x800a000000000800000000000a0000, 0xa2, 0, [0xa2, 0xb00]⟩,
  ⟨0x800000c000000000800000000000a0000, 0xa2, 0, [0xa2, 0xd00]⟩,
  ⟨0x800c000000000000800000000000a0000, 0xa2, 0, [0xa2, 0xe00]⟩,
  ⟨0x100000400408120000, 0x122, 0, [0x122, 0x40c]⟩,
  ⟨0x100000800808120000, 0x122, 0, [0x122, 0x80c]⟩,
  ⟨0x100400000410120000, 0x122, 0, [0x122, 0x414]⟩,
  ⟨0x100800000810120000, 0x122, 0, [0x122, 0x814]⟩,
  ⟨0x400000100000000480120000, 0x122, 0, [0x122, 0x484]⟩,
  ⟨0x800000100000000880120000, 0x122, 0, [0x122, 0x884]⟩,
  ⟨0x800000000000000100000000c00120000, 0x122, 0, [0x122, 0xc04]⟩,
  ⟨0x200000100000280000120000, 0x122, 0, [0x122, 0x288]⟩,
  ⟨0x400000100000480000120000, 0x122, 0, [0x122, 0x488]⟩,
  ⟨0x800000100000880000120000, 0x122, 0, [0x122, 0x888]⟩,
  ⟨0x400000000000100000600000120000, 0x122, 0, [0x122, 0x608]⟩,
  ⟨0x800000000000100000a00000120000, 0x122, 0, [0x122, 0xa08]⟩,
  ⟨0x800000000000000100000c00000120000, 0x122, 0, [0x122, 0xc08]⟩,
  ⟨0x400100440000000120000, 0x122, 0, [0x122, 0x450]⟩,
  ⟨0x800100840000000120000, 0x122, 0, [0x122, 0x850]⟩,
  ⟨0x200000100280000000120000, 0x122, 0, [0x122, 0x290]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x800000000000c00100000000000120000, 0x122, 0, [0x122, 0xc40]⟩,
  ⟨0x400000600000100000000000120000, 0x122, 0, [0x122, 0x680]⟩,
  ⟨0x800000a00000100000000000120000, 0x122, 0, [0x122, 0xa80]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x400000800808420000, 0x422, 0, [0x422, 0x80c]⟩,
  ⟨0x800000000000400000a00000420000, 0x422, 0, [0x422, 0xa08]⟩,
  ⟨0x800400840000000420000, 0x422, 0, [0x422, 0x850]⟩,
  ⟨0x200000000000400408280000, 0x282, 0, [0x282, 0x40c]⟩,
  ⟨0x200000000000800808280000, 0x282, 0, [0x282, 0x80c]⟩,
  ⟨0x200400000440000000280000, 0x282, 0, [0x282, 0x450]⟩,
  ⟨0x200800000840000000280000, 0x282, 0, [0x282, 0x850]⟩,
  ⟨0x800000000200c00000000000000280000, 0x282, 0, [0x282, 0xc40]⟩,
  ⟨0x200000000000000400408300000, 0x302, 0, [0x302, 0x40c]⟩,
  ⟨0x200000000000000800808300000, 0x302, 0, [0x302, 0x80c]⟩,
  ⟨0x200000400000440000000300000, 0x302, 0, [0x302, 0x450]⟩,
  ⟨0x200000800000840000000300000, 0x302, 0, [0x302, 0x850]⟩,
  ⟨0x800000200000c00000000000000300000, 0x302, 0, [0x302, 0xc40]⟩,
  ⟨0x400000000000000000800808600000, 0x602, 0, [0x602, 0x80c]⟩,
  ⟨0x400000000800000840000000600000, 0x602, 0, [0x602, 0x850]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x400000080088420000, 0x8c, 0, [0x8c, 0x422]⟩,
  ⟨0x800000080088820000, 0x8c, 0, [0x8c, 0x822]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x400000440080088000000, 0x8c, 0, [0x8c, 0x450]⟩,
  ⟨0x800000840080088000000, 0x8c, 0, [0x8c, 0x850]⟩,
  ⟨0x200000000000300080088000000, 0x8c, 0, [0x8c, 0x310]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x400000000000000600080088000000, 0x8c, 0, [0x8c, 0x610]⟩,
  ⟨0x800000000000000a00080088000000, 0x8c, 0, [0x8c, 0xa10]⟩,
  ⟨0x800000000000000000c00080088000000, 0x8c, 0, [0x8c, 0xc10]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x800000000000000c00000080088000000, 0x8c, 0, [0x8c, 0xc20]⟩,
  ⟨0x800000000000c00000000080088000000, 0x8c, 0, [0x8c, 0xc40]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x400000440100108000000, 0x10c, 0, [0x10c, 0x450]⟩,
  ⟨0x800000840100108000000, 0x10c, 0, [0x10c, 0x850]⟩,
  ⟨0x200000000280100108000000, 0x10c, 0, [0x10c, 0x290]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x800000000000c00000000100108000000, 0x10c, 0, [0x10c, 0xc40]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x800000400408820000, 0x40c, 0, [0x40c, 0x822]⟩,
  ⟨0x800000000000000000400408a00000, 0x40c, 0, [0x40c, 0xa02]⟩,
  ⟨0x800000840400408000000, 0x40c, 0, [0x40c, 0x850]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x200000400000280000420000, 0x288, 0, [0x288, 0x422]⟩,
  ⟨0x200000800000280000820000, 0x288, 0, [0x288, 0x822]⟩,
  ⟨0x200400000440280000000000, 0x288, 0, [0x288, 0x450]⟩,
  ⟨0x200800000840280000000000, 0x288, 0, [0x288, 0x850]⟩,
  ⟨0x800000000200c00000000280000000000, 0x288, 0, [0x288, 0xc40]⟩,
  ⟨0x200000000400000300000420000, 0x308, 0, [0x308, 0x422]⟩,
  ⟨0x200000000800000300000820000, 0x308, 0, [0x308, 0x822]⟩,
  ⟨0x200000400000440300000000000, 0x308, 0, [0x308, 0x450]⟩,
  ⟨0x200000800000840300000000000, 0x308, 0, [0x308, 0x850]⟩,
  ⟨0x800000200000c00000000300000000000, 0x308, 0, [0x308, 0xc40]⟩,
  ⟨0x400000000000800000600000820000, 0x608, 0, [0x608, 0x822]⟩,
  ⟨0x400000000800000840600000000000, 0x608, 0, [0x608, 0x850]⟩,
  ⟨0x400800440000000820000, 0x450, 0, [0x450, 0x822]⟩,
  ⟨0x800000000400000440000000a00000, 0x450, 0, [0x450, 0xa02]⟩,
  ⟨0x400000440800808000000, 0x450, 0, [0x450, 0x80c]⟩,
  ⟨0x800000000400000440a00000000000, 0x450, 0, [0x450, 0xa08]⟩]

private theorem single5_eq : (eligibleSingletons false false 1 2)[24 + 5]? = some single5 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows5_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single5).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single5)) = rows5 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs5_eq : pairs 0 rows5 = items5 := by
  decide +kernel

private theorem items5_eq :
    (cacheAt (c0Rows false false) single5 0 2).map item = items5 :=
  cache_frozen fixed_eq rows5_eq pairs5_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search5 : start 1 0 0x10038024002007026004c006 points5 items5 = true := by
  decide +kernel

private theorem checked5 : checkQuarter 1 5 = true := by
  unfold checkQuarter
  rw [single5_eq]
  exact quarter_sound _ _ _ 0 0x10038024002007026004c006 points5 _ (by decide +kernel) items5_eq search5

private def single6 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x464 0x400440000000460000000, 1)]

private def points6 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x464]

private def rows6 : List Data := [
  ⟨0x80000000090000, 0x92, 0, false, true⟩,
  ⟨0x100000000110000, 0x112, 0, false, true⟩,
  ⟨0x200000000210000, 0x212, 0, false, false⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, false, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, true, true⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x200000000000220000, 0x222, 0, true, false⟩,
  ⟨0x800000000000820000, 0x822, 0, true, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, true, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, false, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, false, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, false⟩,
  ⟨0x800808000000, 0x80c, 0, true, false⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, false, false⟩,
  ⟨0x200000000000000000300000000, 0x304, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, true, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, false, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, true, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, false, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x200000240000000000000, 0x250, 0, true, false⟩,
  ⟨0x800000840000000000000, 0x850, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items6 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x400800808410000, 0x412, 0, [0x412, 0x80c]⟩,
  ⟨0x800000000a00000400000000410000, 0x412, 0, [0x412, 0xa40]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x800002002080a0000, 0xa2, 0, [0xa2, 0x20c]⟩,
  ⟨0x800008008080a0000, 0xa2, 0, [0xa2, 0x80c]⟩,
  ⟨0x801000001100a0000, 0xa2, 0, [0xa2, 0x114]⟩,
  ⟨0x802000002100a0000, 0xa2, 0, [0xa2, 0x214]⟩,
  ⟨0x808000008100a0000, 0xa2, 0, [0xa2, 0x814]⟩,
  ⟨0x2000000000800000003000a0000, 0xa2, 0, [0xa2, 0x304]⟩,
  ⟨0x8000000000800000009000a0000, 0xa2, 0, [0xa2, 0x904]⟩,
  ⟨0x800000000000080000000a000a0000, 0xa2, 0, [0xa2, 0xa04]⟩,
  ⟨0x2000000000800003000000a0000, 0xa2, 0, [0xa2, 0x308]⟩,
  ⟨0x4000000000800005000000a0000, 0xa2, 0, [0xa2, 0x508]⟩,
  ⟨0x8000000000800009000000a0000, 0xa2, 0, [0xa2, 0x908]⟩,
  ⟨0x4000000000000800006000000a0000, 0xa2, 0, [0xa2, 0x608]⟩,
  ⟨0x800000000000080000a000000a0000, 0xa2, 0, [0xa2, 0xa08]⟩,
  ⟨0x800000000000000080000c000000a0000, 0xa2, 0, [0xa2, 0xc08]⟩,
  ⟨0x2000802400000000a0000, 0xa2, 0, [0xa2, 0x250]⟩,
  ⟨0x8000808400000000a0000, 0xa2, 0, [0xa2, 0x850]⟩,
  ⟨0x2000000000803000000000a0000, 0xa2, 0, [0xa2, 0x310]⟩,
  ⟨0x4000000000805000000000a0000, 0xa2, 0, [0xa2, 0x510]⟩,
  ⟨0x8000000000809000000000a0000, 0xa2, 0, [0xa2, 0x910]⟩,
  ⟨0x4000000000000806000000000a0000, 0xa2, 0, [0xa2, 0x610]⟩,
  ⟨0x800000000000080a000000000a0000, 0xa2, 0, [0xa2, 0xa10]⟩,
  ⟨0x800000000000000080c000000000a0000, 0xa2, 0, [0xa2, 0xc10]⟩,
  ⟨0x800000000a000800000000000a0000, 0xa2, 0, [0xa2, 0xa40]⟩,
  ⟨0x4006000000000800000000000a0000, 0xa2, 0, [0xa2, 0x700]⟩,
  ⟨0x800a000000000800000000000a0000, 0xa2, 0, [0xa2, 0xb00]⟩,
  ⟨0x800000c000000000800000000000a0000, 0xa2, 0, [0xa2, 0xd00]⟩,
  ⟨0x800c000000000000800000000000a0000, 0xa2, 0, [0xa2, 0xe00]⟩,
  ⟨0x100000200208120000, 0x122, 0, [0x122, 0x20c]⟩,
  ⟨0x100000800808120000, 0x122, 0, [0x122, 0x80c]⟩,
  ⟨0x100200000210120000, 0x122, 0, [0x122, 0x214]⟩,
  ⟨0x100800000810120000, 0x122, 0, [0x122, 0x814]⟩,
  ⟨0x200000100000000280120000, 0x122, 0, [0x122, 0x284]⟩,
  ⟨0x800000100000000880120000, 0x122, 0, [0x122, 0x884]⟩,
  ⟨0x800000000000100000000a00120000, 0x122, 0, [0x122, 0xa04]⟩,
  ⟨0x200000100000280000120000, 0x122, 0, [0x122, 0x288]⟩,
  ⟨0x400000100000480000120000, 0x122, 0, [0x122, 0x488]⟩,
  ⟨0x800000100000880000120000, 0x122, 0, [0x122, 0x888]⟩,
  ⟨0x400000000000100000600000120000, 0x122, 0, [0x122, 0x608]⟩,
  ⟨0x800000000000100000a00000120000, 0x122, 0, [0x122, 0xa08]⟩,
  ⟨0x800000000000000100000c00000120000, 0x122, 0, [0x122, 0xc08]⟩,
  ⟨0x200100240000000120000, 0x122, 0, [0x122, 0x250]⟩,
  ⟨0x800100840000000120000, 0x122, 0, [0x122, 0x850]⟩,
  ⟨0x200000100280000000120000, 0x122, 0, [0x122, 0x290]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x800000000a00100000000000120000, 0x122, 0, [0x122, 0xa40]⟩,
  ⟨0x400000600000100000000000120000, 0x122, 0, [0x122, 0x680]⟩,
  ⟨0x800000a00000100000000000120000, 0x122, 0, [0x122, 0xa80]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x200000800808220000, 0x222, 0, [0x222, 0x80c]⟩,
  ⟨0x400000200000480000220000, 0x222, 0, [0x222, 0x488]⟩,
  ⟨0x400000000200000500000220000, 0x222, 0, [0x222, 0x508]⟩,
  ⟨0x800000000000000200000c00000220000, 0x222, 0, [0x222, 0xc08]⟩,
  ⟨0x800200840000000220000, 0x222, 0, [0x222, 0x850]⟩,
  ⟨0x400000000000800808480000, 0x482, 0, [0x482, 0x80c]⟩,
  ⟨0x400800000840000000480000, 0x482, 0, [0x482, 0x850]⟩,
  ⟨0x800000400a00000000000000480000, 0x482, 0, [0x482, 0xa40]⟩,
  ⟨0x400000000000000800808500000, 0x502, 0, [0x502, 0x80c]⟩,
  ⟨0x400000800000840000000500000, 0x502, 0, [0x502, 0x850]⟩,
  ⟨0x800400000a00000000000000500000, 0x502, 0, [0x502, 0xa40]⟩,
  ⟨0x400000000000000000800808600000, 0x602, 0, [0x602, 0x80c]⟩,
  ⟨0x400000000800000840000000600000, 0x602, 0, [0x602, 0x850]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x200000080088220000, 0x8c, 0, [0x8c, 0x222]⟩,
  ⟨0x800000080088820000, 0x8c, 0, [0x8c, 0x822]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x200000240080088000000, 0x8c, 0, [0x8c, 0x250]⟩,
  ⟨0x800000840080088000000, 0x8c, 0, [0x8c, 0x850]⟩,
  ⟨0x200000000000300080088000000, 0x8c, 0, [0x8c, 0x310]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x400000000000000600080088000000, 0x8c, 0, [0x8c, 0x610]⟩,
  ⟨0x800000000000000a00080088000000, 0x8c, 0, [0x8c, 0xa10]⟩,
  ⟨0x800000000000000000c00080088000000, 0x8c, 0, [0x8c, 0xc10]⟩,
  ⟨0x200000000300000080088000000, 0x8c, 0, [0x8c, 0x320]⟩,
  ⟨0x800000000900000080088000000, 0x8c, 0, [0x8c, 0x920]⟩,
  ⟨0x800000000000a00000080088000000, 0x8c, 0, [0x8c, 0xa20]⟩,
  ⟨0x800000000a00000000080088000000, 0x8c, 0, [0x8c, 0xa40]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x200000240100108000000, 0x10c, 0, [0x10c, 0x250]⟩,
  ⟨0x800000840100108000000, 0x10c, 0, [0x10c, 0x850]⟩,
  ⟨0x200000000280100108000000, 0x10c, 0, [0x10c, 0x290]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x200000280000100108000000, 0x10c, 0, [0x10c, 0x2a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000a00000000100108000000, 0x10c, 0, [0x10c, 0xa40]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x400200208410000, 0x20c, 0, [0x20c, 0x412]⟩,
  ⟨0x800000200208820000, 0x20c, 0, [0x20c, 0x822]⟩,
  ⟨0x400000000000200208480000, 0x20c, 0, [0x20c, 0x482]⟩,
  ⟨0x400000000000000200208500000, 0x20c, 0, [0x20c, 0x502]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x800000840200208000000, 0x20c, 0, [0x20c, 0x850]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x400000800000480000820000, 0x488, 0, [0x488, 0x822]⟩,
  ⟨0x400800000840480000000000, 0x488, 0, [0x488, 0x850]⟩,
  ⟨0x800000400a00000000480000000000, 0x488, 0, [0x488, 0xa40]⟩,
  ⟨0x400000000800000500000820000, 0x508, 0, [0x508, 0x822]⟩,
  ⟨0x400000800000840500000000000, 0x508, 0, [0x508, 0x850]⟩,
  ⟨0x800400000a00000000500000000000, 0x508, 0, [0x508, 0xa40]⟩,
  ⟨0x400000000000800000600000820000, 0x608, 0, [0x608, 0x822]⟩,
  ⟨0x400000000800000840600000000000, 0x608, 0, [0x608, 0x850]⟩,
  ⟨0x200800240000000820000, 0x250, 0, [0x250, 0x822]⟩,
  ⟨0x400200000240000000480000, 0x250, 0, [0x250, 0x482]⟩,
  ⟨0x400000200000240000000500000, 0x250, 0, [0x250, 0x502]⟩,
  ⟨0x800000000000200000240000000c00000, 0x250, 0, [0x250, 0xc02]⟩,
  ⟨0x200000240800808000000, 0x250, 0, [0x250, 0x80c]⟩,
  ⟨0x400200000240480000000000, 0x250, 0, [0x250, 0x488]⟩,
  ⟨0x400000200000240500000000000, 0x250, 0, [0x250, 0x508]⟩,
  ⟨0x800000000000200000240c00000000000, 0x250, 0, [0x250, 0xc08]⟩]

private theorem single6_eq : (eligibleSingletons false false 1 2)[24 + 6]? = some single6 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows6_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single6).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single6)) = rows6 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs6_eq : pairs 0 rows6 = items6 := by
  decide +kernel

private theorem items6_eq :
    (cacheAt (c0Rows false false) single6 0 2).map item = items6 :=
  cache_frozen fixed_eq rows6_eq pairs6_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search6 : start 1 0 0x10058044002007046004c006 points6 items6 = true := by
  decide +kernel

private theorem checked6 : checkQuarter 1 6 = true := by
  unfold checkQuarter
  rw [single6_eq]
  exact quarter_sound _ _ _ 0 0x10058044002007046004c006 points6 _ (by decide +kernel) items6_eq search6

private def single7 : Family := [(mk 0x4a 0x40000048000, 0), (mk 0x864 0x800840000000860000000, 1)]

private def points7 : List Nat := [0x7, 0x38, 0x1c0, 0x4a, 0x864]

private def rows7 : List Data := [
  ⟨0x80000000090000, 0x92, 0, false, true⟩,
  ⟨0x100000000110000, 0x112, 0, false, true⟩,
  ⟨0x200000000210000, 0x212, 0, false, false⟩,
  ⟨0x400000000410000, 0x412, 0, false, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x800000000000a0000, 0xa2, 0, true, true⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x200000000000220000, 0x222, 0, true, false⟩,
  ⟨0x400000000000420000, 0x422, 0, true, false⟩,
  ⟨0x200000000000000000280000, 0x282, 0, false, false⟩,
  ⟨0x400000000000000000480000, 0x482, 0, false, false⟩,
  ⟨0x800000000000000000880000, 0x882, 0, true, false⟩,
  ⟨0x200000000000000000000300000, 0x302, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, false, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, true, false⟩,
  ⟨0x80088000000, 0x8c, 0, true, true⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, false⟩,
  ⟨0x400408000000, 0x40c, 0, true, false⟩,
  ⟨0x80000090000000, 0x94, 0, false, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, false⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x200000000000000280000000, 0x284, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, false, false⟩,
  ⟨0x200000000000000000300000000, 0x304, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x200000000000280000000000, 0x288, 0, false, false⟩,
  ⟨0x400000000000480000000000, 0x488, 0, false, false⟩,
  ⟨0x800000000000880000000000, 0x888, 0, true, false⟩,
  ⟨0x200000000000000300000000000, 0x308, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, true, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, false, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x200000240000000000000, 0x250, 0, true, false⟩,
  ⟨0x400000440000000000000, 0x450, 0, true, false⟩,
  ⟨0x200000000280000000000000, 0x290, 0, false, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x200000000000300000000000000, 0x310, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x200000280000000000000000, 0x2a0, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x200000000300000000000000000, 0x320, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, true, false⟩,
  ⟨0x400000600000000000000000000000, 0x680, 0, false, false⟩,
  ⟨0x800000a00000000000000000000000, 0xa80, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x400600000000000000000000000000, 0x700, 0, false, false⟩,
  ⟨0x800a00000000000000000000000000, 0xb00, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items7 : List Item := [
  ⟨0x80100108090000, 0x92, 0, [0x92, 0x10c]⟩,
  ⟨0x800001001080a0000, 0xa2, 0, [0xa2, 0x10c]⟩,
  ⟨0x800002002080a0000, 0xa2, 0, [0xa2, 0x20c]⟩,
  ⟨0x800004004080a0000, 0xa2, 0, [0xa2, 0x40c]⟩,
  ⟨0x801000001100a0000, 0xa2, 0, [0xa2, 0x114]⟩,
  ⟨0x802000002100a0000, 0xa2, 0, [0xa2, 0x214]⟩,
  ⟨0x804000004100a0000, 0xa2, 0, [0xa2, 0x414]⟩,
  ⟨0x2000000000800000003000a0000, 0xa2, 0, [0xa2, 0x304]⟩,
  ⟨0x4000000000800000005000a0000, 0xa2, 0, [0xa2, 0x504]⟩,
  ⟨0x4000000000000800000006000a0000, 0xa2, 0, [0xa2, 0x604]⟩,
  ⟨0x2000000000800003000000a0000, 0xa2, 0, [0xa2, 0x308]⟩,
  ⟨0x4000000000800005000000a0000, 0xa2, 0, [0xa2, 0x508]⟩,
  ⟨0x8000000000800009000000a0000, 0xa2, 0, [0xa2, 0x908]⟩,
  ⟨0x4000000000000800006000000a0000, 0xa2, 0, [0xa2, 0x608]⟩,
  ⟨0x800000000000080000a000000a0000, 0xa2, 0, [0xa2, 0xa08]⟩,
  ⟨0x800000000000000080000c000000a0000, 0xa2, 0, [0xa2, 0xc08]⟩,
  ⟨0x2000802400000000a0000, 0xa2, 0, [0xa2, 0x250]⟩,
  ⟨0x4000804400000000a0000, 0xa2, 0, [0xa2, 0x450]⟩,
  ⟨0x2000000000803000000000a0000, 0xa2, 0, [0xa2, 0x310]⟩,
  ⟨0x4000000000805000000000a0000, 0xa2, 0, [0xa2, 0x510]⟩,
  ⟨0x8000000000809000000000a0000, 0xa2, 0, [0xa2, 0x910]⟩,
  ⟨0x4000000000000806000000000a0000, 0xa2, 0, [0xa2, 0x610]⟩,
  ⟨0x800000000000080a000000000a0000, 0xa2, 0, [0xa2, 0xa10]⟩,
  ⟨0x800000000000000080c000000000a0000, 0xa2, 0, [0xa2, 0xc10]⟩,
  ⟨0x4000000006000800000000000a0000, 0xa2, 0, [0xa2, 0x640]⟩,
  ⟨0x4006000000000800000000000a0000, 0xa2, 0, [0xa2, 0x700]⟩,
  ⟨0x800a000000000800000000000a0000, 0xa2, 0, [0xa2, 0xb00]⟩,
  ⟨0x800000c000000000800000000000a0000, 0xa2, 0, [0xa2, 0xd00]⟩,
  ⟨0x800c000000000000800000000000a0000, 0xa2, 0, [0xa2, 0xe00]⟩,
  ⟨0x100000200208120000, 0x122, 0, [0x122, 0x20c]⟩,
  ⟨0x100000400408120000, 0x122, 0, [0x122, 0x40c]⟩,
  ⟨0x100200000210120000, 0x122, 0, [0x122, 0x214]⟩,
  ⟨0x100400000410120000, 0x122, 0, [0x122, 0x414]⟩,
  ⟨0x200000100000000280120000, 0x122, 0, [0x122, 0x284]⟩,
  ⟨0x400000100000000480120000, 0x122, 0, [0x122, 0x484]⟩,
  ⟨0x400000000000100000000600120000, 0x122, 0, [0x122, 0x604]⟩,
  ⟨0x200000100000280000120000, 0x122, 0, [0x122, 0x288]⟩,
  ⟨0x400000100000480000120000, 0x122, 0, [0x122, 0x488]⟩,
  ⟨0x800000100000880000120000, 0x122, 0, [0x122, 0x888]⟩,
  ⟨0x400000000000100000600000120000, 0x122, 0, [0x122, 0x608]⟩,
  ⟨0x800000000000100000a00000120000, 0x122, 0, [0x122, 0xa08]⟩,
  ⟨0x800000000000000100000c00000120000, 0x122, 0, [0x122, 0xc08]⟩,
  ⟨0x200100240000000120000, 0x122, 0, [0x122, 0x250]⟩,
  ⟨0x400100440000000120000, 0x122, 0, [0x122, 0x450]⟩,
  ⟨0x200000100280000000120000, 0x122, 0, [0x122, 0x290]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x400000000600100000000000120000, 0x122, 0, [0x122, 0x640]⟩,
  ⟨0x400000600000100000000000120000, 0x122, 0, [0x122, 0x680]⟩,
  ⟨0x800000a00000100000000000120000, 0x122, 0, [0x122, 0xa80]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x200000400408220000, 0x222, 0, [0x222, 0x40c]⟩,
  ⟨0x800000200000880000220000, 0x222, 0, [0x222, 0x888]⟩,
  ⟨0x800000000200000900000220000, 0x222, 0, [0x222, 0x908]⟩,
  ⟨0x800000000000000200000c00000220000, 0x222, 0, [0x222, 0xc08]⟩,
  ⟨0x400200440000000220000, 0x222, 0, [0x222, 0x450]⟩,
  ⟨0x800000400000880000420000, 0x422, 0, [0x422, 0x888]⟩,
  ⟨0x800000000400000900000420000, 0x422, 0, [0x422, 0x908]⟩,
  ⟨0x800000000000400000a00000420000, 0x422, 0, [0x422, 0xa08]⟩,
  ⟨0x100080088110000, 0x8c, 0, [0x8c, 0x112]⟩,
  ⟨0x200080088210000, 0x8c, 0, [0x8c, 0x212]⟩,
  ⟨0x400080088410000, 0x8c, 0, [0x8c, 0x412]⟩,
  ⟨0x800080088810000, 0x8c, 0, [0x8c, 0x812]⟩,
  ⟨0x100000080088120000, 0x8c, 0, [0x8c, 0x122]⟩,
  ⟨0x200000080088220000, 0x8c, 0, [0x8c, 0x222]⟩,
  ⟨0x400000080088420000, 0x8c, 0, [0x8c, 0x422]⟩,
  ⟨0x200000000000000080088300000, 0x8c, 0, [0x8c, 0x302]⟩,
  ⟨0x400000000000000080088500000, 0x8c, 0, [0x8c, 0x502]⟩,
  ⟨0x800000000000000080088900000, 0x8c, 0, [0x8c, 0x902]⟩,
  ⟨0x400000000000000000080088600000, 0x8c, 0, [0x8c, 0x602]⟩,
  ⟨0x800000000000000000080088a00000, 0x8c, 0, [0x8c, 0xa02]⟩,
  ⟨0x800000000000000000000080088c00000, 0x8c, 0, [0x8c, 0xc02]⟩,
  ⟨0x200000240080088000000, 0x8c, 0, [0x8c, 0x250]⟩,
  ⟨0x400000440080088000000, 0x8c, 0, [0x8c, 0x450]⟩,
  ⟨0x200000000000300080088000000, 0x8c, 0, [0x8c, 0x310]⟩,
  ⟨0x400000000000500080088000000, 0x8c, 0, [0x8c, 0x510]⟩,
  ⟨0x800000000000900080088000000, 0x8c, 0, [0x8c, 0x910]⟩,
  ⟨0x400000000000000600080088000000, 0x8c, 0, [0x8c, 0x610]⟩,
  ⟨0x800000000000000a00080088000000, 0x8c, 0, [0x8c, 0xa10]⟩,
  ⟨0x800000000000000000c00080088000000, 0x8c, 0, [0x8c, 0xc10]⟩,
  ⟨0x200000000300000080088000000, 0x8c, 0, [0x8c, 0x320]⟩,
  ⟨0x400000000500000080088000000, 0x8c, 0, [0x8c, 0x520]⟩,
  ⟨0x400000000000600000080088000000, 0x8c, 0, [0x8c, 0x620]⟩,
  ⟨0x400000000600000000080088000000, 0x8c, 0, [0x8c, 0x640]⟩,
  ⟨0x400600000000000000080088000000, 0x8c, 0, [0x8c, 0x700]⟩,
  ⟨0x800a00000000000000080088000000, 0x8c, 0, [0x8c, 0xb00]⟩,
  ⟨0x800000c00000000000000080088000000, 0x8c, 0, [0x8c, 0xd00]⟩,
  ⟨0x800c00000000000000000080088000000, 0x8c, 0, [0x8c, 0xe00]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x200000000000100108280000, 0x10c, 0, [0x10c, 0x282]⟩,
  ⟨0x400000000000100108480000, 0x10c, 0, [0x10c, 0x482]⟩,
  ⟨0x800000000000100108880000, 0x10c, 0, [0x10c, 0x882]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x200000240100108000000, 0x10c, 0, [0x10c, 0x250]⟩,
  ⟨0x400000440100108000000, 0x10c, 0, [0x10c, 0x450]⟩,
  ⟨0x200000000280100108000000, 0x10c, 0, [0x10c, 0x290]⟩,
  ⟨0x400000000480100108000000, 0x10c, 0, [0x10c, 0x490]⟩,
  ⟨0x800000000880100108000000, 0x10c, 0, [0x10c, 0x890]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x200000280000100108000000, 0x10c, 0, [0x10c, 0x2a0]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x400000000600000000100108000000, 0x10c, 0, [0x10c, 0x640]⟩,
  ⟨0x400000600000000000100108000000, 0x10c, 0, [0x10c, 0x680]⟩,
  ⟨0x800000a00000000000100108000000, 0x10c, 0, [0x10c, 0xa80]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x800200208810000, 0x20c, 0, [0x20c, 0x812]⟩,
  ⟨0x400000200208420000, 0x20c, 0, [0x20c, 0x422]⟩,
  ⟨0x800000000000200208880000, 0x20c, 0, [0x20c, 0x882]⟩,
  ⟨0x800000000000000200208900000, 0x20c, 0, [0x20c, 0x902]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x400000440200208000000, 0x20c, 0, [0x20c, 0x450]⟩,
  ⟨0x800400408810000, 0x40c, 0, [0x40c, 0x812]⟩,
  ⟨0x800000000000400408880000, 0x40c, 0, [0x40c, 0x882]⟩,
  ⟨0x800000000000000400408900000, 0x40c, 0, [0x40c, 0x902]⟩,
  ⟨0x800000000000000000400408a00000, 0x40c, 0, [0x40c, 0xa02]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x200400240000000420000, 0x250, 0, [0x250, 0x422]⟩,
  ⟨0x800200000240000000880000, 0x250, 0, [0x250, 0x882]⟩,
  ⟨0x800000200000240000000900000, 0x250, 0, [0x250, 0x902]⟩,
  ⟨0x800000000000200000240000000c00000, 0x250, 0, [0x250, 0xc02]⟩,
  ⟨0x200000240400408000000, 0x250, 0, [0x250, 0x40c]⟩,
  ⟨0x800200000240880000000000, 0x250, 0, [0x250, 0x888]⟩,
  ⟨0x800000200000240900000000000, 0x250, 0, [0x250, 0x908]⟩,
  ⟨0x800000000000200000240c00000000000, 0x250, 0, [0x250, 0xc08]⟩,
  ⟨0x800400000440000000880000, 0x450, 0, [0x450, 0x882]⟩,
  ⟨0x800000400000440000000900000, 0x450, 0, [0x450, 0x902]⟩,
  ⟨0x800000000400000440000000a00000, 0x450, 0, [0x450, 0xa02]⟩,
  ⟨0x800400000440880000000000, 0x450, 0, [0x450, 0x888]⟩,
  ⟨0x800000400000440900000000000, 0x450, 0, [0x450, 0x908]⟩,
  ⟨0x800000000400000440a00000000000, 0x450, 0, [0x450, 0xa08]⟩,
  ⟨0x400000000600000800000000810000, 0x640, 0, [0x640, 0x812]⟩,
  ⟨0x400000800600000000000000880000, 0x640, 0, [0x640, 0x882]⟩,
  ⟨0x400800000600000000000000900000, 0x640, 0, [0x640, 0x902]⟩,
  ⟨0x400000800600000000880000000000, 0x640, 0, [0x640, 0x888]⟩,
  ⟨0x400800000600000000900000000000, 0x640, 0, [0x640, 0x908]⟩]

private theorem single7_eq : (eligibleSingletons false false 1 2)[24 + 7]? = some single7 := by
  rw [singles_eq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem rows7_eq : (((candidateTable.filter fun a =>
    decide (a.2 ≤ 0) && (fixed ++ single7).all (compatible a)).filter
      fun a => disjoint (rowEdges a) 0).map (data fixed single7)) = rows7 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pairs7_eq : pairs 0 rows7 = items7 := by
  decide +kernel

private theorem items7_eq :
    (cacheAt (c0Rows false false) single7 0 2).map item = items7 :=
  cache_frozen fixed_eq rows7_eq pairs7_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search7 : start 1 0 0x10098084002007086004c006 points7 items7 = true := by
  decide +kernel

private theorem checked7 : checkQuarter 1 7 = true := by
  unfold checkQuarter
  rw [single7_eq]
  exact quarter_sound _ _ _ 0 0x10098084002007086004c006 points7 _ (by decide +kernel) items7_eq search7

private theorem quarterProof : (n : Nat) → n < 8 → checkQuarter 1 n = true
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | 3, _ => checked3
  | 4, _ => checked4
  | 5, _ => checked5
  | 6, _ => checked6
  | 7, _ => checked7
  | n + 8, h => False.elim (by omega)

end QuarterSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  fun i => QuarterSearch.quarterProof i.val i.isLt
