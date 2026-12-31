import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1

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
open private OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.checkQuarter
  OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.quarter from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1 (checkQuarter quarter)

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

private def fixed : Family := [(mk 0x7 0x4006, 0), (mk 0x78 0x40060070000000000, 1), (mk 0x380 0x200300000000000000000000000, 0)]

private def singles : List Family := [
  [(mk 0x8a 0x80000088000, 0), (mk 0x112 0x100000000110000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x212 0x200000000210000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x122 0x100000000000120000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x222 0x200000000000220000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x142 0x100000000000000140000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x242 0x200000000000000240000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x10c 0x100108000000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x20c 0x200208000000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0x94 0x80000090000000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0xa4 0x800000000a0000000, 0)],
  [(mk 0x8a 0x80000088000, 0), (mk 0xc4 0x800000000000c0000000, 0)]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem singles_eq : eligibleSingletons true false 1 2 = singles := by
  decide +kernel

private theorem fixed_eq : c0Rows true false = fixed := by
  decide +kernel

private def single0 : Family := [(mk 0x8a 0x80000088000, 0), (mk 0x10c 0x100108000000, 0)]

private def points0 : List Nat := [0x7, 0x78, 0x380, 0x8a, 0x10c]

private def rows0 : List Data := [
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, false, true⟩,
  ⟨0x400000000410000, 0x412, 0, false, false⟩,
  ⟨0x800000000810000, 0x812, 0, false, false⟩,
  ⟨0x100000000000120000, 0x122, 0, true, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, true⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x100000000000000140000, 0x142, 0, true, true⟩,
  ⟨0x200000000000000240000, 0x242, 0, false, true⟩,
  ⟨0x400000000000000440000, 0x442, 0, false, false⟩,
  ⟨0x800000000000000840000, 0x842, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, true, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, true, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, false, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, false, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, false, false⟩,
  ⟨0x80000090000000, 0x94, 0, true, true⟩,
  ⟨0x200000210000000, 0x214, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x800000000a0000000, 0xa4, 0, true, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x800000000000c0000000, 0xc4, 0, true, true⟩,
  ⟨0x200000000000240000000, 0x244, 0, false, true⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, true, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, true, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, true, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400480000000000000000000, 0x4c0, 0, false, false⟩,
  ⟨0x800880000000000000000000, 0x8c0, 0, false, false⟩,
  ⟨0x400000500000000000000000000, 0x540, 0, false, false⟩,
  ⟨0x800000900000000000000000000, 0x940, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items0 : List Item := [
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x200000100000240110000, 0x112, 0, [0x112, 0x244]⟩,
  ⟨0x400000100000440110000, 0x112, 0, [0x112, 0x444]⟩,
  ⟨0x800000100000840110000, 0x112, 0, [0x112, 0x844]⟩,
  ⟨0x400000000100000480110000, 0x112, 0, [0x112, 0x484]⟩,
  ⟨0x800000000100000880110000, 0x112, 0, [0x112, 0x884]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x800000000000000000100000c00110000, 0x112, 0, [0x112, 0xc04]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x400480000100000000110000, 0x112, 0, [0x112, 0x4c0]⟩,
  ⟨0x800880000100000000110000, 0x112, 0, [0x112, 0x8c0]⟩,
  ⟨0x400000000600000100000000110000, 0x112, 0, [0x112, 0x640]⟩,
  ⟨0x800000000a00000100000000110000, 0x112, 0, [0x112, 0xa40]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x100200000210120000, 0x122, 0, [0x122, 0x214]⟩,
  ⟨0x100400000410120000, 0x122, 0, [0x122, 0x414]⟩,
  ⟨0x100800000810120000, 0x122, 0, [0x122, 0x814]⟩,
  ⟨0x200100000000240120000, 0x122, 0, [0x122, 0x244]⟩,
  ⟨0x400100000000440120000, 0x122, 0, [0x122, 0x444]⟩,
  ⟨0x800100000000840120000, 0x122, 0, [0x122, 0x844]⟩,
  ⟨0x400000100000000480120000, 0x122, 0, [0x122, 0x484]⟩,
  ⟨0x800000100000000880120000, 0x122, 0, [0x122, 0x884]⟩,
  ⟨0x400000000000100000000600120000, 0x122, 0, [0x122, 0x604]⟩,
  ⟨0x800000000000100000000a00120000, 0x122, 0, [0x122, 0xa04]⟩,
  ⟨0x800000000000000100000000c00120000, 0x122, 0, [0x122, 0xc04]⟩,
  ⟨0x400000000000100000600000120000, 0x122, 0, [0x122, 0x608]⟩,
  ⟨0x800000000000100000a00000120000, 0x122, 0, [0x122, 0xa08]⟩,
  ⟨0x800000000000000100000c00000120000, 0x122, 0, [0x122, 0xc08]⟩,
  ⟨0x400000100480000000120000, 0x122, 0, [0x122, 0x490]⟩,
  ⟨0x800000100880000000120000, 0x122, 0, [0x122, 0x890]⟩,
  ⟨0x400000000000100600000000120000, 0x122, 0, [0x122, 0x610]⟩,
  ⟨0x800000000000100a00000000120000, 0x122, 0, [0x122, 0xa10]⟩,
  ⟨0x800000000000000100c00000000120000, 0x122, 0, [0x122, 0xc10]⟩,
  ⟨0x400480100000000000120000, 0x122, 0, [0x122, 0x4c0]⟩,
  ⟨0x800880100000000000120000, 0x122, 0, [0x122, 0x8c0]⟩,
  ⟨0x400000000600100000000000120000, 0x122, 0, [0x122, 0x640]⟩,
  ⟨0x800000000a00100000000000120000, 0x122, 0, [0x122, 0xa40]⟩,
  ⟨0x800000000000c00100000000000120000, 0x122, 0, [0x122, 0xc40]⟩,
  ⟨0x800000000c00000100000000000120000, 0x122, 0, [0x122, 0xc80]⟩,
  ⟨0x800c00000000000100000000000120000, 0x122, 0, [0x122, 0xe00]⟩,
  ⟨0x100000200000210140000, 0x142, 0, [0x142, 0x214]⟩,
  ⟨0x100000400000410140000, 0x142, 0, [0x142, 0x414]⟩,
  ⟨0x100000800000810140000, 0x142, 0, [0x142, 0x814]⟩,
  ⟨0x100200000000220140000, 0x142, 0, [0x142, 0x224]⟩,
  ⟨0x100400000000420140000, 0x142, 0, [0x142, 0x424]⟩,
  ⟨0x100800000000820140000, 0x142, 0, [0x142, 0x824]⟩,
  ⟨0x400100000000000480140000, 0x142, 0, [0x142, 0x484]⟩,
  ⟨0x800100000000000880140000, 0x142, 0, [0x142, 0x884]⟩,
  ⟨0x400000000100000000000600140000, 0x142, 0, [0x142, 0x604]⟩,
  ⟨0x800000000100000000000a00140000, 0x142, 0, [0x142, 0xa04]⟩,
  ⟨0x800000000000100000000000c00140000, 0x142, 0, [0x142, 0xc04]⟩,
  ⟨0x400000000100000000600000140000, 0x142, 0, [0x142, 0x608]⟩,
  ⟨0x800000000100000000a00000140000, 0x142, 0, [0x142, 0xa08]⟩,
  ⟨0x800000000000100000000c00000140000, 0x142, 0, [0x142, 0xc08]⟩,
  ⟨0x400100000480000000140000, 0x142, 0, [0x142, 0x490]⟩,
  ⟨0x800100000880000000140000, 0x142, 0, [0x142, 0x890]⟩,
  ⟨0x400000000100000600000000140000, 0x142, 0, [0x142, 0x610]⟩,
  ⟨0x800000000100000a00000000140000, 0x142, 0, [0x142, 0xa10]⟩,
  ⟨0x800000000000100000c00000000140000, 0x142, 0, [0x142, 0xc10]⟩,
  ⟨0x400100480000000000140000, 0x142, 0, [0x142, 0x4a0]⟩,
  ⟨0x800100880000000000140000, 0x142, 0, [0x142, 0x8a0]⟩,
  ⟨0x400000000100600000000000140000, 0x142, 0, [0x142, 0x620]⟩,
  ⟨0x800000000100a00000000000140000, 0x142, 0, [0x142, 0xa20]⟩,
  ⟨0x800000000000100c00000000000140000, 0x142, 0, [0x142, 0xc20]⟩,
  ⟨0x800000000c00100000000000000140000, 0x142, 0, [0x142, 0xc80]⟩,
  ⟨0x800c00000000100000000000000140000, 0x142, 0, [0x142, 0xe00]⟩,
  ⟨0x400800000000000000880500000, 0x502, 0, [0x502, 0x884]⟩,
  ⟨0x800400000000000000a00000500000, 0x502, 0, [0x502, 0xa08]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x200080000090220000, 0x94, 0, [0x94, 0x222]⟩,
  ⟨0x400080000090420000, 0x94, 0, [0x94, 0x422]⟩,
  ⟨0x800080000090820000, 0x94, 0, [0x94, 0x822]⟩,
  ⟨0x100000080000090140000, 0x94, 0, [0x94, 0x142]⟩,
  ⟨0x200000080000090240000, 0x94, 0, [0x94, 0x242]⟩,
  ⟨0x400000080000090440000, 0x94, 0, [0x94, 0x442]⟩,
  ⟨0x800000080000090840000, 0x94, 0, [0x94, 0x842]⟩,
  ⟨0x400000000000080000090500000, 0x94, 0, [0x94, 0x502]⟩,
  ⟨0x800000000000080000090900000, 0x94, 0, [0x94, 0x902]⟩,
  ⟨0x400000000000000080000090600000, 0x94, 0, [0x94, 0x602]⟩,
  ⟨0x800000000000000080000090a00000, 0x94, 0, [0x94, 0xa02]⟩,
  ⟨0x800000000000000000080000090c00000, 0x94, 0, [0x94, 0xc02]⟩,
  ⟨0x400000000000000080600090000000, 0x94, 0, [0x94, 0x608]⟩,
  ⟨0x800000000000000080a00090000000, 0x94, 0, [0x94, 0xa08]⟩,
  ⟨0x800000000000000000080c00090000000, 0x94, 0, [0x94, 0xc08]⟩,
  ⟨0x400000000500080000090000000, 0x94, 0, [0x94, 0x520]⟩,
  ⟨0x800000000900080000090000000, 0x94, 0, [0x94, 0x920]⟩,
  ⟨0x400000000000600080000090000000, 0x94, 0, [0x94, 0x620]⟩,
  ⟨0x800000000000a00080000090000000, 0x94, 0, [0x94, 0xa20]⟩,
  ⟨0x800000000000000c00080000090000000, 0x94, 0, [0x94, 0xc20]⟩,
  ⟨0x400000500000080000090000000, 0x94, 0, [0x94, 0x540]⟩,
  ⟨0x800000900000080000090000000, 0x94, 0, [0x94, 0x940]⟩,
  ⟨0x400000000600000080000090000000, 0x94, 0, [0x94, 0x640]⟩,
  ⟨0x800000000a00000080000090000000, 0x94, 0, [0x94, 0xa40]⟩,
  ⟨0x800000000000c00000080000090000000, 0x94, 0, [0x94, 0xc40]⟩,
  ⟨0x800000c00000000000080000090000000, 0x94, 0, [0x94, 0xd00]⟩,
  ⟨0x800c00000000000000080000090000000, 0x94, 0, [0x94, 0xe00]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x802000000a0210000, 0xa4, 0, [0xa4, 0x212]⟩,
  ⟨0x804000000a0410000, 0xa4, 0, [0xa4, 0x412]⟩,
  ⟨0x808000000a0810000, 0xa4, 0, [0xa4, 0x812]⟩,
  ⟨0x1000800000000a0140000, 0xa4, 0, [0xa4, 0x142]⟩,
  ⟨0x2000800000000a0240000, 0xa4, 0, [0xa4, 0x242]⟩,
  ⟨0x4000800000000a0440000, 0xa4, 0, [0xa4, 0x442]⟩,
  ⟨0x8000800000000a0840000, 0xa4, 0, [0xa4, 0x842]⟩,
  ⟨0x4000000000800000000a0500000, 0xa4, 0, [0xa4, 0x502]⟩,
  ⟨0x8000000000800000000a0900000, 0xa4, 0, [0xa4, 0x902]⟩,
  ⟨0x4000000000000800000000a0600000, 0xa4, 0, [0xa4, 0x602]⟩,
  ⟨0x8000000000000800000000a0a00000, 0xa4, 0, [0xa4, 0xa02]⟩,
  ⟨0x8000000000000000800000000a0c00000, 0xa4, 0, [0xa4, 0xc02]⟩,
  ⟨0x4000000000000800006000a0000000, 0xa4, 0, [0xa4, 0x608]⟩,
  ⟨0x800000000000080000a000a0000000, 0xa4, 0, [0xa4, 0xa08]⟩,
  ⟨0x800000000000000080000c000a0000000, 0xa4, 0, [0xa4, 0xc08]⟩,
  ⟨0x4000000000805000000a0000000, 0xa4, 0, [0xa4, 0x510]⟩,
  ⟨0x8000000000809000000a0000000, 0xa4, 0, [0xa4, 0x910]⟩,
  ⟨0x4000000000000806000000a0000000, 0xa4, 0, [0xa4, 0x610]⟩,
  ⟨0x800000000000080a000000a0000000, 0xa4, 0, [0xa4, 0xa10]⟩,
  ⟨0x800000000000000080c000000a0000000, 0xa4, 0, [0xa4, 0xc10]⟩,
  ⟨0x4000005000800000000a0000000, 0xa4, 0, [0xa4, 0x540]⟩,
  ⟨0x8000009000800000000a0000000, 0xa4, 0, [0xa4, 0x940]⟩,
  ⟨0x4000000006000800000000a0000000, 0xa4, 0, [0xa4, 0x640]⟩,
  ⟨0x800000000a000800000000a0000000, 0xa4, 0, [0xa4, 0xa40]⟩,
  ⟨0x800000000000c000800000000a0000000, 0xa4, 0, [0xa4, 0xc40]⟩,
  ⟨0x800000c000000000800000000a0000000, 0xa4, 0, [0xa4, 0xd00]⟩,
  ⟨0x800c000000000000800000000a0000000, 0xa4, 0, [0xa4, 0xe00]⟩,
  ⟨0x800001000000c0110000, 0xc4, 0, [0xc4, 0x112]⟩,
  ⟨0x800002000000c0210000, 0xc4, 0, [0xc4, 0x212]⟩,
  ⟨0x800004000000c0410000, 0xc4, 0, [0xc4, 0x412]⟩,
  ⟨0x800008000000c0810000, 0xc4, 0, [0xc4, 0x812]⟩,
  ⟨0x801000000000c0120000, 0xc4, 0, [0xc4, 0x122]⟩,
  ⟨0x802000000000c0220000, 0xc4, 0, [0xc4, 0x222]⟩,
  ⟨0x804000000000c0420000, 0xc4, 0, [0xc4, 0x422]⟩,
  ⟨0x808000000000c0820000, 0xc4, 0, [0xc4, 0x822]⟩,
  ⟨0x4000000800000000000c0500000, 0xc4, 0, [0xc4, 0x502]⟩,
  ⟨0x8000000800000000000c0900000, 0xc4, 0, [0xc4, 0x902]⟩,
  ⟨0x4000000000800000000000c0600000, 0xc4, 0, [0xc4, 0x602]⟩,
  ⟨0x8000000000800000000000c0a00000, 0xc4, 0, [0xc4, 0xa02]⟩,
  ⟨0x8000000000000800000000000c0c00000, 0xc4, 0, [0xc4, 0xc02]⟩,
  ⟨0x4000000000800000006000c0000000, 0xc4, 0, [0xc4, 0x608]⟩,
  ⟨0x800000000080000000a000c0000000, 0xc4, 0, [0xc4, 0xa08]⟩,
  ⟨0x800000000000080000000c000c0000000, 0xc4, 0, [0xc4, 0xc08]⟩,
  ⟨0x4000000800005000000c0000000, 0xc4, 0, [0xc4, 0x510]⟩,
  ⟨0x8000000800009000000c0000000, 0xc4, 0, [0xc4, 0x910]⟩,
  ⟨0x4000000000800006000000c0000000, 0xc4, 0, [0xc4, 0x610]⟩,
  ⟨0x800000000080000a000000c0000000, 0xc4, 0, [0xc4, 0xa10]⟩,
  ⟨0x800000000000080000c000000c0000000, 0xc4, 0, [0xc4, 0xc10]⟩,
  ⟨0x4000000805000000000c0000000, 0xc4, 0, [0xc4, 0x520]⟩,
  ⟨0x8000000809000000000c0000000, 0xc4, 0, [0xc4, 0x920]⟩,
  ⟨0x4000000000806000000000c0000000, 0xc4, 0, [0xc4, 0x620]⟩,
  ⟨0x800000000080a000000000c0000000, 0xc4, 0, [0xc4, 0xa20]⟩,
  ⟨0x800000000000080c000000000c0000000, 0xc4, 0, [0xc4, 0xc20]⟩,
  ⟨0x800000c000000800000000000c0000000, 0xc4, 0, [0xc4, 0xd00]⟩,
  ⟨0x800c000000000800000000000c0000000, 0xc4, 0, [0xc4, 0xe00]⟩,
  ⟨0x800400000000000000480900000, 0x484, 0, [0x484, 0x902]⟩,
  ⟨0x800000400000000000a00480000000, 0x484, 0, [0x484, 0xa08]⟩,
  ⟨0x400800000000000000600000900000, 0x608, 0, [0x608, 0x902]⟩,
  ⟨0x400000800000000000600880000000, 0x608, 0, [0x608, 0x884]⟩]

private theorem single0_eq : (eligibleSingletons true false 1 2)[6 + 0]? = some single0 := by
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
    (cacheAt (c0Rows true false) single0 0 2).map item = items0 :=
  cache_frozen fixed_eq rows0_eq pairs0_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search0 : start 3 0 0x2003000000400601f010808c006 points0 items0 = true := by
  decide +kernel

private theorem checked0 : checkQuarter 3 0 = true := by
  unfold checkQuarter
  rw [single0_eq]
  exact quarter_sound _ _ _ 0 0x2003000000400601f010808c006 points0 _ (by decide +kernel) items0_eq search0

private def single1 : Family := [(mk 0x8a 0x80000088000, 0), (mk 0x20c 0x200208000000, 0)]

private def points1 : List Nat := [0x7, 0x78, 0x380, 0x8a, 0x20c]

private def rows1 : List Data := [
  ⟨0x100000000110000, 0x112, 0, false, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, false, false⟩,
  ⟨0x800000000810000, 0x812, 0, false, false⟩,
  ⟨0x100000000000120000, 0x122, 0, false, true⟩,
  ⟨0x200000000000220000, 0x222, 0, true, true⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x100000000000000140000, 0x142, 0, false, true⟩,
  ⟨0x200000000000000240000, 0x242, 0, true, true⟩,
  ⟨0x400000000000000440000, 0x442, 0, false, false⟩,
  ⟨0x800000000000000840000, 0x842, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, true, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, true, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, false, false⟩,
  ⟨0x80000090000000, 0x94, 0, true, true⟩,
  ⟨0x100000110000000, 0x114, 0, false, true⟩,
  ⟨0x400000410000000, 0x414, 0, false, false⟩,
  ⟨0x800000810000000, 0x814, 0, false, false⟩,
  ⟨0x800000000a0000000, 0xa4, 0, true, true⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x800000000000c0000000, 0xc4, 0, true, true⟩,
  ⟨0x100000000000140000000, 0x144, 0, false, true⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000480000000, 0x484, 0, true, false⟩,
  ⟨0x800000000000000880000000, 0x884, 0, true, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, true, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, true, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, true, false⟩,
  ⟨0x400000000480000000000000, 0x490, 0, false, false⟩,
  ⟨0x800000000880000000000000, 0x890, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, false, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, false, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400480000000000000000000, 0x4c0, 0, false, false⟩,
  ⟨0x800880000000000000000000, 0x8c0, 0, false, false⟩,
  ⟨0x400000500000000000000000000, 0x540, 0, false, false⟩,
  ⟨0x800000900000000000000000000, 0x940, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, false, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items1 : List Item := [
  ⟨0x400200000420210000, 0x212, 0, [0x212, 0x424]⟩,
  ⟨0x800200000820210000, 0x212, 0, [0x212, 0x824]⟩,
  ⟨0x400000200000440210000, 0x212, 0, [0x212, 0x444]⟩,
  ⟨0x800000200000840210000, 0x212, 0, [0x212, 0x844]⟩,
  ⟨0x400000000200000480210000, 0x212, 0, [0x212, 0x484]⟩,
  ⟨0x800000000200000880210000, 0x212, 0, [0x212, 0x884]⟩,
  ⟨0x400000000000200000500210000, 0x212, 0, [0x212, 0x504]⟩,
  ⟨0x800000000000200000900210000, 0x212, 0, [0x212, 0x904]⟩,
  ⟨0x800000000000000000200000c00210000, 0x212, 0, [0x212, 0xc04]⟩,
  ⟨0x400000000000200500000210000, 0x212, 0, [0x212, 0x508]⟩,
  ⟨0x800000000000200900000210000, 0x212, 0, [0x212, 0x908]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x400000480200000000210000, 0x212, 0, [0x212, 0x4a0]⟩,
  ⟨0x800000880200000000210000, 0x212, 0, [0x212, 0x8a0]⟩,
  ⟨0x400000000500200000000210000, 0x212, 0, [0x212, 0x520]⟩,
  ⟨0x800000000900200000000210000, 0x212, 0, [0x212, 0x920]⟩,
  ⟨0x800000000000000c00200000000210000, 0x212, 0, [0x212, 0xc20]⟩,
  ⟨0x400480000200000000210000, 0x212, 0, [0x212, 0x4c0]⟩,
  ⟨0x800880000200000000210000, 0x212, 0, [0x212, 0x8c0]⟩,
  ⟨0x400000500000200000000210000, 0x212, 0, [0x212, 0x540]⟩,
  ⟨0x800000900000200000000210000, 0x212, 0, [0x212, 0x940]⟩,
  ⟨0x800000000000c00000200000000210000, 0x212, 0, [0x212, 0xc40]⟩,
  ⟨0x800000000c00000000200000000210000, 0x212, 0, [0x212, 0xc80]⟩,
  ⟨0x800000c00000000000200000000210000, 0x212, 0, [0x212, 0xd00]⟩,
  ⟨0x200400000410220000, 0x222, 0, [0x222, 0x414]⟩,
  ⟨0x200800000810220000, 0x222, 0, [0x222, 0x814]⟩,
  ⟨0x400200000000440220000, 0x222, 0, [0x222, 0x444]⟩,
  ⟨0x800200000000840220000, 0x222, 0, [0x222, 0x844]⟩,
  ⟨0x400000200000000480220000, 0x222, 0, [0x222, 0x484]⟩,
  ⟨0x800000200000000880220000, 0x222, 0, [0x222, 0x884]⟩,
  ⟨0x400000000200000000500220000, 0x222, 0, [0x222, 0x504]⟩,
  ⟨0x800000000200000000900220000, 0x222, 0, [0x222, 0x904]⟩,
  ⟨0x800000000000000200000000c00220000, 0x222, 0, [0x222, 0xc04]⟩,
  ⟨0x400000000200000500000220000, 0x222, 0, [0x222, 0x508]⟩,
  ⟨0x800000000200000900000220000, 0x222, 0, [0x222, 0x908]⟩,
  ⟨0x800000000000000200000c00000220000, 0x222, 0, [0x222, 0xc08]⟩,
  ⟨0x400000200480000000220000, 0x222, 0, [0x222, 0x490]⟩,
  ⟨0x800000200880000000220000, 0x222, 0, [0x222, 0x890]⟩,
  ⟨0x400000000200500000000220000, 0x222, 0, [0x222, 0x510]⟩,
  ⟨0x800000000200900000000220000, 0x222, 0, [0x222, 0x910]⟩,
  ⟨0x800000000000000200c00000000220000, 0x222, 0, [0x222, 0xc10]⟩,
  ⟨0x400480200000000000220000, 0x222, 0, [0x222, 0x4c0]⟩,
  ⟨0x800880200000000000220000, 0x222, 0, [0x222, 0x8c0]⟩,
  ⟨0x400000500200000000000220000, 0x222, 0, [0x222, 0x540]⟩,
  ⟨0x800000900200000000000220000, 0x222, 0, [0x222, 0x940]⟩,
  ⟨0x800000000000c00200000000000220000, 0x222, 0, [0x222, 0xc40]⟩,
  ⟨0x800000000c00000200000000000220000, 0x222, 0, [0x222, 0xc80]⟩,
  ⟨0x800000c00000000200000000000220000, 0x222, 0, [0x222, 0xd00]⟩,
  ⟨0x200000400000410240000, 0x242, 0, [0x242, 0x414]⟩,
  ⟨0x200000800000810240000, 0x242, 0, [0x242, 0x814]⟩,
  ⟨0x200400000000420240000, 0x242, 0, [0x242, 0x424]⟩,
  ⟨0x200800000000820240000, 0x242, 0, [0x242, 0x824]⟩,
  ⟨0x400200000000000480240000, 0x242, 0, [0x242, 0x484]⟩,
  ⟨0x800200000000000880240000, 0x242, 0, [0x242, 0x884]⟩,
  ⟨0x400000200000000000500240000, 0x242, 0, [0x242, 0x504]⟩,
  ⟨0x800000200000000000900240000, 0x242, 0, [0x242, 0x904]⟩,
  ⟨0x800000000000200000000000c00240000, 0x242, 0, [0x242, 0xc04]⟩,
  ⟨0x400000200000000500000240000, 0x242, 0, [0x242, 0x508]⟩,
  ⟨0x800000200000000900000240000, 0x242, 0, [0x242, 0x908]⟩,
  ⟨0x800000000000200000000c00000240000, 0x242, 0, [0x242, 0xc08]⟩,
  ⟨0x400200000480000000240000, 0x242, 0, [0x242, 0x490]⟩,
  ⟨0x800200000880000000240000, 0x242, 0, [0x242, 0x890]⟩,
  ⟨0x400000200000500000000240000, 0x242, 0, [0x242, 0x510]⟩,
  ⟨0x800000200000900000000240000, 0x242, 0, [0x242, 0x910]⟩,
  ⟨0x800000000000200000c00000000240000, 0x242, 0, [0x242, 0xc10]⟩,
  ⟨0x400200480000000000240000, 0x242, 0, [0x242, 0x4a0]⟩,
  ⟨0x800200880000000000240000, 0x242, 0, [0x242, 0x8a0]⟩,
  ⟨0x400000200500000000000240000, 0x242, 0, [0x242, 0x520]⟩,
  ⟨0x800000200900000000000240000, 0x242, 0, [0x242, 0x920]⟩,
  ⟨0x800000000000200c00000000000240000, 0x242, 0, [0x242, 0xc20]⟩,
  ⟨0x800000000c00200000000000000240000, 0x242, 0, [0x242, 0xc80]⟩,
  ⟨0x800000c00000200000000000000240000, 0x242, 0, [0x242, 0xd00]⟩,
  ⟨0x400000800000000000000880600000, 0x602, 0, [0x602, 0x884]⟩,
  ⟨0x400800000000000000900000600000, 0x602, 0, [0x602, 0x908]⟩,
  ⟨0x100080000090120000, 0x94, 0, [0x94, 0x122]⟩,
  ⟨0x200080000090220000, 0x94, 0, [0x94, 0x222]⟩,
  ⟨0x400080000090420000, 0x94, 0, [0x94, 0x422]⟩,
  ⟨0x800080000090820000, 0x94, 0, [0x94, 0x822]⟩,
  ⟨0x100000080000090140000, 0x94, 0, [0x94, 0x142]⟩,
  ⟨0x200000080000090240000, 0x94, 0, [0x94, 0x242]⟩,
  ⟨0x400000080000090440000, 0x94, 0, [0x94, 0x442]⟩,
  ⟨0x800000080000090840000, 0x94, 0, [0x94, 0x842]⟩,
  ⟨0x400000000000080000090500000, 0x94, 0, [0x94, 0x502]⟩,
  ⟨0x800000000000080000090900000, 0x94, 0, [0x94, 0x902]⟩,
  ⟨0x400000000000000080000090600000, 0x94, 0, [0x94, 0x602]⟩,
  ⟨0x800000000000000080000090a00000, 0x94, 0, [0x94, 0xa02]⟩,
  ⟨0x800000000000000000080000090c00000, 0x94, 0, [0x94, 0xc02]⟩,
  ⟨0x400000000000080500090000000, 0x94, 0, [0x94, 0x508]⟩,
  ⟨0x800000000000080900090000000, 0x94, 0, [0x94, 0x908]⟩,
  ⟨0x800000000000000000080c00090000000, 0x94, 0, [0x94, 0xc08]⟩,
  ⟨0x400000000500080000090000000, 0x94, 0, [0x94, 0x520]⟩,
  ⟨0x800000000900080000090000000, 0x94, 0, [0x94, 0x920]⟩,
  ⟨0x400000000000600080000090000000, 0x94, 0, [0x94, 0x620]⟩,
  ⟨0x800000000000a00080000090000000, 0x94, 0, [0x94, 0xa20]⟩,
  ⟨0x800000000000000c00080000090000000, 0x94, 0, [0x94, 0xc20]⟩,
  ⟨0x400000500000080000090000000, 0x94, 0, [0x94, 0x540]⟩,
  ⟨0x800000900000080000090000000, 0x94, 0, [0x94, 0x940]⟩,
  ⟨0x400000000600000080000090000000, 0x94, 0, [0x94, 0x640]⟩,
  ⟨0x800000000a00000080000090000000, 0x94, 0, [0x94, 0xa40]⟩,
  ⟨0x800000000000c00000080000090000000, 0x94, 0, [0x94, 0xc40]⟩,
  ⟨0x800000c00000000000080000090000000, 0x94, 0, [0x94, 0xd00]⟩,
  ⟨0x800c00000000000000080000090000000, 0x94, 0, [0x94, 0xe00]⟩,
  ⟨0x200100000110220000, 0x114, 0, [0x114, 0x222]⟩,
  ⟨0x200000100000110240000, 0x114, 0, [0x114, 0x242]⟩,
  ⟨0x801000000a0110000, 0xa4, 0, [0xa4, 0x112]⟩,
  ⟨0x802000000a0210000, 0xa4, 0, [0xa4, 0x212]⟩,
  ⟨0x804000000a0410000, 0xa4, 0, [0xa4, 0x412]⟩,
  ⟨0x808000000a0810000, 0xa4, 0, [0xa4, 0x812]⟩,
  ⟨0x1000800000000a0140000, 0xa4, 0, [0xa4, 0x142]⟩,
  ⟨0x2000800000000a0240000, 0xa4, 0, [0xa4, 0x242]⟩,
  ⟨0x4000800000000a0440000, 0xa4, 0, [0xa4, 0x442]⟩,
  ⟨0x8000800000000a0840000, 0xa4, 0, [0xa4, 0x842]⟩,
  ⟨0x4000000000800000000a0500000, 0xa4, 0, [0xa4, 0x502]⟩,
  ⟨0x8000000000800000000a0900000, 0xa4, 0, [0xa4, 0x902]⟩,
  ⟨0x4000000000000800000000a0600000, 0xa4, 0, [0xa4, 0x602]⟩,
  ⟨0x8000000000000800000000a0a00000, 0xa4, 0, [0xa4, 0xa02]⟩,
  ⟨0x8000000000000000800000000a0c00000, 0xa4, 0, [0xa4, 0xc02]⟩,
  ⟨0x4000000000800005000a0000000, 0xa4, 0, [0xa4, 0x508]⟩,
  ⟨0x8000000000800009000a0000000, 0xa4, 0, [0xa4, 0x908]⟩,
  ⟨0x800000000000000080000c000a0000000, 0xa4, 0, [0xa4, 0xc08]⟩,
  ⟨0x4000000000805000000a0000000, 0xa4, 0, [0xa4, 0x510]⟩,
  ⟨0x8000000000809000000a0000000, 0xa4, 0, [0xa4, 0x910]⟩,
  ⟨0x4000000000000806000000a0000000, 0xa4, 0, [0xa4, 0x610]⟩,
  ⟨0x800000000000080a000000a0000000, 0xa4, 0, [0xa4, 0xa10]⟩,
  ⟨0x800000000000000080c000000a0000000, 0xa4, 0, [0xa4, 0xc10]⟩,
  ⟨0x4000005000800000000a0000000, 0xa4, 0, [0xa4, 0x540]⟩,
  ⟨0x8000009000800000000a0000000, 0xa4, 0, [0xa4, 0x940]⟩,
  ⟨0x4000000006000800000000a0000000, 0xa4, 0, [0xa4, 0x640]⟩,
  ⟨0x800000000a000800000000a0000000, 0xa4, 0, [0xa4, 0xa40]⟩,
  ⟨0x800000000000c000800000000a0000000, 0xa4, 0, [0xa4, 0xc40]⟩,
  ⟨0x800000c000000000800000000a0000000, 0xa4, 0, [0xa4, 0xd00]⟩,
  ⟨0x800c000000000000800000000a0000000, 0xa4, 0, [0xa4, 0xe00]⟩,
  ⟨0x100200000120210000, 0x124, 0, [0x124, 0x212]⟩,
  ⟨0x200100000000120240000, 0x124, 0, [0x124, 0x242]⟩,
  ⟨0x800001000000c0110000, 0xc4, 0, [0xc4, 0x112]⟩,
  ⟨0x800002000000c0210000, 0xc4, 0, [0xc4, 0x212]⟩,
  ⟨0x800004000000c0410000, 0xc4, 0, [0xc4, 0x412]⟩,
  ⟨0x800008000000c0810000, 0xc4, 0, [0xc4, 0x812]⟩,
  ⟨0x801000000000c0120000, 0xc4, 0, [0xc4, 0x122]⟩,
  ⟨0x802000000000c0220000, 0xc4, 0, [0xc4, 0x222]⟩,
  ⟨0x804000000000c0420000, 0xc4, 0, [0xc4, 0x422]⟩,
  ⟨0x808000000000c0820000, 0xc4, 0, [0xc4, 0x822]⟩,
  ⟨0x4000000800000000000c0500000, 0xc4, 0, [0xc4, 0x502]⟩,
  ⟨0x8000000800000000000c0900000, 0xc4, 0, [0xc4, 0x902]⟩,
  ⟨0x4000000000800000000000c0600000, 0xc4, 0, [0xc4, 0x602]⟩,
  ⟨0x8000000000800000000000c0a00000, 0xc4, 0, [0xc4, 0xa02]⟩,
  ⟨0x8000000000000800000000000c0c00000, 0xc4, 0, [0xc4, 0xc02]⟩,
  ⟨0x4000000800000005000c0000000, 0xc4, 0, [0xc4, 0x508]⟩,
  ⟨0x8000000800000009000c0000000, 0xc4, 0, [0xc4, 0x908]⟩,
  ⟨0x800000000000080000000c000c0000000, 0xc4, 0, [0xc4, 0xc08]⟩,
  ⟨0x4000000800005000000c0000000, 0xc4, 0, [0xc4, 0x510]⟩,
  ⟨0x8000000800009000000c0000000, 0xc4, 0, [0xc4, 0x910]⟩,
  ⟨0x4000000000800006000000c0000000, 0xc4, 0, [0xc4, 0x610]⟩,
  ⟨0x800000000080000a000000c0000000, 0xc4, 0, [0xc4, 0xa10]⟩,
  ⟨0x800000000000080000c000000c0000000, 0xc4, 0, [0xc4, 0xc10]⟩,
  ⟨0x4000000805000000000c0000000, 0xc4, 0, [0xc4, 0x520]⟩,
  ⟨0x8000000809000000000c0000000, 0xc4, 0, [0xc4, 0x920]⟩,
  ⟨0x4000000000806000000000c0000000, 0xc4, 0, [0xc4, 0x620]⟩,
  ⟨0x800000000080a000000000c0000000, 0xc4, 0, [0xc4, 0xa20]⟩,
  ⟨0x800000000000080c000000000c0000000, 0xc4, 0, [0xc4, 0xc20]⟩,
  ⟨0x800000c000000800000000000c0000000, 0xc4, 0, [0xc4, 0xd00]⟩,
  ⟨0x800c000000000800000000000c0000000, 0xc4, 0, [0xc4, 0xe00]⟩,
  ⟨0x100000200000140210000, 0x144, 0, [0x144, 0x212]⟩,
  ⟨0x100200000000140220000, 0x144, 0, [0x144, 0x222]⟩,
  ⟨0x800000400000000000000480a00000, 0x484, 0, [0x484, 0xa02]⟩,
  ⟨0x800400000000000900480000000, 0x484, 0, [0x484, 0x908]⟩,
  ⟨0x800400000000000000500000a00000, 0x508, 0, [0x508, 0xa02]⟩,
  ⟨0x400800000000000500880000000, 0x508, 0, [0x508, 0x884]⟩]

private theorem single1_eq : (eligibleSingletons true false 1 2)[6 + 1]? = some single1 := by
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
    (cacheAt (c0Rows true false) single1 0 2).map item = items1 :=
  cache_frozen fixed_eq rows1_eq pairs1_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search1 : start 3 0 0x2003000000400602f020808c006 points1 items1 = true := by
  decide +kernel

private theorem checked1 : checkQuarter 3 1 = true := by
  unfold checkQuarter
  rw [single1_eq]
  exact quarter_sound _ _ _ 0 0x2003000000400602f020808c006 points1 _ (by decide +kernel) items1_eq search1

private def single2 : Family := [(mk 0x8a 0x80000088000, 0), (mk 0x94 0x80000090000000, 0)]

private def points2 : List Nat := [0x7, 0x78, 0x380, 0x8a, 0x94]

private def rows2 : List Data := [
  ⟨0x100000000110000, 0x112, 0, true, true⟩,
  ⟨0x200000000210000, 0x212, 0, true, true⟩,
  ⟨0x400000000410000, 0x412, 0, true, false⟩,
  ⟨0x800000000810000, 0x812, 0, true, false⟩,
  ⟨0x100000000000120000, 0x122, 0, false, true⟩,
  ⟨0x200000000000220000, 0x222, 0, false, true⟩,
  ⟨0x400000000000420000, 0x422, 0, false, false⟩,
  ⟨0x800000000000820000, 0x822, 0, false, false⟩,
  ⟨0x100000000000000140000, 0x142, 0, false, true⟩,
  ⟨0x200000000000000240000, 0x242, 0, false, true⟩,
  ⟨0x400000000000000440000, 0x442, 0, false, false⟩,
  ⟨0x800000000000000840000, 0x842, 0, false, false⟩,
  ⟨0x400000000000000000000500000, 0x502, 0, false, false⟩,
  ⟨0x800000000000000000000900000, 0x902, 0, false, false⟩,
  ⟨0x400000000000000000000000600000, 0x602, 0, false, false⟩,
  ⟨0x800000000000000000000000a00000, 0xa02, 0, false, false⟩,
  ⟨0x800000000000000000000000000c00000, 0xc02, 0, false, false⟩,
  ⟨0x100108000000, 0x10c, 0, true, true⟩,
  ⟨0x200208000000, 0x20c, 0, true, true⟩,
  ⟨0x400408000000, 0x40c, 0, true, false⟩,
  ⟨0x800808000000, 0x80c, 0, true, false⟩,
  ⟨0x100000000120000000, 0x124, 0, false, true⟩,
  ⟨0x200000000220000000, 0x224, 0, false, true⟩,
  ⟨0x400000000420000000, 0x424, 0, false, false⟩,
  ⟨0x800000000820000000, 0x824, 0, false, false⟩,
  ⟨0x100000000000140000000, 0x144, 0, false, true⟩,
  ⟨0x200000000000240000000, 0x244, 0, false, true⟩,
  ⟨0x400000000000440000000, 0x444, 0, false, false⟩,
  ⟨0x800000000000840000000, 0x844, 0, false, false⟩,
  ⟨0x400000000000000000500000000, 0x504, 0, false, false⟩,
  ⟨0x800000000000000000900000000, 0x904, 0, false, false⟩,
  ⟨0x400000000000000000000600000000, 0x604, 0, false, false⟩,
  ⟨0x800000000000000000000a00000000, 0xa04, 0, false, false⟩,
  ⟨0x800000000000000000000000c00000000, 0xc04, 0, false, false⟩,
  ⟨0x400000000000000500000000000, 0x508, 0, false, false⟩,
  ⟨0x800000000000000900000000000, 0x908, 0, false, false⟩,
  ⟨0x400000000000000000600000000000, 0x608, 0, false, false⟩,
  ⟨0x800000000000000000a00000000000, 0xa08, 0, false, false⟩,
  ⟨0x800000000000000000000c00000000000, 0xc08, 0, false, false⟩,
  ⟨0x400000000000500000000000000, 0x510, 0, false, false⟩,
  ⟨0x800000000000900000000000000, 0x910, 0, false, false⟩,
  ⟨0x400000000000000600000000000000, 0x610, 0, false, false⟩,
  ⟨0x800000000000000a00000000000000, 0xa10, 0, false, false⟩,
  ⟨0x800000000000000000c00000000000000, 0xc10, 0, false, false⟩,
  ⟨0x400000480000000000000000, 0x4a0, 0, true, false⟩,
  ⟨0x800000880000000000000000, 0x8a0, 0, true, false⟩,
  ⟨0x400000000500000000000000000, 0x520, 0, false, false⟩,
  ⟨0x800000000900000000000000000, 0x920, 0, false, false⟩,
  ⟨0x400000000000600000000000000000, 0x620, 0, false, false⟩,
  ⟨0x800000000000a00000000000000000, 0xa20, 0, false, false⟩,
  ⟨0x800000000000000c00000000000000000, 0xc20, 0, false, false⟩,
  ⟨0x400480000000000000000000, 0x4c0, 0, true, false⟩,
  ⟨0x800880000000000000000000, 0x8c0, 0, true, false⟩,
  ⟨0x400000500000000000000000000, 0x540, 0, false, false⟩,
  ⟨0x800000900000000000000000000, 0x940, 0, false, false⟩,
  ⟨0x400000000600000000000000000000, 0x640, 0, false, false⟩,
  ⟨0x800000000a00000000000000000000, 0xa40, 0, false, false⟩,
  ⟨0x800000000000c00000000000000000000, 0xc40, 0, false, false⟩,
  ⟨0x800000000c00000000000000000000000, 0xc80, 0, true, false⟩,
  ⟨0x800000c00000000000000000000000000, 0xd00, 0, false, false⟩,
  ⟨0x800c00000000000000000000000000000, 0xe00, 0, false, false⟩]

private def items2 : List Item := [
  ⟨0x100200208110000, 0x112, 0, [0x112, 0x20c]⟩,
  ⟨0x100400408110000, 0x112, 0, [0x112, 0x40c]⟩,
  ⟨0x100800808110000, 0x112, 0, [0x112, 0x80c]⟩,
  ⟨0x200100000220110000, 0x112, 0, [0x112, 0x224]⟩,
  ⟨0x400100000420110000, 0x112, 0, [0x112, 0x424]⟩,
  ⟨0x800100000820110000, 0x112, 0, [0x112, 0x824]⟩,
  ⟨0x200000100000240110000, 0x112, 0, [0x112, 0x244]⟩,
  ⟨0x400000100000440110000, 0x112, 0, [0x112, 0x444]⟩,
  ⟨0x800000100000840110000, 0x112, 0, [0x112, 0x844]⟩,
  ⟨0x400000000000000100000600110000, 0x112, 0, [0x112, 0x604]⟩,
  ⟨0x800000000000000100000a00110000, 0x112, 0, [0x112, 0xa04]⟩,
  ⟨0x800000000000000000100000c00110000, 0x112, 0, [0x112, 0xc04]⟩,
  ⟨0x400000000000000100600000110000, 0x112, 0, [0x112, 0x608]⟩,
  ⟨0x800000000000000100a00000110000, 0x112, 0, [0x112, 0xa08]⟩,
  ⟨0x800000000000000000100c00000110000, 0x112, 0, [0x112, 0xc08]⟩,
  ⟨0x400000480100000000110000, 0x112, 0, [0x112, 0x4a0]⟩,
  ⟨0x800000880100000000110000, 0x112, 0, [0x112, 0x8a0]⟩,
  ⟨0x400000000000600100000000110000, 0x112, 0, [0x112, 0x620]⟩,
  ⟨0x800000000000a00100000000110000, 0x112, 0, [0x112, 0xa20]⟩,
  ⟨0x800000000000000c00100000000110000, 0x112, 0, [0x112, 0xc20]⟩,
  ⟨0x400480000100000000110000, 0x112, 0, [0x112, 0x4c0]⟩,
  ⟨0x800880000100000000110000, 0x112, 0, [0x112, 0x8c0]⟩,
  ⟨0x400000000600000100000000110000, 0x112, 0, [0x112, 0x640]⟩,
  ⟨0x800000000a00000100000000110000, 0x112, 0, [0x112, 0xa40]⟩,
  ⟨0x800000000000c00000100000000110000, 0x112, 0, [0x112, 0xc40]⟩,
  ⟨0x800000000c00000000100000000110000, 0x112, 0, [0x112, 0xc80]⟩,
  ⟨0x800c00000000000000100000000110000, 0x112, 0, [0x112, 0xe00]⟩,
  ⟨0x200400408210000, 0x212, 0, [0x212, 0x40c]⟩,
  ⟨0x200800808210000, 0x212, 0, [0x212, 0x80c]⟩,
  ⟨0x400200000420210000, 0x212, 0, [0x212, 0x424]⟩,
  ⟨0x800200000820210000, 0x212, 0, [0x212, 0x824]⟩,
  ⟨0x400000200000440210000, 0x212, 0, [0x212, 0x444]⟩,
  ⟨0x800000200000840210000, 0x212, 0, [0x212, 0x844]⟩,
  ⟨0x400000000000200000500210000, 0x212, 0, [0x212, 0x504]⟩,
  ⟨0x800000000000200000900210000, 0x212, 0, [0x212, 0x904]⟩,
  ⟨0x800000000000000000200000c00210000, 0x212, 0, [0x212, 0xc04]⟩,
  ⟨0x400000000000200500000210000, 0x212, 0, [0x212, 0x508]⟩,
  ⟨0x800000000000200900000210000, 0x212, 0, [0x212, 0x908]⟩,
  ⟨0x800000000000000000200c00000210000, 0x212, 0, [0x212, 0xc08]⟩,
  ⟨0x400000480200000000210000, 0x212, 0, [0x212, 0x4a0]⟩,
  ⟨0x800000880200000000210000, 0x212, 0, [0x212, 0x8a0]⟩,
  ⟨0x400000000500200000000210000, 0x212, 0, [0x212, 0x520]⟩,
  ⟨0x800000000900200000000210000, 0x212, 0, [0x212, 0x920]⟩,
  ⟨0x800000000000000c00200000000210000, 0x212, 0, [0x212, 0xc20]⟩,
  ⟨0x400480000200000000210000, 0x212, 0, [0x212, 0x4c0]⟩,
  ⟨0x800880000200000000210000, 0x212, 0, [0x212, 0x8c0]⟩,
  ⟨0x400000500000200000000210000, 0x212, 0, [0x212, 0x540]⟩,
  ⟨0x800000900000200000000210000, 0x212, 0, [0x212, 0x940]⟩,
  ⟨0x800000000000c00000200000000210000, 0x212, 0, [0x212, 0xc40]⟩,
  ⟨0x800000000c00000000200000000210000, 0x212, 0, [0x212, 0xc80]⟩,
  ⟨0x800000c00000000000200000000210000, 0x212, 0, [0x212, 0xd00]⟩,
  ⟨0x400800808410000, 0x412, 0, [0x412, 0x80c]⟩,
  ⟨0x800000880400000000410000, 0x412, 0, [0x412, 0x8a0]⟩,
  ⟨0x800880000400000000410000, 0x412, 0, [0x412, 0x8c0]⟩,
  ⟨0x100000200208120000, 0x122, 0, [0x122, 0x20c]⟩,
  ⟨0x100000000200208140000, 0x142, 0, [0x142, 0x20c]⟩,
  ⟨0x200100108210000, 0x10c, 0, [0x10c, 0x212]⟩,
  ⟨0x400100108410000, 0x10c, 0, [0x10c, 0x412]⟩,
  ⟨0x800100108810000, 0x10c, 0, [0x10c, 0x812]⟩,
  ⟨0x200000100108220000, 0x10c, 0, [0x10c, 0x222]⟩,
  ⟨0x400000100108420000, 0x10c, 0, [0x10c, 0x422]⟩,
  ⟨0x800000100108820000, 0x10c, 0, [0x10c, 0x822]⟩,
  ⟨0x200000000100108240000, 0x10c, 0, [0x10c, 0x242]⟩,
  ⟨0x400000000100108440000, 0x10c, 0, [0x10c, 0x442]⟩,
  ⟨0x800000000100108840000, 0x10c, 0, [0x10c, 0x842]⟩,
  ⟨0x400000000000000000100108600000, 0x10c, 0, [0x10c, 0x602]⟩,
  ⟨0x800000000000000000100108a00000, 0x10c, 0, [0x10c, 0xa02]⟩,
  ⟨0x800000000000000000000100108c00000, 0x10c, 0, [0x10c, 0xc02]⟩,
  ⟨0x400000000000000600100108000000, 0x10c, 0, [0x10c, 0x610]⟩,
  ⟨0x800000000000000a00100108000000, 0x10c, 0, [0x10c, 0xa10]⟩,
  ⟨0x800000000000000000c00100108000000, 0x10c, 0, [0x10c, 0xc10]⟩,
  ⟨0x400000480000100108000000, 0x10c, 0, [0x10c, 0x4a0]⟩,
  ⟨0x800000880000100108000000, 0x10c, 0, [0x10c, 0x8a0]⟩,
  ⟨0x400000000000600000100108000000, 0x10c, 0, [0x10c, 0x620]⟩,
  ⟨0x800000000000a00000100108000000, 0x10c, 0, [0x10c, 0xa20]⟩,
  ⟨0x800000000000000c00000100108000000, 0x10c, 0, [0x10c, 0xc20]⟩,
  ⟨0x400480000000100108000000, 0x10c, 0, [0x10c, 0x4c0]⟩,
  ⟨0x800880000000100108000000, 0x10c, 0, [0x10c, 0x8c0]⟩,
  ⟨0x400000000600000000100108000000, 0x10c, 0, [0x10c, 0x640]⟩,
  ⟨0x800000000a00000000100108000000, 0x10c, 0, [0x10c, 0xa40]⟩,
  ⟨0x800000000000c00000000100108000000, 0x10c, 0, [0x10c, 0xc40]⟩,
  ⟨0x800000000c00000000000100108000000, 0x10c, 0, [0x10c, 0xc80]⟩,
  ⟨0x800c00000000000000000100108000000, 0x10c, 0, [0x10c, 0xe00]⟩,
  ⟨0x400200208410000, 0x20c, 0, [0x20c, 0x412]⟩,
  ⟨0x800200208810000, 0x20c, 0, [0x20c, 0x812]⟩,
  ⟨0x400000200208420000, 0x20c, 0, [0x20c, 0x422]⟩,
  ⟨0x800000200208820000, 0x20c, 0, [0x20c, 0x822]⟩,
  ⟨0x400000000200208440000, 0x20c, 0, [0x20c, 0x442]⟩,
  ⟨0x800000000200208840000, 0x20c, 0, [0x20c, 0x842]⟩,
  ⟨0x400000000000000200208500000, 0x20c, 0, [0x20c, 0x502]⟩,
  ⟨0x800000000000000200208900000, 0x20c, 0, [0x20c, 0x902]⟩,
  ⟨0x800000000000000000000200208c00000, 0x20c, 0, [0x20c, 0xc02]⟩,
  ⟨0x400000000000500200208000000, 0x20c, 0, [0x20c, 0x510]⟩,
  ⟨0x800000000000900200208000000, 0x20c, 0, [0x20c, 0x910]⟩,
  ⟨0x800000000000000000c00200208000000, 0x20c, 0, [0x20c, 0xc10]⟩,
  ⟨0x400000480000200208000000, 0x20c, 0, [0x20c, 0x4a0]⟩,
  ⟨0x800000880000200208000000, 0x20c, 0, [0x20c, 0x8a0]⟩,
  ⟨0x400000000500000200208000000, 0x20c, 0, [0x20c, 0x520]⟩,
  ⟨0x800000000900000200208000000, 0x20c, 0, [0x20c, 0x920]⟩,
  ⟨0x800000000000000c00000200208000000, 0x20c, 0, [0x20c, 0xc20]⟩,
  ⟨0x400480000000200208000000, 0x20c, 0, [0x20c, 0x4c0]⟩,
  ⟨0x800880000000200208000000, 0x20c, 0, [0x20c, 0x8c0]⟩,
  ⟨0x400000500000000200208000000, 0x20c, 0, [0x20c, 0x540]⟩,
  ⟨0x800000900000000200208000000, 0x20c, 0, [0x20c, 0x940]⟩,
  ⟨0x800000000000c00000000200208000000, 0x20c, 0, [0x20c, 0xc40]⟩,
  ⟨0x800000000c00000000000200208000000, 0x20c, 0, [0x20c, 0xc80]⟩,
  ⟨0x800000c00000000000000200208000000, 0x20c, 0, [0x20c, 0xd00]⟩,
  ⟨0x800400408810000, 0x40c, 0, [0x40c, 0x812]⟩,
  ⟨0x800000880000400408000000, 0x40c, 0, [0x40c, 0x8a0]⟩,
  ⟨0x800880000000400408000000, 0x40c, 0, [0x40c, 0x8c0]⟩,
  ⟨0x100200000120210000, 0x124, 0, [0x124, 0x212]⟩,
  ⟨0x100000200000140210000, 0x144, 0, [0x144, 0x212]⟩,
  ⟨0x400000480800000000810000, 0x4a0, 0, [0x4a0, 0x812]⟩,
  ⟨0x400000480000800808000000, 0x4a0, 0, [0x4a0, 0x80c]⟩,
  ⟨0x400480000800000000810000, 0x4c0, 0, [0x4c0, 0x812]⟩,
  ⟨0x400480000000800808000000, 0x4c0, 0, [0x4c0, 0x80c]⟩]

private theorem single2_eq : (eligibleSingletons true false 1 2)[6 + 2]? = some single2 := by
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
    (cacheAt (c0Rows true false) single2 0 2).map item = items2 :=
  cache_frozen fixed_eq rows2_eq pairs2_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem search2 : start 3 0 0x2003000000400e00f009008c006 points2 items2 = true := by
  decide +kernel

private theorem checked2 : checkQuarter 3 2 = true := by
  unfold checkQuarter
  rw [single2_eq]
  exact quarter_sound _ _ _ 0 0x2003000000400e00f009008c006 points2 _ (by decide +kernel) items2_eq search2

private theorem quarterProof : (n : Nat) → n < 3 → checkQuarter 3 n = true
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | n + 3, h => False.elim (by omega)

end QuarterSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 :=
  fun i => QuarterSearch.quarterProof i.val i.isLt
