import OMAReductions.R_oeis_a121571_R1_H3_R1_H1_R2

-- Proof of oeis-a121571.R1.H3.R1.H1.R2.H1 using 8 low-memory shifted windowed DP
-- groups (adapted from PrimeFourthWindows in PR #231961) plus single-prime tail shifts.
-- Credit: @Oceanswave, @vmancier
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/231961

namespace OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1

open Finset

private def whole : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | _ :: ds, 0 => whole ds 0
  | d :: ds, k + 1 => whole ds (k + 1) ||| (whole ds k <<< d)

private def rows (bound : ℕ) : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | _ :: ws, 0 => rows bound ws 0
  | w :: ws, k + 1 => rows bound ws (k + 1) |||
      (((rows bound ws k) <<< (w ^ 4 / 240)) &&& (2 ^ (bound + 1) - 1))

private theorem row_spec (bound : ℕ) (ps : List ℕ) (uniq : ps.Nodup) (k q : ℕ) (hq : q ≤ bound) :
    (rows bound ps k).testBit q = true ↔
    ∃ T ⊆ ps.toFinset, T.card = k ∧ ∑ p ∈ T, p ^ 4 / 240 = q := by
  classical
  induction ps generalizing k q with
  | nil =>
    cases k with
    | zero => simp [rows, Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
    | succ k => simp [rows]
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp uniq).1
    have tail := (List.nodup_cons.mp uniq).2
    rw [List.toFinset_cons]
    cases k with
    | zero =>
      rw [rows, ih tail 0 q hq]
      simp
    | succ k =>
      rw [rows, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq, Nat.lt_succ_iff, hq, and_true]
      constructor
      · rintro (skip | ⟨hw, hit⟩)
        · obtain ⟨T, sub, card, total⟩ := (ih tail (k + 1) q hq).mp skip
          exact ⟨T, sub.trans (subset_insert p _), card, total⟩
        · obtain ⟨T, sub, card, total⟩ := (ih tail k (q - p ^ 4 / 240) (by omega)).mp hit
          have fresh : p ∉ T := fun h => hp (sub h)
          refine ⟨insert p T, insert_subset_insert _ sub, by simp [fresh, card], ?_⟩
          rw [sum_insert fresh, total]; omega
      · rintro ⟨T, sub, card, total⟩
        by_cases used : p ∈ T
        · right
          have sub' : T.erase p ⊆ ps.toFinset := by
            intro t ht
            exact (mem_insert.mp (sub (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
          have part := sum_erase_add T (fun w : ℕ => w ^ 4 / 240) used
          change (∑ w ∈ T.erase p, w ^ 4 / 240) + p ^ 4 / 240 = ∑ w ∈ T, w ^ 4 / 240 at part
          rw [total] at part
          exact ⟨by omega, (ih tail k (q - p ^ 4 / 240) (by omega)).mpr
            ⟨T.erase p, sub', by rw [card_erase_of_mem used, card]; omega, by omega⟩⟩
        · left
          exact (ih tail (k + 1) q hq).mpr ⟨T, fun i hi =>
            (mem_insert.mp (sub hi)).resolve_left (fun eq => used (eq ▸ hi)), card, total⟩

private theorem rows_whole (B : ℕ) (ps : List ℕ) (k i : ℕ) (hi : i ≤ B) :
    (rows B ps k).testBit i = (whole (ps.map fun p => p ^ 4 / 240) k).testBit i := by
  induction ps generalizing k i with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => exact ih _ _ hi
    | succ k =>
      rw [rows, List.map_cons, whole, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      rw [ih _ _ hi, ih _ _ (Nat.sub_le _ _ |>.trans hi)]
      simp [show i < B + 1 by omega]

private def trim (x c : ℕ) : ℕ := if x >>> c = 0 then x else x &&& ((1 <<< c) - 1)

private def value (c d a b : ℕ) : ℕ :=
  if c = 0 then 0 else (trim a c ||| (if c ≤ d then 0 else (trim b (c - d)) <<< d))

private def applyCells : List (ℕ × ℕ) → List ℕ → ℕ → List ℕ
  | [], _, _ => []
  | (c, d) :: cs, old, lower =>
      value c d (old.headD 0) lower :: applyCells cs old.tail (old.headD 0)

private def finalRow (steps : List (List (ℕ × ℕ))) : List ℕ :=
  steps.foldl (fun old cs => applyCells cs old 0) [1]

private theorem trim_bit (x c i : ℕ) : (trim x c).testBit i = (decide (i < c) && x.testBit i) := by
  by_cases short : x >>> c = 0
  · rw [trim, if_pos short]
    by_cases fit : i < c
    · simp [fit]
    · have eq : (x >>> c).testBit (i - c) = x.testBit i := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_lt fit)]
      rw [short, Nat.zero_testBit] at eq
      simp [fit, eq.symm]
  · rw [trim, if_neg short, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem value_bit (c d a b i : ℕ) (hi : i < c) :
    (value c d a b).testBit i = (a.testBit i || (decide (d ≤ i) && b.testBit (i - d))) := by
  have pos : c ≠ 0 := by omega
  rw [value, if_neg pos, Nat.testBit_or, trim_bit]
  by_cases out : c ≤ d
  · simp [out, hi, show ¬ d ≤ i by omega]
  · rw [if_neg out, Nat.testBit_shiftLeft, trim_bit]
    by_cases under : d ≤ i
    · simp [hi, under, show i - d < c - d by omega]
    · simp [hi, under]

private def field (xs : List ℕ) (k : ℕ) : ℕ := xs[k]?.getD 0

private theorem field_head (xs : List ℕ) : field xs 0 = xs.headD 0 := by cases xs <;> rfl

private theorem field_tail (xs : List ℕ) (k : ℕ) : field xs.tail k = field xs (k + 1) := by
  cases xs <;> rfl

private theorem size_cells (cs : List (ℕ × ℕ)) (old : List ℕ) (p : ℕ) :
    (applyCells cs old p).length = cs.length := by
  induction cs generalizing old p with
  | nil => rfl
  | cons cell cs ih => rcases cell with ⟨c, d⟩; simp [applyCells, ih]

private theorem cell_index (cs : List (ℕ × ℕ)) (old : List ℕ) (lower k : ℕ) (hk : k < cs.length) :
    field (applyCells cs old lower) k =
      value (cs[k].1) (cs[k].2) (field old k) (if k = 0 then lower else field old (k - 1)) := by
  induction cs generalizing old lower k with
  | nil => simp at hk
  | cons cell cs ih =>
    rcases cell with ⟨c, d⟩
    cases k with
    | zero => cases old <;> rfl
    | succ k =>
      change field (applyCells cs old.tail (old.headD 0)) k = _
      rw [ih _ _ k (by simpa using hk)]
      simp only [List.getElem_cons_succ, field_tail, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
      cases k <;> simp [field_head]

private abbrev Shape := List (ℕ × ℕ)
private def slot (cs : Shape) (k : ℕ) : ℕ × ℕ := cs[k]?.getD (0, 0)

private def fullStep (cs : Shape) (old : List ℕ) : List ℕ :=
  List.ofFn (n := cs.length) fun k =>
    field old k.val ||| ((if k.val = 0 then 0 else field old (k.val - 1)) <<< (cs[k].2))

private def safe (old cs : Shape) : Bool :=
  (List.range cs.length).all fun k =>
    let (c, d) := slot cs k
    decide ((k ≥ old.length ∨ c ≤ (slot old k).1) ∧
       (k = 0 ∨ k - 1 ≥ old.length ∨ c ≤ d + (slot old (k - 1)).1))

private structure Accurate (shape : Shape) (packed actual : List ℕ) : Prop where
  psize : packed.length = shape.length
  asize : actual.length = shape.length
  bits : ∀ k i, k < shape.length → i < (slot shape k).1 →
    (field packed k).testBit i = (field actual k).testBit i

private theorem arbitrary {ss : Shape} {xs ys : List ℕ} (ok : Accurate ss xs ys)
    (k i : ℕ) (within : k ≥ ss.length ∨ i < (slot ss k).1) :
    (field xs k).testBit i = (field ys k).testBit i := by
  rcases within with out | inside
  · rw [field, field, List.getElem?_eq_none (by have := ok.psize; omega),
      List.getElem?_eq_none (by have := ok.asize; omega)]
  · by_cases yes : k < ss.length
    · exact ok.bits k i yes inside
    · have a : xs[k]? = none := List.getElem?_eq_none (by have := ok.psize; omega)
      have b : ys[k]? = none := List.getElem?_eq_none (by have := ok.asize; omega)
      simp [field, a, b]

private theorem accurate_step {old cs : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (valid : safe old cs = true) :
    Accurate cs (applyCells cs xs 0) (fullStep cs ys) := by
  refine ⟨size_cells _ _ _, by simp [fullStep], ?_⟩
  intro k i hk hi
  have rule := of_decide_eq_true (List.all_eq_true.mp valid k (List.mem_range.mpr hk))
  change (k ≥ old.length ∨ (slot cs k).1 ≤ (slot old k).1) ∧
    (k = 0 ∨ k - 1 ≥ old.length ∨ (slot cs k).1 ≤ (slot cs k).2 + (slot old (k - 1)).1) at rule
  have here : slot cs k = cs[k] := by simp [slot, List.getElem?_eq_getElem hk]
  rw [here] at hi rule
  rw [cell_index _ _ _ _ hk, value_bit _ _ _ _ _ hi]
  have wide : field (fullStep cs ys) k =
      field ys k ||| ((if k = 0 then 0 else field ys (k - 1)) <<< cs[k].2) := by
    have idx : k < (fullStep cs ys).length := by simpa only [fullStep, List.length_ofFn] using hk
    change ((fullStep cs ys)[k]?.getD 0) = _
    rw [List.getElem?_eq_getElem idx]
    simp only [fullStep, Option.getD_some, List.getElem_ofFn]
    rfl
  rw [wide, Nat.testBit_or, Nat.testBit_shiftLeft, arbitrary ok k i (by omega)]
  by_cases use : cs[k].2 ≤ i
  · by_cases zero : k = 0
    · simp [zero]
    · have good : k - 1 ≥ old.length ∨ i - cs[k].2 < (slot old (k - 1)).1 := by omega
      simp only [zero, if_false, arbitrary ok _ _ good]
  · simp [use]

private def validChain : Shape → List Shape → Bool
  | _, [] => true
  | old, cs :: tail => safe old cs && validChain cs tail

private def terminal : Shape → List Shape → Shape
  | old, [] => old
  | _, cs :: tail => terminal cs tail

private theorem verified_chain {old : Shape} {xs ys : List ℕ} (ok : Accurate old xs ys)
    (steps : List Shape) (checks : validChain old steps = true) :
    Accurate (terminal old steps)
      (steps.foldl (fun acc cs => applyCells cs acc 0) xs)
      (steps.foldl (fun acc cs => fullStep cs acc) ys) := by
  induction steps generalizing old xs ys with
  | nil => exact ok
  | cons cs ss ih =>
    obtain ⟨next, rest⟩ := Bool.and_eq_true_iff.mp checks
    exact ih (accurate_step ok next) rest

private theorem output_bits (guard : ℕ) (steps : List Shape)
    (checks : validChain [(guard, 0)] steps = true) {k i : ℕ}
    (present : k < (terminal [(guard, 0)] steps).length)
    (lim : i < (slot (terminal [(guard, 0)] steps) k).1) :
    (field (finalRow steps) k).testBit i =
    (field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k).testBit i := by
  have initial : Accurate [(guard, 0)] [1] [1] := ⟨rfl, rfl, by intros; rfl⟩
  exact (verified_chain initial steps checks).bits k i present lim

private theorem field_out (xs : List ℕ) (k : ℕ) (out : xs.length ≤ k) : field xs k = 0 := by
  simp [field, List.getElem?_eq_none out]

private theorem full_size (cs : Shape) (old : List ℕ) : (fullStep cs old).length = cs.length :=
  List.length_ofFn

private theorem full_field (cs : Shape) (old : List ℕ) (k : ℕ) (hk : k < cs.length) :
    field (fullStep cs old) k =
      field old k ||| ((if k = 0 then 0 else field old (k - 1)) <<< cs[k].2) := by
  have idx : k < (fullStep cs old).length := by simpa only [full_size] using hk
  change ((fullStep cs old)[k]?.getD 0) = _
  rw [List.getElem?_eq_getElem idx]
  simp only [fullStep, Option.getD_some, List.getElem_ofFn]
  rfl

private theorem double_shift (x a b : ℕ) : (x <<< a) <<< b = x <<< (a + b) := by
  simp only [Nat.shiftLeft_eq, pow_add, mul_assoc]

private def aligned (K : ℕ) (base : ℕ → ℕ) (d : ℕ) (old : ℕ) (cs : Shape) : Bool :=
  decide (cs.length = min (old + 1) (K + 1)) &&
  (List.range (cs.length - 1)).all fun j => decide (base j + d = base (j + 1) + (slot cs (j + 1)).2)

private theorem advance_raw (K : ℕ) (base : ℕ → ℕ) {ds : List ℕ} {ys : List ℕ} {d : ℕ} {cs : Shape}
    (inv : ∀ k ≤ K, whole ds k = field ys k <<< base k)
    (ok : aligned K base d ys.length cs = true) (k : ℕ) (hk : k ≤ K) :
    whole (d :: ds) k = field (fullStep cs ys) k <<< base k := by
  obtain ⟨len, check⟩ := Bool.and_eq_true_iff.mp ok
  have size : cs.length = min (ys.length + 1) (K + 1) := of_decide_eq_true len
  by_cases has : k < cs.length
  · rw [full_field cs ys k has]
    cases k with
    | zero => simp [whole, inv _ (by omega)]
    | succ k =>
      have t := of_decide_eq_true (List.all_eq_true.mp check k (List.mem_range.mpr (by omega)))
      have e : base k + d = base (k + 1) + cs[k + 1].2 := by
        simpa [slot, List.getElem?_eq_getElem has] using t
      rw [whole, inv _ hk, inv _ (by omega), Nat.shiftLeft_or_distrib]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, double_shift, e,
        add_comm (base (k + 1))]
  · have far : ys.length < k := by omega
    rw [field_out (fullStep cs ys) k (by rw [full_size]; omega), Nat.zero_shiftLeft]
    cases k with
    | zero => omega
    | succ k =>
      rw [whole, inv _ hk, inv k (by omega), field_out ys k (by omega),
        field_out ys (k + 1) (by omega)]
      simp

private def compatible (K : ℕ) (base : ℕ → ℕ) : ℕ → List ℕ → List Shape → Bool
  | _, [], [] => true
  | n, d :: ds, cs :: steps => aligned K base d n cs && compatible K base cs.length ds steps
  | _, _, _ => false

private theorem chain_raw (K : ℕ) (base : ℕ → ℕ) (ds : List ℕ) (steps : List Shape) {ys old : List ℕ}
    (known : ∀ k ≤ K, whole old k = field ys k <<< base k)
    (ok : compatible K base ys.length ds steps = true) :
    ∀ k ≤ K, whole (ds.reverse ++ old) k =
      field (steps.foldl (fun acc cs => fullStep cs acc) ys) k <<< base k := by
  induction ds generalizing ys old steps with
  | nil =>
    cases steps with
    | nil => simpa using known
    | cons _ _ => simp [compatible] at ok
  | cons d ds ih =>
    cases steps with
    | nil => simp [compatible] at ok
    | cons cs steps =>
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      have here := advance_raw K base known a
      have rest := ih steps here (by simpa only [full_size] using b)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons]
        using rest

private theorem all_raw (K : ℕ) (base : ℕ → ℕ) (at0 : base 0 = 0)
    (ds : List ℕ) (steps : List Shape) (ok : compatible K base 1 ds steps = true)
    (k : ℕ) (hk : k ≤ K) :
    whole ds.reverse k = field (steps.foldl (fun acc cs => fullStep cs acc) [1]) k <<< base k := by
  have start (j : ℕ) (_ : j ≤ K) : whole [] j = field [1] j <<< base j := by
    cases j with
    | zero => simp [whole, field, at0]
    | succ j => simp [whole, field]
  simpa only [List.append_nil] using chain_raw K base ds steps start ok k hk

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len) - 1) = ((1 <<< len) - 1)) {i : ℕ}
    (l : lo ≤ i) (h : i < lo + len) : word.testBit i = true := by
  have e := congrArg (fun x : ℕ => x.testBit (i - lo)) check
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, show lo + (i - lo) = i by omega,
    decide_eq_true (show i - lo < len by omega), Bool.and_true] at e
  exact e

private def primesAll : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379]
private def baseTable : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319]
private def windowsH1 : List (ℕ × ℕ) := [
  (16000000,77000000),
  (4200000,34176960),
  (2100000,9745264),
  (1800000,4631555),
  (1700000,3853685),
  (1700000,3753685),
  (1800000,3753685),
  (2100000,3853685),
  (2300000,4631555),
  (2700000,4831555),
  (3300000,5641299),
  (3900000,7032271),
  (4600000,8177607),
  (5300000,10145264),
  (6500000,10845264),
  (7600000,14758831),
  (8900000,15858831),
  (10200000,19204056),
  (12000000,20504056),
  (13900000,22304056),
  (16100000,24963491),
  (18900000,32638025),
  (21800000,35438025),
  (25000000,39976960),
  (28700000,44934794),
  (32800000,50517143),
  (37700000,57330581),
  (43300000,68408545),
  (49500000,80311975),
  (55400000,86511975),
  (63000000,92411975),
  (71300000,113015053),
  (80600000,121315053),
  (89800000,130615053),
  (101100000,150209697),
  (113700000,161509697),
  (126100000,182909634),
  (139500000,201688028),
  (155900000,220153661),
  (172400000,241869737),
  (191300000,262056928),
  (212200000,294802487),
  (232900000,328795554),
  (256900000,361323603)
]

private def baseFn (k : ℕ) : ℕ := baseTable[k]?.getD 0
private def dsAll : List ℕ := primesAll.map (fun p => p ^ 4 / 240)

private def groupMeta (K guard : ℕ) (steps : List Shape) (items : List (ℕ × ℕ × ℕ)) : Bool :=
  items.all fun (k, lo, hi) =>
    decide (k ≤ K ∧ baseFn k ≤ lo ∧ lo ≤ hi ∧
      k < (terminal [(guard, 0)] steps).length ∧
      hi - baseFn k ≤ (slot (terminal [(guard, 0)] steps) k).1)

private def checkGroup (steps : List Shape) (items : List (ℕ × ℕ × ℕ)) : Bool :=
  let out := finalRow steps
  items.all fun (k, lo, hi) =>
    let off := lo - baseFn k
    let len := hi - lo
    let m := (1 <<< len) - 1
    decide (((field out k) >>> off) &&& m = m)

private theorem dp_group_sound (K M pBound guard : ℕ) (steps : List Shape)
    (items : List (ℕ × ℕ × ℕ))
    (hpr : (primesAll.take M).Nodup ∧ ∀ a ∈ primesAll.take M, a.Prime ∧ 5 < a ∧ a < pBound)
    (hvalid : validChain [(guard, 0)] steps = true)
    (hcompat : compatible K baseFn 1 (dsAll.take M) steps = true)
    (hmeta : groupMeta K guard steps items = true)
    (hchk : checkGroup steps items = true)
    {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ items) (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < pBound) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  have hm := of_decide_eq_true (List.all_eq_true.mp hmeta (k, lo, hi) hmem)
  obtain ⟨hkK, hbase, hle, hpres, hslot⟩ := hm
  have hc := of_decide_eq_true (List.all_eq_true.mp hchk (k, lo, hi) hmem)
  have hbit : (field (finalRow steps) k).testBit (q - baseFn k) = true :=
    ones_on hc (by omega) (by omega)
  have hraw := all_raw K baseFn rfl (dsAll.take M) steps hcompat k hkK
  have hout := output_bits guard steps hvalid hpres (i := q - baseFn k) (by omega)
  have hwhole : (whole (dsAll.take M).reverse k).testBit q = true := by
    rw [hraw, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, ← hout]
    exact hbit
  have hmap : (dsAll.take M).reverse = (primesAll.take M).reverse.map (fun p => p ^ 4 / 240) := by
    simp [dsAll, List.map_take, List.map_reverse]
  have hrow : (rows q (primesAll.take M).reverse k).testBit q = true := by
    rw [rows_whole q (primesAll.take M).reverse k q le_rfl, ← hmap]
    exact hwhole
  obtain ⟨T, hTsub, hTcard, hTsum⟩ :=
    (row_spec q (primesAll.take M).reverse (List.nodup_reverse.mpr hpr.1) k q le_rfl).mp hrow
  refine ⟨T, ?_, hTcard, hTsum⟩
  intro a ha
  have hmemT := hTsub ha
  rw [List.toFinset_reverse] at hmemT
  exact hpr.2 a (List.mem_toFinset.mp hmemT)

private theorem tail_shift {k p B q : ℕ} {s : Finset ℕ}
    (hp : p.Prime ∧ 5 < p) (hpB : p < B)
    (hs : ∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < p) (hsc : s.card = k)
    (hsum : (∑ a ∈ s, a ^ 4 / 240) + p ^ 4 / 240 = q) :
    ∃ t : Finset ℕ, (∀ a ∈ t, a.Prime ∧ 5 < a ∧ a < B) ∧ t.card = k + 1 ∧
      (∑ a ∈ t, a ^ 4 / 240) = q := by
  have hnot : p ∉ s := fun h => Nat.lt_irrefl p (hs p h).2.2
  refine ⟨insert p s, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | has
    · exact ⟨hp.1, hp.2, hpB⟩
    · have h := hs a has
      exact ⟨h.1, h.2.1, h.2.2.trans hpB⟩
  · rw [card_insert_of_notMem hnot, hsc]
  · rw [sum_insert hnot]; omega

private def guardG1 : ℕ := 76990958
private def itemsG1 : List (ℕ × ℕ × ℕ) := [(8,16000000,77000000), (9,4200000,34176960)]

set_option maxRecDepth 25000 in
private def stepsG1 : List Shape := [
  [(76983159,0), (76990958,0)],
  [(76971446,0), (76983210,51), (76990958,0)],
  [(76957320,0), (76971555,109), (76983268,58), (76990958,0)],
  [(76937336,0), (76957658,338), (76971842,287), (76983497,229), (76990958,0)],
  [(76905002,0), (76937869,533), (76958140,482), (76972266,424), (76983692,195), (76990958,0)],
  [(76855679,0), (76906158,1156), (76938974,1105), (76959187,1047), (76973084,818), (76984315,623), (76990958,0)],
  [(76800935,0), (76858616,2937), (76909044,2886), (76941802,2828), (76961786,2599), (76975488,2404), (76986096,1781), (76990958,0)],
  [(76720820,0), (76804773,3838), (76862403,3787), (76912773,3729), (76945302,3500), (76965091,3305), (76978170,2682), (76986997,901), (76990958,0)],
  [(76622747,0), (76728619,7799), (76812521,7748), (76870093,7690), (76920234,7461), (76952568,7266), (76971734,6643), (76983032,4862), (76990958,3961), (34160109,0)],
  [(76516195,0), (76634511,11764), (76740332,11713), (76824176,11655), (76881519,11426), (76931465,11231), (76963176,10608), (76980561,8827), (76990958,7926), (34160109,3965)],
  [(76368148,0), (76530430,14235), (76648695,14184), (76754458,14126), (76838073,13897), (76895221,13702), (76944544,13079), (76974474,11298), (76990958,10397), (34160109,6436)],
  [(76190737,0), (76388470,20322), (76550701,20271), (76668908,20213), (76774442,19984), (76857862,19789), (76914387,19166), (76961929,17385), (76990958,16484), (34160109,12523)],
  [(75962188,0), (76223604,32867), (76421286,32816), (76583459,32758), (76701437,32529), (76806776,32334), (76889573,31711), (76944317,29930), (76990958,29029), (34160109,25068)],
  [(75643805,0), (76012667,50479), (76274032,50428), (76471656,50370), (76633600,50141), (76751383,49946), (76856099,49323), (76937115,47542), (76990958,46641), (34160109,42680)],
  [(75267911,0), (75701486,57681), (76070297,57630), (76331604,57572), (76528999,57343), (76690748,57148), (76807908,56525), (76910843,54744), (76990958,53843), (34160109,49882)],
  [(74882912,0), (75351864,83953), (75785388,83902), (76154141,83844), (76415219,83615), (76612419,83420), (76773545,82797), (76888924,81016), (76990958,80115), (34160109,76154)],
  [(74442629,0), (74988784,105872), (75457685,105821), (75891151,105763), (76259675,105534), (76520558,105339), (76717135,104716), (76876480,102935), (76990958,102034), (34160109,98073)],
  [(73972796,0), (74560945,118316), (75107049,118265), (75575892,118207), (76009129,117978), (76377458,117783), (76637718,117160), (76832514,115379), (76990958,114478), (34160109,110517)],
  [(73455724,0), (74135078,162282), (74723176,162231), (75269222,162173), (75737836,161944), (76170878,161749), (76538584,161126), (76797063,159345), (76990958,158444), (34160109,154483)],
  [(72569531,0), (73653457,197733), (74332760,197682), (74920800,197624), (75466617,197395), (75935036,197200), (76367455,196577), (76733380,194796), (76990958,193895), (34160109,189934)],
  [(71603874,0), (72830947,261416), (73914822,261365), (74594067,261307), (75181878,261078), (75727500,260883), (76195296,260260), (76625934,258479), (76990958,257578), (34160109,253617)],
  [(70504932,0), (71972736,368862), (73199758,368811), (74283575,368753), (74962591,368524), (75550207,368329), (76095206,367706), (76561221,365925), (76990958,365024), (34160109,361063)],
  [(69383096,0), (70938507,433575), (72406260,433524), (73633224,433466), (74716812,433237), (75395633,433042), (75982626,432419), (76525844,430638), (76990958,429737), (34160109,425776)],
  [(67798373,0), (69852048,468952), (71407408,468901), (72875103,468843), (74101838,468614), (75185231,468419), (75863429,467796), (76448641,466015), (76990958,465114), (34160109,461153)],
  [(66178348,0), (68344528,546155), (70398152,546104), (71953454,546046), (73420920,545817), (74647460,545622), (75730230,544999), (76406647,543218), (76990958,542317), (34160109,538356)],
  [(64234952,0), (66766497,588149), (68932626,588098), (70986192,588040), (72541265,587811), (74008536,587616), (75234453,586993), (76315442,585212), (76990958,584311), (34160109,580350)],
  [(61973017,0), (64914306,679354), (67445800,679303), (69611871,679245), (71665208,679016), (73220086,678821), (74686734,678198), (75910870,676417), (76990958,675516), (34160109,671555)],
  [(59816135,0), (63056943,1083926), (65998181,1083875), (68529617,1083817), (70695459,1083588), (72748601,1083393), (74302856,1082770), (75767723,1080989), (76990958,1080088), (34160109,1076127)],
  [(57310947,0), (61043208,1227073), (64283965,1227022), (67225145,1226964), (69756352,1226735), (71921999,1226540), (73974518,1225917), (75526992,1224136), (76990958,1223235), (34160109,1219274)],
  [(54501154,0), (58778751,1467804), (62510961,1467753), (65751660,1467695), (68692611,1467466), (71223623,1467271), (73388647,1466648), (75439385,1464867), (76990958,1463966), (34160109,1460005)],
  [(51584562,0), (56056565,1555411), (60334111,1555360), (64066263,1555302), (67306733,1555073), (70247489,1554878), (72777878,1554255), (74941121,1552474), (76990958,1551573), (34160109,1547612)],
  [(48092983,0), (53638237,2053675), (58110189,2053624), (62387677,2053566), (66119600,2053337), (69359875,2053142), (72300008,2052519), (74828616,2050738), (76990958,2049837), (34160109,2045876)],
  [(44477973,0), (50259163,2166180), (55804366,2166129), (60276260,2166071), (64553519,2165842), (68285247,2165647), (71524899,2165024), (74463251,2163243), (76990958,2162342), (34160109,2158381)],
  [(40733951,0), (47009518,2531545), (52790657,2531494), (58335802,2531436), (62807467,2531207), (67084531,2531012), (70815636,2530389), (74053507,2528608), (76990958,2527707), (34160109,2523746)],
  [(37140920,0), (43675240,2941289), (49950756,2941238), (55731837,2941180), (61276753,2940951), (65748223,2940756), (70024664,2940133), (73753988,2938352), (76990958,2937451), (34160109,2933490)],
  [(32122907,0), (40381728,3240808), (46915997,3240757), (53191455,3240699), (58972307,3240470), (64517028,3240275), (68987875,3239652), (73262535,3237871), (76990958,3236970), (34160109,3233009)],
  [(25551122,0), (35855168,3732261), (44113938,3732210), (50648149,3732152), (56923378,3731923), (62704035,3731728), (68248133,3731105), (72717199,3729324), (76990958,3728423), (34160109,3724462)],
  [(18765238,0), (29828719,4277597), (40132714,4277546), (48391426,4277488), (54925408,4277259), (61200442,4277064), (66980476,4276441), (72522793,4274660), (76990958,4273759), (34160109,4269798)],
  [(11778674,0), (23237241,4472003), (34300671,4471952), (44604608,4471894), (52863091,4471665), (59396878,4471470), (65671289,4470847), (71449542,4469066), (76990958,4468165), (34160109,4464204)],
  [(5043540,0), (17323928,5545254), (28782444,5545203), (39845816,5545145), (50149524,5544916), (58407812,5544721), (64940976,5544098), (71213606,5542317), (76990958,5541416), (34160109,5537455)],
  [(0,0), (10824730,5781190), (23105067,5781139), (34563525,5781081), (45626668,5780852), (55930181,5780657), (64187846,5780034), (70719229,5778253), (76990958,5777352), (34160109,5773391)],
  [(0,0), (3505271,6275567), (17100246,6275516), (29380525,6275458), (40838754,6275229), (51901702,6275034), (62204592,6274411), (70460476,6272630), (76990958,6271729), (34160109,6267768)],
  [(0,0), (0,6534320), (10039540,6534269), (23634457,6534211), (35914507,6533982), (47372541,6533787), (58434866,6533164), (68735975,6531383), (76990958,6530482), (34160109,6526521)],
  [(0,0), (0,8258821), (4242527,8258770), (18298252,8258712), (31892940,8258483), (44172795,8258288), (55630206,8257665), (66690750,8255884), (76990958,8254983), (34160109,8251022)],
  [(0,0), (0,10304046), (0,10303995), (14546464,10303937), (28601960,10303708), (42196453,10303513), (54475685,10302890), (65931315,10301109), (76990958,10300208), (34160109,10296247)],
  [(0,0), (0,11063481), (0,11063430), (9071930,11063372), (25609607,11063143), (39664908,11062948), (53258778,11062325), (65536229,11060544), (76990958,11059643), (34160109,11055682)],
  [(0,0), (0,11458567), (0,11458516), (2353547,11458458), (20530159,11458229), (37067641,11458034), (51122319,11457411), (64714408,11455630), (76990958,11454729), (34160109,11450768)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (14633597,12280050), (32810014,12279855), (49346873,12279232), (63399770,12277451), (76990958,12276550), (34160109,12272589)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (8293839,13594688), (28228090,13594493), (46403884,13593870), (62938962,13592089), (76990958,13591188), (34160109,13587227)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (532540,14055496), (22349140,14055301), (42282768,14054678), (60456781,14052897), (76990958,14051996), (34160109,14048035)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (17070022,16537482), (38885999,16536859), (58817846,16535078), (76990958,16534177), (34160109,16530216)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (12773730,18176417), (35245816,18175794), (57060012,18174013), (76990958,18173112), (34160109,18169151)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (8177943,19934251), (32707358,19933628), (55177663,19931847), (76990958,19930946), (34160109,19926985)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (4016588,21816600), (29993920,21815977), (54521554,21814196), (76990958,21813295), (34160109,21809334)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (26488674,22472086), (52464225,22470305), (76990958,22469404), (34160109,22465443)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (24293222,24529415), (51016308,24527634), (76990958,24526733), (34160109,24522772)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (19563175,25977332), (50268773,25975551), (76990958,25974650), (34160109,25970689)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (9277233,26724867), (46286261,26723086), (76990958,26722185), (34160109,26718224)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (39982831,30705598), (76990958,30704697), (34160109,30700736)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (76990958,37008127), (34160109,37004166)]
]

set_option maxRecDepth 25000 in
private theorem validG1 : validChain [(guardG1, 0)] stepsG1 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG1 : compatible 9 baseFn 1 (dsAll.take 60) stepsG1 = true := by decide +kernel

private theorem metaG1 : groupMeta 9 guardG1 stepsG1 itemsG1 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG1 : checkGroup stepsG1 itemsG1 = true := by decide +kernel

private theorem coverG1 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG1)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 311) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 9 60 311 guardG1 stepsG1 itemsG1
    (by decide +kernel) validG1 compatG1 metaG1 checkG1 hmem hqlo hqhi

private def guardG2 : ℕ := 36744016
private def itemsG2 : List (ℕ × ℕ × ℕ) := [(10,2100000,9745264), (11,1800000,4631555), (12,1700000,3853685), (13,1700000,3753685), (14,1800000,3753685), (15,2100000,3853685), (16,2300000,4631555), (17,2700000,4831555), (18,3300000,5641299), (19,3900000,7032271), (20,4600000,8177607), (21,5300000,10145264), (22,6500000,10845264), (23,7600000,14758831), (24,8900000,15858831), (25,10200000,19204056), (26,12000000,20504056), (27,13900000,22304056), (28,16100000,24963491), (29,18900000,32638025), (30,21800000,35438025), (31,25000000,39976960), (32,28700000,44934794), (33,32800000,50517143)]

set_option maxRecDepth 25000 in
private def stepsG2 : List Shape := [
  [(34212471,0), (36744016,0)],
  [(31271233,0), (34212522,51), (36744016,0)],
  [(28030534,0), (31271342,109), (34212580,58), (36744016,0)],
  [(24298611,0), (28030872,338), (31271629,287), (34212809,229), (36744016,0)],
  [(20021547,0), (24299144,533), (28031354,482), (31272053,424), (34213004,195), (36744016,0)],
  [(15550700,0), (20022703,1156), (24300249,1105), (28032401,1047), (31272871,818), (34213627,623), (36744016,0)],
  [(10156420,0), (15553637,2937), (20025589,2886), (24303077,2828), (28035000,2599), (31275275,2404), (34215408,1781), (36744016,0)],
  [(9241876,0), (10160258,3838), (15557424,3787), (20029318,3729), (24306577,3500), (28038305,3305), (31277957,2682), (34216309,901), (36744016,0)],
  [(9087393,0), (9249675,7799), (10168006,7748), (15565114,7690), (20036779,7461), (24313843,7266), (28044948,6643), (31282819,4862), (34220270,3961), (36744016,0)],
  [(8901424,0), (9099157,11764), (9261388,11713), (10179661,11655), (15576540,11426), (20048010,11231), (24324451,10608), (28053775,8827), (31290745,7926), (34224235,3965), (36744016,0)],
  [(8654243,0), (8915659,14235), (9113341,14184), (9275514,14126), (10193558,13897), (15590242,13702), (20061089,13079), (24335749,11298), (28064172,10397), (31297181,6436), (34226706,2471), (36744016,0)],
  [(8305703,0), (8674565,20322), (8935930,20271), (9133554,20213), (9295498,19984), (10213347,19789), (15609408,19166), (20078474,17385), (24352233,16484), (28076695,12523), (31305739,8558), (34232793,6087), (36744016,0)],
  [(7904995,0), (8338570,32867), (8707381,32816), (8968688,32758), (9166083,32529), (9327832,32334), (10245058,31711), (15639338,29930), (20107503,29029), (24377301,25068), (28097798,21103), (31324371,18632), (34245338,12545), (36744016,0)],
  [(7486522,0), (7955474,50479), (8388998,50428), (8757751,50370), (9018829,50141), (9216029,49946), (9377155,49323), (10292600,47542), (15685979,46641), (20150183,42680), (24416016,38715), (28134042,36244), (31354528,30157), (34262950,17612), (36744016,0)],
  [(6998048,0), (7544203,57681), (8013104,57630), (8446570,57572), (8815094,57343), (9075977,57148), (9272554,56525), (9431899,54744), (10346443,53843), (15735861,49882), (20196100,45917), (24459462,43446), (28171401,37359), (31379342,24814), (34270152,7202), (36744016,0)],
  [(6493852,0), (7082001,83953), (7628105,83902), (8096948,83844), (8530185,83615), (8898514,83420), (9158774,82797), (9353570,81016), (9512014,80115), (10422597,76154), (15808050,72189), (20265818,69718), (24523093,63631), (28222487,51086), (31412816,33474), (34296424,26272), (36744016,0)],
  [(5920370,0), (6599724,105872), (7187822,105821), (7733868,105763), (8202482,105534), (8635524,105339), (9003230,104716), (9261709,102935), (9455604,102034), (9610087,98073), (10516705,94108), (15899687,91637), (20351368,85550), (24596098,73005), (28277880,55393), (31461007,48191), (34318343,21919), (36744016,0)],
  [(4954760,0), (6038686,118316), (6717989,118265), (7306029,118207), (7851846,117978), (8320265,117783), (8752684,117160), (9118609,115379), (9376187,114478), (9566121,110517), (9716639,106552), (10620786,104081), (15997681,97994), (20436817,85449), (24663935,67837), (28338515,60635), (31495370,34363), (34330787,12444), (36744016,0)],
  [(3889969,0), (5117042,162282), (6200917,162231), (6880162,162173), (7467973,161944), (8013595,161749), (8481391,161126), (8912029,159345), (9277053,158444), (9530670,154483), (9716639,150518), (7050807,148047), (10762746,141960), (16127096,129415), (20548620,111803), (24768536,104601), (28416844,78329), (31551780,56410), (34374753,43966), (36744016,0)],
  [(2619898,0), (4087702,197733), (5314724,197682), (6398541,197624), (7077557,197395), (7665173,197200), (8210172,196577), (8676187,194796), (9105924,193895), (9466987,189934), (9716639,185969), (4588685,183498), (7228218,177411), (10927612,164866), (16274350,147254), (20688672,140052), (24882316,113780), (28508705,91861), (31631197,79417), (34410204,35451), (36744016,0)],
  [(1325903,0), (2881314,261416), (4349067,261365), (5576031,261307), (6659619,261078), (7338440,260883), (7925433,260260), (8468651,258479), (8933765,257578), (9359541,253617), (9716639,249652), (4588685,247181), (4222583,241094), (7456767,228549), (11138549,210937), (16478085,203735), (20866135,177463), (25037860,155544), (28651805,143100), (31730331,99134), (34473887,63683), (36744016,0)],
  [(0,0), (1694765,368862), (3250125,368811), (4717820,368753), (5944555,368524), (7027948,368329), (7706146,367706), (8291358,365925), (8833675,365024), (9294828,361063), (9716639,357098), (4588685,354627), (3790483,348540), (4558578,335995), (7775150,318383), (11449730,311181), (16762994,284909), (21129125,262990), (25288406,250546), (28858385,206580), (31901460,171129), (34581333,107446), (36744016,0)],
  [(0,0), (74665,433575), (2128289,433524), (3683591,433466), (5151057,433237), (6377597,433042), (7460367,432419), (8136784,430638), (8721095,429737), (9259451,425776), (9716639,421811), (4588685,419340), (3790483,413253), (3657606,400708), (4941674,383096), (8151044,375894), (11799352,349622), (17090697,327703), (21444384,315259), (25559699,271293), (29094227,235842), (32073619,172159), (34646046,64713), (36744016,0)],
  [(0,0), (0,468952), (543566,468901), (2597132,468843), (4152205,468614), (5619476,468419), (6845393,467796), (7926382,466015), (8601898,465114), (9182248,461153), (9716639,457188), (4588685,454717), (3790483,448630), (3657606,436085), (3607117,418473), (5352945,411271), (8536043,384999), (12162432,363080), (17441333,350636), (21751054,306670), (25830918,271219), (29301763,207536), (32173709,100090), (34681423,35377), (36744016,0)],
  [(0,0), (0,546155), (0,546104), (1089612,546046), (3142949,545817), (4697827,545622), (6164475,544999), (7388611,543218), (8468699,542317), (9140254,538356), (9716639,534391), (4588685,531920), (3790483,525833), (3657606,513288), (3607117,495676), (3839137,488474), (5815147,462202), (8976326,440283), (12590271,427839), (17825206,383873), (22099476,348422), (26115657,284739), (29479056,177293), (32286289,112580), (34758626,77203), (36744016,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (1677423,587811), (3730565,587616), (5284820,586993), (6749687,585212), (7972922,584311), (9049049,580350), (9716639,576385), (4588685,573914), (3790483,567827), (3657606,555282), (3607117,537670), (3747932,530468), (4343333,504196), (6297424,482277), (9446159,469833), (13016138,425867), (18215622,390416), (22426209,326733), (26334944,219287), (29633630,154574), (32405486,119197), (34800620,41994), (36744016,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (190597,679016), (2356244,678821), (4408763,678198), (5961237,676417), (7425203,675516), (8644477,671555), (9716639,667590), (4588685,665119), (3790483,659032), (3657606,646487), (3607117,628875), (3649426,621673), (4343333,595401), (4810598,573482), (6858462,561038), (9963231,517072), (13497759,481621), (18633560,417938), (22736701,310492), (26580723,245779), (29844032,210402), (32538685,133199), (34891825,91205), (36744016,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (1273990,1083393), (3439014,1082770), (5489752,1080989), (7041325,1080088), (8501330,1076127), (9716639,1072162), (4588685,1069691), (3790483,1063604), (3657606,1051059), (3607117,1033447), (3649426,1026245), (4343333,999973), (4437451,978054), (5776208,965610), (7780106,921644), (10849424,886193), (14320269,822510), (19348624,715064), (23387052,650351), (27195697,614974), (30381803,537771), (33034462,495777), (35296397,404572), (36744016,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (2499907,1225917), (4663150,1224136), (6712987,1223235), (8260599,1219274), (9716639,1215309), (4588685,1212838), (3790483,1206751), (3657606,1194206), (3607117,1176594), (3649426,1169392), (4343333,1143120), (4437451,1121201), (5128869,1108757), (6840999,1064791), (8809446,1029340), (11815081,965657), (15178480,858211), (20142122,793498), (24145173,758121), (27876615,680918), (31020727,638924), (33582181,547719), (35439544,143147), (36744016,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (1436166,1466648), (3964774,1464867), (6127116,1463966), (8172992,1460005), (9716639,1456040), (4588685,1453569), (3790483,1447482), (3657606,1434937), (3607117,1417325), (3649426,1410123), (4343333,1383851), (4437451,1361932), (5128869,1349488), (6357549,1305522), (8111070,1270071), (10015834,1206388), (12914023,1098942), (16212709,1034229), (21140974,998852), (25066822,921649), (28756270,879655), (31809177,788450), (33966059,383878), (35680275,240731), (36744016,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (50288,1554255), (2988640,1552474), (5516347,1551573), (7674728,1547612), (9716639,1543647), (4588685,1541176), (3790483,1535089), (3657606,1522544), (3607117,1504932), (3649426,1497730), (4343333,1471458), (4437451,1449539), (5128869,1437095), (6357549,1393129), (7305142,1357678), (9405065,1293995), (11202383,1186549), (14035859,1121836), (17299168,1086459), (22150230,1009256), (26034084,967262), (29632327,876057), (32280662,471485), (34294397,328338), (35767882,87607), (36744016,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (2101026,2050738), (5038477,2049837), (7562223,2045876), (9716639,2041911), (4588685,2039440), (3790483,2033353), (3657606,2020808), (3607117,2003196), (3649426,1995994), (4343333,1969722), (4437451,1947803), (5128869,1935359), (6357549,1891393), (7305142,1855942), (9011373,1792259), (11089878,1684813), (12822483,1620100), (15620582,1584723), (18806688,1507520), (23615756,1465526), (27408405,1374321), (30602076,969749), (33107264,826602), (34880268,585871), (36266146,498264), (36744016,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (1026398,2163243), (4263368,2162342), (7196858,2158381), (9716639,2154416), (4588685,2151945), (3790483,2145858), (3657606,2133313), (3607117,2115701), (3649426,2108499), (4343333,2082227), (4437451,2060308), (5128869,2047864), (6357549,2003898), (7305142,1968447), (9011373,1904764), (10724513,1797318), (12822483,1732605), (14267191,1697228), (17240607,1620025), (20384719,1578031), (25102582,1486826), (28490659,1082254), (31541183,939107), (33805640,698376), (35491037,610769), (36378651,112505), (36744016,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (3554105,2527707), (6787114,2523746), (9716639,2519781), (4588685,2517310), (3790483,2511223), (3657606,2498678), (3607117,2481066), (3649426,2473864), (4343333,2447592), (4437451,2425673), (5128869,2413229), (6357549,2369263), (7305142,2333812), (9011373,2270129), (10314769,2162683), (12822483,2097970), (13857447,2062593), (16252581,1985390), (19184003,1943396), (22236910,1852191), (26550201,1447619), (29795131,1304472), (32604924,1063741), (34781774,976134), (35968907,477870), (36744016,365365)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (2763133,2937451), (6487595,2933490), (9716639,2929525), (4588685,2927054), (3790483,2920967), (3657606,2908422), (3607117,2890810), (3649426,2883608), (4343333,2857336), (4437451,2835417), (5128869,2822973), (6357549,2779007), (7305142,2743556), (9011373,2679873), (10015250,2572427), (12822483,2507714), (13557928,2472337), (16252581,2395134), (17847695,2353140), (21445938,2261935), (24094273,1857363), (28264417,1714216), (31268616,1473485), (33990802,1385878), (35669388,887614), (36744016,775109)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (1726344,3236970), (5996142,3233009), (9716639,3229044), (4588685,3226573), (3790483,3220486), (3657606,3207941), (3607117,3190329), (3649426,3183127), (4343333,3156855), (4437451,3134936), (5128869,3122492), (6357549,3078526), (7305142,3043075), (9011373,2979392), (9523797,2871946), (12822483,2807233), (13453521,2771856), (16252581,2694653), (16964422,2652659), (20409149,2561454), (23602820,2156882), (26108008,2013735), (30037421,1773004), (32954013,1685397), (35177935,1187133), (36744016,1074628)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (986602,3728423), (5450806,3724462), (9716639,3720497), (4588685,3718026), (3790483,3711939), (3657606,3699394), (3607117,3681782), (3649426,3674580), (4343333,3648308), (4437451,3626389), (5128869,3613945), (6357549,3569979), (7305142,3534528), (9011373,3470845), (9342501,3363399), (12822483,3298686), (13453521,3263309), (16252581,3186106), (16964422,3144112), (19669407,3052907), (23057484,2648335), (26108008,2505188), (28224428,2264457), (32214271,2176850), (34632599,1678586), (36744016,1566081)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (5256400,4269798), (9716639,4265833), (4588685,4263362), (3790483,4257275), (3657606,4244730), (3607117,4227118), (3649426,4219916), (4343333,4193644), (4437451,4171725), (5128869,4159281), (6357549,4115315), (7305142,4079864), (9011373,4016181), (9342501,3908735), (12822483,3844022), (13453521,3808645), (16252581,3731442), (16964422,3689448), (18401750,3598243), (22863078,3193671), (26108008,3050524), (27507116,2809793), (30946614,2722186), (34438193,2223922), (36744016,2111417)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (4183149,4464204), (9716639,4460239), (4588685,4457768), (3790483,4451681), (3657606,4439136), (3607117,4421524), (3649426,4414322), (4343333,4388050), (4437451,4366131), (5128869,4353687), (6357549,4309721), (7305142,4274270), (9011373,4210587), (9342501,4103141), (12822483,4038428), (13453521,4003051), (16252581,3925848), (16964422,3883854), (18085058,3792649), (21789827,3388077), (26108008,3244930), (27440194,3004199), (30423708,2916592), (33364942,2418328), (36744016,2305823)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (3947213,5537455), (9716639,5533490), (4588685,5531019), (3790483,5524932), (3657606,5512387), (3607117,5494775), (3649426,5487573), (4343333,5461301), (4437451,5439382), (5128869,5426938), (6357549,5382972), (7305142,5347521), (9011373,5283838), (9342501,5176392), (12822483,5111679), (13453521,5076302), (16252581,4999099), (16964422,4957105), (18085058,4865900), (21553891,4461328), (26108008,4318181), (27440194,4077450), (30423708,3989843), (33327857,3491579), (36744016,3379074)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (3452836,5773391), (9716639,5769426), (4588685,5766955), (3790483,5760868), (3657606,5748323), (3607117,5730711), (3649426,5723509), (4343333,5697237), (4437451,5675318), (5128869,5662874), (6357549,5618908), (7305142,5583457), (9011373,5519774), (9342501,5412328), (12822483,5347615), (13453521,5312238), (16252581,5235035), (16964422,5193041), (18085058,5101836), (21059514,4697264), (26108008,4554117), (27440194,4313386), (30423708,4225779), (33327857,3727515), (36744016,3615010)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (3194083,6267768), (9716639,6263803), (4588685,6261332), (3790483,6255245), (3657606,6242700), (3607117,6225088), (3649426,6217886), (4343333,6191614), (4437451,6169695), (5128869,6157251), (6357549,6113285), (7305142,6077834), (9011373,6014151), (9342501,5906705), (12822483,5841992), (13453521,5806615), (16252581,5729412), (16964422,5687418), (18085058,5596213), (20800761,5191641), (26108008,5048494), (27440194,4807763), (30423708,4720156), (33327857,4221892), (36744016,4109387)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (1469582,6526521), (9716639,6522556), (4588685,6520085), (3790483,6513998), (3657606,6501453), (3607117,6483841), (3649426,6476639), (4343333,6450367), (4437451,6428448), (5128869,6416004), (6357549,6372038), (7305142,6336587), (9011373,6272904), (9342501,6165458), (12822483,6100745), (13453521,6065368), (16252581,5988165), (16964422,5946171), (18085058,5854966), (19660557,5450394), (26108008,5307247), (27440194,5066516), (30423708,4978909), (33327857,4480645), (36744016,4368140)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (9716639,8247057), (4588685,8244586), (3790483,8238499), (3657606,8225954), (3607117,8208342), (3649426,8201140), (4343333,8174868), (4437451,8152949), (5128869,8140505), (6357549,8096539), (7305142,8061088), (9011373,7997405), (9342501,7889959), (12822483,7825246), (13453521,7789869), (16252581,7712666), (16964422,7670672), (18085058,7579467), (19660557,7174895), (26108008,7031748), (27440194,6791017), (30423708,6703410), (33327857,6205146), (36744016,6092641)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (9716639,10292282), (4588685,10289811), (3790483,10283724), (3657606,10271179), (3607117,10253567), (3649426,10246365), (4343333,10220093), (4437451,10198174), (5128869,10185730), (6357549,10141764), (7305142,10106313), (9011373,10042630), (9342501,9935184), (12822483,9870471), (13453521,9835094), (16252581,9757891), (16964422,9715897), (18085058,9624692), (19660557,9220120), (26108008,9076973), (27440194,8836242), (30423708,8748635), (33327857,8250371), (36744016,8137866)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (9716639,11051717), (4588685,11049246), (3790483,11043159), (3657606,11030614), (3607117,11013002), (3649426,11005800), (4343333,10979528), (4437451,10957609), (5128869,10945165), (6357549,10901199), (7305142,10865748), (9011373,10802065), (9342501,10694619), (12822483,10629906), (13453521,10594529), (16252581,10517326), (16964422,10475332), (18085058,10384127), (19660557,9979555), (26108008,9836408), (27440194,9595677), (30423708,9508070), (33327857,9009806), (36744016,8897301)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (9716639,11446803), (4588685,11444332), (3790483,11438245), (3657606,11425700), (3607117,11408088), (3649426,11400886), (4343333,11374614), (4437451,11352695), (5128869,11340251), (6357549,11296285), (7305142,11260834), (9011373,11197151), (9342501,11089705), (12822483,11024992), (13453521,10989615), (16252581,10912412), (16964422,10870418), (18085058,10779213), (19660557,10374641), (26108008,10231494), (27440194,9990763), (30423708,9903156), (33327857,9404892), (36744016,9292387)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (9716639,12268624), (4588685,12266153), (3790483,12260066), (3657606,12247521), (3607117,12229909), (3649426,12222707), (4343333,12196435), (4437451,12174516), (5128869,12162072), (6357549,12118106), (7305142,12082655), (9011373,12018972), (9342501,11911526), (12822483,11846813), (13453521,11811436), (16252581,11734233), (16964422,11692239), (18085058,11601034), (19660557,11196462), (26108008,11053315), (27440194,10812584), (30423708,10724977), (33327857,10226713), (36744016,10114208)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (9716639,13583262), (4588685,13580791), (3790483,13574704), (3657606,13562159), (3607117,13544547), (3649426,13537345), (4343333,13511073), (4437451,13489154), (5128869,13476710), (6357549,13432744), (7305142,13397293), (9011373,13333610), (9342501,13226164), (12822483,13161451), (13453521,13126074), (16252581,13048871), (16964422,13006877), (18085058,12915672), (19660557,12511100), (26108008,12367953), (27440194,12127222), (30423708,12039615), (33327857,11541351), (36744016,11428846)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (9716639,14044070), (4588685,14041599), (3790483,14035512), (3657606,14022967), (3607117,14005355), (3649426,13998153), (4343333,13971881), (4437451,13949962), (5128869,13937518), (6357549,13893552), (7305142,13858101), (9011373,13794418), (9342501,13686972), (12822483,13622259), (13453521,13586882), (16252581,13509679), (16964422,13467685), (18085058,13376480), (19660557,12971908), (26108008,12828761), (27440194,12588030), (30423708,12500423), (33327857,12002159), (36744016,11889654)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (9716639,16526251), (4588685,16523780), (3790483,16517693), (3657606,16505148), (3607117,16487536), (3649426,16480334), (4343333,16454062), (4437451,16432143), (5128869,16419699), (6357549,16375733), (7305142,16340282), (9011373,16276599), (9342501,16169153), (12822483,16104440), (13453521,16069063), (16252581,15991860), (16964422,15949866), (18085058,15858661), (19660557,15454089), (26108008,15310942), (27440194,15070211), (30423708,14982604), (33327857,14484340), (36744016,14371835)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (9716639,18165186), (4588685,18162715), (3790483,18156628), (3657606,18144083), (3607117,18126471), (3649426,18119269), (4343333,18092997), (4437451,18071078), (5128869,18058634), (6357549,18014668), (7305142,17979217), (9011373,17915534), (9342501,17808088), (12822483,17743375), (13453521,17707998), (16252581,17630795), (16964422,17588801), (18085058,17497596), (19660557,17093024), (26108008,16949877), (27440194,16709146), (30423708,16621539), (33327857,16123275), (36744016,16010770)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (9716639,19923020), (4588685,19920549), (3790483,19914462), (3657606,19901917), (3607117,19884305), (3649426,19877103), (4343333,19850831), (4437451,19828912), (5128869,19816468), (6357549,19772502), (7305142,19737051), (9011373,19673368), (9342501,19565922), (12822483,19501209), (13453521,19465832), (16252581,19388629), (16964422,19346635), (18085058,19255430), (19660557,18850858), (26108008,18707711), (27440194,18466980), (30423708,18379373), (33327857,17881109), (36744016,17768604)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (9716639,21805369), (4588685,21802898), (3790483,21796811), (3657606,21784266), (3607117,21766654), (3649426,21759452), (4343333,21733180), (4437451,21711261), (5128869,21698817), (6357549,21654851), (7305142,21619400), (9011373,21555717), (9342501,21448271), (12822483,21383558), (13453521,21348181), (16252581,21270978), (16964422,21228984), (18085058,21137779), (19660557,20733207), (26108008,20590060), (27440194,20349329), (30423708,20261722), (33327857,19763458), (36744016,19650953)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (9716639,22461478), (4588685,22459007), (3790483,22452920), (3657606,22440375), (3607117,22422763), (3649426,22415561), (4343333,22389289), (4437451,22367370), (5128869,22354926), (6357549,22310960), (7305142,22275509), (9011373,22211826), (9342501,22104380), (12822483,22039667), (13453521,22004290), (16252581,21927087), (16964422,21885093), (18085058,21793888), (19660557,21389316), (26108008,21246169), (27440194,21005438), (30423708,20917831), (33327857,20419567), (36744016,20307062)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (9716639,24518807), (4588685,24516336), (3790483,24510249), (3657606,24497704), (3607117,24480092), (3649426,24472890), (4343333,24446618), (4437451,24424699), (5128869,24412255), (6357549,24368289), (7305142,24332838), (9011373,24269155), (9342501,24161709), (12822483,24096996), (13453521,24061619), (16252581,23984416), (16964422,23942422), (18085058,23851217), (19660557,23446645), (26108008,23303498), (27440194,23062767), (30423708,22975160), (33327857,22476896), (36744016,22364391)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (9716639,25966724), (4588685,25964253), (3790483,25958166), (3657606,25945621), (3607117,25928009), (3649426,25920807), (4343333,25894535), (4437451,25872616), (5128869,25860172), (6357549,25816206), (7305142,25780755), (9011373,25717072), (9342501,25609626), (12822483,25544913), (13453521,25509536), (16252581,25432333), (16964422,25390339), (18085058,25299134), (19660557,24894562), (26108008,24751415), (27440194,24510684), (30423708,24423077), (33327857,23924813), (36744016,23812308)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (9716639,26714259), (4588685,26711788), (3790483,26705701), (3657606,26693156), (3607117,26675544), (3649426,26668342), (4343333,26642070), (4437451,26620151), (5128869,26607707), (6357549,26563741), (7305142,26528290), (9011373,26464607), (9342501,26357161), (12822483,26292448), (13453521,26257071), (16252581,26179868), (16964422,26137874), (18085058,26046669), (19660557,25642097), (26108008,25498950), (27440194,25258219), (30423708,25170612), (33327857,24672348), (36744016,24559843)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (9716639,30696771), (4588685,30694300), (3790483,30688213), (3657606,30675668), (3607117,30658056), (3649426,30650854), (4343333,30624582), (4437451,30602663), (5128869,30590219), (6357549,30546253), (7305142,30510802), (9011373,30447119), (9342501,30339673), (12822483,30274960), (13453521,30239583), (16252581,30162380), (16964422,30120386), (18085058,30029181), (19660557,29624609), (26108008,29481462), (27440194,29240731), (30423708,29153124), (33327857,28654860), (36744016,28542355)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (9716639,37000201), (4588685,36997730), (3790483,36991643), (3657606,36979098), (3607117,36961486), (3649426,36954284), (4343333,36928012), (4437451,36906093), (5128869,36893649), (6357549,36849683), (7305142,36814232), (9011373,36750549), (9342501,36643103), (12822483,36578390), (13453521,36543013), (16252581,36465810), (16964422,36423816), (18085058,36332611), (19660557,35928039), (26108008,35784892), (27440194,35544161), (30423708,35456554), (33327857,34958290), (36744016,34845785)]
]

set_option maxRecDepth 25000 in
private theorem validG2 : validChain [(guardG2, 0)] stepsG2 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG2 : compatible 33 baseFn 1 (dsAll.take 60) stepsG2 = true := by decide +kernel

private theorem metaG2 : groupMeta 33 guardG2 stepsG2 itemsG2 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG2 : checkGroup stepsG2 itemsG2 = true := by decide +kernel

private theorem coverG2 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG2)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 311) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 33 60 311 guardG2 stepsG2 itemsG2
    (by decide +kernel) validG2 compatG2 metaG2 checkG2 hmem hqlo hqhi

private def guardG3 : ℕ := 78046363
private def itemsG3 : List (ℕ × ℕ × ℕ) := [(34,37700000,57330581), (35,43300000,68408545), (36,49500000,80311975), (37,55400000,86511975), (38,63000000,92411975), (39,71300000,113015053)]

set_option maxRecDepth 25000 in
private def stepsG3 : List Shape := [
  [(72501109,0), (78046363,0)],
  [(66719970,0), (72501160,51), (78046363,0)],
  [(60444512,0), (66720079,109), (72501218,58), (78046363,0)],
  [(53910530,0), (60444850,338), (66720366,287), (72501447,229), (78046363,0)],
  [(45652242,0), (53911063,533), (60445332,482), (66720790,424), (72501642,195), (78046363,0)],
  [(35349352,0), (45653398,1156), (53912168,1105), (60446379,1047), (66721608,818), (72502265,623), (78046363,0)],
  [(24288808,0), (35352289,2937), (45656284,2886), (53914996,2828), (60448978,2599), (66724012,2404), (72504046,1781), (78046363,0)],
  [(12957125,0), (24292646,3838), (35356076,3787), (45660013,3729), (53918496,3500), (60452283,3305), (66726694,2682), (72504947,901), (78046363,0)],
  [(2660878,0), (12964924,7799), (24300394,7748), (35363766,7690), (45667474,7461), (53925762,7266), (60458926,6643), (66731556,4862), (72508908,3961), (78046363,0)],
  [(0,0), (2672642,11764), (12976637,11713), (24312049,11655), (35375192,11426), (45678705,11231), (53936370,10608), (60467753,8827), (66739482,7926), (72512873,3965), (78046363,0)],
  [(0,0), (0,14235), (2686826,14184), (12990763,14126), (24325946,13897), (35388894,13702), (45691784,13079), (53947668,11298), (60478150,10397), (66745918,6436), (72515344,2471), (78046363,0)],
  [(0,0), (0,20322), (0,20271), (2707039,20213), (13010747,19984), (24345735,19789), (35408060,19166), (45709169,17385), (53964152,16484), (60490673,12523), (66754476,8558), (72521431,6087), (78046363,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (2739568,32529), (13043081,32334), (24377446,31711), (35437990,29930), (45738198,29029), (53989220,25068), (60511776,21103), (66773108,18632), (72533976,12545), (78046363,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (2789514,49946), (13092404,49323), (24424988,47542), (35484631,46641), (45780878,42680), (54027935,38715), (60548020,36244), (66803265,30157), (72551588,17612), (78046363,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (2846039,56525), (13147148,54744), (24478831,53843), (35534513,49882), (45826795,45917), (54071381,43446), (60585379,37359), (66828079,24814), (72558790,7202), (78046363,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (2927055,81016), (13227263,80115), (24554985,76154), (35606702,72189), (45896513,69718), (54135012,63631), (60636465,51086), (66861553,33474), (72585062,26272), (78046363,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (3029089,102034), (13325336,98073), (24649093,94108), (35698339,91637), (45982063,85550), (54208017,73005), (60691858,55393), (66909744,48191), (72606981,21919), (78046363,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (3139606,110517), (13431888,106552), (24753174,104081), (35796333,97994), (46067512,85449), (54275854,67837), (60752493,60635), (66944107,34363), (72619425,12444), (78046363,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (3290124,150518), (13579935,148047), (24895134,141960), (35925748,129415), (46179315,111803), (54380455,104601), (60830822,78329), (67000517,56410), (72663391,43966), (78046363,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (3473622,183498), (13757346,177411), (25060000,164866), (36073002,147254), (46319367,140052), (54494235,113780), (60922683,91861), (67079934,79417), (72698842,35451), (78046363,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (3714716,241094), (13985895,228549), (25270937,210937), (36276737,203735), (46496830,177463), (54649779,155544), (61065783,143100), (67179068,99134), (72762525,63683), (78046363,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (4050711,335995), (14304278,318383), (25582118,311181), (36561646,284909), (46759820,262990), (54900325,250546), (61272363,206580), (67350197,171129), (72869971,107446), (78046363,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (4433807,383096), (14680172,375894), (25931740,349622), (36889349,327703), (47075079,315259), (55171618,271293), (61508205,235842), (67522356,172159), (72934684,64713), (78046363,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (4845078,411271), (15065171,384999), (26294820,363080), (37239985,350636), (47381749,306670), (55442837,271219), (61715741,207536), (67622446,100090), (72970061,35377), (78046363,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (5307280,462202), (15505454,440283), (26722659,427839), (37623858,383873), (47730171,348422), (55727576,284739), (61893034,177293), (67735026,112580), (73047264,77203), (78046363,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (5789557,482277), (15975287,469833), (27148526,425867), (38014274,390416), (48056904,326733), (55946863,219287), (62047608,154574), (67854223,119197), (73089258,41994), (78046363,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (6350595,561038), (16492359,517072), (27630147,481621), (38432212,417938), (48367396,310492), (56192642,245779), (62258010,210402), (67987422,133199), (73180463,91205), (78046363,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (7272239,921644), (17378552,886193), (28452657,822510), (39147276,715064), (49017747,650351), (56807616,614974), (62795781,537771), (68483199,495777), (73585035,404572), (78046363,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (8301579,1029340), (18344209,965657), (29310868,858211), (39940774,793498), (49775868,758121), (57488534,680918), (63434705,638924), (69030918,547719), (73728182,143147), (78046363,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (9507967,1206388), (19443151,1098942), (30345097,1034229), (40939626,998852), (50697517,921649), (58368189,879655), (64223155,788450), (69414796,383878), (73968913,240731), (78046363,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (10694516,1186549), (20564987,1121836), (31431556,1086459), (41948882,1009256), (51664779,967262), (59244246,876057), (64694640,471485), (69743134,328338), (74056520,87607), (78046363,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (1684710,1684813), (12314616,1620100), (22149710,1584723), (32939076,1507520), (43414408,1465526), (53039100,1374321), (60213995,969749), (65521242,826602), (70329005,585871), (74554784,498264), (78046363,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (3417315,1732605), (14011844,1697228), (23769735,1620025), (34517107,1578031), (44901234,1486826), (54121354,1082254), (61153102,939107), (66219618,698376), (70939774,610769), (74667289,112505), (78046363,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (5479908,2062593), (15997234,1985390), (25713131,1943396), (36369298,1852191), (46348853,1447619), (55425826,1304472), (62216843,1063741), (67195752,976134), (71417644,477870), (75032654,365365), (78046363,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (7875042,2395134), (18350374,2353140), (27975066,2261935), (38226661,1857363), (48063069,1714216), (56899311,1473485), (63602721,1385878), (68083366,887614), (72192753,775109), (75442398,409744), (78046363,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (10527701,2652659), (20911828,2561454), (30131948,2156882), (40240396,2013735), (49836073,1773004), (58584708,1685397), (64789854,1187133), (69157994,1074628), (72902016,709263), (75741917,299519), (78046363,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (2801395,3144112), (13580608,3052907), (23560163,2648335), (32637136,2505188), (42504853,2264457), (52012923,2176850), (60263294,1678586), (66355935,1566081), (70358710,1200716), (73692988,790972), (76233370,491453), (78046363,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (6399638,3598243), (16774279,3193671), (26610687,3050524), (35446929,2809793), (45227039,2722186), (54236845,2223922), (62374711,2111417), (68101987,1746052), (71695018,1336308), (74729777,1036789), (76778706,545336), (78046363,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (9787715,3388077), (20019209,3244930), (29614886,3004199), (38363521,2916592), (47645367,2418328), (56542668,2305823), (64315169,1940458), (69632701,1530714), (72926213,1231195), (75469519,739742), (76973112,194406), (78046363,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (3810162,4461328), (14105896,4318181), (24096659,4077450), (33604729,3989843), (41855100,3491579), (51024441,3379074), (59556377,3013709), (66919134,2603965), (71937147,2304446), (74739206,1812993), (76737176,1267657), (78046363,1073251)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (8364279,4554117), (18419282,4313386), (28322438,4225779), (37332244,3727515), (45470110,3615010), (54274086,3249645), (62396278,2839901), (69459516,2540382), (73986076,2048929), (76242799,1503593), (78046363,1309187)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (3181279,5048494), (13172042,4807763), (23139438,4720156), (32544330,4221892), (41441631,4109387), (49214132,3744022), (57608364,3334278), (65431037,3034759), (72002822,2543306), (75984046,1997970), (78046363,1803564)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (8247795,5066516), (18150951,4978909), (27620083,4480645), (36912470,4368140), (45444406,4002775), (52807163,3593031), (60901876,3293512), (68233096,2802059), (74259545,2256723), (78046363,2062317)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (4226228,6791017), (14951205,6703410), (24356097,6205146), (33712724,6092641), (42639746,5727276), (50761938,5317532), (57825176,5018013), (65428436,4526560), (72214320,3981224), (78046363,3786818)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (935248,8836242), (12974863,8748635), (23201576,8250371), (32493963,8137866), (41485225,7772501), (50002503,7362757), (57825176,7063238), (64273915,6571785), (71454885,6026449), (78046363,5832043)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (10443318,9508070), (21984669,9009806), (32098877,8897301), (41025899,8531936), (49607417,8122192), (57825176,7822673), (63057008,7331220), (71059799,6785884), (78046363,6591478)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (7846051,9903156), (19848210,9404892), (31277056,9292387), (41025899,8927022), (49162564,8517278), (57825176,8217759), (60920549,7726306), (70237978,7180970), (78046363,6986564)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (3588424,10724977), (18072764,10226713), (29962418,10114208), (41025899,9748843), (49162564,9339099), (57825176,9039580), (60292905,8548127), (68923340,8002791), (78046363,7808385)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (15129775,11541351), (29501610,11428846), (41025899,11063481), (49162564,10653737), (57825176,10354218), (60292905,9862765), (68462532,9317429), (78046363,9123023)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (11008659,12002159), (27019429,11889654), (41025899,11524289), (49162564,11114545), (57825176,10815026), (60292905,10323573), (65980351,9778237), (78046363,9583831)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (7611890,14484340), (25380494,14371835), (41025899,14006470), (49162564,13596726), (57825176,13297207), (60292905,12805754), (64341416,12260418), (78046363,12066012)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (3971707,16123275), (23622660,16010770), (41025899,15645405), (49162564,15235661), (57825176,14936142), (60292905,14444689), (62583582,13899353), (78046363,13704947)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (1433249,17881109), (21740311,17768604), (41025899,17403239), (49162564,16993495), (57825176,16693976), (60292905,16202523), (61915298,15657187), (78046363,15462781)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (21084202,19650953), (41025899,19285588), (49162564,18875844), (57825176,18576325), (60292905,18084872), (61915298,17539536), (78046363,17345130)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (19026873,20307062), (41025899,19941697), (49162564,19531953), (57825176,19232434), (60292905,18740981), (61915298,18195645), (78046363,18001239)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (17578956,22364391), (41025899,21999026), (49162564,21589282), (57825176,21289763), (60292905,20798310), (61915298,20252974), (78046363,20058568)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (16831421,23812308), (41025899,23446943), (49162564,23037199), (57825176,22737680), (60292905,22246227), (61915298,21700891), (78046363,21506485)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (12848909,24559843), (41025899,24194478), (49162564,23784734), (57825176,23485215), (60292905,22993762), (61915298,22448426), (78046363,22254020)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (6545479,28542355), (41025899,28176990), (49162564,27767246), (57825176,27467727), (60292905,26976274), (61915298,26430938), (78046363,26236532)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (41025899,34480420), (49162564,34070676), (57825176,33771157), (60292905,33279704), (61915298,32734368), (78046363,32539962)]
]

set_option maxRecDepth 25000 in
private theorem validG3 : validChain [(guardG3, 0)] stepsG3 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG3 : compatible 39 baseFn 1 (dsAll.take 60) stepsG3 = true := by decide +kernel

private theorem metaG3 : groupMeta 39 guardG3 stepsG3 itemsG3 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG3 : checkGroup stepsG3 itemsG3 = true := by decide +kernel

private theorem coverG3 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG3)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 311) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 39 60 311 guardG3 stepsG3 itemsG3
    (by decide +kernel) validG3 compatG3 metaG3 checkG3 hmem hqlo hqhi

private def guardG4 : ℕ := 102404636
private def itemsG4 : List (ℕ × ℕ × ℕ) := [(40,80600000,121315053), (41,89800000,130615053), (42,101100000,150209697), (43,113700000,161509697)]

set_option maxRecDepth 25000 in
private def stepsG4 : List Shape := [
  [(94145815,0), (102404636,0)],
  [(83841820,0), (94145866,51), (102404636,0)],
  [(72778448,0), (83841929,109), (94145924,58), (102404636,0)],
  [(61478796,0), (72778786,338), (83842216,287), (94146153,229), (102404636,0)],
  [(50020762,0), (61479329,533), (72779268,482), (83842640,424), (94146348,195), (102404636,0)],
  [(37741530,0), (50021918,1156), (61480434,1105), (72780315,1047), (83843458,818), (94146971,623), (102404636,0)],
  [(24149441,0), (37744467,2937), (50024804,2886), (61483262,2828), (72782914,2599), (83845862,2404), (94148752,1781), (102404636,0)],
  [(10097445,0), (24153279,3838), (37748254,3787), (50028533,3729), (61486762,3500), (72786219,3305), (83848544,2682), (94149653,901), (102404636,0)],
  [(0,0), (10105244,7799), (24161027,7748), (37755944,7690), (50035994,7461), (61494028,7266), (72792862,6643), (83853406,4862), (94153614,3961), (102404636,0)],
  [(0,0), (0,11764), (10116957,11713), (24172682,11655), (37767370,11426), (50047225,11231), (61504636,10608), (72801689,8827), (83861332,7926), (94157579,3965), (102404636,0)],
  [(0,0), (0,14235), (0,14184), (10131083,14126), (24186579,13897), (37781072,13702), (50060304,13079), (61515934,11298), (72812086,10397), (83867768,6436), (94160050,2471), (102404636,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (10151067,19984), (24206368,19789), (37800238,19166), (50077689,17385), (61532418,16484), (72824609,12523), (83876326,8558), (94166137,6087), (102404636,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (10183401,32334), (24238079,31711), (37830168,29930), (50106718,29029), (61557486,25068), (72845712,21103), (83894958,18632), (94178682,12545), (102404636,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (10232724,49323), (24285621,47542), (37876809,46641), (50149398,42680), (61596201,38715), (72881956,36244), (83925115,30157), (94196294,17612), (102404636,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (10287468,54744), (24339464,53843), (37926691,49882), (50195315,45917), (61639647,43446), (72919315,37359), (83949929,24814), (94203496,7202), (102404636,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (10367583,80115), (24415618,76154), (37998880,72189), (50265033,69718), (61703278,63631), (72970401,51086), (83983403,33474), (94229768,26272), (102404636,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (10465656,98073), (24509726,94108), (38090517,91637), (50350583,85550), (61776283,73005), (73025794,55393), (84031594,48191), (94251687,21919), (102404636,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (10572208,106552), (24613807,104081), (38188511,97994), (50436032,85449), (61844120,67837), (73086429,60635), (84065957,34363), (94264131,12444), (102404636,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (10720255,148047), (24755767,141960), (38317926,129415), (50547835,111803), (61948721,104601), (73164758,78329), (84122367,56410), (94308097,43966), (102404636,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (10897666,177411), (24920633,164866), (38465180,147254), (50687887,140052), (62062501,113780), (73256619,91861), (84201784,79417), (94343548,35451), (102404636,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (11126215,228549), (25131570,210937), (38668915,203735), (50865350,177463), (62218045,155544), (73399719,143100), (84300918,99134), (94407231,63683), (102404636,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (11444598,318383), (25442751,311181), (38953824,284909), (51128340,262990), (62468591,250546), (73606299,206580), (84472047,171129), (94514677,107446), (102404636,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (11820492,375894), (25792373,349622), (39281527,327703), (51443599,315259), (62739884,271293), (73842141,235842), (84644206,172159), (94579390,64713), (102404636,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (12205491,384999), (26155453,363080), (39632163,350636), (51750269,306670), (63011103,271219), (74049677,207536), (84744296,100090), (94614767,35377), (102404636,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (12645774,440283), (26583292,427839), (40016036,383873), (52098691,348422), (63295842,284739), (74226970,177293), (84856876,112580), (94691970,77203), (102404636,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (13115607,469833), (27009159,425867), (40406452,390416), (52425424,326733), (63515129,219287), (74381544,154574), (84976073,119197), (94733964,41994), (102404636,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (13632679,517072), (27490780,481621), (40824390,417938), (52735916,310492), (63760908,245779), (74591946,210402), (85109272,133199), (94825169,91205), (102404636,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (14518872,886193), (28313290,822510), (41539454,715064), (53386267,650351), (64375882,614974), (75129717,537771), (85605049,495777), (95229741,404572), (102404636,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (907155,1029340), (15484529,965657), (29171501,858211), (42332952,793498), (54144388,758121), (65056800,680918), (75768641,638924), (86152768,547719), (95372888,143147), (102404636,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (2113543,1206388), (16583471,1098942), (30205730,1034229), (43331804,998852), (55066037,921649), (65936455,879655), (76557091,788450), (86536646,383878), (95613619,240731), (102404636,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (3300092,1186549), (17705307,1121836), (31292189,1086459), (44341060,1009256), (56033299,967262), (66812512,876057), (77028576,471485), (86864984,328338), (95701226,87607), (102404636,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (4920192,1620100), (19290030,1584723), (32799709,1507520), (45806586,1465526), (57407620,1374321), (67782261,969749), (77855178,826602), (87450855,585871), (96199490,498264), (102404636,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (6617420,1697228), (20910055,1620025), (34377740,1578031), (47293412,1486826), (58489874,1082254), (68721368,939107), (78553554,698376), (88061624,610769), (96311995,112505), (102404636,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (8602810,1985390), (22853451,1943396), (36229931,1852191), (48741031,1447619), (59794346,1304472), (69785109,1063741), (79529688,976134), (88539494,477870), (96677360,365365), (102404636,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (10955950,2353140), (25115386,2261935), (38087294,1857363), (50455247,1714216), (61267831,1473485), (71170987,1385878), (80417302,887614), (89314603,775109), (97087104,409744), (102404636,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (140924,2652659), (13517404,2561454), (27272268,2156882), (40101029,2013735), (52228251,1773004), (62953228,1685397), (72358120,1187133), (81491930,1074628), (90023866,709263), (97386623,299519), (102404636,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (3193831,3052907), (16165739,2648335), (29777456,2505188), (42365486,2264457), (54405101,2176850), (64631814,1678586), (73924201,1566081), (82692646,1200716), (90814838,790972), (97878076,491453), (102404636,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (6387502,3193671), (19216263,3050524), (32587249,2809793), (45087672,2722186), (56629023,2223922), (66743231,2111417), (75670253,1746052), (84028954,1336308), (91851627,1036789), (98423412,545336), (102404636,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (9632432,3244930), (22220462,3004199), (35503841,2916592), (47506000,2418328), (58934846,2305823), (68683689,1940458), (77200967,1530714), (85260149,1231195), (92591369,739742), (98617818,194406), (102404636,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (13709882,4077450), (26210305,3989843), (38995420,3491579), (50885074,3379074), (61948555,3013709), (71287654,2603965), (79505413,2304446), (87073142,1812993), (93859026,1267657), (99691069,1073251), (102404636,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (2953057,4313386), (17935661,4225779), (29937820,3727515), (42610430,3615010), (54134719,3249645), (64788456,2839901), (73828036,2540382), (81554342,2048929), (88576735,1503593), (95168213,1309187), (99927005,235936), (102404636,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (7673213,4720156), (22157553,4221892), (34047207,4109387), (46354452,3744022), (57468997,3334278), (67823215,3034759), (76371342,2543306), (83552312,1997970), (90380299,1803564), (95898526,730313), (100421382,494377), (102404636,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (12153858,4480645), (26525693,4368140), (38049982,4002775), (49947483,3593031), (60762509,3293512), (70625274,2802059), (78628065,2256723), (85614629,2062317), (91369365,989066), (96651656,753130), (100680135,258753), (102404636,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (2235729,6205146), (18246499,6092641), (32252969,5727276), (43367514,5317532), (54965496,5018013), (65289069,4526560), (74606498,3981224), (82414883,3786818), (88328196,2713567), (93846996,2477631), (98634910,1983254), (102404636,1724501)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (10373595,8137866), (26019000,7772501), (39615726,7362757), (50430752,7063238), (61537281,6571785), (71315518,6026449), (80438541,5832043), (87173675,4758792), (92851052,4522856), (97875475,4028479), (102404636,3769726)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (1502292,8897301), (18905531,8531936), (34141192,8122192), (47438399,7822673), (57761972,7331220), (68323165,6785884), (77906996,6591478), (85956768,5518227), (92455966,5282291), (97638966,4787914), (102404636,4529161)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (10429314,8927022), (27422809,8517278), (42358951,8217759), (55164705,7726306), (64942942,7180970), (75309729,6986564), (83820309,5913313), (91634145,5677377), (97638966,5183000), (102404636,4924247)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (892569,9748843), (19768413,9339099), (36462389,9039580), (50907078,8548127), (63167496,8002791), (72751327,7808385), (82044863,6735134), (90319507,6499198), (97638966,6004821), (102404636,5746068)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (11546306,10653737), (30122631,10354218), (46325154,9862765), (60224507,9317429), (72290519,9123023), (80801099,8049772), (89858699,7813836), (97638966,7319459), (102404636,7060706)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (3128898,11114545), (22361332,10815026), (40446204,10323573), (56103391,9778237), (69808338,9583831), (80801099,8510580), (87376518,8274644), (97638966,7780267), (102404636,7521514)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (16426105,13297207), (35167086,12805754), (52706622,12260418), (68169403,12066012), (80801099,10992761), (85737583,10756825), (97638966,10262448), (102404636,10003695)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (10072484,14936142), (30870794,14444689), (49066439,13899353), (66411569,13704947), (80801099,12631696), (84319899,12395760), (97638966,11901383), (102404636,11642630)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (4028780,16693976), (26275007,16202523), (46527981,15657187), (64529220,15462781), (80801099,14389530), (84319899,14153594), (97638966,13659217), (102404636,13400464)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (22113652,18084872), (43814543,17539536), (63873111,17345130), (80801099,16271879), (84319899,16035943), (97638966,15541566), (102404636,15282813)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (17860871,18740981), (40309297,18195645), (61815782,18001239), (80801099,16927988), (84319899,16692052), (97638966,16197675), (102404636,15938922)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (11682907,20798310), (38113845,20252974), (60367865,20058568), (80801099,18985317), (84319899,18749381), (97638966,18255004), (102404636,17996251)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (649430,22246227), (33383798,21700891), (59620330,21506485), (80801099,20433234), (84319899,20197298), (97638966,19702921), (102404636,19444168)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (23097856,22448426), (55637818,22254020), (80801099,21180769), (84319899,20944833), (97638966,20450456), (102404636,20191703)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (49334388,26236532), (80801099,25163281), (84319899,24927345), (97638966,24432968), (102404636,24174215)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (80801099,31466711), (84319899,31230775), (97638966,30736398), (102404636,30477645)]
]

set_option maxRecDepth 25000 in
private theorem validG4 : validChain [(guardG4, 0)] stepsG4 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG4 : compatible 43 baseFn 1 (dsAll.take 60) stepsG4 = true := by decide +kernel

private theorem metaG4 : groupMeta 43 guardG4 stepsG4 itemsG4 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG4 : checkGroup stepsG4 itemsG4 = true := by decide +kernel

private theorem coverG4 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG4)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 311) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 43 60 311 guardG4 stepsG4 itemsG4
    (by decide +kernel) validG4 compatG4 metaG4 checkG4 hmem hqlo hqhi

private def guardG5 : ℕ := 102173376
private def itemsG5 : List (ℕ × ℕ × ℕ) := [(44,126100000,152678966), (45,139500000,179841324)]

set_option maxRecDepth 25000 in
private def stepsG5 : List Shape := [
  [(91109895,0), (102173376,0)],
  [(79651379,0), (91109946,51), (102173376,0)],
  [(67371100,0), (79651488,109), (91110004,58), (102173376,0)],
  [(53776412,0), (67371438,338), (79651775,287), (91110233,229), (102173376,0)],
  [(39721111,0), (53776945,533), (67371920,482), (79652199,424), (91110428,195), (102173376,0)],
  [(23184252,0), (39722267,1156), (53778050,1105), (67372967,1047), (79653017,818), (91111051,623), (102173376,0)],
  [(5010239,0), (23187189,2937), (39725153,2886), (53780878,2828), (67375566,2599), (79655421,2404), (91112832,1781), (102173376,0)],
  [(0,0), (5014077,3838), (23190976,3787), (39728882,3729), (53784378,3500), (67378871,3305), (79658103,2682), (91113733,901), (102173376,0)],
  [(0,0), (0,7799), (5021825,7748), (23198666,7690), (39736343,7461), (53791644,7266), (67385514,6643), (79662965,4862), (91117694,3961), (102173376,0)],
  [(0,0), (0,11764), (0,11713), (5033480,11655), (23210092,11426), (39747574,11231), (53802252,10608), (67394341,8827), (79670891,7926), (91121659,3965), (102173376,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (5047377,13897), (23223794,13702), (39760653,13079), (53813550,11298), (67404738,10397), (79677327,6436), (91124130,2471), (102173376,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (5067166,19789), (23242960,19166), (39778038,17385), (53830034,16484), (67417261,12523), (79685885,8558), (91130217,6087), (102173376,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (5098877,31711), (23272890,29930), (39807067,29029), (53855102,25068), (67438364,21103), (79704517,18632), (91142762,12545), (102173376,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (5146419,47542), (23319531,46641), (39849747,42680), (53893817,38715), (67474608,36244), (79734674,30157), (91160374,17612), (102173376,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (5200262,53843), (23369413,49882), (39895664,45917), (53937263,43446), (67511967,37359), (79759488,24814), (91167576,7202), (102173376,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (5276416,76154), (23441602,72189), (39965382,69718), (54000894,63631), (67563053,51086), (79792962,33474), (91193848,26272), (102173376,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (5370524,94108), (23533239,91637), (40050932,85550), (54073899,73005), (67618446,55393), (79841153,48191), (91215767,21919), (102173376,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (5474605,104081), (23631233,97994), (40136381,85449), (54141736,67837), (67679081,60635), (79875516,34363), (91228211,12444), (102173376,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (5616565,141960), (23760648,129415), (40248184,111803), (54246337,104601), (67757410,78329), (79931926,56410), (91272177,43966), (102173376,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (5781431,164866), (23907902,147254), (40388236,140052), (54360117,113780), (67849271,91861), (80011343,79417), (91307628,35451), (102173376,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (5992368,210937), (24111637,203735), (40565699,177463), (54515661,155544), (67992371,143100), (80110477,99134), (91371311,63683), (102173376,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (6303549,311181), (24396546,284909), (40828689,262990), (54766207,250546), (68198951,206580), (80281606,171129), (91478757,107446), (102173376,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (6653171,349622), (24724249,327703), (41143948,315259), (55037500,271293), (68434793,235842), (80453765,172159), (91543470,64713), (102173376,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (7016251,363080), (25074885,350636), (41450618,306670), (55308719,271219), (68642329,207536), (80553855,100090), (91578847,35377), (102173376,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (7444090,427839), (25458758,383873), (41799040,348422), (55593458,284739), (68819622,177293), (80666435,112580), (91656050,77203), (102173376,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (7869957,425867), (25849174,390416), (42125773,326733), (55812745,219287), (68974196,154574), (80785632,119197), (91698044,41994), (102173376,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (8351578,481621), (26267112,417938), (42436265,310492), (56058524,245779), (69184598,210402), (80918831,133199), (91789249,91205), (102173376,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (9174088,822510), (26982176,715064), (43086616,650351), (56673498,614974), (69722369,537771), (81414608,495777), (92193821,404572), (102173376,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (10032299,858211), (27775674,793498), (43844737,758121), (57354416,680918), (70361293,638924), (81962327,547719), (92336968,143147), (102173376,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (11066528,1034229), (28774526,998852), (44766386,921649), (58234071,879655), (71149743,788450), (82346205,383878), (92577699,240731), (102173376,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (12152987,1086459), (29783782,1009256), (45733648,967262), (59110128,876057), (71621228,471485), (82674543,328338), (92665306,87607), (102173376,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (13660507,1507520), (31249308,1465526), (47107969,1374321), (60079877,969749), (72447830,826602), (83260414,585871), (93163570,498264), (102173376,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (15238538,1578031), (32736134,1486826), (48190223,1082254), (61018984,939107), (73146206,698376), (83871183,610769), (93276075,112505), (102173376,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (17090729,1852191), (34183753,1447619), (49494695,1304472), (62082725,1063741), (74122340,976134), (84349053,477870), (93641440,365365), (102173376,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (97234,2261935), (18948092,1857363), (35897969,1714216), (50968180,1473485), (63468603,1385878), (75009954,887614), (85124162,775109), (94051184,409744), (102173376,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (2254116,2156882), (20961827,2013735), (37670973,1773004), (52653577,1685397), (64655736,1187133), (76084582,1074628), (85833425,709263), (94350703,299519), (102173376,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (4759304,2505188), (23226284,2264457), (39847823,2176850), (54332163,1678586), (66221817,1566081), (77285298,1200716), (86624397,790972), (94842156,491453), (102173376,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (7569097,2809793), (25948470,2722186), (42071745,2223922), (56443580,2111417), (67967869,1746052), (78621606,1336308), (87661186,1036789), (95387492,545336), (102173376,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (10485689,2916592), (28366798,2418328), (44377568,2305823), (58384038,1940458), (69498583,1530714), (79852801,1231195), (88400928,739742), (95581898,194406), (102173376,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (13977268,3491579), (31745872,3379074), (47391277,3013709), (60988003,2603965), (71803029,2304446), (81665794,1812993), (89668585,1267657), (96655149,1073251), (102173376,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (17592278,3615010), (34995517,3249645), (50231178,2839901), (63528385,2540382), (73851958,2048929), (83169387,1503593), (90977772,1309187), (96891085,235936), (102173376,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (2050712,4109387), (21336300,3744022), (38329795,3334278), (53265937,3034759), (66071691,2543306), (75849928,1997970), (84972951,1803564), (91708085,730313), (97385462,494377), (102173376,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (6053487,4002775), (24929331,3593031), (41623307,3293512), (56067996,2802059), (68328414,2256723), (77912245,2062317), (85962017,989066), (92461215,753130), (97644215,258753), (102173376,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (11371019,5317532), (29947344,5018013), (46149867,4526560), (60049220,3981224), (72115232,3786818), (80625812,2713567), (88439648,2477631), (94444469,1983254), (99368716,1724501), (102173376,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (18434257,7063238), (36519129,6571785), (52176316,6026449), (65881263,5832043), (76874024,4758792), (85148668,4522856), (92468127,4028479), (98214195,3769726), (101413941,2045225), (102173376,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (7024496,7822673), (25765477,7331220), (43305013,6785884), (58767794,6591478), (71399490,5518227), (82156315,5282291), (89936582,4787914), (96997288,4529161), (101018855,2804660), (102173376,759435)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (14750802,7726306), (32946447,7180970), (50291577,6986564), (64681107,5913313), (77076867,5677377), (87339315,5183000), (94860829,4924247), (100197034,3199746), (102173376,1154521)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (2500619,8548127), (22753593,8002791), (40754832,7808385), (57026711,6735134), (71180305,6499198), (83081688,6004821), (93085383,5746068), (98882396,4021567), (102173376,1976342)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (11818048,9317429), (31876616,9123023), (48804604,8049772), (64840547,7813836), (78499764,7319459), (90142394,7060706), (98421588,5336205), (102173376,3290980)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (21401879,9583831), (40387196,8510580), (57079248,8274644), (72620814,7780267), (86021278,7521514), (95939407,5797013), (102173376,3751788)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (11961406,12066012), (32394640,10992761), (51144021,10756825), (67341696,10262448), (82624509,10003695), (94300472,8279194), (102173376,6233969)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (3412333,13704947), (24593102,12631696), (44790400,12395760), (63045404,11901383), (78984326,11642630), (92542638,9918129), (102173376,7872904)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (17801863,14389530), (38746696,14153594), (58449617,13659217), (76445868,13400464), (90660289,11675963), (102173376,9630738)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (12456648,16271879), (33837806,16035943), (54288262,15541566), (73732430,15282813), (90004180,13558312), (102173376,11513087)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (4221355,16927988), (29148700,16692052), (50035481,16197675), (70227184,15938922), (87946851,14214421), (102173376,12169196)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (22970736,18749381), (47403704,18255004), (68031732,17996251), (86498934,16271750), (102173376,14226525)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (11937259,20197298), (42673657,19702921), (66847872,19444168), (85751399,17719667), (102173376,15674442)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (32387715,20450456), (62865360,20191703), (85315074,18467202), (102173376,16421977)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (24117294,24432968), (56561930,24174215), (85315074,22449714), (102173376,20404489)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (21137915,30736398), (54594939,30477645), (85315074,28753144), (102173376,26707919)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (18041718,32703389), (53582551,32444636), (85315074,30720135), (102173376,28674910)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (8018019,33715777), (51498742,33457024), (85315074,31732523), (102173376,29687298)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (43558852,35540833), (85315074,33816332), (102173376,31771107)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (85315074,41756222), (102173376,39710997)]
]

set_option maxRecDepth 25000 in
private theorem validG5 : validChain [(guardG5, 0)] stepsG5 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG5 : compatible 45 baseFn 1 (dsAll.take 64) stepsG5 = true := by decide +kernel

private theorem metaG5 : groupMeta 45 guardG5 stepsG5 itemsG5 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG5 : checkGroup stepsG5 itemsG5 = true := by decide +kernel

private theorem coverG5 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG5)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 337) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 45 64 337 guardG5 stepsG5 itemsG5
    (by decide +kernel) validG5 compatG5 metaG5 checkG5 hmem hqlo hqhi

private def guardG6 : ℕ := 124627098
private def itemsG6 : List (ℕ × ℕ × ℕ) := [(46,155900000,199909697), (47,172400000,217714515), (48,191300000,237097512)]

set_option maxRecDepth 25000 in
private def stepsG6 : List Shape := [
  [(111032072,0), (124627098,0)],
  [(96976289,0), (111032123,51), (124627098,0)],
  [(80438383,0), (96976398,109), (111032181,58), (124627098,0)],
  [(62261771,0), (80438721,338), (96976685,287), (111032410,229), (124627098,0)],
  [(43251459,0), (62262304,533), (80439203,482), (96977109,424), (111032605,195), (124627098,0)],
  [(25075665,0), (43252615,1156), (62263409,1105), (80440250,1047), (96977927,818), (111033228,623), (124627098,0)],
  [(5143818,0), (25078602,2937), (43255501,2886), (62266237,2828), (80442849,2599), (96980331,2404), (111035009,1781), (124627098,0)],
  [(0,0), (5147656,3838), (25082389,3787), (43259230,3729), (62269737,3500), (80446154,3305), (96983013,2682), (111035910,901), (124627098,0)],
  [(0,0), (0,7799), (5155404,7748), (25090079,7690), (43266691,7461), (62277003,7266), (80452797,6643), (96987875,4862), (111039871,3961), (124627098,0)],
  [(0,0), (0,11764), (0,11713), (5167059,11655), (25101505,11426), (43277922,11231), (62287611,10608), (80461624,8827), (96995801,7926), (111043836,3965), (124627098,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (5180956,13897), (25115207,13702), (43291001,13079), (62298909,11298), (80472021,10397), (97002237,6436), (111046307,2471), (124627098,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (5200745,19789), (25134373,19166), (43308386,17385), (62315393,16484), (80484544,12523), (97010795,8558), (111052394,6087), (124627098,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (5232456,31711), (25164303,29930), (43337415,29029), (62340461,25068), (80505647,21103), (97029427,18632), (111064939,12545), (124627098,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (5279998,47542), (25210944,46641), (43380095,42680), (62379176,38715), (80541891,36244), (97059584,30157), (111082551,17612), (124627098,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (5333841,53843), (25260826,49882), (43426012,45917), (62422622,43446), (80579250,37359), (97084398,24814), (111089753,7202), (124627098,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (5409995,76154), (25333015,72189), (43495730,69718), (62486253,63631), (80630336,51086), (97117872,33474), (111116025,26272), (124627098,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (5504103,94108), (25424652,91637), (43581280,85550), (62559258,73005), (80685729,55393), (97166063,48191), (111137944,21919), (124627098,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (5608184,104081), (25522646,97994), (43666729,85449), (62627095,67837), (80746364,60635), (97200426,34363), (111150388,12444), (124627098,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (5750144,141960), (25652061,129415), (43778532,111803), (62731696,104601), (80824693,78329), (97256836,56410), (111194354,43966), (124627098,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (5915010,164866), (25799315,147254), (43918584,140052), (62845476,113780), (80916554,91861), (97336253,79417), (111229805,35451), (124627098,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (6125947,210937), (26003050,203735), (44096047,177463), (63001020,155544), (81059654,143100), (97435387,99134), (111293488,63683), (124627098,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (6437128,311181), (26287959,284909), (44359037,262990), (63251566,250546), (81266234,206580), (97606516,171129), (111400934,107446), (124627098,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (6786750,349622), (26615662,327703), (44674296,315259), (63522859,271293), (81502076,235842), (97778675,172159), (111465647,64713), (124627098,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (7149830,363080), (26966298,350636), (44980966,306670), (63794078,271219), (81709612,207536), (97878765,100090), (111501024,35377), (124627098,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (7577669,427839), (27350171,383873), (45329388,348422), (64078817,284739), (81886905,177293), (97991345,112580), (111578227,77203), (124627098,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (8003536,425867), (27740587,390416), (45656121,326733), (64298104,219287), (82041479,154574), (98110542,119197), (111620221,41994), (124627098,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (8485157,481621), (28158525,417938), (45966613,310492), (64543883,245779), (82251881,210402), (98243741,133199), (111711426,91205), (124627098,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (9307667,822510), (28873589,715064), (46616964,650351), (65158857,614974), (82789652,537771), (98739518,495777), (112115998,404572), (124627098,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (10165878,858211), (29667087,793498), (47375085,758121), (65839775,680918), (83428576,638924), (99287237,547719), (112259145,143147), (124627098,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (11200107,1034229), (30665939,998852), (48296734,921649), (66719430,879655), (84217026,788450), (99671115,383878), (112499876,240731), (124627098,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (12286566,1086459), (31675195,1009256), (49263996,967262), (67595487,876057), (84688511,471485), (99999453,328338), (112587483,87607), (124627098,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (13794086,1507520), (33140721,1465526), (50638317,1374321), (68565236,969749), (85515113,826602), (100585324,585871), (113085747,498264), (124627098,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (15372117,1578031), (34627547,1486826), (51720571,1082254), (69504343,939107), (86213489,698376), (101196093,610769), (113198252,112505), (124627098,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (17224308,1852191), (36075166,1447619), (53025043,1304472), (70568084,1063741), (87189623,976134), (101673963,477870), (113563617,365365), (124627098,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (19081671,1857363), (37789382,1714216), (54498528,1473485), (71953962,1385878), (88077237,887614), (102449072,775109), (113973361,409744), (124627098,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (505346,2156882), (21095406,2013735), (39562386,1773004), (56183925,1685397), (73141095,1187133), (89151865,1074628), (103158335,709263), (114272880,299519), (124627098,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (3010534,2505188), (23359863,2264457), (41739236,2176850), (57862511,1678586), (74707176,1566081), (90352581,1200716), (103949307,790972), (114764333,491453), (124627098,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (5820327,2809793), (26082049,2722186), (43963158,2223922), (59973928,2111417), (76453228,1746052), (91688889,1336308), (104986096,1036789), (115309669,545336), (124627098,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (8736919,2916592), (28500377,2418328), (46268981,2305823), (61914386,1940458), (77983942,1530714), (92920084,1231195), (105725838,739742), (115504075,194406), (124627098,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (12228498,3491579), (31879451,3379074), (49282690,3013709), (64518351,2603965), (80288388,2304446), (94733077,1812993), (106993495,1267657), (116577326,1073251), (124627098,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (15843508,3615010), (35129096,3249645), (52122591,2839901), (67058733,2540382), (82337317,2048929), (96236670,1503593), (108302682,1309187), (116813262,235936), (124627098,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (19587530,3744022), (38463374,3334278), (55157350,3034759), (69602039,2543306), (84335287,1997970), (98040234,1803564), (109032995,730313), (117307639,494377), (124627098,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (3648608,4002775), (23180561,3593031), (41756886,3293512), (57959409,2802059), (71858762,2256723), (86397604,2062317), (99029300,989066), (109786125,753130), (117566392,258753), (124627098,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (8966140,5317532), (28198574,5018013), (46283446,4526560), (61940633,3981224), (75645580,3786818), (89111171,2713567), (101506931,2477631), (111769379,1983254), (119290893,1724501), (124627098,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (16029378,7063238), (34770359,6571785), (52309895,6026449), (67772676,5832043), (80404372,4758792), (93634027,4522856), (105535410,4028479), (115539105,3769726), (121336118,2045225), (124627098,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (2562288,7822673), (23360598,7331220), (41556243,6785884), (58901373,6591478), (73290903,5518227), (85686663,5282291), (98421941,4787914), (110064571,4529161), (118343765,2804660), (122095553,759435), (124627098,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (10288594,7726306), (30541568,7180970), (48542807,6986564), (64814686,5913313), (78968280,5677377), (90869663,5183000), (103346188,4924247), (113264317,3199746), (119498286,1154521), (122490639,395086), (124627098,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (18291385,8002791), (38349953,7808385), (55277941,6735134), (71313884,6499198), (84973101,6004821), (96615731,5746068), (107367755,4021567), (115240659,1976342), (120715193,1216907), (123312460,821821), (124627098,0)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (5907923,9317429), (27414408,9123023), (46399725,8049772), (63091777,7813836), (78633343,7319459), (92033807,7060706), (101951936,5336205), (110658735,3290980), (117772204,2531545), (122851652,2136459), (124627098,1314638)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (15491754,9583831), (35924988,8510580), (54674369,8274644), (70872044,7780267), (86154857,7521514), (97830820,5797013), (105703724,3751788), (113651088,2992353), (120369471,2597267), (124627098,1775446)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (5303746,12066012), (26484515,10992761), (46681813,10756825), (64936817,10262448), (80875739,10003695), (94434051,8279194), (104064789,6233969), (111178258,5474534), (118730536,5079448), (124627098,4257627)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (17935442,12631696), (38880275,12395760), (58583196,11901383), (76579447,11642630), (90793868,9918129), (102306955,7872904), (111178258,7113469), (117524499,6718383), (124627098,5896562)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (7161691,14389530), (32089036,14153594), (52539492,13659217), (71983660,13400464), (88255410,11675963), (100424606,9630738), (111178258,8871303), (117524499,8476217), (124627098,7654396)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (23197634,16035943), (47630602,15541566), (67822305,15282813), (85541972,13558312), (99768497,11513087), (111178258,10753652), (117524499,10358566), (124627098,9536745)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (8658911,16692052), (39395309,16197675), (63569524,15938922), (82036726,14214421), (97711168,12169196), (111178258,11409761), (117524499,11014675), (124627098,10192854)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (26913915,18255004), (57391560,17996251), (79841274,16271750), (96263251,14226525), (111178258,13467090), (117524499,13072004), (124627098,12250183)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (13913447,19702921), (46358083,19444168), (75111227,17719667), (95515716,15674442), (111178258,14915007), (117524499,14519921), (124627098,13698100)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (648126,20450456), (34105150,20191703), (64825285,18467202), (91533204,16421977), (111178258,15662542), (117524499,15267456), (124627098,14445635)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (24822341,24174215), (56554864,22449714), (85229774,20404489), (111178258,19645054), (117524499,19249968), (124627098,18428147)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (19759153,30477645), (53575485,28753144), (83262783,26707919), (111178258,25948484), (117524499,25553398), (124627098,24731577)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (8723066,32444636), (50479288,30720135), (82250395,28674910), (111178258,27915475), (117524499,27520389), (124627098,26698568)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (0,33457024), (40455589,31732523), (80166586,29687298), (111178258,28927863), (117524499,28532777), (124627098,27710956)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (0,35540833), (0,33816332), (72226696,31771107), (111178258,31011672), (117524499,30616586), (124627098,29794765)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (0,41756222), (0,39710997), (111178258,38951562), (117524499,38556476), (124627098,37734655)]
]

set_option maxRecDepth 25000 in
private theorem validG6 : validChain [(guardG6, 0)] stepsG6 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG6 : compatible 48 baseFn 1 (dsAll.take 64) stepsG6 = true := by decide +kernel

private theorem metaG6 : groupMeta 48 guardG6 stepsG6 itemsG6 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG6 : checkGroup stepsG6 itemsG6 = true := by decide +kernel

private theorem coverG6 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG6)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 337) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 48 64 337 guardG6 stepsG6 itemsG6
    (by decide +kernel) validG6 compatG6 metaG6 checkG6 hmem hqlo hqhi

private def guardG7 : ℕ := 147666734
private def itemsG7 : List (ℕ × ℕ × ℕ) := [(49,212200000,260509634), (50,232900000,287788028)]

set_option maxRecDepth 25000 in
private def stepsG7 : List Shape := [
  [(131128719,0), (147666734,0)],
  [(112951820,0), (131128770,51), (147666734,0)],
  [(93017145,0), (112951929,109), (131128828,58), (147666734,0)],
  [(71200350,0), (93017483,338), (112952216,287), (131129057,229), (147666734,0)],
  [(48727641,0), (71200883,533), (93017965,482), (112952640,424), (131129252,195), (147666734,0)],
  [(24198226,0), (48728797,1156), (71201988,1105), (93019012,1047), (112953458,818), (131129875,623), (147666734,0)],
  [(0,0), (24201163,2937), (48731683,2886), (71204816,2828), (93021611,2599), (112955862,2404), (131131656,1781), (147666734,0)],
  [(0,0), (0,3838), (24204950,3787), (48735412,3729), (71208316,3500), (93024916,3305), (112958544,2682), (131132557,901), (147666734,0)],
  [(0,0), (0,7799), (0,7748), (24212640,7690), (48742873,7461), (71215582,7266), (93031559,6643), (112963406,4862), (131136518,3961), (147666734,0)],
  [(0,0), (0,11764), (0,11713), (0,11655), (24224066,11426), (48754104,11231), (71226190,10608), (93040386,8827), (112971332,7926), (131140483,3965), (147666734,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (0,13897), (24237768,13702), (48767183,13079), (71237488,11298), (93050783,10397), (112977768,6436), (131142954,2471), (147666734,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (0,19789), (24256934,19166), (48784568,17385), (71253972,16484), (93063306,12523), (112986326,8558), (131149041,6087), (147666734,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (0,31711), (24286864,29930), (48813597,29029), (71279040,25068), (93084409,21103), (113004958,18632), (131161586,12545), (147666734,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (0,47542), (24333505,46641), (48856277,42680), (71317755,38715), (93120653,36244), (113035115,30157), (131179198,17612), (147666734,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (0,53843), (24383387,49882), (48902194,45917), (71361201,43446), (93158012,37359), (113059929,24814), (131186400,7202), (147666734,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (0,76154), (24455576,72189), (48971912,69718), (71424832,63631), (93209098,51086), (113093403,33474), (131212672,26272), (147666734,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (0,94108), (24547213,91637), (49057462,85550), (71497837,73005), (93264491,55393), (113141594,48191), (131234591,21919), (147666734,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (0,104081), (24645207,97994), (49142911,85449), (71565674,67837), (93325126,60635), (113175957,34363), (131247035,12444), (147666734,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (0,141960), (24774622,129415), (49254714,111803), (71670275,104601), (93403455,78329), (113232367,56410), (131291001,43966), (147666734,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (0,164866), (24921876,147254), (49394766,140052), (71784055,113780), (93495316,91861), (113311784,79417), (131326452,35451), (147666734,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (0,210937), (25125611,203735), (49572229,177463), (71939599,155544), (93638416,143100), (113410918,99134), (131390135,63683), (147666734,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (0,311181), (25410520,284909), (49835219,262990), (72190145,250546), (93844996,206580), (113582047,171129), (131497581,107446), (147666734,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (0,349622), (25738223,327703), (50150478,315259), (72461438,271293), (94080838,235842), (113754206,172159), (131562294,64713), (147666734,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (228687,363080), (26088859,350636), (50457148,306670), (72732657,271219), (94288374,207536), (113854296,100090), (131597671,35377), (147666734,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (656526,427839), (26472732,383873), (50805570,348422), (73017396,284739), (94465667,177293), (113966876,112580), (131674874,77203), (147666734,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (1082393,425867), (26863148,390416), (51132303,326733), (73236683,219287), (94620241,154574), (114086073,119197), (131716868,41994), (147666734,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (1564014,481621), (27281086,417938), (51442795,310492), (73482462,245779), (94830643,210402), (114219272,133199), (131808073,91205), (147666734,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (2386524,822510), (27996150,715064), (52093146,650351), (74097436,614974), (95368414,537771), (114715049,495777), (132212645,404572), (147666734,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (3244735,858211), (28789648,793498), (52851267,758121), (74778354,680918), (96007338,638924), (115262768,547719), (132355792,143147), (147666734,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (4278964,1034229), (29788500,998852), (53772916,921649), (75658009,879655), (96795788,788450), (115646646,383878), (132596523,240731), (147666734,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (5365423,1086459), (30797756,1009256), (54740178,967262), (76534066,876057), (97267273,471485), (115974984,328338), (132684130,87607), (147666734,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (6872943,1507520), (32263282,1465526), (56114499,1374321), (77503815,969749), (98093875,826602), (116560855,585871), (133182394,498264), (147666734,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (8450974,1578031), (33750108,1486826), (57196753,1082254), (78442922,939107), (98792251,698376), (117171624,610769), (133294899,112505), (147666734,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (10303165,1852191), (35197727,1447619), (58501225,1304472), (79506663,1063741), (99768385,976134), (117649494,477870), (133660264,365365), (147666734,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (12160528,1857363), (36911943,1714216), (59974710,1473485), (80892541,1385878), (100655999,887614), (118424603,775109), (134070008,409744), (147666734,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (0,2156882), (14174263,2013735), (38684947,1773004), (61660107,1685397), (82079674,1187133), (101730627,1074628), (119133866,709263), (134369527,299519), (147666734,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (0,2505188), (16438720,2264457), (40861797,2176850), (63338693,1678586), (83645755,1566081), (102931343,1200716), (119924838,790972), (134860980,491453), (147666734,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (0,2809793), (19160906,2722186), (43085719,2223922), (65450110,2111417), (85391807,1746052), (104267651,1336308), (120961627,1036789), (135406316,545336), (147666734,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (0,2916592), (21579234,2418328), (45391542,2305823), (67390568,1940458), (86922521,1530714), (105498846,1231195), (121701369,739742), (135600722,194406), (147666734,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (398465,3491579), (24958308,3379074), (48405251,3013709), (69994533,2603965), (89226967,2304446), (107311839,1812993), (122969026,1267657), (136673973,1073251), (147666734,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (4013475,3615010), (28207953,3249645), (51245152,2839901), (72534915,2540382), (91275896,2048929), (108815432,1503593), (124278213,1309187), (136909909,235936), (147666734,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (7757497,3744022), (31542231,3334278), (54279911,3034759), (75078221,2543306), (93273866,1997970), (110618996,1803564), (125008526,730313), (137404286,494377), (147666734,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (0,4002775), (11350528,3593031), (34835743,3293512), (57081970,2802059), (77334944,2256723), (95336183,2062317), (111608062,989066), (125761656,753130), (137663039,258753), (147666734,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (0,5317532), (16368541,5018013), (39362303,4526560), (61063194,3981224), (81121762,3786818), (98049750,2713567), (114085693,2477631), (127744910,1983254), (139387540,1724501), (147666734,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (0,7063238), (22940326,6571785), (45388752,6026449), (66895237,5832043), (85880554,4758792), (102572606,4522856), (118114172,4028479), (131514636,3769726), (141432765,2045225), (147666734,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (0,7822673), (6725423,7331220), (29726210,6785884), (51980230,6591478), (72413464,5518227), (91162845,5282291), (107360520,4787914), (122643333,4529161), (134319296,2804660), (142192200,759435), (147666734,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (0,7726306), (13906393,7180970), (36712774,6986564), (57893543,5913313), (78090841,5677377), (96345845,5183000), (112284767,4924247), (125843079,3199746), (135473817,1154521), (142587286,395086), (147666734,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (0,8002791), (21714778,7808385), (43447908,6735134), (64392741,6499198), (84095662,6004821), (102091913,5746068), (116306334,4021567), (127819421,1976342), (136690724,1216907), (143409107,821821), (147666734,0)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (0,9317429), (4601269,9123023), (29764550,8049772), (51261744,7813836), (71712200,7319459), (91156368,7060706), (107428118,5336205), (119597314,3290980), (130350966,2531545), (138827183,2136459), (144723745,1314638), (147666734,0)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (0,9583831), (13111849,8510580), (38039194,8274644), (59042011,7780267), (79233714,7521514), (96953381,5797013), (111179906,3751788), (122589667,2992353), (132948233,2597267), (140602629,1775446), (145184553,460808), (147666734,0)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (0,12066012), (0,10992761), (23868674,10756825), (48301642,10262448), (69045706,10003695), (87512908,8279194), (103187350,6233969), (116654440,5474534), (127669115,5079448), (137205860,4257627), (143545618,2942989), (147666734,2482181)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (0,12631696), (5033659,12395760), (35770057,11901383), (59944272,11642630), (78963835,9918129), (95385812,7872904), (110300819,7113469), (123372823,6718383), (133565677,5896562), (141787784,4581924), (147666734,4121116)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (0,14389530), (0,14153594), (18692876,13659217), (49170521,13400464), (71620235,11675963), (88594573,9630738), (104257115,8871303), (118777036,8476217), (131027219,7654396), (139905435,6339758), (147666734,5878950)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (0,16035943), (1531053,15541566), (33975689,15282813), (62728833,13558312), (83133322,11513087), (99348225,10753652), (114615681,10358566), (128313781,9536745), (139249326,8222107), (147666734,7761299)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (0,16692052), (0,16197675), (17469975,15938922), (48190110,14214421), (74898029,12169196), (94543083,11409761), (110362900,11014675), (124808535,10192854), (137191997,8878216), (147666734,8417408)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (0,18255004), (2009202,17996251), (33741725,16271750), (62416635,14226525), (88365119,13467090), (107615087,13072004), (122613083,12250183), (135744080,10935545), (147666734,10474737)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (0,19702921), (0,19444168), (19728869,17719667), (49416167,15674442), (77331642,14915007), (102885040,14519921), (121313187,13698100), (134996545,12383462), (147666734,11922654)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (0,20450456), (0,20191703), (4379739,18467202), (36150846,16421977), (65078709,15662542), (92599098,15267456), (117330675,14445635), (134444184,13130997), (147666734,12670189)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (0,24174215), (0,22449714), (24784228,20404489), (55795900,19645054), (84328677,19249968), (111027245,18428147), (134444184,17113509), (147666734,16652701)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (0,30477645), (0,28753144), (11781150,26707919), (50732712,25948484), (81349298,25553398), (109060254,24731577), (134444184,23416939), (147666734,22956131)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (0,32444636), (0,30720135), (0,28674910), (39696625,27915475), (78253101,27520389), (108047866,26698568), (134444184,25383930), (147666734,24923122)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (0,33457024), (0,31732523), (0,29687298), (0,28927863), (68229402,28532777), (105964057,27710956), (134444184,26396318), (147666734,25935510)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (0,35540833), (0,33816332), (0,31771107), (0,31011672), (0,30616586), (98024167,29794765), (134444184,28480127), (147666734,28019319)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (0,41756222), (0,39710997), (0,38951562), (0,38556476), (0,37734655), (134444184,36420017), (147666734,35959209)]
]

set_option maxRecDepth 25000 in
private theorem validG7 : validChain [(guardG7, 0)] stepsG7 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG7 : compatible 50 baseFn 1 (dsAll.take 64) stepsG7 = true := by decide +kernel

private theorem metaG7 : groupMeta 50 guardG7 stepsG7 itemsG7 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG7 : checkGroup stepsG7 itemsG7 = true := by decide +kernel

private theorem coverG7 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG7)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 337) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 50 64 337 guardG7 stepsG7 itemsG7
    (by decide +kernel) validG7 compatG7 metaG7 checkG7 hmem hqlo hqhi

private def guardG8 : ℕ := 156894342
private def itemsG8 : List (ℕ × ℕ × ℕ) := [(51,256900000,313553661)]

set_option maxRecDepth 25000 in
private def stepsG8 : List Shape := [
  [(138717392,0), (156894342,0)],
  [(118782659,0), (138717443,51), (156894342,0)],
  [(96965635,0), (118782768,109), (138717501,58), (156894342,0)],
  [(74492731,0), (96965973,338), (118783055,287), (138717730,229), (156894342,0)],
  [(49962693,0), (74493264,533), (96966455,482), (118783479,424), (138717925,195), (156894342,0)],
  [(23985361,0), (49963849,1156), (74494369,1105), (96967502,1047), (118784297,818), (138718548,623), (156894342,0)],
  [(0,0), (23988298,2937), (49966735,2886), (74497197,2828), (96970101,2599), (118786701,2404), (138720329,1781), (156894342,0)],
  [(0,0), (0,3838), (23992085,3787), (49970464,3729), (74500697,3500), (96973406,3305), (118789383,2682), (138721230,901), (156894342,0)],
  [(0,0), (0,7799), (0,7748), (23999775,7690), (49977925,7461), (74507963,7266), (96980049,6643), (118794245,4862), (138725191,3961), (156894342,0)],
  [(0,0), (0,11764), (0,11713), (0,11655), (24011201,11426), (49989156,11231), (74518571,10608), (96988876,8827), (118802171,7926), (138729156,3965), (156894342,0)],
  [(0,0), (0,14235), (0,14184), (0,14126), (0,13897), (24024903,13702), (50002235,13079), (74529869,11298), (96999273,10397), (118808607,6436), (138731627,2471), (156894342,0)],
  [(0,0), (0,20322), (0,20271), (0,20213), (0,19984), (0,19789), (24044069,19166), (50019620,17385), (74546353,16484), (97011796,12523), (118817165,8558), (138737714,6087), (156894342,0)],
  [(0,0), (0,32867), (0,32816), (0,32758), (0,32529), (0,32334), (0,31711), (24073999,29930), (50048649,29029), (74571421,25068), (97032899,21103), (118835797,18632), (138750259,12545), (156894342,0)],
  [(0,0), (0,50479), (0,50428), (0,50370), (0,50141), (0,49946), (0,49323), (0,47542), (24120640,46641), (50091329,42680), (74610136,38715), (97069143,36244), (118865954,30157), (138767871,17612), (156894342,0)],
  [(0,0), (0,57681), (0,57630), (0,57572), (0,57343), (0,57148), (0,56525), (0,54744), (0,53843), (24170522,49882), (50137246,45917), (74653582,43446), (97106502,37359), (118890768,24814), (138775073,7202), (156894342,0)],
  [(0,0), (0,83953), (0,83902), (0,83844), (0,83615), (0,83420), (0,82797), (0,81016), (0,80115), (0,76154), (24242711,72189), (50206964,69718), (74717213,63631), (97157588,51086), (118924242,33474), (138801345,26272), (156894342,0)],
  [(0,0), (0,105872), (0,105821), (0,105763), (0,105534), (0,105339), (0,104716), (0,102935), (0,102034), (0,98073), (0,94108), (24334348,91637), (50292514,85550), (74790218,73005), (97212981,55393), (118972433,48191), (138823264,21919), (156894342,0)],
  [(0,0), (0,118316), (0,118265), (0,118207), (0,117978), (0,117783), (0,117160), (0,115379), (0,114478), (0,110517), (0,106552), (0,104081), (24432342,97994), (50377963,85449), (74858055,67837), (97273616,60635), (119006796,34363), (138835708,12444), (156894342,0)],
  [(0,0), (0,162282), (0,162231), (0,162173), (0,161944), (0,161749), (0,161126), (0,159345), (0,158444), (0,154483), (0,150518), (0,148047), (0,141960), (24561757,129415), (50489766,111803), (74962656,104601), (97351945,78329), (119063206,56410), (138879674,43966), (156894342,0)],
  [(0,0), (0,197733), (0,197682), (0,197624), (0,197395), (0,197200), (0,196577), (0,194796), (0,193895), (0,189934), (0,185969), (0,183498), (0,177411), (0,164866), (24709011,147254), (50629818,140052), (75076436,113780), (97443806,91861), (119142623,79417), (138915125,35451), (156894342,0)],
  [(0,0), (0,261416), (0,261365), (0,261307), (0,261078), (0,260883), (0,260260), (0,258479), (0,257578), (0,253617), (0,249652), (0,247181), (0,241094), (0,228549), (0,210937), (24912746,203735), (50807281,177463), (75231980,155544), (97586906,143100), (119241757,99134), (138978808,63683), (156894342,0)],
  [(0,0), (0,368862), (0,368811), (0,368753), (0,368524), (0,368329), (0,367706), (0,365925), (0,365024), (0,361063), (0,357098), (0,354627), (0,348540), (0,335995), (0,318383), (0,311181), (25197655,284909), (51070271,262990), (75482526,250546), (97793486,206580), (119412886,171129), (139086254,107446), (156894342,0)],
  [(0,0), (0,433575), (0,433524), (0,433466), (0,433237), (0,433042), (0,432419), (0,430638), (0,429737), (0,425776), (0,421811), (0,419340), (0,413253), (0,400708), (0,383096), (0,375894), (0,349622), (25525358,327703), (51385530,315259), (75753819,271293), (98029328,235842), (119585045,172159), (139150967,64713), (156894342,0)],
  [(0,0), (0,468952), (0,468901), (0,468843), (0,468614), (0,468419), (0,467796), (0,466015), (0,465114), (0,461153), (0,457188), (0,454717), (0,448630), (0,436085), (0,418473), (0,411271), (0,384999), (0,363080), (25875994,350636), (51692200,306670), (76025038,271219), (98236864,207536), (119685135,100090), (139186344,35377), (156894342,0)],
  [(0,0), (0,546155), (0,546104), (0,546046), (0,545817), (0,545622), (0,544999), (0,543218), (0,542317), (0,538356), (0,534391), (0,531920), (0,525833), (0,513288), (0,495676), (0,488474), (0,462202), (0,440283), (0,427839), (26259867,383873), (52040622,348422), (76309777,284739), (98414157,177293), (119797715,112580), (139263547,77203), (156894342,0)],
  [(0,0), (0,588149), (0,588098), (0,588040), (0,587811), (0,587616), (0,586993), (0,585212), (0,584311), (0,580350), (0,576385), (0,573914), (0,567827), (0,555282), (0,537670), (0,530468), (0,504196), (0,482277), (0,469833), (121993,425867), (26650283,390416), (52367355,326733), (76529064,219287), (98568731,154574), (119916912,119197), (139305541,41994), (156894342,0)],
  [(0,0), (0,679354), (0,679303), (0,679245), (0,679016), (0,678821), (0,678198), (0,676417), (0,675516), (0,671555), (0,667590), (0,665119), (0,659032), (0,646487), (0,628875), (0,621673), (0,595401), (0,573482), (0,561038), (0,517072), (603614,481621), (27068221,417938), (52677847,310492), (76774843,245779), (98779133,210402), (120050111,133199), (139396746,91205), (156894342,0)],
  [(0,0), (0,1083926), (0,1083875), (0,1083817), (0,1083588), (0,1083393), (0,1082770), (0,1080989), (0,1080088), (0,1076127), (0,1072162), (0,1069691), (0,1063604), (0,1051059), (0,1033447), (0,1026245), (0,999973), (0,978054), (0,965610), (0,921644), (0,886193), (1426124,822510), (27783285,715064), (53328198,650351), (77389817,614974), (99316904,537771), (120545888,495777), (139801318,404572), (156894342,0)],
  [(0,0), (0,1227073), (0,1227022), (0,1226964), (0,1226735), (0,1226540), (0,1225917), (0,1224136), (0,1223235), (0,1219274), (0,1215309), (0,1212838), (0,1206751), (0,1194206), (0,1176594), (0,1169392), (0,1143120), (0,1121201), (0,1108757), (0,1064791), (0,1029340), (0,965657), (2284335,858211), (28576783,793498), (54086319,758121), (78070735,680918), (99955828,638924), (121093607,547719), (139944465,143147), (156894342,0)],
  [(0,0), (0,1467804), (0,1467753), (0,1467695), (0,1467466), (0,1467271), (0,1466648), (0,1464867), (0,1463966), (0,1460005), (0,1456040), (0,1453569), (0,1447482), (0,1434937), (0,1417325), (0,1410123), (0,1383851), (0,1361932), (0,1349488), (0,1305522), (0,1270071), (0,1206388), (0,1098942), (3318564,1034229), (29575635,998852), (55007968,921649), (78950390,879655), (100744278,788450), (121477485,383878), (140185196,240731), (156894342,0)],
  [(0,0), (0,1555411), (0,1555360), (0,1555302), (0,1555073), (0,1554878), (0,1554255), (0,1552474), (0,1551573), (0,1547612), (0,1543647), (0,1541176), (0,1535089), (0,1522544), (0,1504932), (0,1497730), (0,1471458), (0,1449539), (0,1437095), (0,1393129), (0,1357678), (0,1293995), (0,1186549), (0,1121836), (4405023,1086459), (30584891,1009256), (55975230,967262), (79826447,876057), (101215763,471485), (121805823,328338), (140272803,87607), (156894342,0)],
  [(0,0), (0,2053675), (0,2053624), (0,2053566), (0,2053337), (0,2053142), (0,2052519), (0,2050738), (0,2049837), (0,2045876), (0,2041911), (0,2039440), (0,2033353), (0,2020808), (0,2003196), (0,1995994), (0,1969722), (0,1947803), (0,1935359), (0,1891393), (0,1855942), (0,1792259), (0,1684813), (0,1620100), (0,1584723), (5912543,1507520), (32050417,1465526), (57349551,1374321), (80796196,969749), (102042365,826602), (122391694,585871), (140771067,498264), (156894342,0)],
  [(0,0), (0,2166180), (0,2166129), (0,2166071), (0,2165842), (0,2165647), (0,2165024), (0,2163243), (0,2162342), (0,2158381), (0,2154416), (0,2151945), (0,2145858), (0,2133313), (0,2115701), (0,2108499), (0,2082227), (0,2060308), (0,2047864), (0,2003898), (0,1968447), (0,1904764), (0,1797318), (0,1732605), (0,1697228), (0,1620025), (7490574,1578031), (33537243,1486826), (58431805,1082254), (81735303,939107), (102740741,698376), (123002463,610769), (140883572,112505), (156894342,0)],
  [(0,0), (0,2531545), (0,2531494), (0,2531436), (0,2531207), (0,2531012), (0,2530389), (0,2528608), (0,2527707), (0,2523746), (0,2519781), (0,2517310), (0,2511223), (0,2498678), (0,2481066), (0,2473864), (0,2447592), (0,2425673), (0,2413229), (0,2369263), (0,2333812), (0,2270129), (0,2162683), (0,2097970), (0,2062593), (0,1985390), (0,1943396), (9342765,1852191), (34984862,1447619), (59736277,1304472), (82799044,1063741), (103716875,976134), (123480333,477870), (141248937,365365), (156894342,0)],
  [(0,0), (0,2941289), (0,2941238), (0,2941180), (0,2940951), (0,2940756), (0,2940133), (0,2938352), (0,2937451), (0,2933490), (0,2929525), (0,2927054), (0,2920967), (0,2908422), (0,2890810), (0,2883608), (0,2857336), (0,2835417), (0,2822973), (0,2779007), (0,2743556), (0,2679873), (0,2572427), (0,2507714), (0,2472337), (0,2395134), (0,2353140), (0,2261935), (11200128,1857363), (36699078,1714216), (61209762,1473485), (84184922,1385878), (104604489,887614), (124255442,775109), (141658681,409744), (156894342,0)],
  [(0,0), (0,3240808), (0,3240757), (0,3240699), (0,3240470), (0,3240275), (0,3239652), (0,3237871), (0,3236970), (0,3233009), (0,3229044), (0,3226573), (0,3220486), (0,3207941), (0,3190329), (0,3183127), (0,3156855), (0,3134936), (0,3122492), (0,3078526), (0,3043075), (0,2979392), (0,2871946), (0,2807233), (0,2771856), (0,2694653), (0,2652659), (0,2561454), (0,2156882), (13213863,2013735), (38472082,1773004), (62895159,1685397), (85372055,1187133), (105679117,1074628), (124964705,709263), (141958200,299519), (156894342,0)],
  [(0,0), (0,3732261), (0,3732210), (0,3732152), (0,3731923), (0,3731728), (0,3731105), (0,3729324), (0,3728423), (0,3724462), (0,3720497), (0,3718026), (0,3711939), (0,3699394), (0,3681782), (0,3674580), (0,3648308), (0,3626389), (0,3613945), (0,3569979), (0,3534528), (0,3470845), (0,3363399), (0,3298686), (0,3263309), (0,3186106), (0,3144112), (0,3052907), (0,2648335), (0,2505188), (15478320,2264457), (40648932,2176850), (64573745,1678586), (86938136,1566081), (106879833,1200716), (125755677,790972), (142449653,491453), (156894342,0)],
  [(0,0), (0,4277597), (0,4277546), (0,4277488), (0,4277259), (0,4277064), (0,4276441), (0,4274660), (0,4273759), (0,4269798), (0,4265833), (0,4263362), (0,4257275), (0,4244730), (0,4227118), (0,4219916), (0,4193644), (0,4171725), (0,4159281), (0,4115315), (0,4079864), (0,4016181), (0,3908735), (0,3844022), (0,3808645), (0,3731442), (0,3689448), (0,3598243), (0,3193671), (0,3050524), (0,2809793), (18200506,2722186), (42872854,2223922), (66685162,2111417), (88684188,1746052), (108216141,1336308), (126792466,1036789), (142994989,545336), (156894342,0)],
  [(0,0), (0,4472003), (0,4471952), (0,4471894), (0,4471665), (0,4471470), (0,4470847), (0,4469066), (0,4468165), (0,4464204), (0,4460239), (0,4457768), (0,4451681), (0,4439136), (0,4421524), (0,4414322), (0,4388050), (0,4366131), (0,4353687), (0,4309721), (0,4274270), (0,4210587), (0,4103141), (0,4038428), (0,4003051), (0,3925848), (0,3883854), (0,3792649), (0,3388077), (0,3244930), (0,3004199), (0,2916592), (20618834,2418328), (45178677,2305823), (68625620,1940458), (90214902,1530714), (109447336,1231195), (127532208,739742), (143189395,194406), (156894342,0)],
  [(0,0), (0,5545254), (0,5545203), (0,5545145), (0,5544916), (0,5544721), (0,5544098), (0,5542317), (0,5541416), (0,5537455), (0,5533490), (0,5531019), (0,5524932), (0,5512387), (0,5494775), (0,5487573), (0,5461301), (0,5439382), (0,5426938), (0,5382972), (0,5347521), (0,5283838), (0,5176392), (0,5111679), (0,5076302), (0,4999099), (0,4957105), (0,4865900), (0,4461328), (0,4318181), (0,4077450), (0,3989843), (0,3491579), (23997908,3379074), (48192386,3013709), (71229585,2603965), (92519348,2304446), (111260329,1812993), (128799865,1267657), (144262646,1073251), (156894342,0)],
  [(0,0), (0,5781190), (0,5781139), (0,5781081), (0,5780852), (0,5780657), (0,5780034), (0,5778253), (0,5777352), (0,5773391), (0,5769426), (0,5766955), (0,5760868), (0,5748323), (0,5730711), (0,5723509), (0,5697237), (0,5675318), (0,5662874), (0,5618908), (0,5583457), (0,5519774), (0,5412328), (0,5347615), (0,5312238), (0,5235035), (0,5193041), (0,5101836), (0,4697264), (0,4554117), (0,4313386), (0,4225779), (0,3727515), (0,3615010), (27247553,3249645), (51032287,2839901), (73769967,2540382), (94568277,2048929), (112763922,1503593), (130109052,1309187), (144498582,235936), (156894342,0)],
  [(0,0), (0,6275567), (0,6275516), (0,6275458), (0,6275229), (0,6275034), (0,6274411), (0,6272630), (0,6271729), (0,6267768), (0,6263803), (0,6261332), (0,6255245), (0,6242700), (0,6225088), (0,6217886), (0,6191614), (0,6169695), (0,6157251), (0,6113285), (0,6077834), (0,6014151), (0,5906705), (0,5841992), (0,5806615), (0,5729412), (0,5687418), (0,5596213), (0,5191641), (0,5048494), (0,4807763), (0,4720156), (0,4221892), (0,4109387), (2814585,3744022), (30581831,3334278), (54067046,3034759), (76313273,2543306), (96566247,1997970), (114567486,1803564), (130839365,730313), (144992959,494377), (156894342,0)],
  [(0,0), (0,6534320), (0,6534269), (0,6534211), (0,6533982), (0,6533787), (0,6533164), (0,6531383), (0,6530482), (0,6526521), (0,6522556), (0,6520085), (0,6513998), (0,6501453), (0,6483841), (0,6476639), (0,6450367), (0,6428448), (0,6416004), (0,6372038), (0,6336587), (0,6272904), (0,6165458), (0,6100745), (0,6065368), (0,5988165), (0,5946171), (0,5854966), (0,5450394), (0,5307247), (0,5066516), (0,4978909), (0,4480645), (0,4368140), (0,4002775), (6407616,3593031), (33875343,3293512), (56869105,2802059), (78569996,2256723), (98628564,2062317), (115556552,989066), (131592495,753130), (145251712,258753), (156894342,0)],
  [(0,0), (0,8258821), (0,8258770), (0,8258712), (0,8258483), (0,8258288), (0,8257665), (0,8255884), (0,8254983), (0,8251022), (0,8247057), (0,8244586), (0,8238499), (0,8225954), (0,8208342), (0,8201140), (0,8174868), (0,8152949), (0,8140505), (0,8096539), (0,8061088), (0,7997405), (0,7889959), (0,7825246), (0,7789869), (0,7712666), (0,7670672), (0,7579467), (0,7174895), (0,7031748), (0,6791017), (0,6703410), (0,6205146), (0,6092641), (0,5727276), (0,5317532), (11425629,5018013), (38401903,4526560), (60850329,3981224), (82356814,3786818), (101342131,2713567), (118034183,2477631), (133575749,1983254), (146976213,1724501), (156894342,0)],
  [(0,0), (0,10304046), (0,10303995), (0,10303937), (0,10303708), (0,10303513), (0,10302890), (0,10301109), (0,10300208), (0,10296247), (0,10292282), (0,10289811), (0,10283724), (0,10271179), (0,10253567), (0,10246365), (0,10220093), (0,10198174), (0,10185730), (0,10141764), (0,10106313), (0,10042630), (0,9935184), (0,9870471), (0,9835094), (0,9757891), (0,9715897), (0,9624692), (0,9220120), (0,9076973), (0,8836242), (0,8748635), (0,8250371), (0,8137866), (0,7772501), (0,7362757), (0,7063238), (17997414,6571785), (44428352,6026449), (66682372,5832043), (87115606,4758792), (105864987,4522856), (122062662,4028479), (137345475,3769726), (149021438,2045225), (156894342,0)],
  [(0,0), (0,11063481), (0,11063430), (0,11063372), (0,11063143), (0,11062948), (0,11062325), (0,11060544), (0,11059643), (0,11055682), (0,11051717), (0,11049246), (0,11043159), (0,11030614), (0,11013002), (0,11005800), (0,10979528), (0,10957609), (0,10945165), (0,10901199), (0,10865748), (0,10802065), (0,10694619), (0,10629906), (0,10594529), (0,10517326), (0,10475332), (0,10384127), (0,9979555), (0,9836408), (0,9595677), (0,9508070), (0,9009806), (0,8897301), (0,8531936), (0,8122192), (0,7822673), (0,7331220), (24783298,6785884), (51019830,6591478), (72200599,5518227), (92397897,5282291), (110652901,4787914), (126591823,4529161), (140150135,2804660), (149780873,759435), (156894342,0)],
  [(0,0), (0,11458567), (0,11458516), (0,11458458), (0,11458229), (0,11458034), (0,11457411), (0,11455630), (0,11454729), (0,11450768), (0,11446803), (0,11444332), (0,11438245), (0,11425700), (0,11408088), (0,11400886), (0,11374614), (0,11352695), (0,11340251), (0,11296285), (0,11260834), (0,11197151), (0,11089705), (0,11024992), (0,10989615), (0,10912412), (0,10870418), (0,10779213), (0,10374641), (0,10231494), (0,9990763), (0,9903156), (0,9404892), (0,9292387), (0,8927022), (0,8517278), (0,8217759), (0,7726306), (0,7180970), (31769862,6986564), (56933143,5913313), (77877976,5677377), (97580897,5183000), (115577148,4924247), (129791569,3199746), (141304656,1154521), (150175959,395086), (156894342,0)],
  [(0,0), (0,12280388), (0,12280337), (0,12280279), (0,12280050), (0,12279855), (0,12279232), (0,12277451), (0,12276550), (0,12272589), (0,12268624), (0,12266153), (0,12260066), (0,12247521), (0,12229909), (0,12222707), (0,12196435), (0,12174516), (0,12162072), (0,12118106), (0,12082655), (0,12018972), (0,11911526), (0,11846813), (0,11811436), (0,11734233), (0,11692239), (0,11601034), (0,11196462), (0,11053315), (0,10812584), (0,10724977), (0,10226713), (0,10114208), (0,9748843), (0,9339099), (0,9039580), (0,8548127), (0,8002791), (7038285,7808385), (38504996,6735134), (63432341,6499198), (83882797,6004821), (103326965,5746068), (119598715,4021567), (131767911,1976342), (142521563,1216907), (150997780,821821), (156894342,0)],
  [(0,0), (0,13595026), (0,13594975), (0,13594917), (0,13594688), (0,13594493), (0,13593870), (0,13592089), (0,13591188), (0,13587227), (0,13583262), (0,13580791), (0,13574704), (0,13562159), (0,13544547), (0,13537345), (0,13511073), (0,13489154), (0,13476710), (0,13432744), (0,13397293), (0,13333610), (0,13226164), (0,13161451), (0,13126074), (0,13048871), (0,13006877), (0,12915672), (0,12511100), (0,12367953), (0,12127222), (0,12039615), (0,11541351), (0,11428846), (0,11063481), (0,10653737), (0,10354218), (0,9862765), (0,9317429), (0,9123023), (15088057,8049772), (46318832,7813836), (70751800,7319459), (90943503,7060706), (108663170,5336205), (122889695,3290980), (134299456,2531545), (144658022,2136459), (152312418,1314638), (156894342,0)],
  [(0,0), (0,14055834), (0,14055783), (0,14055725), (0,14055496), (0,14055301), (0,14054678), (0,14052897), (0,14051996), (0,14048035), (0,14044070), (0,14041599), (0,14035512), (0,14022967), (0,14005355), (0,13998153), (0,13971881), (0,13949962), (0,13937518), (0,13893552), (0,13858101), (0,13794418), (0,13686972), (0,13622259), (0,13586882), (0,13509679), (0,13467685), (0,13376480), (0,12971908), (0,12828761), (0,12588030), (0,12500423), (0,12002159), (0,11889654), (0,11524289), (0,11114545), (0,10815026), (0,10323573), (0,9778237), (0,9583831), (0,8510580), (23362701,8274644), (54099099,7780267), (78273314,7521514), (96740516,5797013), (112414958,3751788), (125882048,2992353), (136896723,2597267), (146433468,1775446), (152773226,460808), (156894342,0)],
  [(0,0), (0,16538015), (0,16537964), (0,16537906), (0,16537677), (0,16537482), (0,16536859), (0,16535078), (0,16534177), (0,16530216), (0,16526251), (0,16523780), (0,16517693), (0,16505148), (0,16487536), (0,16480334), (0,16454062), (0,16432143), (0,16419699), (0,16375733), (0,16340282), (0,16276599), (0,16169153), (0,16104440), (0,16069063), (0,15991860), (0,15949866), (0,15858661), (0,15454089), (0,15310942), (0,15070211), (0,14982604), (0,14484340), (0,14371835), (0,14006470), (0,13596726), (0,13297207), (0,12805754), (0,12260418), (0,12066012), (0,10992761), (921760,10756825), (33625149,10262448), (64102794,10003695), (86552508,8279194), (102974485,6233969), (117889492,5474534), (130961496,5079448), (141154350,4257627), (149376457,2942989), (155255407,2482181), (156894342,0)],
  [(0,0), (0,18176950), (0,18176899), (0,18176841), (0,18176612), (0,18176417), (0,18175794), (0,18174013), (0,18173112), (0,18169151), (0,18165186), (0,18162715), (0,18156628), (0,18144083), (0,18126471), (0,18119269), (0,18092997), (0,18071078), (0,18058634), (0,18014668), (0,17979217), (0,17915534), (0,17808088), (0,17743375), (0,17707998), (0,17630795), (0,17588801), (0,17497596), (0,17093024), (0,16949877), (0,16709146), (0,16621539), (0,16123275), (0,16010770), (0,15645405), (0,15235661), (0,14936142), (0,14444689), (0,13899353), (0,13704947), (0,12631696), (0,12395760), (12823143,11901383), (45267779,11642630), (74020923,9918129), (94425412,7872904), (110087954,7113469), (124607875,6718383), (136858058,5896562), (145736274,4581924), (153497573,4121116), (156894342,1638935)],
  [(0,0), (0,19934784), (0,19934733), (0,19934675), (0,19934446), (0,19934251), (0,19933628), (0,19931847), (0,19930946), (0,19926985), (0,19923020), (0,19920549), (0,19914462), (0,19901917), (0,19884305), (0,19877103), (0,19850831), (0,19828912), (0,19816468), (0,19772502), (0,19737051), (0,19673368), (0,19565922), (0,19501209), (0,19465832), (0,19388629), (0,19346635), (0,19255430), (0,18850858), (0,18707711), (0,18466980), (0,18379373), (0,17881109), (0,17768604), (0,17403239), (0,16993495), (0,16693976), (0,16202523), (0,15657187), (0,15462781), (0,14389530), (0,14153594), (0,13659217), (26223607,13400464), (56943742,11675963), (83651661,9630738), (103296715,8871303), (118564171,8476217), (132262271,7654396), (143197816,6339758), (151615224,5878950), (156894342,3396769)],
  [(0,0), (0,21817133), (0,21817082), (0,21817024), (0,21816795), (0,21816600), (0,21815977), (0,21814196), (0,21813295), (0,21809334), (0,21805369), (0,21802898), (0,21796811), (0,21784266), (0,21766654), (0,21759452), (0,21733180), (0,21711261), (0,21698817), (0,21654851), (0,21619400), (0,21555717), (0,21448271), (0,21383558), (0,21348181), (0,21270978), (0,21228984), (0,21137779), (0,20733207), (0,20590060), (0,20349329), (0,20261722), (0,19763458), (0,19650953), (0,19285588), (0,18875844), (0,18576325), (0,18084872), (0,17539536), (0,17345130), (0,16271879), (0,16035943), (0,15541566), (8049396,15282813), (39781919,13558312), (68456829,11513087), (94405313,10753652), (113655281,10358566), (128100916,9536745), (140484378,8222107), (150959115,7761299), (156894342,5279118)],
  [(0,0), (0,22473242), (0,22473191), (0,22473133), (0,22472904), (0,22472709), (0,22472086), (0,22470305), (0,22469404), (0,22465443), (0,22461478), (0,22459007), (0,22452920), (0,22440375), (0,22422763), (0,22415561), (0,22389289), (0,22367370), (0,22354926), (0,22310960), (0,22275509), (0,22211826), (0,22104380), (0,22039667), (0,22004290), (0,21927087), (0,21885093), (0,21793888), (0,21389316), (0,21246169), (0,21005438), (0,20917831), (0,20419567), (0,20307062), (0,19941697), (0,19531953), (0,19232434), (0,18740981), (0,18195645), (0,18001239), (0,16927988), (0,16692052), (0,16197675), (0,15938922), (22263817,14214421), (51951115,12169196), (79866590,11409761), (105419988,11014675), (123848135,10192854), (136979132,8878216), (148901786,8417408), (156894342,5935227)],
  [(0,0), (0,24530571), (0,24530520), (0,24530462), (0,24530233), (0,24530038), (0,24529415), (0,24527634), (0,24526733), (0,24522772), (0,24518807), (0,24516336), (0,24510249), (0,24497704), (0,24480092), (0,24472890), (0,24446618), (0,24424699), (0,24412255), (0,24368289), (0,24332838), (0,24269155), (0,24161709), (0,24096996), (0,24061619), (0,23984416), (0,23942422), (0,23851217), (0,23446645), (0,23303498), (0,23062767), (0,22975160), (0,22476896), (0,22364391), (0,21999026), (0,21589282), (0,21289763), (0,20798310), (0,20252974), (0,20058568), (0,18985317), (0,18749381), (0,18255004), (0,17996251), (4719235,16271750), (36490342,14226525), (65418205,13467090), (92938594,13072004), (117670171,12250183), (134783680,10935545), (147453869,10474737), (156894342,7992556)],
  [(0,0), (0,25978488), (0,25978437), (0,25978379), (0,25978150), (0,25977955), (0,25977332), (0,25975551), (0,25974650), (0,25970689), (0,25966724), (0,25964253), (0,25958166), (0,25945621), (0,25928009), (0,25920807), (0,25894535), (0,25872616), (0,25860172), (0,25816206), (0,25780755), (0,25717072), (0,25609626), (0,25544913), (0,25509536), (0,25432333), (0,25390339), (0,25299134), (0,24894562), (0,24751415), (0,24510684), (0,24423077), (0,23924813), (0,23812308), (0,23446943), (0,23037199), (0,22737680), (0,22246227), (0,21700891), (0,21506485), (0,20433234), (0,20197298), (0,19702921), (0,19444168), (0,17719667), (20393677,15674442), (51405349,14915007), (79938126,14519921), (106636694,13698100), (130053633,12383462), (146706334,11922654), (156894342,9440473)],
  [(0,0), (0,26726023), (0,26725972), (0,26725914), (0,26725685), (0,26725490), (0,26724867), (0,26723086), (0,26722185), (0,26718224), (0,26714259), (0,26711788), (0,26705701), (0,26693156), (0,26675544), (0,26668342), (0,26642070), (0,26620151), (0,26607707), (0,26563741), (0,26528290), (0,26464607), (0,26357161), (0,26292448), (0,26257071), (0,26179868), (0,26137874), (0,26046669), (0,25642097), (0,25498950), (0,25258219), (0,25170612), (0,24672348), (0,24559843), (0,24194478), (0,23784734), (0,23485215), (0,22993762), (0,22448426), (0,22254020), (0,21180769), (0,20944833), (0,20450456), (0,20191703), (0,18467202), (0,16421977), (36056219,15662542), (66672805,15267456), (94383761,14445635), (119767691,13130997), (142723822,12670189), (156894342,10188008)],
  [(0,0), (0,30708535), (0,30708484), (0,30708426), (0,30708197), (0,30708002), (0,30707379), (0,30705598), (0,30704697), (0,30700736), (0,30696771), (0,30694300), (0,30688213), (0,30675668), (0,30658056), (0,30650854), (0,30624582), (0,30602663), (0,30590219), (0,30546253), (0,30510802), (0,30447119), (0,30339673), (0,30274960), (0,30239583), (0,30162380), (0,30120386), (0,30029181), (0,29624609), (0,29481462), (0,29240731), (0,29153124), (0,28654860), (0,28542355), (0,28176990), (0,27767246), (0,27467727), (0,26976274), (0,26430938), (0,26236532), (0,25163281), (0,24927345), (0,24432968), (0,24174215), (0,22449714), (0,20404489), (16749711,19645054), (55306187,19249968), (85100952,18428147), (111497270,17113509), (136420392,16652701), (156894342,14170520)],
  [(0,0), (0,37011965), (0,37011914), (0,37011856), (0,37011627), (0,37011432), (0,37010809), (0,37009028), (0,37008127), (0,37004166), (0,37000201), (0,36997730), (0,36991643), (0,36979098), (0,36961486), (0,36954284), (0,36928012), (0,36906093), (0,36893649), (0,36849683), (0,36814232), (0,36750549), (0,36643103), (0,36578390), (0,36543013), (0,36465810), (0,36423816), (0,36332611), (0,35928039), (0,35784892), (0,35544161), (0,35456554), (0,34958290), (0,34845785), (0,34480420), (0,34070676), (0,33771157), (0,33279704), (0,32734368), (0,32539962), (0,31466711), (0,31230775), (0,30736398), (0,30477645), (0,28753144), (0,26707919), (20362,25948484), (42303109,25553398), (80037764,24731577), (108517891,23416939), (134453401,22956131), (156894342,20473950)],
  [(0,0), (0,38978956), (0,38978905), (0,38978847), (0,38978618), (0,38978423), (0,38977800), (0,38976019), (0,38975118), (0,38971157), (0,38967192), (0,38964721), (0,38958634), (0,38946089), (0,38928477), (0,38921275), (0,38895003), (0,38873084), (0,38860640), (0,38816674), (0,38781223), (0,38717540), (0,38610094), (0,38545381), (0,38510004), (0,38432801), (0,38390807), (0,38299602), (0,37895030), (0,37751883), (0,37511152), (0,37423545), (0,36925281), (0,36812776), (0,36447411), (0,36037667), (0,35738148), (0,35246695), (0,34701359), (0,34506953), (0,33433702), (0,33197766), (0,32703389), (0,32444636), (0,30720135), (0,28674910), (0,27915475), (27540751,27520389), (69001677,26698568), (105421694,25383930), (133441013,24923122), (156894342,22440941)],
  [(0,0), (0,39991344), (0,39991293), (0,39991235), (0,39991006), (0,39990811), (0,39990188), (0,39988407), (0,39987506), (0,39983545), (0,39979580), (0,39977109), (0,39971022), (0,39958477), (0,39940865), (0,39933663), (0,39907391), (0,39885472), (0,39873028), (0,39829062), (0,39793611), (0,39729928), (0,39622482), (0,39557769), (0,39522392), (0,39445189), (0,39403195), (0,39311990), (0,38907418), (0,38764271), (0,38523540), (0,38435933), (0,37937669), (0,37825164), (0,37459799), (0,37050055), (0,36750536), (0,36259083), (0,35713747), (0,35519341), (0,34446090), (0,34210154), (0,33715777), (0,33457024), (0,31732523), (0,29687298), (0,28927863), (7122408,28532777), (55251707,27710956), (95397995,26396318), (131357204,25935510), (156894342,23453329)],
  [(0,0), (0,42075153), (0,42075102), (0,42075044), (0,42074815), (0,42074620), (0,42073997), (0,42072216), (0,42071315), (0,42067354), (0,42063389), (0,42060918), (0,42054831), (0,42042286), (0,42024674), (0,42017472), (0,41991200), (0,41969281), (0,41956837), (0,41912871), (0,41877420), (0,41813737), (0,41706291), (0,41641578), (0,41606201), (0,41528998), (0,41487004), (0,41395799), (0,40991227), (0,40848080), (0,40607349), (0,40519742), (0,40021478), (0,39908973), (0,39543608), (0,39133864), (0,38834345), (0,38342892), (0,37797556), (0,37603150), (0,36529899), (0,36293963), (0,35799586), (0,35540833), (0,33816332), (0,31771107), (0,31011672), (0,30616586), (36917173,29794765), (83731834,28480127), (123417314,28019319), (156894342,25537138)],
  [(0,0), (0,50015043), (0,50014992), (0,50014934), (0,50014705), (0,50014510), (0,50013887), (0,50012106), (0,50011205), (0,50007244), (0,50003279), (0,50000808), (0,49994721), (0,49982176), (0,49964564), (0,49957362), (0,49931090), (0,49909171), (0,49896727), (0,49852761), (0,49817310), (0,49753627), (0,49646181), (0,49581468), (0,49546091), (0,49468888), (0,49426894), (0,49335689), (0,48931117), (0,48787970), (0,48547239), (0,48459632), (0,47961368), (0,47848863), (0,47483498), (0,47073754), (0,46774235), (0,46282782), (0,45737446), (0,45543040), (0,44469789), (0,44233853), (0,43739476), (0,43480723), (0,41756222), (0,39710997), (0,38951562), (0,38556476), (25117711,37734655), (73337190,36420017), (119691043,35959209), (156894342,33477028)],
  [(0,0), (0,53741314), (0,53741263), (0,53741205), (0,53740976), (0,53740781), (0,53740158), (0,53738377), (0,53737476), (0,53733515), (0,53729550), (0,53727079), (0,53720992), (0,53708447), (0,53690835), (0,53683633), (0,53657361), (0,53635442), (0,53622998), (0,53579032), (0,53543581), (0,53479898), (0,53372452), (0,53307739), (0,53272362), (0,53195159), (0,53153165), (0,53061960), (0,52657388), (0,52514241), (0,52273510), (0,52185903), (0,51687639), (0,51575134), (0,51209769), (0,50800025), (0,50500506), (0,50009053), (0,49463717), (0,49269311), (0,48196060), (0,47960124), (0,47465747), (0,47206994), (0,45482493), (0,43437268), (0,42677833), (0,42282747), (14161523,41460926), (65263999,40146288), (113022670,39685480), (156894342,37203299)],
  [(0,0), (0,60409687), (0,60409636), (0,60409578), (0,60409349), (0,60409154), (0,60408531), (0,60406750), (0,60405849), (0,60401888), (0,60397923), (0,60395452), (0,60389365), (0,60376820), (0,60359208), (0,60352006), (0,60325734), (0,60303815), (0,60291371), (0,60247405), (0,60211954), (0,60148271), (0,60040825), (0,59976112), (0,59940735), (0,59863532), (0,59821538), (0,59730333), (0,59325761), (0,59182614), (0,58941883), (0,58854276), (0,58356012), (0,58243507), (0,57878142), (0,57468398), (0,57168879), (0,56677426), (0,56132090), (0,55937684), (0,54864433), (0,54628497), (0,54134120), (0,53875367), (0,52150866), (0,50105641), (0,49346206), (0,48951120), (0,48129299), (60976184,46814661), (111617852,46353853), (156894342,43871672)],
  [(0,0), (0,61814505), (0,61814454), (0,61814396), (0,61814167), (0,61813972), (0,61813349), (0,61811568), (0,61810667), (0,61806706), (0,61802741), (0,61800270), (0,61794183), (0,61781638), (0,61764026), (0,61756824), (0,61730552), (0,61708633), (0,61696189), (0,61652223), (0,61616772), (0,61553089), (0,61445643), (0,61380930), (0,61345553), (0,61268350), (0,61226356), (0,61135151), (0,60730579), (0,60587432), (0,60346701), (0,60259094), (0,59760830), (0,59648325), (0,59282960), (0,58873216), (0,58573697), (0,58082244), (0,57536908), (0,57342502), (0,56269251), (0,56033315), (0,55538938), (0,55280185), (0,53555684), (0,51510459), (0,50751024), (0,50355938), (0,49534117), (0,48219479), (108734855,47758671), (156894342,45276490)],
  [(0,0), (0,64697502), (0,64697451), (0,64697393), (0,64697164), (0,64696969), (0,64696346), (0,64694565), (0,64693664), (0,64689703), (0,64685738), (0,64683267), (0,64677180), (0,64664635), (0,64647023), (0,64639821), (0,64613549), (0,64591630), (0,64579186), (0,64535220), (0,64499769), (0,64436086), (0,64328640), (0,64263927), (0,64228550), (0,64151347), (0,64109353), (0,64018148), (0,63613576), (0,63470429), (0,63229698), (0,63142091), (0,62643827), (0,62531322), (0,62165957), (0,61756213), (0,61456694), (0,60965241), (0,60419905), (0,60225499), (0,59152248), (0,58916312), (0,58421935), (0,58163182), (0,56438681), (0,54393456), (0,53634021), (0,53238935), (0,52417114), (0,51102476), (0,50641668), (156894342,48159487)]
]

set_option maxRecDepth 25000 in
private theorem validG8 : validChain [(guardG8, 0)] stepsG8 = true := by decide +kernel

set_option maxRecDepth 25000 in
private theorem compatG8 : compatible 51 baseFn 1 (dsAll.take 68) stepsG8 = true := by decide +kernel

private theorem metaG8 : groupMeta 51 guardG8 stepsG8 itemsG8 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem checkG8 : checkGroup stepsG8 itemsG8 = true := by decide +kernel

private theorem coverG8 {k lo hi q : ℕ} (hmem : (k, lo, hi) ∈ itemsG8)
    (hqlo : lo ≤ q) (hqhi : q < hi) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 359) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q :=
  dp_group_sound 51 68 359 guardG8 stepsG8 itemsG8
    (by decide +kernel) validG8 compatG8 metaG8 checkG8 hmem hqlo hqhi


private theorem cover_le43 {k q : ℕ} (hk8 : 8 ≤ k) (hk43 : k ≤ 43)
    (hqlo : (windowsH1[k - 8]?.getD (0, 0)).1 ≤ q)
    (hqhi : q < (windowsH1[k - 8]?.getD (0, 0)).2) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 311) ∧ s.card = k ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  have hcase : (k, (windowsH1[k - 8]?.getD (0, 0)).1, (windowsH1[k - 8]?.getD (0, 0)).2) ∈ itemsG1 ∨
      (k, (windowsH1[k - 8]?.getD (0, 0)).1, (windowsH1[k - 8]?.getD (0, 0)).2) ∈ itemsG2 ∨
      (k, (windowsH1[k - 8]?.getD (0, 0)).1, (windowsH1[k - 8]?.getD (0, 0)).2) ∈ itemsG3 ∨
      (k, (windowsH1[k - 8]?.getD (0, 0)).1, (windowsH1[k - 8]?.getD (0, 0)).2) ∈ itemsG4 := by
    have htab : ∀ j : Fin 36,
        let kk := j.val + 8
        let w := windowsH1[j.val]?.getD (0, 0)
        (kk, w.1, w.2) ∈ itemsG1 ∨ (kk, w.1, w.2) ∈ itemsG2 ∨
        (kk, w.1, w.2) ∈ itemsG3 ∨ (kk, w.1, w.2) ∈ itemsG4 := by decide +kernel
    have h := htab ⟨k - 8, by omega⟩
    dsimp only at h
    rwa [show k - 8 + 8 = k by omega] at h
  rcases hcase with h | h | h | h
  · exact coverG1 h hqlo hqhi
  · exact coverG2 h hqlo hqhi
  · exact coverG3 h hqlo hqhi
  · exact coverG4 h hqlo hqhi

private theorem cover_row44 {q : ℕ} (hqlo : 126100000 ≤ q) (hqhi : q < 182909634) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 337) ∧ s.card = 44 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 152678966
  · obtain ⟨s, hs, hsc, hss⟩ := coverG5 (k := 44) (lo := 126100000) (hi := 152678966) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := coverG4 (k := 43) (lo := 113700000) (hi := 161509697) (by decide) (by omega) (by omega) (q := q - 38978966)
    exact tail_shift (p := 311) (B := 337) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row45 {q : ℕ} (hqlo : 139500000 ≤ q) (hqhi : q < 201688028) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 347) ∧ s.card = 45 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 179841324
  · obtain ⟨s, hs, hsc, hss⟩ := coverG5 (k := 45) (lo := 139500000) (hi := 179841324) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row44 (by omega) (by omega) (q := q - 53741324)
    exact tail_shift (p := 337) (B := 347) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row46 {q : ℕ} (hqlo : 155900000 ≤ q) (hqhi : q < 220153661) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 349) ∧ s.card = 46 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 199909697
  · obtain ⟨s, hs, hsc, hss⟩ := coverG6 (k := 46) (lo := 155900000) (hi := 199909697) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row45 (by omega) (by omega) (q := q - 60409697)
    exact tail_shift (p := 347) (B := 349) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row47 {q : ℕ} (hqlo : 172400000 ≤ q) (hqhi : q < 241869737) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 353) ∧ s.card = 47 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 217714515
  · obtain ⟨s, hs, hsc, hss⟩ := coverG6 (k := 47) (lo := 172400000) (hi := 217714515) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row46 (by omega) (by omega) (q := q - 61814515)
    exact tail_shift (p := 349) (B := 353) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row48 {q : ℕ} (hqlo : 191300000 ≤ q) (hqhi : q < 262056928) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 359) ∧ s.card = 48 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 237097512
  · obtain ⟨s, hs, hsc, hss⟩ := coverG6 (k := 48) (lo := 191300000) (hi := 237097512) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row47 (by omega) (by omega) (q := q - 64697512)
    exact tail_shift (p := 353) (B := 359) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row49 {q : ℕ} (hqlo : 212200000 ≤ q) (hqhi : q < 294802487) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 367) ∧ s.card = 49 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 260509634
  · obtain ⟨s, hs, hsc, hss⟩ := coverG7 (k := 49) (lo := 212200000) (hi := 260509634) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row48 (by omega) (by omega) (q := q - 69209634)
    exact tail_shift (p := 359) (B := 367) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row50 {q : ℕ} (hqlo : 232900000 ≤ q) (hqhi : q < 328795554) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 373) ∧ s.card = 50 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 287788028
  · obtain ⟨s, hs, hsc, hss⟩ := coverG7 (k := 50) (lo := 232900000) (hi := 287788028) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row49 (by omega) (by omega) (q := q - 75588028)
    exact tail_shift (p := 367) (B := 373) (by decide +kernel) (by omega)
      hs hsc (by omega)

private theorem cover_row51 {q : ℕ} (hqlo : 256900000 ≤ q) (hqhi : q < 361323603) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a.Prime ∧ 5 < a ∧ a < 379) ∧ s.card = 51 ∧
      (∑ a ∈ s, a ^ 4 / 240) = q := by
  by_cases hmid : q < 313553661
  · obtain ⟨s, hs, hsc, hss⟩ := coverG8 (k := 51) (lo := 256900000) (hi := 313553661) (by decide) hqlo hmid
    exact ⟨s, fun a ha => let h := hs a ha; ⟨h.1, h.2.1, by omega⟩, hsc, hss⟩
  · obtain ⟨s, hs, hsc, hss⟩ := cover_row50 (by omega) (by omega) (q := q - 80653661)
    exact tail_shift (p := 373) (B := 379) (by decide +kernel) (by omega)
      hs hsc (by omega)

end OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H1_R2.H1
  dsimp only
  intro k hk q hlo hhi
  obtain ⟨hk8, hk51⟩ := Finset.mem_Icc.mp hk
  change (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.windowsH1[k - 8]?.getD (0, 0)).1 ≤ q at hlo
  change q < (OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.windowsH1[k - 8]?.getD (0, 0)).2 at hhi
  by_cases h43 : k ≤ 43
  · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_le43 hk8 h43 hlo hhi
    exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
  · have hcases : k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨ k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row44 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row45 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row46 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row47 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row48 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row49 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row50 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
    · obtain ⟨s, hs, hsc, hss⟩ := OMA.P_oeis_a121571_R1_H3_R1_H1_R2_H1.cover_row51 hlo hhi
      exact ⟨s, fun a ha => ⟨(hs a ha).1, (hs a ha).2.1⟩, hsc, hss⟩
