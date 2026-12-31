import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1


/-!
We represent each triple by its twelve-bit incidence mask. The certificate
enumerates linear families of triples with one frame point and two outer points,
up to permutations preserving the frame, cone, and outer points. Each supported
family has an eight-color certificate and a degree check for the remaining pairs.
-/

namespace E19FramePairs
open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Blocks := Finset Block

private def frame : Block := univ.filter (fun v => v.val < 4)
private def outer : Block := univ.filter (fun v => 5 ≤ v.val)
private def cone : Point := 4

private lemma frame_disjoint_outer : Disjoint frame outer := by decide
private lemma univ_partition : frame ∪ (insert cone outer) = univ := by decide

/-- Lines entirely on the four-point side and the cone point. -/
private def base : Blocks := insert frame (frame.image fun x => {cone, x})

/-- The cross pairs still available after inserting the inner lines. -/
private def cross (S : Blocks) : Finset (Point × Point) :=
  ((univ \ outer) ×ˢ outer).filter fun (x, y) =>
    ∀ a ∈ S, ¬ ({x, y} : Block) ⊆ a

private def crossPairs (R : Finset (Point × Point)) : Blocks :=
  R.image fun (x, y) => {x, y}

private def Fits (G : Finset (Point × Point)) (k : ℕ) : Prop :=
  (∀ x : Point, (G.filter fun p => p.1 = x).card ≤ k) ∧
  (∀ y : Point, (G.filter fun p => p.2 = y).card ≤ k)

private def Proper {k : ℕ} {S : Blocks} (c : S → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private def InnerCases (p : Blocks → Prop) : Prop := ∀ S : Blocks,
    p S →
    (∀ a ∈ S, cone ∉ a ∧ 2 ≤ (a ∩ outer).card ∧ (a ∩ frame).card ≤ 1 ∧ a.card ≤ 4) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ x ∈ outer, ∀ y ∈ outer, x ≠ y → ∃ a ∈ S, x ∈ a ∧ y ∈ a) →
    4 ≤ (S.filter fun a => 3 ≤ a.card).card →
    (S.filter fun a => 3 ≤ a.card).card ≤ 12 →
    (∀ x ∈ outer, ∃ a ∈ S, 3 ≤ a.card ∧ x ∈ a) →
    (∑ a ∈ S, (a.card.choose 2 - 1)) ≤ 25 →
    ∃ R : Finset (Point × Point),
      R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c


private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

private def count12 (mask : Nat) : Nat := mask.bitIndices.length

private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

private def clearBit (x : Nat) : Nat := x &&& (x - 1)

private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

private def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

private inductive BTree where
  | shard : List Nat → BTree
  | node : BTree → BTree → BTree

private def BTree.get? : BTree → Nat → Option Nat
  | .shard data, i => data[i]?
  | .node l r, i => if i &&& 1 == 0 then l.get? (i >>> 1) else r.get? (i >>> 1)

private theorem encode12_lt (A : Finset (Fin 12)) : encode12 A < 4096 := by
  change encode12 A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => decide
  | @insert x A hx ih =>
    rw [show encode12 (insert x A) = 2 ^ x.val ||| encode12 A from fold_insert hx]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) x.isLt) ih

private def stance (i : Nat) : Nat := if i < 4 then 0 else if i = 4 then 1 else 2

private def respects (e : Fin 12 ≃ Fin 12) : Prop :=
  ∀ i, stance (e i).val = stance i.val

private theorem frame_iff (x : Fin 12) : x ∈ frame ↔ stance x.val = 0 := by
  fin_cases x <;> decide
private theorem outer_iff (x : Fin 12) : x ∈ outer ↔ stance x.val = 2 := by
  fin_cases x <;> decide
private theorem cone_iff (x : Fin 12) : x = cone ↔ stance x.val = 1 := by
  fin_cases x <;> decide

private theorem respects_frame {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x ∈ frame ↔ x ∈ frame := by simp only [frame_iff, he x]
private theorem respects_outer {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x ∈ outer ↔ x ∈ outer := by simp only [outer_iff, he x]
private theorem respects_cone {e : Fin 12 ≃ Fin 12} (he : respects e) (x : Fin 12) :
    e x = cone ↔ x = cone := by simp only [cone_iff, he x]

private def pos (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

private def bitOrRange (w : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | s, k + 1 => (1 <<< pos w s) ||| bitOrRange w (s + 1) k

private def checkPerm (w : Nat) : Bool :=
  (bitOrRange w 0 4 == 15) && (pos w 4 == 4) && (bitOrRange w 5 7 == 4064)

private theorem bitOrRange_testBit (w s k j : Nat) :
    (bitOrRange w s k).testBit j = true ↔ ∃ t < k, pos w (s + t) = j := by
  induction k generalizing s with
  | zero => simp [bitOrRange]
  | succ k ih =>
    simp only [bitOrRange, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
      · exact ⟨t + 1, Nat.succ_lt_succ ht, by rwa [Nat.add_assoc, Nat.add_comm 1 t] at h⟩
    · rintro ⟨t, ht, h⟩
      cases t with
      | zero => left; simpa using h
      | succ t => right; exact ⟨t, Nat.lt_of_succ_lt_succ ht, by rwa [Nat.add_assoc, Nat.add_comm 1 t]⟩

private theorem perm_of_check {w : Nat} (hw : checkPerm w = true) :
    ∃ e : Fin 12 ≃ Fin 12, respects e ∧ ∀ i, (e i).val = pos w i.val := by
  simp only [checkPerm, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hf, hc⟩, ho⟩ := hw
  have hlt : ∀ i : Fin 12, pos w i.val < 12 ∧ stance (pos w i.val) = stance i.val := by
    intro i
    by_cases h4 : i.val < 4
    · have hb : (bitOrRange w 0 4).testBit (pos w i.val) = true :=
        (bitOrRange_testBit w 0 4 _).mpr ⟨i.val, h4, by simp⟩
      rw [hf] at hb
      have hv : pos w i.val < 4 := by
        have h15 : (15 : Nat) = 2 ^ 4 - 1 := by decide
        rw [h15, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hb; exact hb
      exact ⟨by omega, by simp [stance, h4, hv]⟩
    · by_cases he4 : i.val = 4
      · rw [he4, hc]; exact ⟨by omega, rfl⟩
      · have h5 : i.val - 5 < 7 := by omega
        have hb : (bitOrRange w 5 7).testBit (pos w i.val) = true :=
          (bitOrRange_testBit w 5 7 _).mpr ⟨i.val - 5, h5, by congr 1; omega⟩
        rw [ho] at hb
        have hlo : 5 ≤ pos w i.val ∧ pos w i.val < 12 := by
          by_contra hbad
          have : (4064 : Nat).testBit (pos w i.val) = false := by
            by_cases hlt12 : pos w i.val < 12
            · have hlt5 : pos w i.val < 5 := by omega
              interval_cases pos w i.val <;> decide
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 4064 < 2 ^ 12)
                (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [this] at hb; cases hb
        exact ⟨hlo.2, by simp [stance, h4, he4, show ¬ pos w i.val < 4 by omega, show pos w i.val ≠ 4 by omega]⟩
  let f : Fin 12 → Fin 12 := fun i => ⟨pos w i.val, (hlt i).1⟩
  have hsurj : Function.Surjective f := by
    intro y
    by_cases h4 : y.val < 4
    · have hb : (bitOrRange w 0 4).testBit y.val = true := by
        rw [hf]; interval_cases y.val <;> decide
      obtain ⟨t, ht, hpos⟩ := (bitOrRange_testBit w 0 4 _).mp hb
      exact ⟨⟨t, by omega⟩, Fin.ext (by simpa [f] using hpos)⟩
    · by_cases he4 : y.val = 4
      · exact ⟨⟨4, by omega⟩, Fin.ext (by simp [f, hc, he4])⟩
      · have hb : (bitOrRange w 5 7).testBit y.val = true := by
          rw [ho]
          have h5 : 5 ≤ y.val := by omega
          have := y.isLt
          interval_cases y.val <;> decide
        obtain ⟨t, ht, hpos⟩ := (bitOrRange_testBit w 5 7 _).mp hb
        exact ⟨⟨5 + t, by omega⟩, Fin.ext (by simpa [f] using hpos)⟩
  let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨e, fun i => (hlt i).2, fun _ => rfl⟩

private def moveMask (w m : Nat) : Nat :=
  (List.range 12).foldr (fun i acc => (if m.testBit i then 1 <<< pos w i else 0) ||| acc) 0

private theorem moveMask_bits (w m j : Nat) (is : List Nat) :
    ((is.foldr (fun i acc => (if m.testBit i then 1 <<< pos w i else 0) ||| acc) 0) : Nat).testBit j = true ↔
      ∃ i ∈ is, m.testBit i = true ∧ pos w i = j := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases hi : m.testBit i = true
    · simp only [hi, if_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      aesop
    · simp only [hi, if_false, Nat.zero_testBit, Bool.false_eq_true, false_or]
      aesop

private theorem moveMask_decode {w : Nat} {e : Fin 12 ≃ Fin 12}
    (he : ∀ i, (e i).val = pos w i.val) (m : Nat) :
    decode12 (moveMask w m) = (decode12 m).map e.toEmbedding := by
  ext x
  simp only [decode12, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    moveMask, moveMask_bits, List.mem_range]
  constructor
  · rintro ⟨i, hi, hb, hx⟩
    exact ⟨⟨i, hi⟩, hb, Fin.ext ((he _).trans hx)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, i.isLt, hi, (he i).symm⟩

private def tripleShape (m : Nat) : Bool :=
  (count12 (m &&& 15) == 1) && (count12 (m &&& 4064) == 2) && !(m.testBit 4)

private def candidates : List Nat := [97, 98, 100, 104, 161, 162, 164, 168, 193, 194, 196, 200, 289, 290, 292, 296, 321, 322, 324, 328, 385, 386, 388, 392, 545, 546, 548, 552, 577, 578, 580, 584, 641, 642, 644, 648, 769, 770, 772, 776, 1057, 1058, 1060, 1064, 1089, 1090, 1092, 1096, 1153, 1154, 1156, 1160, 1281, 1282, 1284, 1288, 1537, 1538, 1540, 1544, 2081, 2082, 2084, 2088, 2113, 2114, 2116, 2120, 2177, 2178, 2180, 2184, 2305, 2306, 2308, 2312, 2561, 2562, 2564, 2568, 3073, 3074, 3076, 3080]

private theorem frame_mask : encode12 frame = 15 := by decide +kernel
private theorem outer_mask : encode12 outer = 4064 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem mem_candidates {A : Finset (Fin 12)} (hf : (A ∩ frame).card = 1)
    (ho : (A ∩ outer).card = 2) (hc : cone ∉ A) : encode12 A ∈ candidates := by
  have h : (List.range 4096).all
      (fun m => !(tripleShape m) || candidates.contains m) = true := by decide +kernel
  have hm := List.all_eq_true.mp h (encode12 A) (List.mem_range.mpr (encode12_lt A))
  have ht : tripleShape (encode12 A) = true := by
    simp only [tripleShape, ← frame_mask, ← outer_mask, ← encode12_inter, count12_encode12,
      hf, ho, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', eq_self, true_and]
    exact Bool.eq_false_iff.mpr (fun h => hc ((testBit_encode12 A cone).mp h))
  simpa [ht, List.contains_iff_mem] using hm

private structure Row where
  blocks : List Nat
  colors : List (List Nat)
  exts : Nat

private def rowCands (blocks : List Nat) : List Nat :=
  candidates.filter (quickFits blocks)

private def rowsCount : Nat := 5106

private def pairMasks (is js : List Nat) : List Nat :=
  is.flatMap fun i => (js.filter fun j => i < j).map fun j => (1 <<< i) ||| (1 <<< j)

private def outerPairs : List Nat := pairMasks (List.range' 5 7) (List.range' 5 7)
private def crossMasks : List Nat := pairMasks (List.range 5) (List.range' 5 7)

private def freePair (blocks : List Nat) (p : Nat) : Bool :=
  blocks.all (fun b => (b &&& p) != p)

private def readFields (w n width : Nat) : List Nat :=
  (List.range n).map fun i => (w >>> (width * i)) &&& ((1 <<< width) - 1)

private def bitsOfRow (code : Nat) : Nat :=
  (code >>> 5) &&& ((1 <<< (7 * (code &&& 15))) - 1)

private def orderedCrossZip : List (Nat × Nat) := [(33,0), (34,1), (36,2), (40,3), (48,4), (65,5), (66,6), (68,7), (72,8), (80,9), (129,10), (130,11), (132,12), (136,13), (144,14), (257,15), (258,16), (260,17), (264,18), (272,19), (513,20), (514,21), (516,22), (520,23), (528,24), (1025,25), (1026,26), (1028,27), (1032,28), (1040,29), (2049,30), (2050,31), (2052,32), (2056,33), (2064,34)]
private def orderedOuterList : List Nat := [96, 160, 192, 288, 320, 384, 544, 576, 640, 768, 1056, 1088, 1152, 1280, 1536, 2080, 2112, 2176, 2304, 2560, 3072]

private def outerPair21 : Nat → Nat
  | 0 => 96 | 1 => 160 | 2 => 192 | 3 => 288 | 4 => 320 | 5 => 384 | 6 => 544
  | 7 => 576 | 8 => 640 | 9 => 768 | 10 => 1056 | 11 => 1088 | 12 => 1152 | 13 => 1280
  | 14 => 1536 | 15 => 2080 | 16 => 2112 | 17 => 2176 | 18 => 2304 | 19 => 2560 | 20 => 3072
  | _ => 0

private def candAt (i : Nat) : Nat :=
  if i == 0 || Nat.blt 84 i then 0
  else
    let k := i - 1
    (1 <<< (k &&& 3)) ||| outerPair21 (k >>> 2)

private def decodeBlocks (code : Nat) : List Nat :=
  (readFields (bitsOfRow code) (code &&& 15) 7).map candAt

private def decodeRow (code : Nat) : Row :=
  let n := code &&& 15
  let blocks := decodeBlocks code
  let rest := code >>> (5 + 7 * n)
  if code.testBit 4 then
    let R := orderedCrossZip.filterMap fun (p,i) =>
      if rest.testBit i then some p else none
    let all := [15,17,18,20,24] ++ blocks ++
      (orderedOuterList.filter (freePair blocks)) ++ R
    let colors := all.zip (readFields (rest >>> 35) all.length 3)
    let sets := [0,1,2,3,4,5,6,7].map fun c =>
      (colors.filterMap fun (m,c') => if c' == c then some m else none)
    ⟨blocks,sets,rest >>> (35 + 3 * all.length)⟩
  else ⟨blocks,[],rest⟩

private def BTree.row? (tree : BTree) (i : Nat) : Option Row :=
  (tree.get? i).map decodeRow

private def BTree.find (tree : BTree) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => rowsCount
  | fuel + 1, lo, hi =>
    if Nat.blt lo hi then
      let mid := (lo + hi) / 2
      match tree.get? mid with
      | none => rowsCount
      | some code =>
        let k := bitsOfRow code
        if k == key then mid
        else if Nat.blt k key then tree.find key fuel (mid + 1) hi
        else tree.find key fuel lo mid
    else rowsCount

private def findSecond (m : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, k + 1 => if m.testBit i then i else findSecond m (i + 1) k

private def findPair (m : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (0, 0)
  | i, k + 1 =>
    if m.testBit i then (i, findSecond m (i + 1) k)
    else findPair m (i + 1) k

private def frameBit (m : Nat) : Nat :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

private def tripleIndex (m : Nat) : Nat :=
  let (x, y) := findPair (m >>> 5) 0 7
  1 + 4 * (y * (y - 1) / 2 + x) + frameBit m

private def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

private def insSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (insSort le xs)

private def familyKey (ms : List Nat) : Nat :=
  (insSort Nat.ble ms).foldr (fun m acc => tripleIndex m ||| (acc <<< 7)) 0

private def facSmall : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 24 | 5 => 120 | _ => 720

private def outerPerm : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | depth + 1, k, available =>
    let fac := facSmall depth
    let i := k / fac
    available[i]?.getD 0 :: outerPerm depth (k % fac) (available.eraseIdx i)

private def renamedEdge (p : List Nat) (m : Nat) : Nat :=
  let (x, y) := findPair (m >>> 5) 0 7
  let px := p[x]?.getD 0
  let py := p[y]?.getD 0
  let a := if Nat.ble px py then px else py
  let b := if Nat.ble px py then py else px
  1 <<< (6 * a - a * (a - 1) / 2 + b - a - 1)

private def permWord (rank : Nat) (ms : List Nat) : Nat :=
  let p := outerPerm 7 rank [0, 1, 2, 3, 4, 5, 6]
  let re := ms.map fun m => (m, renamedEdge p m)
  let frameOrder := insSort (fun a b => Nat.blt a.1 b.1 || (a.1 == b.1 && Nat.ble a.2 b.2))
    ([0, 1, 2, 3].map fun f =>
      (re.foldl (fun acc me => if me.1.testBit f then acc ||| me.2 else acc) 0, f))
  let fs := frameOrder.map Prod.snd
  let mapping := ([0, 1, 2, 3].map fs.idxOf) ++ [4] ++ p.map (· + 5)
  mapping.foldr (fun x w => x ||| (w <<< 4)) 0

private def checkOneExt (tree : BTree) (blocks : List Nat) (b rank : Nat) : Bool :=
  let code := permWord rank (b :: blocks)
  let img := (b :: blocks).map (moveMask code)
  let dst := tree.find (familyKey img) 14 0 rowsCount
  if Nat.blt dst rowsCount && checkPerm code then
    match tree.get? dst with
    | none => false
    | some c =>
      let rblocks := decodeBlocks c
      img.all rblocks.contains && rblocks.all img.contains
  else false

private def checkExts (tree : BTree) (blocks : List Nat) : List Nat → Nat → Bool
  | [], _ => true
  | b :: bs, cs =>
    checkOneExt tree blocks b (cs &&& 8191) && checkExts tree blocks bs (cs >>> 13)

private theorem checkExts_mem (tree : BTree) (blocks : List Nat) (bs : List Nat) (cs : Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ rank, checkOneExt tree blocks b rank = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [checkExts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨_, h.1⟩
    · exact ih _ h.2 hmem

private def missing (r : Row) : List Nat :=
  crossMasks.filter (fun p => freePair r.blocks p && !r.colors.flatten.contains p)

private def pairwiseDisjoint : List Nat → Nat → Bool
  | [], _ => true
  | m :: ms, acc => (m &&& acc) == 0 && pairwiseDisjoint ms (m ||| acc)

private theorem disjoint_of_check (ms : List Nat) (acc : Nat)
    (h : pairwiseDisjoint ms acc = true) :
    (∀ m ∈ ms, m &&& acc = 0) ∧ ms.Pairwise (fun a b => a &&& b = 0) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [pairwiseDisjoint, Bool.and_eq_true, beq_iff_eq] at h
    have hs := ih _ h.2
    have hsplit (n : Nat) (hn : n ∈ ms) : n &&& m = 0 ∧ n &&& acc = 0 := by
      have hh := hs.1 n hn
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at hh
      exact hh
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hs.2⟩⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hm
      · exact h.1
      · exact (hsplit n hm).2
    · intro n hn
      rw [Nat.and_comm]
      exact (hsplit n hn).1

private def checkColor (r : Row) : Bool :=
  let flat := r.colors.flatten
  let miss := crossMasks.filter (fun p => freePair r.blocks p && !flat.contains p)
  (r.colors.length == 8) &&
  r.colors.all (fun ms => pairwiseDisjoint ms 0) &&
  (([15, 17, 18, 20, 24] ++ r.blocks) ++ outerPairs.filter (freePair r.blocks)).all
    flat.contains &&
  (List.range 12).all (fun i => Nat.ble (miss.filter (fun m => m.testBit i)).length 4)

private def supportMask (blocks : List Nat) : Nat := blocks.foldr (· ||| ·) 0

private def checkRow (tree : BTree) (r : Row) : Bool :=
  r.blocks.all (fun x => Nat.blt x 4096) &&
  (if (supportMask r.blocks &&& 4064) == 4064 && Nat.ble 4 r.blocks.length then
    checkColor r else true) &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

private def checkIdx (tree : BTree) (idx : Nat) : Bool :=
  match tree.row? idx with
  | none => false
  | some r => checkRow tree r

private def checkRange (tree : BTree) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

private theorem checkRange_mem {tree : BTree} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases eq : idx = start
    · subst eq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem checkRange_add {tree : BTree} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

private theorem row_checks {tree : BTree} {idx : Nat} {r : Row}
    (h : checkIdx tree idx = true) (hr : tree.row? idx = some r) :
    (∀ m ∈ r.blocks, m < 4096) ∧
    ((supportMask r.blocks &&& 4064) = 4064 → 4 ≤ r.blocks.length → checkColor r = true) ∧
    checkExts tree r.blocks (rowCands r.blocks) r.exts = true := by
  simp only [checkIdx, hr, checkRow, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  refine ⟨h.1.1, ?_, h.2⟩
  intro hm hn
  simpa [hm, hn] using h.1.2

private theorem state_cons (m : Nat) (ms : List Nat) :
    stateOf12 (m :: ms) = insert (decode12 m) (stateOf12 ms) := by
  simp [stateOf12, List.toFinset_cons, image_insert]

private theorem state_map (w : Nat) (e : Fin 12 ≃ Fin 12)
    (he : ∀ x, (e x).val = pos w x.val) (ms : List Nat) :
    stateOf12 (ms.map (moveMask w)) = (stateOf12 ms).image (Finset.map e.toEmbedding) := by
  induction ms with
  | nil => simp [stateOf12]
  | cons m ms ih => simp only [List.map_cons, state_cons, moveMask_decode he, image_insert, ih]

private theorem step {tree : BTree} {idx : Nat} {row : Row}
    (hall : ∀ i < rowsCount, checkIdx tree i = true)
    (hi : idx < rowsCount) (hr : tree.row? idx = some row)
    (A : Finset (Fin 12)) (hf : (A ∩ frame).card = 1) (ho : (A ∩ outer).card = 2)
    (hc : cone ∉ A) (hfit : ∀ B ∈ stateOf12 row.blocks, (A ∩ B).card ≤ 1) :
    ∃ j < rowsCount, ∃ dst, tree.row? j = some dst ∧
      ∃ e : Fin 12 ≃ Fin 12, respects e ∧
        stateOf12 dst.blocks = (insert A (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  obtain ⟨hb, _, hs⟩ := row_checks (hall idx hi) hr
  have hmem : encode12 A ∈ rowCands row.blocks := by
    refine List.mem_filter.mpr ⟨mem_candidates hf ho hc, List.all_eq_true.mpr ?_⟩
    intro m hm
    rw [clearBit_zero_iff, ← encode12_decode12 (hb m hm), ← encode12_inter, count12_encode12, inter_comm]
    exact hfit _ (mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩)
  obtain ⟨rank, hcode⟩ := checkExts_mem _ _ _ _ hs _ hmem
  let code := permWord rank (encode12 A :: row.blocks)
  let img := (encode12 A :: row.blocks).map (moveMask code)
  let k := tree.find (familyKey img) 14 0 rowsCount
  change (if Nat.blt k rowsCount && checkPerm code then
      match tree.get? k with
      | none => false
      | some c =>
        let rblocks := decodeBlocks c
        img.all rblocks.contains && rblocks.all img.contains
    else false) = true at hcode
  split at hcode
  · rename_i ht
    simp only [Bool.and_eq_true, Nat.blt_eq] at ht
    cases hg : tree.get? k with
    | none => simp [hg] at hcode
    | some c =>
      have hd : tree.row? k = some (decodeRow c) := by simp [BTree.row?, hg]
      have hblk : (decodeRow c).blocks = decodeBlocks c := by
        dsimp only [decodeRow]; split <;> rfl
      let dst := decodeRow c
      simp only [hg, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
      rw [← hblk] at hcode
      obtain ⟨e, he, hepos⟩ := perm_of_check ht.2
      refine ⟨k, ht.1, dst, hd, e, he, ?_⟩
      have hmem : dst.blocks.toFinset = img.toFinset := by
        ext x
        simp only [List.mem_toFinset]
        exact ⟨hcode.2 x, hcode.1 x⟩
      have hstate := congrArg (fun ms : Finset Nat => ms.image decode12) hmem
      change stateOf12 dst.blocks = stateOf12 img at hstate
      rw [hstate]; dsimp only [img]; rw [state_map code e hepos, state_cons, decode12_encode12]
  · contradiction

private theorem map_keep_inter {e : Fin 12 ≃ Fin 12} {D : Finset (Fin 12)}
    (hD : ∀ x, e x ∈ D ↔ x ∈ D) (A : Finset (Fin 12)) :
    A.map e.toEmbedding ∩ D = (A ∩ D).map e.toEmbedding := by
  ext x
  simp only [mem_inter, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    exact ⟨a, ⟨ha, (hD a).mp hd⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (hD a).mpr hd⟩

private theorem map_twice (e f : Fin 12 ≃ Fin 12) (A : Finset (Fin 12)) :
    (A.map e.toEmbedding).map f.toEmbedding = A.map (e.trans f).toEmbedding := by
  ext x
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨e a, ⟨a, ha, rfl⟩, h⟩

private theorem reach {tree : BTree} {root : Row}
    (hz : tree.row? 0 = some root) (hroot : root.blocks = [])
    (hall : ∀ i < rowsCount, checkIdx tree i = true)
    (J : Finset (Finset (Fin 12)))
    (hshape : ∀ A ∈ J, (A ∩ frame).card = 1 ∧ (A ∩ outer).card = 2 ∧ cone ∉ A)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ j < rowsCount, ∃ dst, tree.row? j = some dst ∧
      ∃ e : Fin 12 ≃ Fin 12, respects e ∧
        stateOf12 dst.blocks = J.image (Finset.map e.toEmbedding) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨0, by decide, root, hz, Equiv.refl _, fun _ => rfl, by simp [hroot, stateOf12]⟩
  | @insert A J ha ih =>
    obtain ⟨j, hj, row, hr, e, he, hstate⟩ :=
      ih (fun B hB => hshape B (mem_insert_of_mem hB))
        (fun B hB C hC => hlin B (mem_insert_of_mem hB) C (mem_insert_of_mem hC))
    obtain ⟨hf, ho, hc⟩ := hshape A (mem_insert_self _ _)
    let B := A.map e.toEmbedding
    have hf' : (B ∩ frame).card = 1 := by
      dsimp only [B]; rw [map_keep_inter (respects_frame he), card_map, hf]
    have ho' : (B ∩ outer).card = 2 := by
      dsimp only [B]; rw [map_keep_inter (respects_outer he), card_map, ho]
    have hc' : cone ∉ B := by
      intro hx
      obtain ⟨x, hx, heq⟩ := mem_map.mp hx
      exact hc ((respects_cone he x).mp heq ▸ hx)
    have hfit : ∀ C ∈ stateOf12 row.blocks, (B ∩ C).card ≤ 1 := by
      intro C hC
      rw [hstate] at hC
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
      dsimp only [B]; rw [← map_inter, card_map]
      exact hlin A (mem_insert_self _ _) D (mem_insert_of_mem hD) (fun eq => ha (eq.symm ▸ hD))
    obtain ⟨k, hk, dst, hd, f, hfp, hdst⟩ := step hall hj hr B hf' ho' hc' hfit
    refine ⟨k, hk, dst, hd, e.trans f, fun x => (hfp (e x)).trans (he x), ?_⟩
    rw [hdst, hstate, image_insert, image_image, image_insert]
    dsimp only [B]; rw [map_twice]; congr 1; exact image_congr fun x _ => map_twice e f x

private theorem supportMask_bit (ms : List Nat) (i : Nat) :
    (supportMask ms).testBit i = true ↔ ∃ m ∈ ms, m.testBit i = true := by
  induction ms with
  | nil => simp [supportMask]
  | cons x xs ih =>
    change (x ||| supportMask xs).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    aesop

private theorem mask_free {row : Row} (hb : ∀ m ∈ row.blocks, m < 4096)
    (P : Finset (Fin 12)) :
    freePair row.blocks (encode12 P) = true ↔
      ∀ A ∈ stateOf12 row.blocks, ¬ P ⊆ A := by
  simp only [freePair, List.all_eq_true, bne_iff_ne]
  constructor
  · intro h A hA hs
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
    have hm' := List.mem_toFinset.mp hm
    have he := h m hm'
    rw [Nat.and_comm, ← encode12_decode12 (hb m hm'), ← encode12_inter, inter_eq_left.mpr hs] at he
    exact he rfl
  · intro h m hm he
    rw [Nat.and_comm, ← encode12_decode12 (hb m hm), ← encode12_inter] at he
    exact h _ (mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩)
      (inter_eq_left.mp (encode12_injective he))

private theorem cross_mem {S : Finset (Finset (Fin 12))} {p : Fin 12 × Fin 12} :
    p ∈ cross S ↔ p.1 ∉ outer ∧ p.2 ∈ outer ∧ ∀ A ∈ S, ¬ ({p.1, p.2} : Finset _) ⊆ A := by
  rcases p with ⟨x,y⟩
  simp [cross, and_assoc]

private theorem mem_pairMasks {xs ys : List Nat} {x y : Fin 12}
    (hx : x.val ∈ xs) (hy : y.val ∈ ys) (hxy : x.val < y.val) :
    encode12 {x,y} ∈ pairMasks xs ys := by
  rw [encode12_pair x y (fun h => (Nat.ne_of_lt hxy) (congrArg Fin.val h))]
  refine List.mem_flatMap.mpr ⟨_, hx, ?_⟩
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hy, decide_eq_true hxy⟩, by simp [Nat.shiftLeft_eq]⟩

private theorem cross_mask {p : Fin 12 × Fin 12} (hx : p.1 ∉ outer) (hy : p.2 ∈ outer) :
    encode12 {p.1,p.2} ∈ crossMasks := by
  have hx' : p.1.val < 5 := by
    simp [outer] at hx
    omega
  have hy' : 5 ≤ p.2.val := by simpa [outer] using hy
  exact mem_pairMasks (List.mem_range.mpr hx')
    (List.mem_range'_1.mpr ⟨hy', by have := p.2.isLt; omega⟩) (by omega)

private theorem outer_pair_mask {x y : Fin 12} (hx : x ∈ outer) (hy : y ∈ outer) (hxy : x < y) :
    encode12 {x,y} ∈ outerPairs := by
  have hx' : 5 ≤ x.val := by simpa [outer] using hx
  have hy' : 5 ≤ y.val := by simpa [outer] using hy
  exact mem_pairMasks
    (List.mem_range'_1.mpr ⟨hx', by have := x.isLt; omega⟩)
    (List.mem_range'_1.mpr ⟨hy', by have := y.isLt; omega⟩) hxy

private theorem pair_encode_inj_on {S : Finset (Finset (Fin 12))} :
    Set.InjOn (fun p : Fin 12 × Fin 12 => encode12 {p.1,p.2}) (↑(cross S) : Set _) := by
  intro p hp q hq he
  have hh := encode12_injective he
  have hp1 := (cross_mem.mp hp).1
  have hp2 := (cross_mem.mp hp).2.1
  have hq1 := (cross_mem.mp hq).1
  have hq2 := (cross_mem.mp hq).2.1
  have h1 : p.1 ∈ ({q.1,q.2} : Finset _) := hh ▸ mem_insert_self _ _
  have h2 : p.2 ∈ ({q.1,q.2} : Finset _) := hh ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2
  exact Prod.ext (h1.resolve_right (fun h => hp1 (h.symm ▸ hq2)))
    (h2.resolve_left (fun h => hq1 (h ▸ hp2)))

private theorem verifyFits {S : Finset (Finset (Fin 12))} {row : Row}
    (hcross : cross S = cross (stateOf12 row.blocks))
    (hb : ∀ m ∈ row.blocks, m < 4096)
    (hdeg : ∀ i ∈ List.range 12, ((missing row).filter (fun m => m.testBit i)).length ≤ 4) :
    Fits (cross S \ (cross S).filter (fun p => row.colors.flatten.contains (encode12 {p.1,p.2}))) 4 := by
  let mask : Fin 12 × Fin 12 → Nat := fun p => encode12 {p.1,p.2}
  let R := (cross S).filter (fun p => row.colors.flatten.contains (mask p))
  let G := cross S \ R
  have hmissing (p : Fin 12 × Fin 12) (hp : p ∈ G) : mask p ∈ missing row := by
    obtain ⟨hpc, hpR⟩ := mem_sdiff.mp hp
    have hnc : row.colors.flatten.contains (mask p) = false :=
      Bool.eq_false_iff.mpr (fun h => hpR (mem_filter.mpr ⟨hpc,h⟩))
    rw [hcross] at hpc
    obtain ⟨hx, hy, hf⟩ := cross_mem.mp hpc
    exact List.mem_filter.mpr ⟨cross_mask hx hy, by simp only [mask, Bool.and_eq_true, Bool.not_eq_true', (mask_free hb _).mpr hf, hnc, and_self]⟩
  have count (f : (Fin 12 × Fin 12) → Fin 12)
      (hf : ∀ p, f p ∈ ({p.1,p.2} : Finset _)) (x : Fin 12) :
      (G.filter fun p => f p = x).card ≤ 4 := by
    let K := G.filter fun p => f p = x
    have hsub : K.image mask ⊆ ((missing row).filter (fun m => m.testBit x.val)).toFinset := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      obtain ⟨hpG, rfl⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmissing p hpG, (testBit_encode12 _ _).mpr (hf p)⟩)
    have hcard : (K.image mask).card = K.card :=
      card_image_of_injOn (fun p hp q hq => pair_encode_inj_on
        (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_sdiff.mp (mem_filter.mp hq).1).1)
    rw [← hcard]
    exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans (hdeg _ (List.mem_range.mpr x.isLt)))
  exact ⟨count Prod.fst (fun _ => mem_insert_self _ _),
    count Prod.snd (fun _ => mem_insert_of_mem (mem_singleton_self _))⟩

private theorem color_sound {row : Row} (hl : row.colors.length = 8)
    (hs : ∀ ms ∈ row.colors, pairwiseDisjoint ms 0 = true) :
    ∃ c : Finset (Fin 12) → Fin 8, ∀ A B,
      encode12 A ∈ row.colors.flatten → encode12 B ∈ row.colors.flatten →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  have hex (A : Finset (Fin 12)) (hA : encode12 A ∈ row.colors.flatten) :
      ∃ k : Fin 8, encode12 A ∈ row.colors[k.val]'(hl.symm ▸ k.isLt) := by
    obtain ⟨ms, hm, hA'⟩ := List.mem_flatten.mp hA
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨j, hl ▸ hj⟩, hA'⟩
  let c (A : Finset (Fin 12)) : Fin 8 :=
    if h : encode12 A ∈ row.colors.flatten then (hex A h).choose else 0
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet he
  have hAm := (hex A hA).choose_spec
  have hBm := (hex B hB).choose_spec
  simp only [c, dif_pos hA, dif_pos hB] at he
  rw [← he] at hBm
  let k := (hex A hA).choose
  have hk : k.val < row.colors.length := hl.symm ▸ k.isLt
  have hpair : (row.colors[k.val]'hk).Pairwise (fun a b => a &&& b = 0) :=
    (disjoint_of_check _ 0 (hs _ (List.getElem_mem hk))).2
  letI : Std.Symm (fun a b : Nat => a &&& b = 0) := ⟨fun a b h => by rwa [Nat.and_comm]⟩
  exact (inter12_nonzero_iff A B).mpr hmeet
    (hpair.forall hAm hBm (fun eq => hne (encode12_injective eq)))

private theorem inner_partition (A : Finset (Fin 12)) (hc : cone ∉ A) :
    (A ∩ frame) ∪ (A ∩ outer) = A := by
  ext x
  have hx : x ∈ frame ∨ x = cone ∨ x ∈ outer := by
    have hx' : x ∈ frame ∪ insert cone outer := by rw [univ_partition]; exact mem_univ _
    simpa only [mem_union, mem_insert] using hx'
  simp only [mem_union, mem_inter]
  rcases hx with hf | rfl | ho <;> tauto

private theorem inner_card (A : Finset (Fin 12)) (hc : cone ∉ A) :
    A.card = (A ∩ frame).card + (A ∩ outer).card := by
  rw [← card_union_of_disjoint (frame_disjoint_outer.mono inter_subset_right inter_subset_right),
    inner_partition A hc]

private theorem inner_cross {S : Finset (Finset (Fin 12))}
    (hs : ∀ A ∈ S, cone ∉ A ∧ (A ∩ outer).card = 2) :
    cross S = cross (S.filter (fun A => 3 ≤ A.card)) := by
  ext p
  simp only [cross_mem]
  refine ⟨fun ⟨hx,hy,h⟩ => ⟨hx,hy,fun A hA => h A (mem_filter.mp hA).1⟩, ?_⟩
  rintro ⟨hx,hy,h⟩
  refine ⟨hx,hy,fun A hA hsub => ?_⟩
  by_cases h3 : 3 ≤ A.card
  · exact h A (mem_filter.mpr ⟨hA,h3⟩) hsub
  · have ho := (hs A hA).2
    have eq := eq_of_subset_of_card_le (inter_subset_left : A ∩ outer ⊆ A) (by omega)
    exact hx (mem_inter.mp (eq.symm ▸ hsub (mem_insert_self _ _))).2

private theorem base_covered (A : Finset (Fin 12)) (hA : A ∈ base) :
    encode12 A ∈ ([15,17,18,20,24] : List Nat) := by
  rcases mem_insert.mp hA with rfl | hA
  · simp [frame_mask]
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    fin_cases x <;> simp [frame] at hx
    all_goals decide +kernel

private theorem terminal {S : Finset (Finset (Fin 12))} {row : Row}
    (hstate : stateOf12 row.blocks = S.filter (fun A => 3 ≤ A.card))
    (hs : ∀ A ∈ S, cone ∉ A ∧ (A ∩ outer).card = 2)
    (hlin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1)
    (hb : ∀ m ∈ row.blocks, m < 4096) (hcheck : checkColor row = true) :
    ∃ R, R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
  simp only [checkColor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, Nat.ble_eq] at hcheck
  obtain ⟨⟨⟨hlen,hdisj⟩,hcover⟩,hdeg⟩ := hcheck
  let R := (cross S).filter (fun p => row.colors.flatten.contains (encode12 {p.1,p.2}))
  refine ⟨R, filter_subset _ _, verifyFits (by rw [hstate]; exact inner_cross hs) hb hdeg, ?_⟩
  obtain ⟨c,hc⟩ := color_sound hlen hdisj
  have hcases (A : Finset (Fin 12)) (hA : A ∈ base ∪ S ∪ crossPairs R) :
      encode12 A ∈ row.colors.flatten := by
    rcases mem_union.mp hA with hA | hA
    · apply hcover
      rcases mem_union.mp hA with hA | hA
      · exact List.mem_append_left _ (List.mem_append_left _ (base_covered A hA))
      · by_cases h3 : 3 ≤ A.card
        · have h : A ∈ stateOf12 row.blocks := hstate.symm ▸ mem_filter.mpr ⟨hA,h3⟩
          obtain ⟨m, hm, rfl⟩ := mem_image.mp h
          have hm' := List.mem_toFinset.mp hm
          rw [encode12_decode12 (hb m hm')]
          exact List.mem_append_left _ (List.mem_append_right _ hm')
        · have ho := (hs A hA).2
          have heq := eq_of_subset_of_card_le (inter_subset_left : A ∩ outer ⊆ A) (by omega)
          have hcardA : A.card = 2 := heq ▸ ho
          obtain ⟨x,y,hxy,hAxy⟩ := (pair12_mask_iff A).mp hcardA
          have hAp : A = {x,y} := encode12_injective
            (hAxy.trans (encode12_pair x y (ne_of_lt hxy)).symm)
          subst A
          have hmem : ({x,y} : Finset (Fin 12)) ⊆ outer := fun z hz => (mem_inter.mp (heq.symm ▸ hz)).2
          have hor := outer_pair_mask (hmem (mem_insert_self _ _)) (hmem (mem_insert_of_mem (mem_singleton_self _))) hxy
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨hor, (mask_free hb {x,y}).mpr ?_⟩)
          intro B hB hsub
          rw [hstate] at hB
          obtain ⟨hBS,hB3⟩ := mem_filter.mp hB
          have hh := hlin {x,y} hA B hBS (by intro eq; rw [← eq] at hB3; omega)
          rw [inter_eq_left.mpr hsub] at hh
          omega
    · obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hA
      -- Absorbed pairs already occur in the color table.
      exact (List.contains_iff_mem.mp (mem_filter.mp hp).2)
  refine ⟨fun A => c A.val, ?_⟩
  intro A B hne hmeet
  exact hc _ _ (hcases _ A.property) (hcases _ B.property) (fun h => hne (Subtype.ext h)) hmeet

private theorem mem_map_equiv {e : Fin 12 ≃ Fin 12} {A : Finset (Fin 12)} {x : Fin 12} :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A :=
  ⟨fun h => by obtain ⟨y,hy,eq⟩ := mem_map.mp h; exact (e.injective eq ▸ hy),
    fun h => mem_map.mpr ⟨x,h,rfl⟩⟩

private theorem cross_transport {e : Fin 12 ≃ Fin 12} (he : respects e)
    (S : Finset (Finset (Fin 12))) (p : Fin 12 × Fin 12) :
    (e p.1, e p.2) ∈ cross (S.image (map e.toEmbedding)) ↔ p ∈ cross S := by
  simp only [cross_mem, respects_outer he, mem_image, insert_subset_iff, singleton_subset_iff]
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,fun A hA hmem => ?_⟩
    exact h _ ⟨A,hA,rfl⟩ ⟨mem_map_equiv.mpr hmem.1,mem_map_equiv.mpr hmem.2⟩
  · rintro ⟨hx,hy,h⟩
    refine ⟨hx,hy,fun B hB hmem => ?_⟩
    obtain ⟨A,hA,rfl⟩ := hB
    exact h _ hA ⟨mem_map_equiv.mp hmem.1,mem_map_equiv.mp hmem.2⟩

private theorem base_transport {e : Fin 12 ≃ Fin 12} (he : respects e)
    {A : Finset (Fin 12)} (hA : A ∈ base) : A.map e.toEmbedding ∈ base := by
  rcases mem_insert.mp hA with rfl | hA
  · have h : frame.map e.toEmbedding = frame := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [mem_map_equiv, respects_frame he]
    rw [h]; exact mem_insert_self _ _
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    have hc := (respects_cone he cone).mpr rfl
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨e x, (respects_frame he x).mpr hx, ?_⟩
    simp [hc]

private theorem pullback {e : Fin 12 ≃ Fin 12} (he : respects e)
    (S : Finset (Finset (Fin 12)))
    (h : let S' := S.image (map e.toEmbedding)
      ∃ R, R ⊆ cross S' ∧ Fits (cross S' \ R) 4 ∧
        ∃ c : ↑(base ∪ S' ∪ crossPairs R) → Fin 8, Proper c) :
    ∃ R, R ⊆ cross S ∧ Fits (cross S \ R) 4 ∧
      ∃ c : ↑(base ∪ S ∪ crossPairs R) → Fin 8, Proper c := by
  let S' := S.image (map e.toEmbedding)
  obtain ⟨R',hsub,hfit,c,hc⟩ := h
  let F := Equiv.prodCongr e e
  let R := (cross S).filter fun p => F p ∈ R'
  have hmove (p : Fin 12 × Fin 12) (hp : p ∈ cross S \ R) : F p ∈ cross S' \ R' := by
    obtain ⟨hpc,hpr⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(cross_transport he S p).mpr hpc,
      fun hh => hpr (mem_filter.mpr ⟨hpc,hh⟩)⟩
  have hbound (f : Fin 12 × Fin 12 → Fin 12) (hf : ∀ p, f (F p) = e (f p))
      (h : ∀ x, ((cross S' \ R').filter (fun p => f p = x)).card ≤ 4) (x : Fin 12) :
      ((cross S \ R).filter (fun p => f p = x)).card ≤ 4 := by
    let G := (cross S \ R).filter (fun p => f p = x)
    have hsub' : G.image F ⊆ (cross S' \ R').filter (fun p => f p = e x) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hmove p hp', (hf p).trans (congrArg e heq)⟩
    change G.card ≤ 4
    rw [← card_image_of_injective _ F.injective]
    exact (card_le_card hsub').trans (h _)
  refine ⟨R,filter_subset _ _,⟨hbound Prod.fst (fun _ => rfl) hfit.1,
    hbound Prod.snd (fun _ => rfl) hfit.2⟩,?_⟩
  have hmem (A : Finset (Fin 12)) (hA : A ∈ base ∪ S ∪ crossPairs R) :
      A.map e.toEmbedding ∈ base ∪ S' ∪ crossPairs R' := by
    rcases mem_union.mp hA with hA | hA
    · rcases mem_union.mp hA with hA | hA
      · exact mem_union_left _ (mem_union_left _ (base_transport he hA))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hA))
    · obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hA
      have hpr : (e x,e y) ∈ R' := (mem_filter.mp hp).2
      exact mem_union_right _ (mem_image.mpr ⟨(e x,e y),hpr,by simp⟩)
  refine ⟨fun A => c ⟨A.val.map e.toEmbedding,hmem _ A.property⟩,?_⟩
  intro A B hne hmeet
  apply hc
  · intro h
    exact hne (Subtype.ext (map_injective _ (Subtype.mk.inj h)))
  · rw [← map_inter]
    exact hmeet.map

private theorem support_checked {r : Row} {J : Finset (Finset (Fin 12))}
    (hJ : stateOf12 r.blocks = J) (hs : ∀ x ∈ outer, ∃ A ∈ J, x ∈ A) :
    supportMask r.blocks &&& 4064 = 4064 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : (4064 : Nat).testBit i = true
  · have hi : i < 12 := by
      by_contra! hn
      have hfalse := Nat.testBit_lt_two_pow (show 4064 < 2 ^ i from
        (by decide : 4064 < 2 ^ 12).trans_le (Nat.pow_le_pow_right (by decide) hn))
      rw [hfalse] at h
      contradiction
    let x : Fin 12 := ⟨i,hi⟩
    have hx : x ∈ outer := (testBit_encode12 outer x).mp (by rw [outer_mask]; exact h)
    obtain ⟨A,hA,hxA⟩ := hs x hx
    rw [← hJ] at hA
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
    have hmx : m.testBit i = true := (mem_filter.mp hxA).2
    rw [h, Bool.and_true]
    exact (supportMask_bit r.blocks i).mpr ⟨m,List.mem_toFinset.mp hm,hmx⟩
  · simp [Bool.eq_false_iff.mpr h]

private theorem solve {tree : BTree} {root : Row}
    (hz : tree.row? 0 = some root) (hroot : root.blocks = [])
    (hall : ∀ i < rowsCount, checkIdx tree i = true) :
    InnerCases (fun S => ∀ a ∈ S, (a ∩ outer).card = 2) := by
  classical
  intro S hp hsize hlin _ hn _ hsup _
  let J := S.filter (fun a => 3 ≤ a.card)
  have hshape : ∀ A ∈ J, (A ∩ frame).card = 1 ∧ (A ∩ outer).card = 2 ∧ cone ∉ A := by
    intro A hA
    obtain ⟨ha,h3⟩ := mem_filter.mp hA
    obtain ⟨hno,_,hf,_⟩ := hsize A ha
    have ho := hp A ha
    have hc := inner_card A hno
    exact ⟨by omega,ho,hno⟩
  obtain ⟨i,hi,r,hr,e,he,hJ⟩ := reach hz hroot hall J hshape
    (fun A hA B hB => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
  apply pullback he S
  let S' := S.image (map e.toEmbedding)
  have hstate : stateOf12 r.blocks = S'.filter (fun A => 3 ≤ A.card) := by
    rw [hJ]
    ext A
    simp only [J,S',mem_image,mem_filter]
    constructor
    · rintro ⟨B,⟨hb,h3⟩,rfl⟩
      exact ⟨⟨B,hb,rfl⟩, by simpa using h3⟩
    · rintro ⟨⟨B,hb,rfl⟩,h3⟩
      exact ⟨B,⟨hb, by simpa using h3⟩,rfl⟩
  have hsize' : ∀ A ∈ S', cone ∉ A ∧ (A ∩ outer).card = 2 := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    refine ⟨fun hm => ?_, by rw [map_keep_inter (respects_outer he),card_map,hp B hB]⟩
    obtain ⟨x,hx,hxc⟩ := mem_map.mp hm
    exact (hsize B hB).1 ((respects_cone he x).mp hxc ▸ hx)
  have hlin' : ∀ A ∈ S', ∀ B ∈ S', A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    rw [← map_inter,card_map]
    exact hlin U hU V hV (fun eq => hne (congrArg _ eq))
  have hsup' : ∀ x ∈ outer, ∃ A ∈ J.image (map e.toEmbedding), x ∈ A := by
    intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨A,hA,h3,hy⟩ := hsup y ((respects_outer he y).mp hx)
    exact ⟨A.map e.toEmbedding,mem_image_of_mem _ (mem_filter.mpr ⟨hA,h3⟩),mem_map_equiv.mpr hy⟩
  obtain ⟨hb,hcol,_⟩ := row_checks (hall i hi) hr
  have hn' : 4 ≤ r.blocks.length := by
    have hh : J.card = (stateOf12 r.blocks).card := by
      rw [hJ,card_image_of_injective _ (map_injective _)]
    change 4 ≤ J.card at hn
    rw [hh] at hn
    exact hn.trans ((card_image_le).trans (List.toFinset_card_le _))
  exact terminal hstate hsize' hlin' hb (hcol (support_checked hJ hsup') hn')

set_option maxRecDepth 4096 in
private def certLLLLLLL : BTree :=
  .shard [0x2001000800400c006003001804802401200901e00f007803c0e107083841c20003001800c00600d006803401a04902481240921e10f087843c2e11708b845c22010008004002004c02601300981e40f207903c8e1470a3851c2805a02d01680b41f20f907c83e4e227113889c442401200900480e7073839c1ce106883441a20d00,
0x36cc33e192d2c69142c56e0b760cc0678dbcd561f500652242e936c35407b801f4820bbc1413a69d017221ad0d0a93e525025,
0x10e43f80f3c8f04e880740305202f0768901c82eee30af83c01f201f0131be6cd58a16f5b300415f04e11800400506e98488076,
0x33f1759d125240422c8c085ecb0e313109a82baeeb36697c0c38aaf0eab42dd8c24095540c9c7937a630b54ec9cedd160b1e50851006208549ebc78c0d6,
0x3ddc486a7b7a230cc57b0ad4a32d75f741363f286ad0b6099508a66d6e1eb2c4d64758c10c866550002900063c180f17221d7,
0x5a55ba850f92fa267ebc31b952c9854117ce3eebd25d30219299af2874cbaece26a1440948708440100664368a93a2097,
0x874889a828cc8849d2dc02d308fa24549b8da5376b0a4d6a79e95c05020ac55708060000284784c9391097,
0x22b5b346596d919c45a099e058826594cc8e2eb10261b25be1e6c2bd2c3573a3397c25adcf02242f087004021882a435cad01a2f7,
0xca21813a9df6aef43870d4246c73e7634d5e088f0b6c6c389692b6393f2edaa4f66b8488067,
0x26ccb5d310283c6350663977323ec4f4e979e8a8af281404e9430400184010deb3508890f198,
0x253b18187898361883c2973ce9121f2bb01b12642ef10e565eb72884446b0b04200006121eab405c9100d8,
0x4ed4280f4eb3f9bbbc825712a258a8ef8d133213c529cd11068,
0x17e2a889778c756f2bfb3311fe5f14dd2b7a2cfa10220e50b88200800141f3768b9111078,
0x117a36a1201b28e80358b4824485bc11a46029615096c61eff88ee356e1deb90254845813882010061423b04e78c0e078,
0x6ad9bbc2ae85e675284195275779f05bda9656a8dab8f028c051d03040104021425c65c44705078,
0xb910ed9e04aacaef85a0e18fe2f3f0830f627391dfea62763a0321262c000118401521ad4e89008058,
0x2024d462a8623217cce227a64c7d0bf2933ebcb3b0cd5901050cd43042000023525b23a70c12178,
0x510735c681b930065a9c734ffcc218b7b9698b35958ceb2b2220316463800008411527be74bd497238,
0x79b903cd4cc55974b7a8d72a0f22aee5d0e4078990200002107ce19a9447ca92199,
0x1734a5c4f5c03f35466d43abd10311145858200840008f0592b506890d099,
0xd1606edae16f2db459e7e688fc945562e51cda1acd41163e2202000420098dd5242c34487099,
0x5b20d842f0b2efe6290af6654a19fac82e75e85a442217d6421000008991e1375a99086079,
0x75791e916c6cd834a6198a29cf59ac4998110f42a801080010a119d9d344868c079,
0x48e13d004ef328af09dcb105d55d0ce530d307ad6021080000a12a3bb5864886079,
0x173c3259a245e9d187fcf761381d8bbf5adcd4d5cccb174ba0452048b9800084204a12e3415cb13141b9,
0xba86a1e0cb187af3bc88b454b1e34d2c6c545323766000084010a915bb24c44588059,
0x83c84b59b34455798af4f5cc654402b111801004200a92db314464c11079,
0x3a01860c1f2cb3a64a7acdd7cb28a6a25caf69aa6842290be11821000010a93dbae5299098239,
0x4d44eba0107d6801126cfcb3c20e7e27e666e15cc1a35142e22001080010a93e33d5cad41d359,
0x94ebd871abcb5288a5d6067ed614eb05058872008400004478b94a73a68b1007a,
0x29c7f2a585eb843ab2bae2a03186631f4a8008021004b8d11ebc6cb52a305a,
0x1389cd2de42c86cce9b1ad98811842bf20c100420005084cd3a2324470c07a,
0x86b2dac9f94a7a9f9c61ef14a91070bc28c10802000509515daa4474b8d19a,
0x18213aa9864d394071d78dcfeb1c4110842720c008401005482f9ba64670a0d07a,
0x1af46035664530b380d788bcfee5cb7046c1085a50c2084200054951ddaa4480c9311a,
0x19c53a54150e8c948e5173af6ad42840542b10c00800108549ee97a5386078603a,
0x3615247137af6abf4028cc215a90e00800100549f296aa4278b9007a,
0x50a889589bb264dcd48188a8a23200420080264682dd8aa4c9068709b,
0x1d1915e82e68ea8de4eb0261c6a0d603004200002a4662ad39e326070b09b,
0x2bc1742b05a8d302cd89a665f1d0084200002a4f94b55a1304c68609b]

set_option maxRecDepth 4096 in
private def certLLLLLLR : BTree :=
  .shard [0x3faa5f412f79c4148ed3191471b8099e2fc31ff148548a3665358030182097936950df6ee3c30c1abd354cd08ec941b0a5,
0x1a6471237e32433213fce6e11c4b566eeda38509e35e066d64d019f38f0a9dda58d1042382ac100030484764a0c91056,
0x23825910351435dca9229390fe95e51c02c801aca18ee4491c9cc7f6af33fb3dd865cb8c02f06d193b9ab78e7d66a182885284e2404800854508c505096,
0x10e31c51959bc02ca30e3081b8433c09982bc789a232a73a61ea2af47a9fab420288e357404200002130508cb110b7,
0x176944a3c478634a1986998573be313df3a283f96aeae4b83ae6482209d1070800018025be78d979d117,
0x30be800ee3ef9a225be3c28a127313ca73d1b586946e9f37e36589c7abc11401d02700011088283f765868b057,
0xf00254d6c449400135c6b402da8c19d118c299099e7607753a2654081b0a6080410802a37647cd18037,
0x1ce32492f8c6095c6fe30408904a1d14c36b14d84782ea928af0a2772ccbd7562442c2508706180010812a4a76c50180d7,
0x9fdabc6cf973c2d25110af7008dc018eb9f672bca942200dca38020000a0f5c2f4674e16198,
0x18ac7df64b47284eaa276321a6c6212181f903c02b542fbe31dcc58ea50140f843c000004611dc32567cd120b8,
0x7919345c44cdb96e92fe30a6123fa03d48c32e23e78d949d208,
0x87c181dcfc9565664bfdd51000824d52a61e92ece8851441f83000100421323c15888a8f058,
0x2256e131ad4509259b6b5ae99cae1af1081484a438400080014213f6ea5309118,
0x249304a2db1bb29e962d4daf9552abdf43bf531d1f68d210aa4458b0401000294254576d5918098,
0x198a22d0e7a15695d928563695161a4c60a7ec78e7a3b5202044cd4380210004151f375280b10178,
0x65647a40c4700ab285385d51032d50888e31e2e0b8a665d9b5b1a042447d2b00a100821523b7507cb0c038,
0xa1193eb9ce7104a83731a84a1c66a0254c898df592eaa1c9a0c8645e8c042008041525c666a541a198,
0x8529154e6cf5f7af373d2432c32cb1219bdf527c682cd71c0a8,
0x9b78ece4026e004937193ba1a2cd62cd32886391a02100001088fd9ae506488e119,
0x7624947c11cd0a75e8fc1aea1151123511c0100020096f5e2e4c60887099,
0xb84792b51dab13a541118ed15ab68990df3768a4b11089,
0x3c60f3068d015a689c088dd9f0d6a8c70d3021b899c01005000a105bb25284d12099,
0x174e040fd552e3c61a3d2cb2098795afb7b195762c7540b06312739001200210a11deb260acc13139,
0x5b075d9afc41290a37787b55b4f46a12e0be6cb0a0d069,
0x105e59135d45ec5aa124b835fdd5f59c7758b5650501041d1c01800010a905f3b6c84f131b9,
0xa633503801d96d2d79099b5d9668aec5ca192130b142020080010a91e0aa447cc8f119,
0x1d61071c572f20e843b975e1e3a5062b776d159903d5a400004a00a92e2ad5698e0d199,
0x26492cd1048981524c710d98569939090e725f561580894f52e400080200a93e0ba62bd2a0059,
0x6d036963a31d4e86742a93e53a6ea0c91089,
0xdc91469278cdd44ae2cedd2b59c090309031ac100420004884fde375aa91900ba,
0x12016d8d71a1cde115aef67d1b9a30a1289742e040420004c8cf5e2d549cf1519a,
0x6610de2ce1680eae2cd9d4e2b8a2211a10c10000108508d05fb760a93213fa,
0x2c4d41c727a0dde95d09184d1e50e00040008509715b2b4474c0b05a,
0x6cf0118b395a8464fe13cdd42dd998142a03352c00842000548d0deb74c90e950fa,
0x10fb9063f88a1b467842f6762a421615cc4c10002100549709b22406489007a,
0x117b7ec2c661312bd4e8c497344214a6b03210000100549f09eb65e688090fa,
0x15c8891d25b7b2d8c161978540042100022c278dd9294c6cc1109b,
0x55cb0b3ae3fd8a51100dac83200400084284a8afddb5687480b05b,
0xb0a5c59705935a1a6bf03360ec85080010002a4b8d05b33529521b21b,
0x2746988d452eb49c8573308001004014233f6ec58233c64c111dc]

set_option maxRecDepth 4096 in
private def certLLLLLRL : BTree :=
  .shard [0x1c4c2a615293f607b03c7fe47723bb691b493089840e221510a849f303981c3fe23b11d9b4ada5984cc24b18d3c69e45b9fe8ff40c306196ecb7622b0010008daa6d54c826415080c064,
0x155710d226c4c01887d0037332517316d4c8120ceb2a657ff89b275b0397ad3e745e1da5b1b570202216ac128040084270a5388076,
0x11bc99e0856b6470c0fb06a1c1be6c4acd0180c9b8d226b231e1b65625d11910bd08ec8f85046,
0x3f11fd5039862438157c4ea6bd458881ed04873915e6ac52bc2cc0960af9a9080200081eb43e5ca0e157,
0x1ef69fc88d0888568a560f290250a07d04d5212c5284eb6f2217bba631111ea0aac2f99908022000243f66b8c8e097,
0x7fc0eb169a7df5584d266344d95e8c921312c7c141a62445e782b2e629302d616080210012832589ce8d057,
0xd7252a0f46d0b0c9168a6910aa3846d51c210e9ab3d46b23d54681448fa0608401000684b82b8d96117,
0x121790b076856532499284807e0fd6827568d067dbca9569c048983a0a4010002a4682c5727397,
0x14e69448701f84f8ea4c8621ba1636fe390096c14f301f4a33b82a4f84dd91d2a7,
0x52a3e4618458b86f45bcdd4d7080a4284d561187bf2a0917e6eafe0432a6a99fb1400b78d85a0c610080111fb85ea919e398,
0x12c90db86145b49984b58dd0ae44d4b9a2459180b1b3b6644377051110cd53842000801221be70b959d398,
0x602614050de2e9b74692d1a769c67f9b4b1951cba7bbdd1a240444a330001004293233c629cf0d098,
0x5134ab4b3d5dd13794a4c3095c58614103aa8387b8dcdaaa42a320299d00210040341fbb6cb129a178,
0xf8a998319601074a1f8c89a51098f0e4168ad665947688d8246162002100401423c1644878c0b8,
0x49510b0dd71f64240e8c3c6f737159f6c74b51bb230486890e8,
0x244434b7800c14a24cdb385888c1b52f220987691515233b5a90f05088,
0x96cc2e40acb83666b2b0dd259f8d10baca0293651e1969cd716c778d56ab7ce5e8c20331f70a082300023525be76d910b118,
0x29308f2e1095328a97662ab7f6b32e71dfac671401410d53002100021527c57464c0f058,
0xc2a55b68a1da4327b99e705c1508c4745580100420084fde335a9cc980d9,
0x8977db0ab3562511e5e57e73075de62061421a18200042009105e33528890f099,
0x6f1a7b143c3cf1f94a8a152ec78ced8d140a0f0ae0000802109905f3c5c9cb0d179,
0x813ed8e125b44032988c2ce9ab85d8eec12888050f5c01080000a0f592c4e507090f9,
0x106a6cf66a15ed37eaae180b0a5de141ae7b907bb85085117e89c20000011a11a1b35c9ca8e199,
0xd4d9041ae9d29a49852ec9bb33450a6006cc5c21000000a12deb66684f98059,
0x3882fd4ce08c31413c9a8dde812c143dde395688111b3745860004200a8fd5233c64b13219,
0x932989e0c417267bc2b603ceacbbc646f0b61081a8439821080100a91a0b75478d95179,
0x6030de181ccde632284e6773f4e884c8861d44d0a420004000a92e0b6567c80a0b9,
0x78699320fd3a27dc49e11ee5aaf5acdce690a09023cc1800084050a93deba6e90a090f9,
0xd442043724353aa11a3999675ed5c7288810562a911801080010a93e5293a54588059,
0x694cd18bca64d0d513770376f5a2244509702e100020004780d1728345888f0ba,
0x2608d31cb75a59e7e1a34a0154a9a10c108000084c82fde334e5868c05a,
0x1d488df28e1c05286d5cbd2ae1917047191a108108000085086f9db8447468709a,
0x961c949e089929885dc24d744caa873d54058a199bc2a10000100d096f992c4c84d9817a,
0x1a275e43f866604e1c99bd46ad214c4603952c10040008548b0dbb24c9089005a,
0x1d6c5866bc22393bad59a8773cd206988c0740e000400085496f992f528ca9411a,
0xe044ec81eccb8d4e1278dddc7698203a90800042008549f05b2b3c70a9319a,
0x9ac0ec59529043962b6e5d7e66e8d2845050850ce10000008549f29eba66b50a015a,
0x1baf2a68d5cb04adc588c464cc68500420000284586dd5263a5068a11b,
0x100e68d566772295c440e58c118b5080200002a4a8eed929487880907b,
0x10f04ddaa12a4f9505d35668501826b]

set_option maxRecDepth 4096 in
private def certLLLLLRR : BTree :=
  .shard [0x9784bc18d0c688b845c1bd0de9c22e1170892f497a31b18d91748ba37b1bdb841c20e1063831c25752ba9c24e11b20d909684b4227d13ea890f97285,
0x508af4561744c905d6325833056872c04c10424b71453ff93f209d2588a51ff09ff049c886f582b146,
0x28ed126c187979d58ede4923ce4858bfe9ce47619e5c8f2b720407042e726a2c1c86e785af4d7b8522421784e020403005484ed697216,
0xa837d6c2246960185b7c65c6165f90ca95a40720cf6381070e8a9424dc1b961ba7ed5ead4a173ac503258ee051000100c623f68a919e2d7,
0x179ca059b5885c550c0d473a27a18507900b3ca422e82810e3601a30f8b5934118a60eb2477d35c1cfab6a9e61480aa061040302c26375cb11201d7,
0x11c7871472899c77d34b1a11f5a6ff33a4c92146c8638507f57b47a92a3b0244036260840004428457ced6a6077,
0x1604a4e6bd0534114b5e39e3969502b933ab48f13b04b8319bac9d3864d7eafd21bfaa884089f907104001046a3f6e88f9c257,
0x30a54466576834b157828ed2ee0c0e19f08b0c84d35304e132a0b6fa464ef3b6a2179df5a2a10842a07088410082a4b84c931f097,
0x16c4dee53185ad5dea614bb9ce477e87f627362947dcb96b18d2909121e14c00010850101c294878b890d8,
0x2845531395571a6d4f4af789832733965470758242ca6a0b8400004011e1385a9c68c0d8,
0x239936463714804b0060774420168740f99666a954340d63480100042131bb25a84f1b178,
0x21d2c52773b29dd2ce3529e225e680ad815b485b160d19d6b473210154c0ab04210004141c2b345c68a098,
0x4868ee9b5840de24eec9c82af23c9ad79dad8e10804c8acc002300401423335a9cd10078,
0x278f3d297378d2e611f6a18d38f82b20422d4ee984423bab459441f84002008021425bd5c98e8b098,
0x133c488bc02062bb532ac501b8cd758de021dfc8cd5e74673852940c06ba02000021520bb6cc541a098,
0x24012016cf367d742ba03600c4089d523c264bd41d2a8,
0x5f1a29898720b4a0cc9f796146a07b9a6a656da43756454f5ef444c012dc3008208421527b3504878c0b8,
0x55d0ad64ab1d736a05cdd7a5951a344f5ba458a0e10d306ea44842000001527ca7ab5517218,
0x123220b4f44d4102c3282b90469724886c6b376eac8c222214d58020842008d0603c6e98f87059,
0x293065d9cf3315f087453b15ac3d5767eb86285006831800480210971a03c5284d11199,
0x59a39a4e727db7e50ac5cb066be2f3b5110429621820004010991d6ab3e58688059,
0x24563481af4dacb11d93559d931a4205a6062a420000200a10dbb25a8cf141b9,
0x4f1988b59d30d2e20bba575816bb8c6d557a3a8c84207521800004610a11e13b706898c039,
0x646bee49f44b707c9b3de35ecea99ab11300204a9801004200a12e2b85ca531b179,
0x7004b405470fc2c28b99ecc735a257546e8c88190c695020040210a909fbb6498b910b9,
0x1144b4508102d4062899e05caae70a0a887e45c00084000a92a0bf76c920d179,
0x443f191c26ae5293d9dcba1393870c4576af4bad8cbaf2c4288421605c04084000a92e33d76c520b099,
0xcfc266ac7609b1325519de199f47da38f6eac28121a14f6a020082010a93e2b65294d0a0f9,
0x376930d37ae9b7fc34a053eee64793c8c02a227c9801004010a93e5456e95118099,
0xbf68a9ca2404eb376b4d2f71c7d2042a710688e008001804b8af9e2e4c8cc9107a,
0x139806e2244368b3c5d8e5d98a144503488e008400005066b55223e64a8f19a,
0x62dd774fca99b789caf09be66c0514a51a82e00000108508f09a2b3e3448609a,
0xc094978920ca711ceb8f43a9a81500585ee0080000850971a0b6608cd181ba,
0xdf402f21fa0afac82f99e3722c541945312000400085494f5db22a4060705a,
0x54cb9c9efb955e445edd02eb86805c0810040100549719dad4278c0e17a,
0x2f60038dad8878c989e915e0e1375d8f52a8c38c05bd4600006008549f19d2f527078c05a,
0x4d00adaf01956752a86c418ec0ccc1950002008025c578d97a33a5068a11b,
0x2863acc7d4612ea5385b511561000420080284b84f5b2c4668c0907b,
0x76cd1f2cea0ca146accd0f423080010002a4f8af9b293c5ca0807b,
0xa501b38318ec5692d6710000108401527c682c572b5068b8d11c]

private def certLLLLL : BTree := .node (.node certLLLLLLL certLLLLLLR) (.node certLLLLLRL certLLLLLRR)

set_option maxRecDepth 4096 in
private def certLLLLRLL : BTree :=
  .shard [0xd866a530489246ae31b0d98d8c64e1bf1cf8e4c45663331397ac6af31b8d9cd8e64f1bf9cfce4e457633b13d7ae0f443a00711d82ec1e200112082d41ee0d306c8a119e324,
0xe4a0273e303c04e1207c2e1fcca203a84ce509e0078a39dc40f32880402738d19b60cf176005259d32020023003e68bd4a02f6,
0x4c1d20c00b70f3569916bc92f9adecb8c06216c463438a12290147849e4e2707dd07eedc121a6,
0xa3468222d826cae893423742baafe93f492d5967a30bdbc8d6a67b90e63ce57490b88462defb3476ae8bc616101cb1010040510549f09eb3516,
0x14ca2bf39d865bbf8a466c34c0aeb14121d666e193629437b15fa73ca33d544f4a590501a990040000624335488f95037,
0x13b0e448ae452419a50d3048414c6cc5b8eb9d7e71d29908f1afa46498e1b50950a97e8ed33b57301044c9f0700024088264764b0d8c0b7,
0x706c5a0dee75391e066a73e88576c8c8240c6c6306b5353a3d3515b414448d48700400080684b64c159d057,
0x290134d8908e844dc0120293daf424192855eb0a5e3615ad8a0c1b681dd18004208042a465a9c585057,
0x3a165a41b5106a71125c384ad13929539e8865462b642be89d3582b8eacd0448dc58000011842a4f7ad999e197,
0x1b59f770bc398b5c1a892928fd8bbe54639b71804211b20cee5656f1051114f8380210000511729485c809078,
0x29997313ea3488f09130ef81bc5b236b407b4a8fbacce16c22172ac8005000212213c669cc90138,
0xa5c1ca11490a62625465a9b4f19d45e12f916b9ad6ccc6a326e82a2264f43802100041321bd6ed0e16058,
0x62d0dd28f2fd4b58e3b177319044ab53aa26599ab1840b1e2c204600040141fb2589cf15178,
0x2390f584c48fdd96cf413410521fed3f8303f0cfade94267539a14c884c83800028401423bb68a5115098,
0x2401208fd88dc3f023400400223481a70b405ad425c682edc315c8,
0x46a80fa068e5446094285ed34673d8c0f7695d2ace5dd884844510b002208021521be7678b0c0b8,
0x34c6623fd21aaeb63b23483aac939adb4bf38ed09844a061943840000821525bd5e78d96298,
0x7b079ebce8f8ea39524b441a37527c26ca529c268,
0x3f9309e4b0d6395133bc5f703bc598ad25e6b0d20723602000401482f19294e68a92119,
0x11f319707c6064c6655f26763158d339aca8a00a2fe3602000420090cd6ac4480d8d059,
0x17b676b0063059864b3b8fe995400c9c1ab943735c0a8422b9d588008401098f5e374c8ca8c079,
0x69a2c2992c16401c0e644f27d4ee8b176661588807e11c00014200a0d16ab4e8868b099,
0x23b4ec8cb95ad3010feed1378203a2036e45bd15d78ee8888a831a1c40004200a119fbb5464b90199,
0x81089883b6e18391cdd6502bd729a188b0817722e400084000a12db1e2a40607039,
0x7cdd30b3e449c1b93b9d82cdde642290844c5c21000000a8ed6a2385c90d079,
0x7e6a60c6e705f43242d956f52d793bd0520a08199c00004200a919dae52850131d9,
0xfcf15fc33daaabde9992a26b4f46bd12bc55811061c1820000210a92debb6490e941d9,
0x1b293416d6914ac794363ba64c2208ac62a401000200a93dd37628090d0f9,
0x136e245039241602a8e1470a4b5d994b8f551bc2aa445a123441c00080201a93e3416ea0d0b099,
0x8304a1973e6691a5ce44f5afef7420a10a06a0c100441004686e18a73c7070c0fa,
0x1e8ce7d47204c58399a2e5cfd8f211544030d0c008020084c78dd9293e5490709a,
0x1a88760496af5231e1e05acaf26bdd508610447d82a100402005084fddb45298b900da,
0x1b1224e1602d45e60ab8b77b1ae0a458885a02c108001005096d17aa4c74d9521a,
0xd25058662274c15ce1675973cd917214c0919e04e008001005486ed9294278b9119a,
0x27307b072d00accc6c415e3ad6f42128a11562c100420005496cd4a0365888805a,
0x2360a690a429dee329241e0abf2eeb18c1ac88cd8810800208549ef9722304c68709a,
0x11ae15a22f28219b4bdcb08c5e1dfcd540c151932ec00882008549f29d334854a0f05a,
0xf856d07870a6a97d7eae12c400bd5950040000428417ced8ae4c64b8c07b,
0xc12343fda8e02c785c559132999bb0004210002a4784f592d567ce141db,
0x5be35000a52ebf5512c1c34c2d83985000010042a4f94f52a2404c8090fb]

set_option maxRecDepth 4096 in
private def certLLLLRLR : BTree :=
  .shard [0x13784414dd510931d3fda1310f255b5dc1af20e2a475143d8848e0c75dd1aea0e6a495133d804940ca15dbbae370ff0990c906025,
0x6c804c1c3a0521a9938ce926621723a283ea41436b1e95b212d664a44e5bb6d90868417c53935a3bf38ad8b10403f38a11000300c85c7ce171d6,
0x140cb24efeb2e4e3b0860eaa5d5a1b3654b846d89fc618fa71a421835a5a580c46a8d476c909e026,
0x1ca2941d8ec64721aa589dc73d1093efdb203ae368a6830feba8cd7006cc222d34ccb0800288021be5cad423037,
0x204f02a45e1a7419686d0664abd1726a0064a1bc19d2b24baba147d5d79a804bb570a28199170180108025c680f088c077,
0x1afe41c5ed0c5201ed8a508cdec5510336d4b494e8021b5002fb985f57a4da566b281402b31608422002284276c9497077,
0xded54a1ba041d25a270357984abab5434c0a54025a31c31baa3d76b888e067,
0x61b33a9ef97b84d96a1a8ee1783f13ff1dbe08024d15f357990265158db4bcbb6afa36b5f2f9fd1189da216018f05190000886a4b6690f86097,
0x154a7c309ec3c411e8b38e8429256cf3e5444bf43b3eac52fc7f250808e313042000022f9e374c6ca8b118,
0x1ac8ce20f18d109c310d7cfa5d141a9ca9ab1f114cde40cce5f5d810255c430021100211df38646c985098,
0x827837d0aa8a19a21f6c770e3c68a22fbcedca31a988440dc230001080212e43e78d9887038,
0x5dcc94c1b2ebc01eb56c17b0aa89626d162f1a51cf91015b04ccb4f47adb53240584ca3b244100401419304e84d12118,
0x4561bfcdb4bbe0dd38b48d04e8aaa519aeadb44fe9607bd5938fd44424408b0402004a1421bb685ca06038,
0x4388c60dc70173bbaeacd6301e662151eb3416b4f044c40ef43842000001425b64244606078,
0x27502127e201ca6c622680215ba441c363f6e733b3048a00ad0300000c42151fb24e7470b0b8,
0x37917f13a07f2c8d1aa07b60dc0e2317a96d1f74b9850280d883802100041523be4e64c0a078,
0x27e5b5e6d884734b8a4867d623a726766a91d5101b10dc0a840000401527ad3258807058,
0x3ac5a86529633a238527139495c4debabaa66210a0256a43842000001527ca6ab8e87098,
0x3ca5d8ab1d48cb7beb8b412e7eea58652072064000840008cf5c2f4e38487099,
0x101e12dc93c69444f2691575674bcb0ddd914201a88958010002109709e2a325888c0f9,
0x72e1747f1c2bdf6074913e279e2cceaa6fccc6e5d9042028c19c030040009919eb768a8f87099,
0x3418d51c5998cf5538fc20e35066b5b25c532c223036000004210a1099294e74a8b119,
0x28f053089426b2b82bdda39ccfd80c40aa0c41820004010a11e0bb6468a90079,
0x5141f0eaf877399c3434998eecb512b220cb9800080210a12e13b6898e8d079,
0x9591fda331e42a4c2e84609698e994e5af8338194d523222020004030a909db22e50688079,
0x471bfa193330b7cb8c1a6299e5598fd9b561224442885901000210a929daa507888c0b9,
0x3f340115ca2d88f49c70c99956f54e89b470234908cc1802084200a92e333507470c079,
0x1ef6e4c7c6392e14af62a93e13764a0e95189,
0xa3197545686e195b2418cf781eb4b94284a40d89801080200a93e5415288e0b059,
0x126e73743011765f500bced67e7d23143601ac4c408401004b8301e2f4464a940fa,
0xf5e18f959df77d5af70b3f9a04ca4290e0e008020004c8ef5a2f4e78e090da,
0x1bba18d1d166997c6235a0687911000042008508eedc16263448805a,
0x2503c117d4350837a6b988eaa2105154ccc10040100509719db66074a8805a,
0x11cc6882284d92646f012ec6298beceeaa04610a60e10880000548f05f3b4c70c1315a,
0x21103583a83a0a62e5998fadd1d0515022704e00040008549715f3666a4e1407a,
0x43788410740bd7bc6d7a11121111a54c00040108549f15f375c9900d11a,
0x18c3359676a5587e3006a3543560308400000244278dd929427c70709b,
0xf0a52eacdd89510715604ec6200420080284b7ad99ad5884f9805b,
0xe707c0669d31701aa8943c9a1943080000802a4f82f9b3352a109e07b,
0x2120d70cc336229d50e748802000021523bb6ca54223a5498c05c]

set_option maxRecDepth 4096 in
private def certLLLLRRL : BTree :=
  .shard [0x43bc6e8c76993bf5dfd21a586084b40193220de359cc2ec8f4078d9cd8cc751eeb79c6cad0f3602ad8e70b2e800b9a78f91990aec4f98f6a4843e958641042017ce0e0f175,
0xa2e5886cb1b98aa2e06686c005692d896f91ee477ce6e5e32d19b0c5a67539234c32f1827d45a7a10f357c1eba3b18448582ac00886008c4688c906076,
0x43201d0d50308c0853d0a184f70e89d7e4e64f40e51d724e06b5b5d563104481d4a64d806c63605096f9db85c6,
0x27dd681697cc80f898c55c1d8aad41d4fd989b2a3e47479a0b548ee2fda984f8d08d0a382600c00084202e5690b8d0d7,
0x1446a25592a9358e49007e94e0e55616414e3f5270b2ad0b10a6a4437a5ca0e147,
0x4ca52cc92b603fb146926ab7c66c2268e0133b752149a83d6eb5310047,
0x218a42c8b415d125431e012431085b1692baa4ac63e02582a34d8746c6ae5a877484805aeb390000b0042a1f326070a097,
0x42b13f842b738247976cf6c7f04b9c7f44188d4b971b64f0a5fd862ea477cc9205067,
0x99b09e16801848e959436a421a5c7880b2192c68fc432bf06a4f94dd899307,
0x27a0818040d9a2f081b33dc2044317d32e96aee0dddda5ae144208e80b8480000211a038669c689078,
0xc30cd35ffa3e5f40d218c2ccfc42b14c9c31e4c4aa54ddd9dd002504673330402080212df3c6c88f95298,
0x254495f18a27ddc04a1e471be0a5105ccccf772a350441eb3002108201323b25e78c911f8,
0xab72d00180d0da7a00d015b7fcc0b06683e0f3faad675d9a879181404e80b0040084214212b4e64c0e178,
0x1212164e0b56c2815670b322ded695f23d16ba86412c680a0421000014253b6a40505078,
0xca28f306b99c85194cac225d960231e9a397181d50fb06fa84ca0596ac80410040151db24c4478b098,
0x441a7b4d9d07d0dba6ecfa518b52b42f5a2653e86a609615c14802000021523437adce9c058,
0x1dd05178344d9a122de0987856cdac43435a0596872f4040000421525c276a4486098,
0x12c82918da80d6a355050ae46ca0033764e9e5bb3fa0f2dc8941305a2c4880008021527c66ccd015218,
0xb42f135b33f612623c03f0b0e95cd3a69eaecb93d01022275218011042008701e333c58a0f139,
0xd51e8a9c504a268c1babae7d356a128223e518200040109109fbc5e9cc910d9,
0x11662380839d3cf3a6702424e90bb84d29b8268a0d0ae0000840109909fb762a930d099,
0x38d86b26450848f46bd99af4b63c814202a029821004000a0f9db668a4e90179,
0x26113497ef05b58c338709996de264a7d8d6ad7b242770806865401100200a11dbb45c88709099,
0x2d0057028413da0e19d15959896e63dca12842a519860004010a12df3b6cb0f14139,
0x1360ae96f4b62533aad4677422bd26499681a2f46401004000a8fdda64280c0d0d9,
0x2f6648d22f5f845dac6f4a6b998c0a8a908e41800084010a91dba6427c686099,
0x642b16101d26487fb079a9baaf58b570844180dc1801004010a92e13b52a111d0f9,
0x164eb266e5372d57dddcb9a6a88b002a0c5801080200a93df3a5680a90039,
0x457b7a5dbeaf26831478a74a42d5369a364860695000004210a93e5335495120039,
0x644264a8d0ef0cd3c3da3afc5442885828c100020084878dd6a63254a0607a,
0x4688fd3a34ce6a399a7af741a80851831ac008400084c86b94a74474a8709a,
0x3e4c6908e41ce1c303677163eaff4ec2620819c28c00840008508cedb305284f1117a,
0x12a004e3a0c9228b9f6755eb16018c182cc810040008509705b2f4a78d8609a,
0x3284aecec4c5fae6e4789415850aa62e10800000548cfdbb15c8ce941da,
0x6269e412c21cee7af57710a2460391ac10042000549705db2385490c07a,
0x739a052388acbba3951706647190f10a10040000549f05f2f5290b100fa,
0x27146ae86225e09f4edc4fc64e531bad5046c043dc400043008549f2a2af5494f0f03a,
0x25dcdc1a4601ed07b116cc54ad1a100020004284784f5bb45aa931b29b,
0xbe9717d31a6bc98958094f702004200802a4b84f592d56a118e19b,
0x6134146b832634d550aac800010840121f3864b55a7427090d17c]

set_option maxRecDepth 4096 in
private def certLLLLRRR : BTree :=
  .shard [0x1896723055174986470a04096a400401b0054ce20d08553dec8b5e7a86c3ea4911ea86ee8365e5a99c4e5d17c0d64207441c80084028a91db9e335,
0xff17d4a0ac8baa7d5b3a4040804757961e90d704e44ba190e5c6bd76b920a24ba87e26985f5fd4e2c481cc6eb101b046,
0x3fa24623cc25a63fbd3cf905908afb7b954ce92261c524c3c84136c151c5ee7f8830d48f09599126,
0x2eb20fb4a1d68a6e63528683211136aca6d1a5882669767198f5f30d69813488a5080002108063b85c6c486097,
0x74432f738b1584d4a0605807c8eb314168997042327814613c61a82748644c0a0039069f5fdaa8f539fafa00888c508638861000263f66c13a42d7,
0xda4d42523a841588ec43333a0cc5cacc9b4ca5c00495723425cd426799ebe3b7268105017e609041004284686ed60f037,
0x201ed4e5d9ae4b75778b787a43e190d1278f82d2411da1681a410e7e080aea426eb5320207,
0x1dea51d3623144e529f63759b086f437b532be36a4f3c64486067,
0x6b1a2a81d9a335284604dcbb40ee762251086a6380200002109eaf5890d17238,
0xccc52227a093c1d227c5b592c0954d2a0954304399fd64b95710448219d54042100003217aa467888f098,
0xddd8043681722e6b52b0811da8ee1e8ab8f2a2204c38384040800131fb45ca539c138,
0x62a0341aaeacd6d53e3825a9d58c2d0e1d59d63ca068142f58c04000840141db65a78c8f118,
0x38e2ae1e2a8431aca4f875653073dac315f1ebee54b630881851dc304000c4014233f5ea539e238,
0x22eed2c725a7248580ee08804fe63055d6f224bd94acdf27afae044420d833840200021425c25699191218,
0x48286b9321501c934b8b0d614120ddd195b572888840ea630020080215213d3e68b91218,
0x3ee40ea4507149a5256c4556c7b0d535b52543766488f048,
0x297e0acc9a35dbf186c6a7f29bba94322e8e7eb03d6b8530f9ba5d1c340456503002110401527bd56a0f0e118,
0xc9216e21fde20f024ef49156608ac38715b189d527ca8add1181a8,
0x67c4f22c4476225c782c4c558151ab59333b1aea2a90943421c000040108ef1bb23a6ca8c059,
0xfa8f67378b325994f2275fbc8c642b3f63de3f724410c587d814200800209721e36447cc87059,
0x4452951e2996c9919033734d1b8cb28d7a99d85a08326a62421008000991df37688901b139,
0x6b82621d88eb43e4351eb8357385544422635c20004000a10df3866a5111199,
0x112c19d1c01a0cbc40d435083cf5d43d2351154822c29c00080200a129fbb64c1495279,
0x6f60ed9b2ae8d95647250f50b8ee2b5cebe1191007055c00080014a12e3383c64709099,
0xda75898785db6e635f387c62926a993b8a2a6b050e10ee6140000c200a90ddb65068788039,
0x16971c22372a8c856b0a6ed0f1633acf696368530982b0aa400080010a92a3bd76b5115119,
0x1430acc72715682a343ac8f3aab2420b72e021000200a93d92d5064b8c059,
0x21a4809a56a5a013469ce5a83af5f1ea72644a90314c5861080000a93e3315698c13099,
0x138a1134d446349c705dae65a3054a0381ac100020084278dd6a6463460607a,
0x6c9032ca7210d848aabb06b90d9b203eb2a100020004b8cf5e2a4c6c89019a,
0xd108b739b41d4d08bda26eb038f2eb92e2a00802000507edda2d3c64b1417a,
0x7c724445e3d40a066cd5b15e8b44143483f04e000401005094f5db160a92930fa,
0x1aa6d7a587935065274f4e4bdacef7718118111702c00844100547ced926485078b0ba,
0x6353cb09395985dbbd6267708522508b08c0080200854950debb545450709a,
0x4f528e946516374c256aa0ce8991cb1400800108549ea4e96283c58805a,
0x29d4c20c85654d07f5a8ecec2804449a98c10040008549f1a0b65ea521e2fa,
0x8224ba9927b5952d6121860cee840840100025c884f17aa445480703b,
0x2585ce3a0bf31b8b1954a4cceab1004200002a3b64b50a0346090d17b,
0x368e594966b1b59bd72a2c28c204c0a6084010002a4f8cf5d335aa10921fb,
0xae61b102aacc65ab14c50840000021527ca8ae96ab485ca0d05c]

private def certLLLLR : BTree := .node (.node certLLLLRLL certLLLLRLR) (.node certLLLLRRL certLLLLRRR)

private def certLLLL : BTree := .node certLLLLL certLLLLR

set_option maxRecDepth 4096 in
private def certLLLRLLL : BTree :=
  .shard [0x20001b2600e1c0a85010c4594ce16b97b26cc6c2002470ca0b04091793265a95ef1b0cd2a0112de822412a5b13510058b9408e05116d9fa2fd62d80481552aae0442281462a3600827628374c3,
0x2f52910149dc82e325a8191d472224bf2074d90ccd35c298d35ea2a7ee29d5f9508984abc567cc0e146,
0x40b22eb368162ce41270b6f74a851d3f80066ee1e66202b1498bb85658123f538d076b94941c6,
0x2d6d68720e4f3c89944702e2e01badc46e716db0bc82d093488bb49d1f10ff6a8955dd559d27a46730481a30800042112549ef5d18056,
0xce5cbe65804a01656fd18e38a8100d88b57380b597cc53a591ea882c2bc18080a008023c2789cc91217,
0x22cd4a6dc20baeca01a6e77f3414db30ee62b592bc894f547b55f1cb9a799f55889020390608c0008026466ec11951d7,
0xfc0420f5aa6e12438521553380abbd9c3bc8486a8afacaf3d6b98445028110f60c400080284a76c4c86077,
0x843989029aaa5953c23150ce076f4b44ca00d9865e0138dab1f380888c6a4376a4f1c0e7,
0x5e13ee0dd90d0503383d25f1b3402c064e340246f42be439f8ee752c11808e706080011802a4f7464b94057,
0xaad25595507be56a7c223084006030319203300298f7a7add574402265f8b8401100010e02b507870c0b8,
0x34f06fc13b88f143c9dc8ba14bbb99d8ef623f1b4ccc3da570579fb94b9c289080a8b04022840121fb36088f9c2b8,
0x1301158d162c980148847e38a49522b8e16672b282645cc4000100421321a94e58488058,
0xcf931afb22568804c029768fc9fec94efcb55295def69ad48ce4770354409d0300011042141f3b64c0e92178,
0x11c32361a72cf0c08349599984cbcea832f02a313d2c667ebcb295517fca105c60e80a880110061423b76898f94058,
0x118c6f8b505a8944db265946fe683282aaf58b02e3241f5a002100401425c676e169a1b8,
0x5262d454f89710ac5ae52478723758e2cae7d10c1808d1a800108001521bb648500d058,
0xd84f5c54257389f1a9437a7f914ddf870a24f611d9ea9676ccc4d59811444383040900021525b65a78c0d098,
0xff9589950ca9d1184670688a530982551ce4dade9c3c63c6d408896113802010401527c24c84b940d8,
0x9bb3d9e5ec594463070a94caf35b9ba21414044f9c000840007ee19aa447cc91099,
0x26220ca4f4b6bdd3933d6d9c2c94ba5b1e79585808a073224000002108f0a03260a109f039,
0x8c80880f5dd5a8386b7ab7ccbf5705d63c112d22326240000021098f1b9e3238488079,
0x2df1a61b1c7cb5b49d5587e6723d62f05ad0cf2991e13c6ec931f189,
0xc55b4ffa80d102cdc807158d0a0023e2c6cabf57267a108222629c22080000a119db85484b8c079,
0x49f4bb422c144f31086c5be23ad906d2a68b04267076400080010a12a3bd76e1725199,
0x2c73ed9b1856c151840c4711874c7dd1326f5c605082b281820080410a8dd526406cc0a039,
0x2ad54bc63d74d3d563f047a4d7afc6711539aacfd991b1821884631021000012a9161bb6ca0c97239,
0x522a468f910dd2b222011d1dd9dba340a84207ca1c20000200a92ddb23a68a8b119,
0x2c93b461eee00cfad8800099e80bb5cc703739e34fea23c4441134629c81000010a93dd3352a0e8f199,
0xfb214f9be3a554d6e306ef425d4e22e6b298bfc2b438e123d85020180010a93e3415e90f171d9,
0x5bd431ac41c42d4ae65f25a904ca1b070a8100420004678a539d345490807a,
0x1dd919c8a9dfa14de592ec2864b41954bd0108001004b9105e2f5478c9629a,
0x42ba15ecb0741a79c48845fa62ac733aa864a0be72000400085084f5bad546ca0b11a,
0xe6a949e5f0bfae8aeae1619411032b00004010850951ddb25294a0f05a,
0x10540508af8f9ce5cee4dc9742282902464c000021085484f5db64a8880c0fa,
0x6605c1c7f067ad4cf76eab32940251188ac0000210854951e0bb5288a9411a,
0x31d55030c896315c5caf0ce0a8a88d18f0e10000008549ef57242c4c8090fa,
0x212c412953251164109947d3ae362c0b0858e3518c410822000549f298af546488a0fa,
0xc46678809bb0a753108d849cb9a20040108026477cc98213e7090f03b,
0x27363e1193d4beae6a1a0c022f0d7080000802a4686ed6a14068c0d0fb,
0x25c62c2666a75a4bc14713880d423080010002a4f94dd6aa3c70c0d17b]

set_option maxRecDepth 4096 in
private def certLLLRLLR : BTree :=
  .shard [0x4fd27ddde2ad126ec9ec93ebe33aab7e98832d42512f98ea6df861fcb4a142003442974c2a608133ab48356be9ea6539a14edd0800d810230824209719e0e175,
0x470421941ed896680068c2309b9438ddc50ccae42ec5a8ca44464a41ef99d1369084cc39d966eb477e6607790114720e30880010477cf1bae096,
0xf982fc444d24aecc9a12e54e625d528fbe4456ccce48ac195900ef77dec2812869748a8d466b8f88026,
0x286eef7b915d95e689c1b7829e3426402cd13e0ca83b18232fc638a3e66a15cebc81444b81602481080214060a119d1b7,
0x1769cb745cb8964e1c595f13d20406b0819b1417f108e4435396a8c731ab581a6401f380840208025c478c97a93d7,
0x10518fcd95239126c69016e0794795326b8c55dc152842345c68c067,
0x87977acd92008ef93ea364588a9d25392fb1c2e46e76a54ebfa28f6b0860d481d086480200042a3b6484a0e037,
0x6ea37b006c01e3709adccee68f0a5858db22b860f2b59d7601fd57eab4ee5de8b771f36c019450ec89000212082a4a8afdda02f7,
0x14faa600b90954b5057a5edb0d21f2b69739ad842f62d5e779741202917d0b846000000f99ae5058789098,
0x2198f6c3b28e4117e3a55424d7de56012647c58833fe74e2ec7725018868ab8021000031de2e447cc111f8,
0x239e58559fca9463ad17007a87da0ea320dda7f99ecb672c5ea57b5cdaa2048830d5338420008432e33c66a931f098,
0x66d0ac0e1430155c38763646de4a04f73d0aa7683b4318fad9db21240af9c802000411323c27abd1151d8,
0x54f26580195289a56f5c3b9aa65178f633553b73b2951eef0302216843840000403421b2569d092118,
0x86880841625df1ab98840c11e840b57b28e0ab55e82cb307062802000401425b23244607058,
0x56d0c41d3a5ea8a84080a5214b63c94f4766ac54f044a306b0384200000151fa946809090d8,
0xa5671930d9651ff305880b46aad06ab295b20166606a802000401523bd3c70b111f8,
0x84477eaeb9d1d21d25f8e0121281a4214293e8695cc691ac2c6742800100021525c68284d98058,
0x36f4654cb87eea614c6cf9525e1975642bf552a9e5b339d32ed597d088a105503840008801527c984e8b14078,
0x63823287d83568554d2528be835a9de7750083214a7c98810840008b01e375298e9b199,
0x434cf82dc637c4df0c9432c41e1d0dd3d8ba3f664714a0054c18000802109705e334c84d94159,
0x5db8d14ea9b20f3d46699ae691756fad605f3a210b18614192008020099198ae589d0191d9,
0xe175fba171ba22ea6151ed9dc653aef9762d89310a908cc1802084010a105f3b6888b90079,
0x6fca9d7c41d62344c5729bb37a1b4ee5357af4e3a5008913cc1c20100010a11df3b70b878c039,
0x1cc5f4404b3b40a9ca8e7cca12e1366684f91189,
0x1a43620c392187299fcd825fda50edc2148a814d5820080200a9099aa4e34488079,
0x1620dd76d73471de900b74cc1988907c4c595e5b568c06207ea182000c200a91e13b4c7078c039,
0x35e96330a5922c862c033ce9a53c8c0a094ee9c20000200a92e32b4674a90059,
0x392316a1a5e0674090eb2dd3038f12ad516b6019318b3d8d40008c000a93e1315ea9320119,
0x56616a49862650d489b4b85c53dd34759c43a8222e22020080200a93e53d6ab9213219,
0x3248ba8cdf16cf28a826c0d91f40a000401004b7cf1b2b4464c0909a,
0xab0d7a58ebe8f53d4caa67746984411a034200421004c8d0de37548cc9219a,
0x5016939148e814bc834acda474d2581b88800042008508d0deb45c9ce9509a,
0x9d3032579203171556d1bbeace82888509c18e10800000509719a2a4c648090fa,
0xe12666bf81722b5e3aa5755b48a83190cb1a30800804108548ef9bae4c6480c07a,
0x8009f7915c7379e87276d1123010a0ae00040008549709ebb6ca108709a,
0x1206ab23448b398620c9954266a86632751ebc800040108549f1592d5698b9405a,
0x4fc990bace2e0ca29c4e17e910802000023c27af192d427cd141fb,
0x925a30faeec09122cd50b50b008420000284b64b55a33c64a9019b,
0x1684b4332982f2b19aa8d80f26b02004210002a4f7ce95a1385c90d19b,
0xd6afa87c4c5a84a9595180421000014254776e16aa4a8878509c]

set_option maxRecDepth 4096 in
private def certLLLRLRL : BTree :=
  .shard [0xd661c480cdebab093eeca25ac238e01e3d4961c7d294736121506be0072845780e37220081cd7200950b2f1dc604471001f94fe47f07b2bdc9ee1527b6084,
0x36854de1e86bc29a43dcd7e55cc344cb265f0449bc5ce0ba981312c210b08881012da12708e1604368b95890c6,
0x717abc9cc2f09097bf02a9c16bd28d1bf0cda23f48272b0db8517137366c19f555c3764a02087f588018081085096cd70d196,
0x1e5ae2a3d6ebe18145ae4fe700024c4b829cbcc9879bde72f89e16b20848cd107088200001f3c6e6cc12037,
0xdb7083851079222a78f6fb025d3452758a2c6ed4e097545c3ca41f52af4b98c53b08460f167090010402443568cc92137,
0x1040ef2c25569b83600327b214104e01cc414a133ac1d52f775e3d39f5eaf728f17ce838669d115107,
0x1ff8cd1912c585a4ac8cdc10ee18bb838f345d787e3958c08b0440632f81f42ae6697caccbb348b440d4b900062180284b84c9623297,
0x73768cbeac07c9f540092404447804f2408c66a68236308b97bcdef0bca222aae3e3439e563aa0211c816080070042a475688c05097,
0x341546ad0451a0d380e05722b9c68a3470606c80a7eae65567e9862600ce2b080000046a4f8ce99a5097,
0x7321ebd43cd09125cbba57cc256b614e907cd7e3d56c28888856b0b84200080119e374c7c888058,
0x810246e500228274a5e58172383876863a567667a8280460f538001080012de335a8890d118,
0x4a0dec8b6c1dfcd04c54fde639b8aad32d556208cb04dc0a002100401323436ec4e9a198,
0x15a0d6c4fb80bb5154d46ce69e1680a67420bb5ca5108068,
0x107286074a09e22402b53604cd9daaa9c4289c870de42042000021423c276a8c110b8,
0xfe667080f148859694e0e900245aa8c5195a7dfd5da9acd662d942808c18b00200844151daa4c84a08078,
0x4bdc370ca72944b2df5a3515ae218c3766178b40ab9c375233d76c5207088,
0x1d9c168817250581502f2169575174725cd264a206e1c000108401525c2529919d318,
0xc083a72d3d9f53524d62671daab040d68f78ba1d373530d5c082260533042100801527c654a0f171b8,
0x26d8e85436fff06a875894313c8e6efd1d42c01427505c0008022086f9a295078d97099,
0x820198c7ed02f7ab8e985bd0069109c2f2e34486089,
0x17fdd682ae8d2b0352b6689846222df3f1394e79dff588405204ea1c000042019909e3764b4d08079,
0x55b93381692806bcc422674e6d0fddd0108ca8aa1820080010a0f99273c6488b119,
0x23762221cb99aa73e3041c7aeadf5fa56c59a3777262a5009421820044200a11a1bd6ec57231d9,
0xcd86911ebc6fa37c8e2cebdc9943933af651da500602b151c01004004a12df345c58885099,
0x78792600a90a46673ad1cb563ebcc470140d88e41c01000010a8fdba33c6488e099,
0xac135ab45d6b920187caa219567d4a67a2b970291096e60d025004000a91a1a73a70a940f9,
0x4f3974c5eb5c30a08ac879a349dc3bb9d86050847521861000200a92e12a447ce180b9,
0xb2773d85c533cd8c65b3dcce69df9d664d010a942a81820080010a93df36325c88a119,
0x31e54b08532293e41e99dcc296bd02289101a9801080010a93e5314868a0d179,
0xa026622b0dfba6a736a437a8a902a19bc0e008400004784f5a28447ca8f09a,
0x1a639801ef634fdc34ce830c40d4b02e008400004c84f5bb44c7ce150fa,
0x3db0e701d84e26e1abd63ee428a14843a8c00802100508cc57a73a6868709a,
0x30cb8c440ca727d2d096f9db85c98c9106a,
0x7d732d944308770d346e94153103f54e00042000548cf5bad427ce1405a,
0x186926a9170bf08e025f65836d5a05969105670008001085497057a6486450709a,
0x630a8258e483b37b94ba029a0591e9d000042008549f05baa4c5050507a,
0x16c052e81105019f82b011f162f4359f749115c889ce8c00043008549f2a0ba6acc50507a,
0x1156ca28b7b0ba292f2434813bd820840008028477cdd726365480c03b,
0x1eef2308c51b0ac6aca3224e1bf11000010802a4b7cb95a6465068911b,
0x35b8d6c040757b35ab64446c110bc444004210002a4f9515ba94a6058609b]

set_option maxRecDepth 4096 in
private def certLLLRLRR : BTree :=
  .shard [0x1c7016ad200d2b7293580082a41046cc349515eddf704a4960a7104710363df530058973971acaf7f2768da86fcd6f5833b62338c8908d89c01120430a8f9da02d5,
0x668330eeb7c5b588fa319731a1665f1cd643e9c664c625970bd1be47562438f2cca60c9d7a9d120e3fb84690ac2c30000118cb8d01e0b056,
0x16d4ba69711e8503ef903dca125ef13779068d4078837a1ee4b8e36ad029cac84551f229553d486f8f19086,
0x22d90666f5c978ca70644c78fc1ea43083043d01ab835e7488a52ce68acab074b201d03488020080233d78cd6a73d7,
0x12d26d61749562fdc0543041ed048d3f341ee4a8ad69a701e8b409f39a0c1cd3c7b9a99ae4dd808481d44700408090263c66a511d2b7,
0x25f50f80bb071076b12b48946c86e92f382332dddb51ba0e3033e74573b2b6b0a202f72608021400284676b5094057,
0x81e42682be1363780ba4d680e640907ea7cd6e6553451b1024e80cc8722a0aa424e74e14067,
0x160092c22fa73d3f63809939fc003c50c6dd0600916c2d8b49b40aacc8c1dcb56ea4b84ed924287,
0x397272d122e4285c961c2e6aea946878e72d767c9a42024546380200002105e375c88f85098,
0xb56c426fe834209e029034956879c9abbf2851207c230020004211e13d78c8a0f138,
0x15326ea3ddb7546f6d876a18a50ba4073786b8477454afe77095824a425e2388010800131f304e70505078,
0x2c14310bde004a4c4bca6e03020068f4a8c6ad9e164f630aa2162cbe0c04010040941db05288c11058,
0x198e311da599caf188e80d7c0a97bf2ee877763ab2060284a8320010840142338629cf0d098,
0x6541b6cdc8c546e8b12dbad30c9cf4c6c511425be76d96250a8,
0x94f28a22eed9f789064b9ae8f3b2a042286aa3040008021521324e6488b118,
0xc08d661173039bc89db320bc399e6e7e12384b78721c22af5ba340a21e3540003084015253b548088a078,
0x46655d520a6ef93789e8c0e0799a068cb2af1bdcaf42823078730021000a1527b76480689078,
0x5e5aef596ecb149e24c842333123005d82e1527ca82c54222e8,
0x9ec0c6a045a4c109847a259326676bd63c2041146615c010800008ec96ac5078d95199,
0x22fa0e22972cc8339a60b0f69bc13d8094f6f5dca0e3c1190d0b409c00094000971a23d788c488079,
0x5ad73c0bbca6924d6ee2faa56f51af753c620418b221821080000991de325e9cc911d9,
0x40b5efc787191499cc6f559d31cd02a402b2a1c20000200a10deb75ab1318159,
0xb239264d860850df487b540a931a9f515d666e8e0a2071a1840084200a129db8526898a119,
0x3c03adcf471b326c32d16f5cab06ef0131442cc1c00080200a12e32f5474a87099,
0x78625d8a4d9e0f906db09219072879caee473811500a7429803000210a90dbaa4c6ca94119,
0xb6521d8f8d6bc60c6039df2050b79c64dd963d0a2282b8a58010a4000a92a2bb64a5288059,
0x107dadeb5540006358bf4b770e3c814610a1c9800084200a93d5264864890179,
0x4c78ca028b23d42c5625bd7d6348a5042467a1801084000a93e2be746068b099,
0xc4c78f9943475d7cabcf9bea7b210c0509f10c108000083e70c97a73c6488709a,
0x8ad97724ac43afab7ad8abd8c20a02350854108020004b8b11e36669511b11a,
0x89f35c3418178534f5b16b942430e11a50800842000507ae172b4e7470b11a,
0x1b75461ca04a706ae6c968a82c1b191eb28100420005094ed9304a6880703a,
0x44c4618e1f5983f88dc71d19d934d52ac961038850000401085476d98a8324478805a,
0x113e1621f1a01a99d7e54d6b17040c1834aa00802000549505fbb5ca509a31a,
0x10e36fcca6d5cbeb13f8086c61938c0a00840000549719eb1549919d21a,
0x6a24b28a6a22acacf5addd128440503a88c10802000549f19eb666b52a021a,
0xa828a9bb7388ec20ac7137f030040100025c680f1b2d5684a0b05b,
0x63ab612e9df53a32c55184840b4200400084284b8b09db65ab129a19b,
0xbaa39ca67c7e3a882551b4d05982080000842a4f8ce9ab33a4c80505b,
0x56619d1832ac3546897a0840100001527ca7ae9aaf404048705c]

private def certLLLRL : BTree := .node (.node certLLLRLLL certLLLRLLR) (.node certLLLRLRL certLLLRLRR)

set_option maxRecDepth 4096 in
private def certLLLRRLL : BTree :=
  .shard [0x3fac27afdd0a5c56618421485a088a1c112996001e0002c0161c10eda703025b097b4f08c0761f1115a7c30c5b397ecf24d295c80da07c321f2f524,
0x83003456960d436dca08eb261354aa5a92c840e217ae69fc08ad31502849880f82aa939c45c12f4b56733f62009567cc22c401003f687cc97156,
0x8019002406605e19701d868c00200180005a03621b198c8c6634a1a59868c363851c25084f5dad546,
0x3285bbf0f070c0055a27006530aeecc8aad2467ad34106df57341acd1c85196302e15cd2cb3803c0f84f5cbe74c86c21a1d63400c44100549f299ae536,
0x1ca271e007801c548f1f118492dcaa07c1ee378c6ce979345913ef1d81bb96a0a20af95608020004a43d7878d97137,
0x31a656138848301383ccc856aec27deced8e8b8e29cab5611d26a19419fa8818020080264784c97a9397,
0xb0ccbd5a896291da4bd8a88ab526e3be86a26d649eb4598a6755518cd6aee80c441988610401080284b769908a097,
0xd9023128fc786fab9401741d6298d070b2e51b89f96ff885aa4676c4f08027,
0x2be8b0e318966b66145620b7b8100a4ead7b0cd947c99ccdc7b3419641bdcf57e0af2888211ea96180200052a4f7cd988a117,
0x2eb68a013940aabf6e0a2580300140f8bb7b2f54a45cf5d2065a08be4480011800111f38667cb08038,
0x498a316126245c2ae4b45020cfc48dee42980b0a32d4c4afc65cf1b1d99029a207c1c8000088a1221b360a111d1f8,
0x1d70c690330dd0c3cf467d110e405e52c87e7819a8940debee88479824a884d4b8c20000013232c4e9090d0f8,
0x79e68839199ea2689dc1f948cd19cb563499a6926ab97dd9b53f46a82a1406a2390200880141fbb5858a0d178,
0xaf579916384bc4ed3d133d86c26d528ac76ace2dacb18641216284800100021423be6474c0f0b8,
0x22298e20a8492c874c8511062396d1e174a84a98999611b8f58c806000401519ae447cc941d8,
0x136418c69552ec7ee2a033f99660e8ccbd1ab67420289b130020084015232b4e74a94058,
0x30cb2c0eeadd76a2266d8ccd10401cb685541860a24454dd6260cb894df416eed0c413817959002008c43525be5cad323398,
0xb295dba65640924a45339713a60d568940e6b57ccd272ec7d28180610b000308021527c27ad97a2298,
0x9055bb0075b40325030e2171a392d1001aeb50dfb74d2144044eb182100001184f1ba63a6ca0b0d9,
0xef22f7153a3aa332b574388f21a738aea9dbd2dd9008521af8180008422090f9c273c70b0b0b9,
0x105745ab4e86e0f727bdaab9cae0b66b9c7910814462980100021098f9e2e4e6488c0f9,
0x553c494b92c2968b12255136381fa5ebb568a86203109820084400a0e19aa447c90d199,
0x4889d645ead2887cb8b03b63ce87b4a5085143285820084000a11a0bb5ca4b941d9,
0x392de1e1b086528a0d489f2e6a6cbb3642802474a1c01014000a12ddad5888a05079,
0x2112d0b5c640b405537450c44e45d85dd50d9aab4b19061634e1401080001a8f95a7487888b099,
0x16462862aae055eb02525ec28a34eeae6ccd85050047521c00004010a919fb762b921d179,
0x2661076838c3c0b4034013414e00e15c3dd73ea77642401507d1821804000a92df3b5288e95259,
0x106a27a2f993947bc51c88202706f356ecd5105140cd5801004200a93deb666b4f10079,
0x11656e20269d7a2c872d2f7a0b2ceaae457d588c43610e7c1001080600a93e4c274cd2141d9,
0x5de8e343a814a9d7a9b9e7120605611a10c100400084688fdc334e84f111da,
0x1cc54b1a37abfa2a6a8880168c000401084c7ec98294e78e0e13a,
0x26320226318c05086f5db65874d141ea,
0x3909b51d7aea6b7a44540014314c000420085096f592d5678a8b09a,
0x200eff69532f1e07fa56bf52eba520325843a72000001085486f9dae528878909a,
0x5fcc811b4a4964b0d40edcd67718a28403710c000421005496f592f384470c0fa,
0x134f7150415f03ab6a55969a9a181097c42a00040100549ef9d35406478a11a,
0x1c1c3e4188916c75023ace6f597440a1084b1ac00800108549f29ead565498c0da,
0x10582d5469b86b712a38988d07a020002108028437cd17272c3448709b,
0x25d2339386e4e635a14ae441a51d2000210802a4a82edab25084b8807b,
0x384672149c7598d9546d00c27943000010042a4f94f5bb15ca110709b]

set_option maxRecDepth 4096 in
private def certLLLRRLR : BTree :=
  .shard [0xd9838c1de375b76173ebb74dd4c05af4d92269baaa48c9b2371a1be45c98835ca15e2022781d17dbd153913f5ed4c40900bf1014005210a0f5dad2d5,
0x21c48dc51c320b1822d32e10a326141c91826449ebc412f370f18d56562b0998abbb157016d3cf0a712eb117c4bf31334f1b282885aa0e30044020c87cccf8f096,
0x26fe56980e1dbc42719e8543241a86e4c22ac9557c4aca51489559fce7a020547ebd41e1a6,
0x151f61f0c172ec232c201c3f6dcf79b9cd915d2508a58e7e2385cad39a1a7,
0x8f91c75c988a263521324a4eb85afa099d4465c5f725e9478ede4150f70d7f0cec333ad6a94048ca0708020001662e485c709097,
0xea924e670b71dfd70b27b042b0e593295055e1cd5b58d7468110a198a60880108028436eb9321117,
0x11ad83616fc62492396537f4f4a54c36a82b92d4e1773986b7ceb966a8c689010b117000201802a3e6ec901b1b7,
0x1f470f85eab328b2435b245bcbcd92be514a384927022a3894443d65785d0b811290f857084000082a4b7ac8d0c0f7,
0x80835217b317191f286d5a70b06d3ce401651ed09485f9817eaa66fcaf006148a98b800018020fde335478c93218,
0x1c7cf2e14a4541db25293059f903e4a245941ee9765dd38a669790886d71749020004011e0af508878c0b8,
0x4aa1b05fdb9c9e6a9f07d640b1f9b0e21102a10e18fba675a4e888084f8ab00200840531a2f528c90f138,
0x12b46c657cb76244435f87b3a6830f08c310a398a7a6ad776ad1820a10c1eb0c200040141baa4460487098,
0x11101d687f3a0c27a29caba5c205ea6c6d9185821fd01e343f59637d6d5a04a204bd3042510001421be60ad199318,
0xace2a524f03bc2c09ad39f057722d04c10ea8d3074b772974414247393042010021425b864bc70c038,
0x9b4927d5ec9be6f327ed3629bf958c2b2637dc0bb25d1a213050794804008401520af4680b0f058,
0x4c88a58e6e08a09f9e8efe34a74e797ff523be76c5319108,
0xf1e9a63a35deae61763a7b4af5913771011408363840008001527b25668a0d138,
0x177677b6289880dd5346917879a0c13a65e4c200acfdd9fced22408a80e943802000061527ca74bd2900f8,
0xe90921a80da1d5743351a56d3410279c20010840008d01c2d569d21a2b9,
0x177003520791ab34fc23275dd51884229118010002109715e2a4c64c11179,
0x5b20d81e425565f59c2af6654b7b5aa518d95b0304b30cc1030084000991a1b75a99087059,
0x43b12503150ea0fa56394ae7d66a4321a098f6020080010a109eb76298d90199,
0x2655ec3266525ad549e41c2567c160e255eefdf08cab9a140d41181820000211a11e1325eb139d359,
0x2097789f98f2d774a68705f5853cf4b8e72875080a2b581c20080004a12e13d7074d16199,
0x3f64e3278b43dc2c795858b37a325402a36e81821004000a909eaa4674e161f9,
0xd66060bd055e25316960f04a2ae73f3ba0af548c30207055800080290a929ebb64b4a90199,
0x3a51d2e293148679b3c9abcd99dda3484a5022605801004200a92e33666950100b9,
0x13003a03dc5a249e627b803dc3672dd5a3c819410b215c00000210a93e13a66a5214139,
0x3453c13a61e004bd18480ed95ae55d73070140c2b511c21000000a93e5455274588059,
0xcc16863e126bd53ccb174cec4158415842e000400084b8501e325268a940fa,
0x69c3df1cc46b6b535e78086c0943828c100420004c8f05f3c64aca9211a,
0x3561577ab8e977c676402a842620c10002100508ef9bad4c4060507a,
0xbee144cb70263ab7be4c5fa454c2802888c10800008509719eb668b55a13da,
0x1b021cd0f051945bd53aa3dee2e357454044422e2c00800108548f09eb25aacf9519a,
0x33c0c8c4716335eadcd7408808a8b10c008420005497199aa487ca0d13a,
0x1ea606f1f0289d1b103d5d7be1602a44890b52e00042000549f198a8324c70c0fa,
0x4a6e0ec68da79cbe7f192c68214342320802100025c178d97a94a78d9809b,
0x2c21942d9066ee4caeee8342681a132208000084284b82d949a2a5050807b,
0x4de41588eb46f28cca85350bfab0080210002a4f84f56ab4c8501017b,
0xb351ce03231c71a353588802000021525c584bd4a64674e140dc]

set_option maxRecDepth 4096 in
private def certLLLRRRL : BTree :=
  .shard [0x319ac62589671382eb8a22e26078c594e3ab7648c0be0e666674c119191e02d072891fa53efee0e331822fc38c84d1697065,
0xb82d706c97e075233e07da69c0cc71dc3189acd4442503b42c02f733638ae54ed2b3b528c4243403103677368e9d584823e5cc0108a308447ee19a23f6,
0x45c5344ad95dc30e92009d176a1cb22ea9a656eaef187c9044eabb40e533d015d2a20e13940f5c4533b352dd33005053eae32000102544670a0e0b6,
0x206ca398ecbe3c336c440a39d0645e8bd6540e180bb2239893045860acd44ca13203c6e68c0d0e7,
0x274bb0d422e150f189f9b952f08820f9821690c4469c094590676cab3fa5bc6cad29f087,
0x2b4c8aa6045a97d08fcd1726ad7b71f5ded2375406d88f0eb5b566e9090a0fa0608821000283e76b8e97117,
0x9283dfe24049b1508e617b08275b740090123a763668d28e9973d7e8110884297000010812a324e7888c0b7,
0x4707ad4604b8a2c6257b29c2b055d1a9028e2c6e474c1d9c2d3585d29dc0b420ccab004400042a4784a9394137,
0x383a660cf85173604b4e07982bc2d671339385fb76d42727197aabdd9da6c131b8d86d747d9c5fc16960c481c8c7024800802a4f9515419237,
0x37b56a50805b6c24e3864096eb14b88c47619d0b0ff34067656acce145023422b0420080091a2384e90c911d8,
0xe9a86dd64fab2739d70b2e3063b808699b29a57530ca00ead40401080012e13c5a98d95218,
0xcf296988905a4bd854a2a08358be09bd32fdd5fcdac2ae6c234280e80b800100441323bd78acb13058,
0x132c685735acb868ae140258221ab858927741e8565d988af681a3102ae5032021080014213b6498c91198,
0x10528d19d48ecac9089b48a21e29e77b79eccc773ecdd29198510312d038220080014254176c8d0f0b8,
0x3bb61a2dbe7c11fd126c086168212d386bc63d9caaa8402841ab00200812151eb7629920a098,
0x1a5501a4bdcb19e121808fda7fc60844416714f14633b893d7ea5d99828c406a438c8000021523af5270c0f158,
0x2379fab37d57aa9c50044507ed070dd0eb2798f989c12d525c584d9491068,
0x54c2bbc9582291de94984fe436af55982a65d9cb33150651216e1c840000021527c674dd0192b8,
0x15382bccc8b10661414c16f1eb4715629a04462b982000420088f5e373658890059,
0x7e305a544827438378b486dc552d00f2a600108001096f16aa444868c079,
0x162306062c4a656e22860b0b559dbdcd3565404223c21800084202990deb2569d209099,
0x258cdbb5fccc754f692b5ea2c5f3154636afdc428442ac45c01000200a0fddb05488c93139,
0x86134945be04a46084580012878d71a774c8112a23285861004000a11ddb82638508039,
0x1846300fb9824339e5738f56bcaa140122035800004210a12e0b26098d980b9,
0xfdb6388aee400c4a348191ebcead5c8c0088afc9c00080200a905ba94c6c588059,
0xdf40d4c8185cce151f3ba6c1c2f09a59f5663c1134240d89c00084001a91df2f4474e121f9,
0x5d803e8f3a0825531d49199ad0bb2e761088407d5801084000a92e13b6c8488c0d9,
0x19ce15f1a3701a516116f740502dd1e28ea5afd1cb5e8500d02473a420040200a93e0b35ca5315079,
0x50f8fe8d4c88d367800943e2754e2fdc9bba0f110650b889821004400a93e53a566498c059,
0x2aec20466d738231636500cf2aab4c2cf716d108b18870010401084884e17aa4e5888709a,
0x2fcf985f14e523305ad5742e9716e0301784a8108400004c8cdda213c4470709a,
0x5a8536345d19f3359eacf9ad8480a20294c10000108508cfd82a4e78c9013a,
0x1422471e6766bc3af10a22a11510c10000108509709db45a64b0709a,
0xf068be1ab1fe550cda02e7ac285264467ce00802000548d05fb7527cd1521a,
0x2b1a5dc2ad765b6f9d8b04ca3c381d9574b504b1859f4600880008549705f3b646090b09a,
0x423ddf6c4614bb3d59b0244c1722c10840000549f09b334a8898803a,
0x12b292e0021b415ccec2eed5c734e1221108e0c10042000549f2a2ba6acc78609a,
0x23bc6fc908b5f433636607e0400021004284a86ed929345480c0fb,
0x141b1af342106f71b732e38914e61000000842a4b8ced6a1385068b05b,
0x28f0946c29ad951151f3a8842000001323c168b95a24064a931dc]

set_option maxRecDepth 4096 in
private def certLLLRRRR : BTree :=
  .shard [0x153bef44fafe7719be5dcaa45373f90ec74a08a06c0ace3644580c5b1a8780a5c8b92f9d8a43d854c4569846836a93d720325,
0x4df947466e0d6a23deb48d129aab99f2ee6081a19d52e4dd845734d15f4c2827c4c84dd60d126,
0x70e41149ca79cd44daa4b94b49a9638a34e96f12da09485633d944ce99260c6b1565c9f9a14e96010c6a810102018549715b23096,
0x2e2034617120b0094af8cee64e0522f8cb4475b61c0de6ae2767ccdc89802e6a70002800423bd78c8809057,
0x3f604a03b318f42996ec5ba23f6bdc7a05be2a53b74494688b301cd068507657b1704bdad0848813170100108826427add01b177,
0x2e54f2ae2423c4219e243382001f4e5d8fcd1bf2b0cb987b4ae5442288fa870080008428476ec8f11097,
0x5b58d32754f40046dcc23021a80e7f249e621e92490eac383e3a84d565c1a6d6f6a0288b017008430042a427edcf9a317,
0x46618f28085ea126dfb323575dac484c23bc029b11dc5715e3b683965599763ab4c3ba11222d416080a20042a4f5c7078b037,
0x6ce6ba425a6c61084454918e0086b4e6a8d1675dc297acc9c31008916384010001109fbc6ea531d2b8,
0xbf1df4bdc3e92d89a90d203a44a89caa970acedd377440a140e54300030840121e2d568cb13058,
0x368a5baf8d159a8d8fd29300880d774658caa9ee6a9844645ec2040008c01321325e9d019118,
0x3810e648a53008a7c6be2ec8b3b0048326e34480200040141eb764b0d11178,
0x65c2f5630e61b155938832f369531481cb99abbca8ca9cc01643e2a8000404214234176d1092218,
0x74f14643f2af38443709e90a133664b598383ba3b3a77284a044cab002108041425c270a511b098,
0x196a7609cb21786a118a9043ea9ff88423bc1286a3f46d0b35671425054f838021100015213f66a541a118,
0x563848cae6d9332995dc59cee844fc758337572f883fb140c2158b3840008041525ab3e5070a0b8,
0x7ae335a6e89a573219543826a95254cec52f57999439aa841416b13804108001527be64849100f8,
0x2c112786f9c782307854c82c69cc5e19da288622b205c000040107af1baa4c74a87099,
0x2ffd2924853288d5656b578c8b54406e9138394200000108ef9e37447cc91199,
0xfe72aabffe21ea609579b56a933f4cba2c816880f066000080210972213d78ace8e179,
0x9463cd327842cb4e97deb1e37060a094314c1c20080000991e12f529ce0e139,
0x2054f2d06b03948332224550d21ee09d0c6e6dd1c662192074a5821000030a1161bb6c8880c0f9,
0x7b0783110d7daed926bb5e6a6ef856cfda54040504c5821080000a12a2bb2634507099,
0xca335f2dd828e2aa404004dc5efa2b4f5ad6e41932063415001104010a12e33b707888c0f9,
0x9c20e38894c2aa8843dcd1d8d35c1dad9e5088c0a545c01000010a90df2d508cb0c0b9,
0x64c3d88f846a6920783206a4167b53bba86eec4242132e81801104010a92d91f3454907099,
0x13fd1709c55fd15cea1f335cd9c411850a27c5c21000000a93db21406088b0d9,
0x5f1a438e391fa545c5f9ca66b3616268561a27206401000010a93e3375284f1c179,
0x8dbad4e6df1d1737359994a85091884e00042000427ee15274474e1519a,
0xe7471197d8bb85dce1745cf50a22a11828e000001084b8d11e2b345490b03a,
0x217a4dce901dd154a8d3332b04170fca000420005082edb316088b9007a,
0x70733a6713a1b927ad5303210c87c56810042000509505db05478c951fa,
0x48d30a85854c1ea675cec7f44120610262c10800100547edd8a63a7068b0da,
0x24ee2905744880cd0d6c9514f22e6b552046709306880840008549515db55490e9015a,
0xdb0619ac924a92924e5ce9d7d4b405c21c0332a00080108549ec97a6405480705a,
0x114d83d086e13ac6eb2054aeca4319c27caa00042000549f25f3a4864a0f15a,
0x96d06876205eb92d63865058e4640002008426427ad16a7445470b09b,
0x178ccdef155aa1f45eac63ad88488194000010842a427eed6a8446470b09b,
0x6086b64b4b9ab486447011614080200042a4f8d05b2f4268a0d11b]

private def certLLLRR : BTree := .node (.node certLLLRRLL certLLLRRLR) (.node certLLLRRRL certLLLRRRR)

private def certLLLR : BTree := .node certLLLRL certLLLRR

private def certLLL : BTree := .node certLLLL certLLLR

set_option maxRecDepth 4096 in
private def certLLRLLLL : BTree :=
  .shard [0x3401a0030018dc0d306981f41700b8091004c026001800c00100086e269934c8fa4b825c1488826413236034a1a507b05bc2de24001280941b31a88d443de2e5172920c0a205101000600000000c406002d016811208703481a4544e2,
0x116a086028a1c8bfa66237fd3cc8a86c0b6c9848bfb662b7f93ce8a96c036cd84abb06d7243c6cb911c6,
0x4002360db07005802c4f627a2cd166c14a0a4d3469a45522a82b415a28c5462a1850c3d05e827c03e0421a10c3a21d170fdde64e6a0dfa869190b1432a4108640950765078b116,
0x29e9fbd24a4abab8880aa7b7efc92d2acae32021f01eb0c9964c1cd4e683a61d3ac89f1d7fa9d059566e20503352c11002809549ee8a90196,
0xb10a6896f026daa863a6d5926911917861a9c2cd60c1133842d8ca76f5d8c68f2a6208817a60102088423c270acf8d137,
0x926a0208ecb6b03683493e84cb78d36c1234e9a51d1996ae08ecd9d252440f856080010142646609d0910f7,
0x19d096f50e22413368b722c21be0032931c39fc13d0e6e98a1f997fab1766528e284784dd9304c7,
0x29927e8f0688c96c8deb7c7bfa454040f918e925c5c943cc860222c3191e3c3a35f1685ba50421d2a618c400042a436ea0f160f7,
0x801173dd44cfa5be380c0bc87178c986268e82d6ae43817e7417bd29d3b650a88d05608c00080aa4f6e90b07037,
0x25be01d990c3804de2ea05a93793c4d7172f9f28b09cc8cd73bd8a123099ab0820084010df3c529cf100f8,
0x2bbd06712298b862dc28f211391ff55971588a20cec9202f3e99946c5cea18c057ca304011048121f3c666c990038,
0x938412a23443b2ffa9048f2f310960a833a5de6e1366a942210a9830820080213213f589d115178,
0x1d4847871a2933e74f2eb0c59a8f75ad26768626af948988584300210003141f3b525c909078,
0x74429b4970ca899c21f77ac12659a6926d9a12b975dc6ec5c7d28a00441930c0100021423b75cb1118238,
0x6bab76a6ccf2f84c99566c90c68e7c7a1765ebee0f476420a285d03000008c21425c668b8e9b098,
0x4ac238832017e24c2344dd38561a7814a0f33ec8470ecef1ea2d43532b3114b644c2a804009021521bb3c64a0f118,
0x9d1b401e227316584dc1eceb1f53b85be1b31106d641958703f0dc80cd526777970698257ad48c0018003525b6486880a0f8,
0x3469403bd9c0afbe305bd9d55aef21713a80c4de3aa61d9ac4012a682b040308001527c16688988058,
0x9c551c1221dbc6fe2bc23e84ce0bd066b3aee851868414b98200802027ecd828447498d119,
0x2642266188ac17919dc71a639a43130ce9d713aae1c6b9f6247a344134f460c220004118f09e2f5488d90199,
0xa1425b3571f7a8d784da924a7708dffadc88850865c1c0000420098dd8294874d96059,
0x4c6446d1b67be2a135005716d439662c52994372a020080200991e13c5ea488e099,
0xb9e47bb01c308c89559cd04a62e79b911a5553022e81821000200a119dad5884d12179,
0x12663f2c956053be99dac798b7265050886c09c00004010a12a3bb68b94911f9,
0x32ec2c9ba2ab885ad2e88d8cbce01d73c2f5554390217b1820084000a12e3417684f181b9,
0x7b296e5d5099052006001ad0af5e15e6ac88884647dc1c01081000a915f3b6ca068a099,
0x14e85da0be92638cda966fac59d65088823115801004010a92dda6406488a119,
0x796c08ce222448f88b23b8b1977c2ca1a6414e82a001084000a93dd314858687059,
0x20e0524559aee3275dc960dabed9b54ce6a024050199820004010a93e33d74ace92219,
0x1def225796176604e8359fb7cb9993024258d8c00840100447cf1bb25298e9507a,
0x236634b31384a26e07a3769b8331eeea314c405a04e000c00084b90f5e32569919005a,
0x9214610118fd51ad5835e792310161846ae100400005084dd92d4c8cc9519a,
0x96ec693633da5f0729d653ac5302d34430b312000420005095161bb6474b9405a,
0x79659d105bfa48aed5b5795acd664d1118a4b18468100460005482fddb6406898a11a,
0x6a5929bf926c09db32990b9065d2607a10a0000010854951ddb25a70c0f0ba,
0x5fc0678374da99570a995d6c7332114c81731010000108549ee99a95074b1311a,
0x9cd03da362e157579eae4211501182ae00040100549f297a94a88e1813a,
0x1f811a4ad5540bb2c38a5c85b45478c108400000264686f19ad4e78c951db,
0x10ba2a4d4ca89c13ce881a7703080000042a467aedb243c5478b09b,
0x1069728d73772711a8030cc427004200002a4f94c572b506498c0db]

set_option maxRecDepth 4096 in
private def certLLRLLLR : BTree :=
  .shard [0xa2e5113749f05b126ef3e3b63d772aa15a0a8a43702305a88da59950bd5f93f9421809466a42cd7f8fdb08d02886424b9910deaa145,
0x11ba2f81f15bcef3f56680f0b228bb2250321ac6f3e7bf8a687b42f37939cb821084f11c4778c949f106,
0xe4b44a08942151b02c3260232656d1880be46a2e420f2c98da0e21c711abb54629201ff545ea8d92026,
0x5562c78b4d68717481ab239d8d159830b28ddb80d80461ac073dce03b4a8a458f9a808001180213d708cb0f117,
0x316ceacef43be36298bc75877b1de9b0eb794f98b755b4e83d1d5032417e140840010425c17cf0b08077,
0x53cb58f188f9339cb1a3e79b5040a4f04bb6458158777bd3cbdeb12ca90419916004a1400284164a5398097,
0x230d0fe5b8c759952eb27abc0be148f6c56cc8f51c337509486869dd1f168b615ba19501730a080228042a3b5498c8f177,
0xa619981c4433a47f17301da2e10488ae2d7d82f13559c65e3ba5774790222281bc16084800802a4a7eeda9d317,
0x419c83ca781e7be9dcb837a72e3375e9ca96ce121c00fc22040008020f5e2b4e88e98258,
0x42785693608e314a6678fda738e648c046f3ad73f456758f988222680b0021180011de2b4e7870c038,
0x23b6d8f36444ed87a2ce02cbe7597ee1b8e73c50fb2cdf38a98e90134427840440004212e33c467490c078,
0xf08e06114b7743d82a713e43809f84c15eb0f1c7e1323c26ec9815068,
0x31acda68422e184410b8c972a013e9a3937319a1d6a02ac2fbea3272b8e944405580b806028001421ab4664a0a118,
0x33e8564b1b5e95b8e535be18f54eb31eb8080a50e0ab802000401425ad4c6ca8a098,
0x2ee417ccf669030e8bca71503a265dd3598b4e908405616384000040151f3b5a992171b8,
0xc6a4f4638c562470468700268188e93d12919de9eeb39e99715a84408c583042208001523b764a5012118,
0x100467604e03fccac7523839fe1fd0e2c4429bc4aa9525c66ccd41a2a8,
0x1abe24a018b404b4e3ce543bbf9726da79104dfa15f57ac83570a2184507ac840000031527c974ad096278,
0x92e2d91d3d7fc5d65eab28234756e6729c85420285c5c0100400088fde3762b931f339,
0x1f48d9014a3a8954005b2491b7147e754fad8a62574c401d3e8180008221096f9e2e5688f99139,
0x82086399b84618770a6411444e337ad77228c32043e558010848009915fb76098f99119,
0x4cc2b4982ac333e2a8c967746c2d6560988a1a521c21000000a105db64a40606079,
0x8646a542d9b2b3173bfc05cd75e470b34b026c147212c00004010a11df2f4474d95199,
0x3ae88722384fa9c512ce7236672c1aae98c890fd62041080200a12e1325ab131b199,
0x12681fe215dd748ca6b4c97284f5cfd764d0a28044fd1820004200a905fbb6ca54210d9,
0x23130793172915ff00a57e84b0933ab7ad1a33012940b4a1c01080000a91e0bb64a1092079,
0x44c6d96f845694ee1eb15fad7d1936b0ab988cd403470ae021080000a92e2c25298d900d9,
0xbb8724c3dce347ac83821c5149aaf950b151dc650e02e02d0210a0000a93e0be74a5415199,
0x3ce998a380c2e3ff1564ac434f3f7791dd1521123435800080210a93e53d62b9017079,
0x12d21b890b627825d5c95f7aa24200c4be2e008001004b7cf1722365458803a,
0x6543968ff88ee0d9adc14ba265a0417ba72100001004c8d05bb15c9868709a,
0x1b34e74e53a77735f21541091814c00842000508d0dbb45a78d9521a,
0x8cf8e78639255661cef56fea8885286018d4c10040100509715f386498c910fa,
0xd39174b8c5c3a2bba37b3a294142a03a14e10800000548eedb314a80d1007a,
0xf25386698b5ccd02cd9abc726e8a540509828e00800100549709eb23a54a0e07a,
0x7ba01d990ba1773c5d03046546457a0e10040000549f09eba6aad01711a,
0x7e24ce469875d630e3082c2520802000423447ae17a748689090fb,
0x12b8466038d6bc6270baa17f5000401004284a8ef5db564c080905b,
0x7d4260c6a64efbd32861a814e1a3000200802a4f7add91d3854a0b05b,
0x8f418194235b2ac4f6350840100001425437aed8ae584478c0dc]

set_option maxRecDepth 4096 in
private def certLLRLLRL : BTree :=
  .shard [0xdd46ea3da1ed0f1478a2fe17f01300983759bacf6a7b53c59e2cbfa5fd5140dc06e09fe1cd0e689a4bd85ec24809b84dc1d231598ac90828c1460778c806401529abcd5eb9723ce378558d3335b982169530887084935159f2f4,
0x11657b6d8c6b134e9a446398043fc06d66701ce996070b0c731c99dfb9c89d686d62009286ae00a0000c427af151d2f6,
0xad9470cc82730e11744b85dd1e02d01194a420a0fb19883804f0ad9470ab7d1ce7f13fbd0966c806026,
0x21418c256269dc461c5c2515173be9e66200164b730130a352dd84e2f4f14f4ba3d5d4040510667484000401f2d508cf161b7,
0x7e0a96d4d6ca39aa1afcf6f2da4f209f626a41c460120dd236a50ae37f4a22288995700009080644270b519c1d7,
0x12066c134865a65b50942c649e4ba3920e9534afde8880002494c7588eb38a8374c8ce95287,
0x30cac6c91b2b20499e149d09774bccbf9e7c4243eb8472020c8a04bcbd81a25fca0ceb9a6a9d28c440328600c23000684b84bd11b317,
0x55fa6216a27df7742bc8ec30864a63601c5aa63789a2f6a4686edb1d2a7,
0x3a388a15a0ee2fd61b3f9613232e4772371890d7a71201077a3d84cd468ddc834117ca9104000c02a4f8c78a8f177,
0x113091eb768ac2a5631f90ca3e078d76a40970cda93eb1eac034a05232b2421000011614078dd30d0d8,
0x2e695522bb76e91f153501b1e10c895ce1af66f2828a8444e80b8001000a12de2f5274b140f8,
0x16013ce654d83153c4d4cb63920212643769dcac99d7a220808ca0b0400284013233f6ed0e85098,
0x355d4360fe35692320d43a8271a66c7b4775651011506a23840100001420b762a9323118,
0x3201b4e4767e32c0243144840099490aeb84a4984de01423c268bd11b128,
0x376c0528dd9d7386de5a8274966973a6396e79045030708b04200040151bb24278d981b8,
0x14eeea1ff1be243c70b689ba18bfe08c3349741a975233d6ec570e068,
0x5c402e1204a68fa529182d2c2d5f841440103fe061525c17cd979e208,
0x3e998f8f221280d7a289e466b873d5234d634bb98068826fc9c840000401527c57c99213038,
0x9c68c27e7c059f5ec64411017845fe63858dd8eec4a08a13d4186100001086f16ab465880c059,
0x9a9789ac28940df8803914c19a34687b561194a117d58010042009105fb35078b131b9,
0x283fb8280dbc747a840bb9582a9accc1642678ca40100020099099294e5470b099,
0x1b347ad79ea91368b5b147356eef5e488302229c1820084000a0f5bb24678a94119,
0x13476a9af9e41e518896402995a3b137adc0a08c234a1820080010a11a1b768b509b059,
0x4378528c318899c39ab66ee675dc4244207405c00084000a12debb6cb4508079,
0x641e38f445d4167635ac074aa5c9861a26e06001080200a8fd9ad5088a8e199,
0xfd31c507d2b122e964de5a8d5cacbd0a08a12c05c00084000a91a0bf764c70c0b9,
0x98708d92be5a24352bfd630abee4c56ae6b422c1081fa021000014a92e0be64a509e119,
0x92ac2603a71b74688a3e6d713106d5397585a0094f522021080008a93df2f4c64b91159,
0x38a667af18626ce888aee373c1c91014a454ddc00004010a93e52b425c68a099,
0xcee38b0bb9b32e7a910288a032ac000021084782f992c507cc951fa,
0xd1b32725fe0198bf73193574264440b620c008420004c84cd6a23e7078c0ba,
0x3e5824106d7baca15eaf56b151180c1858c00802008508afddae4c7468c0da,
0xf085352dddc5561c9abb2bc11199433f06a000401005096f9c335a9909b1ba,
0x1ae84454f0aaca0ccab7f47e6d59a214111a02c00002108548ced41e325498709a,
0x13727204dfb19dc54abc5b1aa7ad88a1043842c000401085496f9b2d3c6480c07a,
0x3ca17ccfc2f4af674bd2888c4022550c00042100549f05b315078b8607a,
0xcb3902c0d836f1579e3286b521052527e0e10000100549f2a0af4480b8505a,
0x1f80fbe760aa2d304754c88ed843c43500021000284686e19ad4e78c951db,
0x206ed685099b1a1622b694ae0ce83080010002a4b7ab95a23a70c0e17b,
0x263c0c8ace3ce345c847444a31943004000802a4f951592d566498c05b]

set_option maxRecDepth 4096 in
private def certLLRLLRR : BTree :=
  .shard [0x4b618f91146b02f49e1d572b40948a5b4c7e88b35897a0f0cab85a0ca419bc97c8bb31812251e81b316687b0514a8a0f97145,
0x3fb4dcae656b92d10cf4d5f512ce5e0d411d417864cb012ae63624c9b5aac21fa2e7e42513f32dab466a32af4b637b0bd23d522881310c400823184b80f19aa196,
0x83c9770a50d1a922382c6dc2ba8244fdad412009bf2622a5865ad6493832363320322ff05acf2f7b1d4d1ae2352e7710812a62e20803010d486ccd0f156,
0x42ca70106d4ac90bc0785fa06a431566b2b8009211899d7a54ecc512102357000050042338529ce8b117,
0x8650e70b2e297161c4b8456dc516d04965840ce2949da143c7c63043c85c92b10b8e739eef1ca9a2087cd800062084663764b121f1d7,
0x426cd8846a4009be104220b1da81d551d1b68fd217bba5533395608888f3170000100528466e84d10037,
0x1242fd67c3a9aa22f38e501aafde64e867b6c3165f4a986d34ecb9aea9f07584045ad428090000842a41669d115117,
0x2e954fc981586cee3bd83761e6fbe6269931945103026c8827a1e86ab58296c8c6b5000004842a4b84d8e0d137,
0x142db567050899b784fe1519b3b3fbaeec7b9cfe16111528414b00600802101e335c9d1181b8,
0xa4a59204b010207741c1bf44da98d0de25ed20b245b9ce8cf574a8a0217343002080c211e13c5668b131b8,
0x10f25fc950c56932470d0b9c1ac8104bb1f7e3cdef2cc655a840a64544400000a42131eaf5890f090d8,
0x2696d2f4450c7403699e21820b049f2c34a828587bd4172067fcecd7a2818160a380020802941c335c68b08038,
0xd02fcf57004b0ba71ce97b816804e37a4fe30c3456b827cb3b6220a21e60c080108401423373e4880c038,
0x3e40bf2fca0880f107ce01d08805d3ba4576679ab92309026883000300421425be6878d94138,
0x33ec385a8e4a8030ce35ffaad327e092126f520bf76c90a0348,
0x2132c255b92c254708b755545a778dd650e029a053a0c042000401523c27adce9a118,
0x2670dccbf5248117d8160e22e5a8eb22e6f692c440296343042100001527b666a108d158,
0x5e24eede04e617794812ea844adc9c7d527ca7ae9011068,
0x2d0ca61f567dc0f44a357026b144dcb73449a06d23a7a4000044108d0de374668890199,
0xb124261048b7c6391b28c660cb59cd1358c86122d1ae400080200971a23c526c890059,
0x4e88ce06eb075e853a1de4411646545820080200991d9304e74688059,
0x12b94f69a709a0910804b64ca5ebbbab966affc0a84108cc1c41004000a10ddb862a9317099,
0x6d1bfcc0fa656132a180cb60df33a4ad02834560e420004000a129db13a60507099,
0x3f33979af6811377048ca6ed89ea5cd11182230b1820004010a12e2c26cd0e9b1b9,
0x6f6a8016f063535e45c1a882aa4e718ca90d9a74878b14129,
0x37223b50b6a9f7bf00dcb59d72eb33281054426a1821004000a92a2bb507898d199,
0x26125d4d92828b3691c1fd2aadac6c420278b1821004000a92e341627090d179,
0x45da9069d7763d42b45d35ba2699088e0b831800084010a93e2ba6a6498e199,
0x12fe6f61bf93443a5844b866b94a74474e0e18a,
0x108338899a9e725aed672cb98a428891740c100420004b8b09e2f5298d980da,
0x319e3ea6d42ef370039e203d44a63d35d2840b68149e30000061085076c961a304878b0ba,
0x10921e0dfe04dc594cda1b2cb45a8ed55ac05c24474b0800802048508f09eb25884d1119a,
0x43783a8a5d4a5d17479d79284d8811320e00040008546ea9422325490b11a,
0x60686c648c34a18c452b13837b8dfa328155b18852000600085494fddb15c88e971ba,
0xa608548d8438b1705d733d6ae5a3600620728e01040100549719db64068c110fa,
0x97f99e5facc5b84eded5a8412908568e00002008549f19eab3a68a9209a,
0x4eb750d72f0071165535cdcc10800000425c588f19a63e64c1105b,
0x1ac4f8ac89d6c38ce836858d0f44208000084284b8aedb344a8880703b,
0x26dc40652902acee1ac6628d13f31000200042a4f8b09d2b4a80c0603b,
0x8afc2ed428596a32a6358840100001527ca5ea511d2a4060705c]

private def certLLRLL : BTree := .node (.node certLLRLLLL certLLRLLLR) (.node certLLRLLRL certLLRLLRR)

set_option maxRecDepth 4096 in
private def certLLRLRLL : BTree :=
  .shard [0xd216923589b1920241547610005bf3e0825de832004144758ffc5c23df8269e7e5b23f48229ed26003d68361e5b0a48343af3fb4ea57d1fa98d1001e2280291500109ebc2f4,
0x51a9c9241cd297e6240c5ece3385b93ea306c86971188889886b5f711f1ee6536699b3e8ce9164b937324083354c100600183e78dd4a23f6,
0x55002b1a740689a88d58c3c5b71977441324afcd105029fd5eb8520767c6447f55755346d10083f3a8020c20085084ed490176,
0xd201a28168dc101a1663819b2e05c36f4070594e046caa09d04acb865ac6b235caf957e43b8d41ba477270b40854b5200402900549f1a08d056,
0x3660000b4211eeec28a16223710b8263ba7ca7716b07a07190e8b9e34828da4382e486890c7,
0x5711bc5318b1c988450ae072d0031a5853e8b5aef19504394ed1a4072193624f9616286e60b54854180044300c264778bd51e377,
0x5b4e498f575652155908560c8a518ec474c04cf9b2869d4db9c2a9019b96144ab5b5f1dd637d71ef2861030a225608822182284b6cbd19a157,
0x10c3056a6ca202333ac896cd54cc8ccf0fc3450aef0b53a92ab88a60cfd9f46ee4a04489ba6010210052a46629d211097,
0x136899c8161b94d9ad5d86441ea53c5a303d2c7e50c5bb0492c1ef1f68d3be9742c4280cc547080012202a4f7ae9695097,
0x832058888ad6073af3e0f4d415132b702ccd7a67dcb420a044cd4b80011800111c335c88c93118,
0x2b85a2922dce6dc182eb4e0a948a4094ae9109507f0d3028c219221b3588901b0a8,
0x9ebfb81da9b424aab200f934d73fb62e9699d07ceeae048c444a33008100421322b75a99008078,
0x5bb11282eade121e85a9bcd2066e6376df0b29455943710cb81c3aa88010002141fb8547c90c0b8,
0x85592230b56d81d124a2e783bf3a78561a8baa06e697615044fd03002100401423bb709908d158,
0xaa454461130b03705532a2b08d85a1b983041994d53d2eb199c02e84562c4040118001514233c58989118,
0x15463cee400212ae82ec433909436f6e59ae88a208418cd4802000401522be6eb5323118,
0x4e280f4de830c3830d608d45d95f582c0a09525bd6cb4c0b0c8,
0x18770e07403e8988928b52da2a87d25d370b1a822d8acba8c800308001527c26ea0d05098,
0x1a9e36a91e3a8216c26b3b9d77e841912221d58200002108301e324e64c0e179,
0x12ac0591fae11476b664bb16b5ed2f01a24446642c0000401090f5c324e78487099,
0xc66c5a79625a9624149928b1403f27aafdc72abbc207018746140200420098f99a74878b11079,
0x3e39776e9951abb3627b0f46930cf62d19f83335cd93b0aa2222a21800004230a0dd9264654a08059,
0xb3d1e230b103e9ca28ec26c0c46d7bb6a599dca10410b441820104200a11a0b7466880c079,
0x63a8de03fe602eac1f210c230c2d933e36979a532984332a42000c000a12db336084c06079,
0x6371bfbbf8e029a72870e1516e6a7357b825442225c1c20004000a8edb314a8880c079,
0xc2103b319d33052b3e0380b3919e25d16b5068b05506000004210a919eb1569cd0b119,
0x1f451e274b16dc5552b438892f04ce8e15ef5c2f7a2141152fd1c22000010a92df324c7c890199,
0x53968143603621c47f5335c9abd63c1124243581821000200a93deb250787090f9,
0x9a55843624038a44085b7080f0c16a93e34174dd8a5409,
0x3b402e42f574501557bc5db9c383bf2850948510cc00802100468701e27426890c03a,
0x10f8d28d6d41b19bc62715ca5a268f16c154a19910100001084c7af1bad5498d9509a,
0x3944e8c0ad4084475c1e1bbbd36b4d55b902217191e60a208000085086dd9264674a0805a,
0x2e716880175ac630fbdaa0548551302e000400085096e17a94668b1109a,
0xacf757b8461c70a7ed8f6218290874bee0e100020005486f5da6406088f05a,
0x2e93138220fc5bca5dba36b4d584684611a20e008000085496ed726324480607a,
0x29e54fcab796703ded20a8818740c00042100549ef9b2b4a88b8911a,
0x9ae1936782ce900d1db997ab5322250843910e00800100549f29d35568501003a,
0x45125da942667c0c475ce50d581ab82200020084284366c151e325878911b,
0x11f87788e9d0ecd02ab15d902e862080200042a4a7eed8ae4064b900db,
0x8928d2aa5d9f4c8c0d10bfa85004200002a4f94f59ae4a80d181fb]

set_option maxRecDepth 4096 in
private def certLLRLRLR : BTree :=
  .shard [0x879432e0a688546d2b492021b202b08a83dc5117f9b96d1aeacf48206c00a82280f61451feae5d98ecb0254b1288403ba1794b52991e13d185,
0x1a8e30c9279a95da43835dd2761db073651935c46f68461429f4c36c80d29158e60f59bba63b914501822c10802040c866b941d0d6,
0x10916d6a309cfb3a86cd2240cdb13755d34e8140f729c514b09d51a699d295dbdced540329d5a4ef93650547ced91e086,
0x785b41cdc0ae622c3abc58ec043b5a2fa1c689b68842f5e889b07f715f61c068b94a0347,
0x58767487ad7e927a92caa5cb0ace70f4afda4f125754ac189b309b45b9c92fac2d79954cde562221086f60140108125c68301e180b7,
0x33795280506cf02293be1ba6f992711ba19266e0b099ae8434e68b0d187,
0xbf39cbb1059b24850afa7d40562788963a795e505c1eb8c35cc89cd83c8c103d0649cbd77f850b32d9aac18c11195088432002a3e5e80d97217,
0x4808069cece2b50f312d91880a2fa4b7cf681f10cb9c0aa4b6ca4f9a287,
0xda124c56da6d4c009ea06f9b6995a1b75c43b395ae8ece7041b08e214800008400fd7a83c34486098,
0x87a4fb19a57f71099463c74d3697358693b5eb05dd171f7723602123038400000231e0385e8888f058,
0x1ff81e0b506e749c210e3a4b0b86ead1d514faa685aef95f1d8343aad2a0c82d62c4040008061316273458605078,
0x32c47620271503b1267714099b25ee1828cf6be16b210d41a2e568ce9a088,
0x1ad08126165bf1c821fa521355ab803e6b8f175a675e5fd7a1728d5909050d843040008441421bd6ea91100f8,
0x3155650e48082de12d1069894a8d97c036ef0aee60c566d2a21b40e5cc012108001425b85298a8a118,
0x1ef28cc81325b84cc49a078461cd56bf409c21524e04e7dddc3daa72c05444294380000142351fbb5c74b90198,
0x90ba0e25e0dcf65752c2b5afa65646412c71a2000108401523be64bd419238,
0x388b9659c8d94b2db96a111c084ee896b644f3043241d62000108401527b25298e8f198,
0x196522621b0388fb12ee1130261d49fcef936db1a3c6b1747d6a9ea44ca970460fc0a040408023527ca6eb4a08078,
0x32e569c88296ebd3aa79af63d1ea4044447cc1c010000108cfdc294e7888b099,
0x6751e61225c305dacab385909a235420200040109711e365e88c89119,
0x3dc2342ce7b430c893e1931c049e5f2e4259919fb7688ce0e0a9,
0xd804e798e238422f7b4b974654402227d5c00080200a109bb45a88d95219,
0x8bb510f12c160748ef9b2dd310a6a116426d60e020084000a11e0be64bd4a7199,
0x1cf4fc323ec6810d89dd39f99e08c01575e7057acd1025222999820004090a12e13d64b4d14119,
0x79948098e8106e311cb9372b4f4a98ee9c5510a83181800084010a909db252990a0279,
0x110c39620640fb7ea0789c9762804071f5f133f7e55dc0988286645c01180000a929db25278a0f119,
0xa8e8f10de5b8e3891e538ae96f2deba5e02150153089c20000200a92e336427888b099,
0x29d4d32f609402a8e60e2cca93e13a5ea529c1e9,
0xcc44967e569c29c2b4f72e5d97911011a0199c01004000a93e5416eb8c940d9,
0xd183e5ae455fe55af4e757704223111e0ce008400004b84f192b4674c0e0ba,
0xdd479775dc99009d9455e0dcd7404c052bcd0e008001004c8f0592b3c7070c0ba,
0x1d793752f6403822aca5b2ae9ad7e5703182631f30a00800018508ef5db6345050807a,
0x1f0af2189ea2688928e742b95c5606172315c0a00800100509719eaf4c8ca0905a,
0x7dfa6ac5542baf779ad2952040918a8e00040008548f09bb25274d1521a,
0x4e8e015bbf2deb37a94041095620e000021005497197aa508490703a,
0x94c65f5ea3051accca7755de1a440830d584ac10840000549f1613a5694c130da,
0xc9e1ff657531a5eac60ac614b8420802100024437cf14a74474a9209b,
0x1fbab0d46a98dcae5590e4043c1c400021080284b7ce18af4c6488a09b,
0x2140330845e06d46a634e14d1cab0000210802a4f84d99ad4a8080507b,
0x8de1701aab1c30a2d52b0040000421525be6ccd6a5447c80c0bc]

set_option maxRecDepth 4096 in
private def certLLRLRRL : BTree :=
  .shard [0x730020010672b3945e02f080e2e917484f2279009c04ea0a505350c3b61db75ebaf44322196303181c9ce4e39f9cfdd46ea326a13506b035880c141b265,
0xd7ccf604958a49545c001619898b190cfd442c47915843a83a2416da9aa3268e1dafaf709e354a9c2600e7080000230a447cbcc90156,
0x1add16429a34c9ab8bd235311492eca2f1ce0edc912bf160491c406f2864432c1820c6372418d9d80775ac7f5b534614faa0483162c03806110509719db4096,
0x1ee2ce0926c24cbbca5d3cdb58088ca4f355aa3d530ed7699142dde0fd4195a79ca880628b170046040020385280d13157,
0x8beb4c47baba164c5aa73fba7a2550298f414f01f8db862d2c6762eb1699ba48091fa870100108025bc5e99094037,
0x7723ba63f82794949cf1420e3a46414226d91162e8b59a83d76d8e90047,
0x2a2591095b4f1bc6d510c894ad2789e34d9654e23ee6658ae75640b801d035088200002a284658985057,
0x5fd25e06403f47d52d2c87b30b48a4c1cdac838276af213807fd4961e8c87177aace3d6c242081cac6004210222a4782b91192b7,
0x18592fc2450f51466cb60934a78ca01554752978c6c9016dd332021082f0f1ae02a4f94e99980c7,
0x11c43761d70c852e466597ec3f47b32304cd9ab5b1ccf850808854b0421000011a0c070a538e078,
0x3874428c9b2746229d28f00cfb66aaabd9bfb36ed633828811168830421040012e0bc6cbd19a0b8,
0x20ef0e19c109c1c9e23602d20dcd7595e9c0281456a63802100001323b76480d0d138,
0x1e365fd8fa8a592aa3822354286662f3d2adbea570119fafc94ce8a8901c31fac28c800040142137688c890078,
0x494605197c7132ab5442cd5f6ccac0f2a7a9c474253b6ac1519268,
0xbdb5f2b0848b6465250d5028f548cb998c6a43c0a80000802151db66295117098,
0x2f289fc750712070151d6a26c76a51ce180b523ae4474a93188,
0x1e910e0d19234aaa51e8e3829891f92d46aed644de3290d2046a0c840100001525c27ac96a3118,
0x79c20039b8cf0ee47c53e201d9a46f97082a7c08e9af599739ac05040df33002008221527c674a4a921f8,
0x146f21f449c5c52ee4868fe034e14ce5d3337d4f56014445294182110400088cd72c5068b13039,
0x1a8b1b10a009024fb3ac16b1addd2e1d5d5b461530143089800004210910deb360a8f16239,
0x22f02135926deef0e7ab8acc1306a0582a400080010990dbb260992192b9,
0x26ec7c37ddaeeca8a5d1dd666c82810b3a2001000210a0fda2d4668b131b9,
0x411be8e1e104a04512b0d59475c786a29091320f9c01000200a11ddad588870c0b9,
0xbfa75c3bc19020f05355ec241a54f5d2ab3bc812426077a000004210a12e0aa4678b100b9,
0x14f40a1c11aace0f67b32ea1fd15d7459979ca0ab010be05801084040a8fddb65a94a0b119,
0x41e22d12aa88a0f1a59a6773af398aa4250405521c00004010a91debb5478890079,
0x39d3300d9abef5fc335cfc6864a92e13b6499214129,
0x1a50d87988cb396909700b0a1c81dca72c6edcdad911a41084d580008c200a93df3a66a5413099,
0x5a8cb2db740c11ce9eaa858c766d150833486bbc6421000000a93e5373a68a8c0f9,
0xe4769bb4014ee2bf9ba74af15614841942c108001004882fd9ae58890191da,
0x1b919106ea018a638c675ed2d2903102264c108000184c86f9bae589901b2ba,
0x126572256e1ef16870ad2d7a7d5844a0889468e04002008508cf5c2d549cf1519a,
0x1fdf0c00983279ba25acdcc7e32d5003521ac0e00042000509705f3b6cc561e31a,
0x34d9374c645acd5665fb4a1004a960ce00840000548cfddb15074b8805a,
0x8bceb980046f5b34ccd5eb0bbf050a8111854e10040000549705f325698e180ba,
0x6792d3171662b58cf57686302a4454311ce10800000549f05f3764a542119a,
0xf83d9992f0b1b59ed5a17d3081790b010002100549f2a2b566b8c9311a,
0x1a72e9f056e945f582b74ccc1b1e408020004284a7aed6ac4a78a0f17b,
0xc9eec30ac5ac5b341d248b03d194004200802a4b8ca8f98243448709b,
0x4c07d60daa2cb513a67668840100001320be6ec14a6465450807c]

set_option maxRecDepth 4096 in
private def certLLRLRRR : BTree :=
  .shard [0x87134b572a7f004c43b5a44b8a3fb827da6ab9d3f00251a54b923f3828e15000084c3dc00f0f60a92dda6125,
0x8ed3bca10f0ff16309324066cb3a0b8f104339a44baa94d0ef1299025c54602ea1e01d8b5e365638736779682105e22c328400804c7ebd186036,
0x2284a1556e0dc493314d5052b4c6ec49e50eab2c6cc4ae5092b506c24a94f42761567a8eef33cad621408225cc118001815496ed3090f6,
0x5c90f71c6df4cfcd54343c1814ef074cbe40b067534624477b825738e544c6018e841042008023bc64a5388057,
0x16c1566a3d1c1acd16444645a81918d7209d0853f76aa3962c556090f0e21510021000263f78a9192137,
0x5caa01189277e084b5d1fac40c8444dc24023b29300f68a888831808b5599470ca77640cdef5082262f0570804310028475c7cb141f7,
0x1a85fc7074cda7150ba4780f20d123b90050b69b2639f83199bce7f77a176bb82822441528708001100aa427add423077,
0x64d1e48fc425873b201a45daa2e1f9d621f08ec8f096e04c481609e74683d5a6e2dedd3d7fa9b06dd1e90a0813106100c10846a4f5670c0b057,
0x42e421022a67546b272e31cea0232c2258b28c62d677ab44344640c04001802109ebc5e5ca0e118,
0x11210e127d3cd07386a009b05d4b64a331501f29ca9dc22a6675a840474c0b002010421219b052a098e158,
0x130b5841441d954fc26caccf8e0751218569ad67af4ce02812842b3002108003320b75cb130c0f8,
0xf0b7f9a6289341f45979732160d7e4e4bbbc7cb1aec6b3d2c48020f94b80002840141eb35a88f8f118,
0xbfc53b1a85b564eb00d39ae554eaf99560b28acd4c6b0a4364531a000108401423415eb139a1b8,
0x17face0165212783841cf80d6426c4251eac7de63acb122d840f444000108403425c2686cb14138,
0xf797b132e8318152c666c639705c2f2c35f7733b6573220a054d4b0420004415213d76990180f8,
0x10ba6b92b21b0a146850882443adf72cc4ea4e9fab628517708730c3e2a0401000315254576b52a20f8,
0x7722e159a708369a0f989893472dca59cd5eb3bc2ee598891107c23000108481527bd74848900f8,
0x1c040781e7688385d4800330f0345dc20a470180c0303ee75e52e31c089082b3b040008601527ca8ae9ab3058,
0x85c52a0b0b77c32fc1ae6ecc542150b4558010040108ef5e2d569cf16199,
0x11f18b6c2a19541ff34e69757a3a50282060358010800109721f3c6c84f94039,
0x318a7c5fe28184de91741994b3cd716c121a0b56a001080010991df3c5c74b0d079,
0x2bf273642f21f3bc8473dd88527a4569a229ca020000210a115db6587498d059,
0x3f80d75e53c8e0eb23a25e204ccaed5994a43bf3d282818b085820080011a12a0bf76b0c0b059,
0xa0b4ccf366c98541768bb92ab5bf8924d49676cebb382d6a0089539c1c22080000a12e33866a8a92119,
0x2492148856134c45983a5de3763c8120aab455c20000200a90debb446088e0f9,
0x10d526496a1a365aefe206d95b0c0cb113d6a0d5b245c11526f5c41000200a92d5a63850586039,
0x771969b3d372000843cdca18a23c26b74ce52d144261636021004002a93d9a95074b13119,
0x53db7456decd047624a1153572ef2f5da56a180207e11820004600a93e3365290f13219,
0x4ee812a2acec15c59ece952a22108e0c00802008427af1ba6427c8900da,
0x67258c156b2c5c7a5caf33b50ec4202919950e000001084b8d01e2e3e64a0e13a,
0x7a74de8dd5da19ad63adef7222230806c0c00042100507eedc323c64a8e19a,
0x6eb3810d0c6558c956fcd91b05306849d12100001005094fddb1585068b0da,
0xadb36d16e81a5f3f420f4afeb5a24451107cce00002100547cedb29446078909a,
0x7b843f8630a57aeab8cd8861488981ee00002100549515da0346078a03a,
0x4e40ed29d68829a40000815739865210ed2ca1ee7010042000549ec94a63a5078b11a,
0x419c2770ee0af4d59cd463d5e75e220891b085950e10040000549f25d335258a0f11a,
0x4801f02e488554f7c8ea4092b644cc550802000026416ec5323403450807b,
0x1a7a161459fae98b2238d05689a83084000002a417cdd8ae4c7068c0fb,
0x272669e4661a817591945c499fab0084200002a4f8d057aa4270b941bb]

private def certLLRLR : BTree := .node (.node certLLRLRLL certLLRLRLR) (.node certLLRLRRL certLLRLRRR)

private def certLLRL : BTree := .node certLLRLL certLLRLR

set_option maxRecDepth 4096 in
private def certLLRRLLL : BTree :=
  .shard [0x80040020610308c04601680b438c5c62e3771bb985cc2b415a09c00da00000001b58dd001800c02d5996ccb2ee27e93f46d0377007803c0ab66ab354ba4a045020205a22d112d429014800b84ec2762a3f5e3,
0x2d31060b544151d0931c7ac8fca05594b63146447b503acb1b1ca34139d00c53771faeef610521f44e400401103d785c80a076,
0x199227b6708a4d6489f888128422352a56b634c04369b7373392840699f36738cb14a4c6f9db94eaf04881c4ac00802382507ced716036,
0xd8c6965c01b10d28b826968271b020cc8b098022c23ab1d400f281d40cdf612e290d484e0e13a549ef9d2b086,
0x45489f72ff42b18716f23fa4604380326f9382e82d461e8b6174b8931aec55f78ccf580a04288170016000423c47070b11057,
0x10c16de9fccb7008b6deb151edd33e00d159583c5db1d51945732783a8cc1420d3f2601021004264686f58a7397,
0x39d1dd390d43b2c719aea70e5f1a7ea4106f559ab33eb13b16b9c608441c2a708500000284b529908a097,
0xd406a11a443221932b864b325cff8b3e3b49da23c42387374262a437cb9599227,
0x1c4a2db856ac0e5e11794fc3b209f49f25e09c98cf4707055cbb553357a62f511aa0c4819e87020201042a4f74a5416097,
0xc435b5b4ba18c5fd2d71f364145748cc115ca8d579cd8f15894a050973800008c010e038669d111058,
0xa2930783993ec1d04e4abf9f3477947a42f2b1fd22c2962868ad44800100021220be78dd929078,
0xe7400e1611d1a5857461620b12f1778b65254ce4f4ba10e8408acc802100001321b76098885058,
0xbda7db20cde9b2b53439980c4c16b62f2ada3f9dd306afb1951100f34300010882141f3b70c8f171b8,
0x1e7c9d85952f8c8828686613bf9aee3e83812aa8644fac358583ab8f051222c37b800030421423bb5878c13038,
0x10388d08aac15a97076a0c9514cc347eb1aef16ae711bb7b1c050446b03004108021425c682a931b198,
0x152ed08907b11a644b7d35ea9226aa0c655a484d11423a8578c76bd32851084373040500821521bd4e90a0a0f8,
0x11170c9cd45a9535b94ccde62b71234c68589d835131963bf221161358c00a108001525bb4c80c90138,
0xe532000c2b7fa73e7dc9acb5939ade2d5d2eee408a206503012100401527c2646488e198,
0x3ab8c98cb195081803662a71d3c6491bc7478b56b8f5d14010246a982010401080e17a9466890f199,
0x6ed4559ab65222893845c06d492eeee73564241123521c000042018f11f38447ce111f9,
0x6c4cdb64d2938607368aa65e9731a3a1408d2a605c2008000098f592b4e70a92199,
0x11964fd180389cc672e531346e839354f50f9c4a82057545c01000010a0ad19d345898d099,
0x6e7444a2ce0d44d3cd46a79f95f7852600558b405c20004000a119fb15e9cc90059,
0x1de1415dd6ce30db1a6c861dd9caf290d48823455821000200a12d92d4678a88079,
0x1e2c5fb2fb34ccac300f2ef16d4bf41d8b47756e8c509012ae45c20100200a8dd7294c90f86099,
0x84bb6ce60e46411625664c75398ba1eaecd12308431a1803004010a9197aa4e9090d0f9,
0x12e318b0156196e9884acde4199db93cc52600a18b5e9801004010a92deb666b52a2219,
0x1dacc3785b0d84fdc13450211783c9139aa9ad3c6658694238c6820084100a93dd356664b13139,
0x48c5e12cfe630c37716f47adcd4a842480a509800084010a93e3416c70a05079,
0x1ca5aee1dcec0d1cf232ab081a14e00040008467ee19a73c6488e19a,
0x590b9e88aeeac2bc5a7a429406d1888e100000084b9109e325ea519121a,
0x1384c109744028d39e773882b20e0a338cc108020005084f5db84c8488f11a,
0xefcc0c4983c08e025c95ed5aaf04610509464e000420005096b9321224060607a,
0x20a63c043a006cc20a5b955a274970478819828000401085484fddb24874b940ba,
0x1f9ac107ee9c297642305d776af29098121a94c100020085496b95a0324470b11a,
0x7018dec3f8e9677b1ec28b0a5014a60c10040100549ef5d2b4a9099015a,
0x25866628d7b4246b12bd7ebecca065a2803903010040100549f29aae56a109319a,
0x114bc595633f62c4154742b10300001004264782f172b447ca8e19b,
0x3175320b0435df76273a9c0c4502e262080200802a4686f5db66294e0c05b,
0x17208b2564d735f540bb23201cc84000210802a4f94e94a83a5478a09b]

set_option maxRecDepth 4096 in
private def certLLRRLLR : BTree :=
  .shard [0xff93796590db9c6aef2983b6bc78ccef66e8e65cbceb799837f07e2d1811730c840ac4b504277dc5913b0b4420152eac098cc788045,
0x20f507c592a729bb85e64ca8fadea49c76ed178d3263ee7a7a689cb11f1880c1b7ceaf41cac6e02a03cd4e008041404788f9e120b6,
0x1fdcc9d1fc7a8c44c1e8dd518eaf15d128e15dc977e682d6749d3bddfb839f37b5f288f157b626b382911ba2cb0040008546eb541a2d6,
0x8dd4173693ab8475ee49b227136187490d348841555cca4c16e58f39a8316ced8422c2a1180102108021b84e58689117,
0x17c0baae3925c8e62a882515a48ee2a482715950fe2a415d8f6a1a448eb190042000825c6785470b097,
0x649ba0e01edf71b5476597e1077533772738cfa32b35368ad9906ae8090d934344840008028426eb5622337,
0x392319a5fa66c81d91bc9e728197d4c708fc961190433930a45a37f9fd2a3b6ca501a067,
0x7e21b2d52840d4a038dc9a6f698c63aa58111e95a1ef12c63566b73419808a584080410802a4b54a1115077,
0xab853c4c7062e66783526b20e23e414b0e479562375586b202db40bf84080008420f9e2e325c80c078,
0x1a091295950dd63e0b2698ea475e10b1422f1b7e5cf47454f59a221320aa0c0400884011de375ca4b09078,
0x8859d1005191e16a443ce7c024c8d0b447ad1775e6c7a3574440444c2b0420080812e3417854a08078,
0x7362a68714e7689383fa31e9ad333752061087c2b040008401323c27add6223b8,
0xba06cfb851d36a3354e3d04cebcb476946008d08b002100401421b76888885058,
0x190be758cb1050cbc9d1b56a0b9593f30d57732b6b0b9842284e9c3040088021425b35aa931b2b8,
0x2367ab6249ebc0564497d3302dd223aef0896fcc8d7ac3b30ea81031422b04830040151faf4e70a0a0b8,
0x22a526d329c6c8ca43aa868a15020c3e68e9c48a22de59cb04d5d20148e163142008001523bd64b4d95218,
0x6ee9330a92d845f5a6ddc26801797484e55b2a153f695b219426645000108481527a82c4478b0b8,
0x305358073404a1e18d6a028bddcab68034b94c44d527ca5478a0f028,
0x1e5c8af1a49d9025e9c33decbcdd486adeba772144140e118000842008ce19a73254908079,
0x1b7e5d34279bda378ded0138df19973c85bbc70a850232a18010042009705f3c6c9511b299,
0x39194266c25bb378dd3a9cda0a2fda98c98d0687468030800109919e2e569cd09099,
0xfa3a19e89021628a8b5332ea57e9b38ede8821084631821004040a105fbb6ca5094119,
0x1aa16bc2c5470ca724329746d1b6745c62b20b735d5cd2a288411d1801084040a11e0b44464a8f099,
0x41563bcab627d16f25922440c832f1dd0b59a30fc8f646a54122705801004220a12e138445470b099,
0xf90fe46d8c9a186a2717278175c5ad7a3d7f3b9993028c0b421801004410a909ba9508c708079,
0x12f40168543085d6a3d1695321016c4ceaba3c6548106ad1821004000a91e13d6474a88079,
0x297606254e726c446b425be065e776a9ca143010b545801080010a92e32f526c709119,
0x3a5477c74115e35215e27f87a59935dc20fc42cff0ad99cfbb05c1544853581841180201a93e1366680d08079,
0x87658b131971406eef47e4089c1d2396f6f62d630a02452b589820180200a93e53d7480c0b059,
0x11e27a685e0abf1ed2b2f2af04153089484c108020004b80f1b2f3c506890da,
0xd21958419bccabbde7bc15a84204d98c0c108400004c8ed15223e6490909a,
0xce202da3f1e73d3702a950207d0c00040108508edd6aa3c64b0807a,
0x87b4914cfcc852bc24beed126432d10163000042100509719b343e64a900fa,
0xddb2d8114a3665fb0c9854caa11a90c10002100548ef9db64a78e0907a,
0x11631c208a48df53ee3da5c18461a684660e10800000549715f2f529921b09a,
0x8a48b62cfd672c8cbdcbe5603230c832fca10000008549f15d374a8090b11a,
0x1452973471cb0a4eb4489b0e262520040008423c47af172b3a68b1311b,
0xf1448e8e9f52faacf3104258c39400020084284b6cd16a5447c80705b,
0x1dececc5c78adcb5bba8438c17081ce5080010002a4f82e9bb14a9080705b,
0x3aa8c06b928fa863a5fd08040108001425c682d982b427cd181bc]

set_option maxRecDepth 4096 in
private def certLLRRLRL : BTree :=
  .shard [0x1ab907028e0002a403907ad0474b4dddd1d67f48dc07d2a910e49eb011f2d2777c75dfd03711f41f607b0d8653309d0d141c6506c98c045,
0x10241cb0054d5cddb2debeea5ee3753a89e28dda1f39b18fea42a2d45e497f8cd402723a4378dd719226,
0x4c61becf683f72e2436ef693f7ae2036c7f88eb31ed8f48b63ae1d742606d0368d096edc1e1a6,
0x2d660326accac68c9449de55aa99b82e945e0625e12d2e139a9cd3975ea028885e97004000061fb8529cf0e137,
0xa17afc0c5b2057825310609eca2845b49d49f128a4f4121a3272048c0ca324153e763b902b7f2bc42948a50718022100244366c151e2d7,
0x54583e432b3a08f48f466d62823823f54ba45ca17dd51bdc4b23b8aa884c1c29840021004283b64a4890057,
0x3fb39f118471640685f10b138f8c1c4716a82ea3c57855cb27143ad60c2c0d43404021080284b8cb530d177,
0x90b9470e027ea71d96255c475c61cc2dc24054c527c35d735c915a3a0b220c3b4080200822a4776b9321037,
0x2c5254420671811117750691f8ad2c5be3ee3e205f5e74009488407676e3139a5688088d7a7004200082a4f94c4586097,
0xea52e155c920067f2bb42494f171b1b2cd2f59b01a44de5c80040802119ebc6ec4f91118,
0x21ba65e6a00b614128ca2c8177cfd0086408cc4e25d2debc5ea931b208,
0xce63be1d618ad3783d8959abd51d43a76900c18040a359f27057f3b1fc6988f405283044008823323b05478d93118,
0x11e6791be361f676e46ea0c12fc3605ba3a5f9e32ee5bb56e40420568ab040180021420bf64bd39e0b8,
0x36325b427884f1ec2516a017e5e69cd6c3ac6f22110852230420000214253b6474a93098,
0x74aea18603a261501886ec37c019b10905ac4cd71b270c5611782e8797a5c00240840151dae5274e17078,
0x2064f80df29343d192eb0d7e73eac2fb575e8e45aa0482819eb04201040152343549d087098,
0x80a2f00be9e6679c77575e632b1220484e443800008401525c266a5321098,
0x5391da8e68f2245a20c4b8d89eb6154044a0d86adf5714d5c0d0208795802008003527c666a9215278,
0x759a46e0aef79959a4cd8ff62cfad72b08e0831cacc6146008000086f9e335c9cc05099,
0x43881e66308a6ba362ee1169d08d7d4a61663ed4c75dd1148883c358010006109109eab507cb8e099,
0x750c2a3700bb03f8955205168d1bae4df5353f9fa8102286a21c600000109909fac4680d16139,
0x13263ff241905eb5212f98d1875de1995541aad0025cacf95060084000a0f9c2e4e88a87099,
0x4b549323b9714ecb22321022d01f5ac61a7adc8990223531c00000230a11d82a4e6090d079,
0x1baef055b2be619b461a46347d42781f9bcb21575c1365023546020000230a12df3b5ca4b10079,
0x27a82cd33c40057607a3b4ae774e1ea0a32142505c20000200a8fdbb23c54a08039,
0x2a8b5666920c295621e0777535337a9d5f242115121c1c03080000a91a1bb6c90e900f9,
0x36ed4ee93460d8699e7afb2a92e1325ea119d2a9,
0x4ad9205048834300198252463f2eb84c6c4986414ee42420000011a93df3656a1115199,
0xaa4047c5a63743fe4e99fb0dac2beca7accee82c45023429800084011a93e53256a0d15179,
0x12b3eb8340a388c1d6b5e99532324315e08100401004788f9e32568498d11a,
0xfcb3022821261060f5d946ed50c4403d1ac008001084c84fdbb25274d1511a,
0x2614c8f741f339df594ac1102872e00800100508ced82a3c5c88507a,
0x192efe15969d5d6eec68ef3a3cc0450a6c54c4c1004000850970592b466890509a,
0x2d985263050ab9aedcb284742811bd0e10000100548cf5db14c70b8c05a,
0x1f3015e298c3344b45d5751b2b131212c33e60a00002008549705b2b507cd0d15a,
0x7009bd4a70eff590f665eb6152a1014a0ce00040008549f05d3556a109705a,
0x11419c3c1b04240a7b3b2cce90a24481f4ac10002008549f2a2ad486899015a,
0xec7d59131fa1eea89809dea0308000004284784dda2d547cc9629b,
0x1b0e0a2766e8ebc9d184286a3f822084200002a4b82d99a95084f9a09b,
0xe19ae529d11d385470c06c]

set_option maxRecDepth 4096 in
private def certLLRRLRR : BTree :=
  .shard [0x6a1b535b12d426a636213b06c04c800413e06964b301316bd1760c315193ec6904b001696b11700c015016811580b414a13b0040a90df2e565,
0x1c4a2ee8c2311cd32a7266436404b65669aa4454ec2c5b245419939cfdd09a8f8e316ae5571ee301115772050020084c5c8d01a1b6,
0x115a7dd6739e051c0ad6011af200e6d92052bb21814d6f8eb15f52a84e318cd48eb8c0f0a6,
0x22f116083241f76ebb4c30e18105b47201611ce91ec8cdf32e3e7cfb8e1673f32b6ac598c05851d4872000108823b05088a88077,
0x1f6b07875e5522c99069828c7d88412717c91071c612da63e6eb531f087,
0xd06957abca12739e11d3a0c28c8af02d345c8d4bc150e19f3d75a5e0a471044157870880008028467eedb30037,
0x607ac1d85ed464e73719a66b9a6040a0da820ea2e49a80f7f6b1d8f38b5211280aa07008310002a42649cc8e177,
0x6bc20923f8d3e85704bd4722e0457b4240210bd589ca4c94ab2a612caab6678ad9b627f6911088a147002000852a4b8cd98a5037,
0x4dc8a907337aec25df681e95214a4a973d756e088144719300210002109a2b508cb110b8,
0xd9ce0336d030db0e1ac6f88e88a4915617186d1675d9af4e07621882519830400104211e23c64acc93058,
0x3821a6ab5f91b8a99e9629d767a1c972eb99e06fba110248e9438c000002131f3c5ea538a0f8,
0xd4304e5306280899b0526525d452c8c47d068d5c9eae98888472ab00202802141db45c5c885098,
0x1efa8ee1a0c1b5b073598f59de8a142449cda4ffb2b4ad8b96762311206b030821000214233b5cb0e9a278,
0x136846e8de90f276e44c0b32d7a2722cb425c16cbcd141a8,
0x2271370ba68562af5c422eb55f3b9dd88d0c935cd2d4c35213b5aa9119108,
0x9b49139aaa8b82651d5270087b5511f88871dc9f376764081445d138000080235253f76b5206098,
0x8f91a5354737854e10ac823add47a8257b4c696810d7c1c002100021527ba5084586038,
0x12a6fae3e12751552f913309a8a662e0a3de0debac5d85e7edca230040c0ab040048401527ca8aa8c94118,
0x6837493b5474725a81ec91205519b4bac6132184752e0200800108ee192f529cf09119,
0xb7e663a25a1b444912098f0b0e8dbdd1d710489826a98210800009721e2f4c7480a0b9,
0x7f888b5714ceb3a7a691859cb03bb568121447531820080200991deb75aa9321419,
0x6349df50080e4562958db908325e735d5471014a07cb9820104200a10df33529d114119,
0x999b1ae35e1434ad1d10ab8d7657a061440e2b781820000210a129fbb54788900b9,
0xf305086d301f97a86d1ab7eccbd5880a8214b031c21000000a12e3345a9909f1b9,
0x13583417728bd9ab507ac6f547050830199821080000a90dbb25284d12199,
0x7664d905e005101d2e9a1b76b0e520a132d307262420080000a92a2c376a4a0f0d9,
0x2df09b665a175852c45467e0df56a3aac2402a1a9821000010a93d7294470a940f9,
0x2d7b8b9840da88c1a03008dbcecda93e32a4c90c95209,
0x3042f148842bee6710cfa250b01ba22e10000100417ef1baa4c84f8a11a,
0x3260d3e10053c1d713f7454a8481ac0e000001084b8cf17a93a68c120fa,
0xbcaf216e09046266a5972b8593068b21a3991000042008507aedc26425c60607a,
0x4c16282d746bf33de1b2e4e30584a908530100001085094edab45c84b9403a,
0x4918fa5139ab8365622c8ad1188b000042008547aedb283c5498c0fa,
0x7a2b856af2b11c433a5b1939f7b462a1015615320c1180200054950ddae4a90d100fa,
0x7e04e24e5a35437beae3d28aa128158c4c0080200854971a0a9487cd1221a,
0x1e9c9d069a4c9a52c69414d2b9a1c295580933733210000100549f1a0af383460705a,
0x2080b56d60d718304d494b4e97d100002108025c87af1b335a9511b21b,
0x3be85be41b989cf7839b434a509c750308020000284b8cf5db662c0c110fb,
0xeba460a8f266c6869c02ab1ac1c3000200042a4f8cf5b334278e1107b,
0x616ebf0e2b2a18d350a858002000421527ca82c541e323c58609c]

private def certLLRRL : BTree := .node (.node certLLRRLLL certLLRRLLR) (.node certLLRRLRL certLLRRLRR)

set_option maxRecDepth 4096 in
private def certLLRRRLL : BTree :=
  .shard [0x10c1860c2fe17f07a83d4e62730d838028000000c1860c1128894e59420a1043db1dd8eeb06983444c22639710888440f847823c0000000174cba6081040b571ab93238f184,
0x2070fc009ba4653e2ac5919cdacbfe79712398b93b05b645011a07e07203240dbc7ce4c7197c070cd729126,
0x1f84b60e02668065c496d955ff82e05986e9069c570f8c1fc879897246e0739b45086dda26126,
0x42e2ea23c619268b379259aa1a7b69f1a1bb11813b19dd7aa3c64c0f127,
0x71691ada643f27da1c11690f5d3e32cb0ff131686396e06f6a6c79dbf32eea35a09ad8cdc0a2c2ac18104a0004243e667ca0f037,
0x3be30f82731d229c9ad952e2ec86917a86242024831aebf71566d21601682c3a8080a0004282e4e74c0d077,
0x1c09a1a0b88240d6506308b2fb24f9776c288ee0a94a5c86585b216c2f5b1b5f6367406244218c6024a0080284b7ad98a5197,
0x9780125c3917062ea7bd8ca5687ba2fca4ce2529873cdd00cbce23e9aa937984ad176bd16626aa0211d296180420842a467edd00b057,
0x1dd1ff41845960d0165a2d9fe6db8853149209f19d527330cc7088538344a3789bbc671d32aca10888686000205842a4f82f931c197,
0x44c4d87c5114e55af914b530555b524b5041d5ed454799b86ee830a884e3380020840111faa4878b900b8,
0x11ce4690e8877e2fe4401751bf24f85eda930b973a8ba3e6b4445305c13000008425221bd568d012138,
0x62c4053143aa66cef322392098c5fbba95376ea0a004fb83800008029323315cb13a4038,
0x15c22cad7b96bbf94812dfc83123d152439931f01a85ff05773a6b4fe932100254c5308000842541fbb6099090178,
0x1d94f8c781c26c56854e3b2b71583b2b63ca99940486c3f62082000421423be76e1113038,
0x6a2d133f32925cb174e9f340493bce78b1c43cd567990a830a3a300200802951ba94470a8c058,
0x16104e9913d551d29b6038829d983a75d1951200fba380010040152333529c888058,
0xc102a83060ab01280901fa0fc1e20bb252a23f3791900d510eea1c046000401525be6cad290198,
0x2258d62170832c8310e6be908eb704a370670d205e827fe3589b2b5a121284c6b000108405527c54c74c13098,
0x130c7aa798f1dca995044cc0cc182100001084f5e33549ce98079,
0x57fa2c1520e321d3ac8dadb9aefd476210a446521c2000400090fde2e4674b140b9,
0x27ddacef2f8ee1eb900abbb2e66f4ddc4210446119ca000001098fdbb04c84588039,
0x111074847f80a1db4a200e3cdd30b286ae6fe84294a221e9c00080200a0edc1e3244586099,
0x16569e827abf2482469e06538e1328982c8d33b9d55408c214d5800180210a11a0bf6ec1523319,
0xb3565d20f1b5c4aa6c54966a3166edcef80ac2143c19c00000210a12ddb66294f10079,
0x8c331dd2fe1806898a0d596672e0acc1329923066001080200a8f9bb25a84d941b9,
0x14d07027434335a34e7f1d6571029013095c00000210a91a0ae529cd18179,
0xd703663a6241723c6e041c9a15ed639926a0048366a5821080000a92e0b25678e180b9,
0x12a27b84296026ed90959fb50d1a399f74dcd6b084042aa05821000240a93deba5e90b94139,
0x8bd0309e3642c12a8da26bad98eb234c22806510e400084000a93e4c674b4c0f099,
0xe9592b98418b8aeeeebf2119860411bc42e00802000477af1bad5488f9209a,
0xcbd89bb6c41328bbf29a2c506433459468a100020004c82f992b4e78c9509a,
0x11ef1483e424d35279de85caa174d1422865967468200021085086f9bb45ca519621a,
0x120e4ff0da850c99776ea3b9980c4283468e008000085096f5b344a88f9413a,
0xa497632dc1cb623d64d691320d940b54e5010802000548af9dae4c80c1117a,
0x9f87629280f48ce57642d99181961c3ec0a000020085496f9726485068907a,
0x1c0cbf0e16443dbd6eb928200543baac10002008549f0592b4c70a9417a,
0xa89637ca359d013575502d34643243a74a810040100549f29eb156749900da,
0xdbe879ad6553b96acc84081998140802008028437cedb30424478a11b,
0xf34225362c7e3f1b6309b0a019a2084000042a4a86ed929505478c05b,
0x48cc092b53112d95ab4ac890b043fa94084000802a4f95059ae4480c0507b]

set_option maxRecDepth 4096 in
private def certLLRRRLR : BTree :=
  .shard [0xd68d5978da930f36d1c014b4fd3c30755273ba511c5110871b15c501f86b2a8282484fe4523b59afa9d48269c104e7fc3472e59d762251006a980000c711a12db22075,
0x117455b231b41a71922e8eab93cb5466e8d4a43cff8e286bd16b25bc0861274886a4b920c6,
0x7b63ab077639f8a6a9c88f403b693b12c6070881502fb9d24c337782da14f09fd85ed482ed91c0a6,
0x4f683e09ce5413a86392d723d71123f7b1759a0068854bd57b12d5c0d5c0c2c1660410420080223e66a111b137,
0x3682104ed533dbfb0f7cd442c41064236ef653eb269a4e7d49829be2637544868c067,
0xd6045638a732193613c3485f91a4cbea83023ea5b018520f72f08a68437cdd72c027,
0x171154c304a7a88901c07412c0fe81a20000e906d105169ecd4272d79685820a6508080220042a3f5464b92197,
0x79627f1ac877ccdd32c4ae0ed872502dbedc7e48e5917be8cbb1e2e523aca408fa88000230802a4b7aed01a2d7,
0xae228e8e4907a03a5230e6418056d62d1e112c839cc10292d6763e35ce9310422983140300401017a43c6cb941b8,
0xf3c414506302de8a64a2d120344207a9391495dd52649e15bbc9a08914c438400000231e0c070b8f96198,
0x620c3960a4c4028c0c4dfd2ee4023cad50f3dac2e910c09644384010000131bae528d01a238,
0x13f4d6e80a04ed0fed2459eca953f8cf6002bb15736b1cd5905044039304210000141bb23e68c0d138,
0xab96acb75cf023bb6462c04b5698b7503b9f469e52c2eed5908050e06b00a100021422bb5898c111f8,
0x2631384ab64a4e7405a4534fe800b5ab3cd6f321f72706b3205829e684044000421425bb64b0707038,
0x1cfe4b20354c25b9a7a508ec4c4d36e561d1112a8665a6b586ca046ad4002008401520bb62b9314078,
0x538104a8d5efa3cb00ca9fdf849d560c8a5e99c22bba5052284f93040100021523c17cedb181b8,
0xbdc20d2eea342460136562bb2ace8532d2c059647382002000421527b25e64a94058,
0x33019881c00ec3481a49522dabecad00ae106b172840000401527ca74dd28c0b8,
0x107927e4bf209e0bbd6fd9666894202be29c200000108d05e273254907099,
0x1c601c528b3a60ad9cbf17546f3d66a0c44108589c010002009719e365a78805079,
0x5090a5c944455876085427abbf0cab862111221d5821000200991a1bd6ed1721419,
0x4f9a3b63ee849733887cc6f5c2995bca044447541c20004000a109fb76460689099,
0x84d97b89446180f643ab25614f598d75e8810888be15c00004200a11e13864a4e951f9,
0x1f471d386c3faf08292bbc8f1e8d0a12e13d76d96ac4a9,
0x5324e95a8ca57370e0e0745cbabd7c686a2244133441c23000000a909ebb5499017219,
0x8511cf53424fc66d17b427dcef4ba8485301465c5821080000a92a0bb6270c13059,
0x46b435422986a3165d41ab33bb3862a0943181820004200a92e33d5484910179,
0xaa2306742b10cc3c28a71a429985f4b93d6b08884447585821000200a93e13d6cc4586099,
0x25e0e4c11a34c88186a118079f19a156eb9b157b82234843181821004000a93e5455aa910c079,
0xab77f794d616cc5577aac53306100b67e88100020084b88f5e365694f9a13a,
0x270cd4e5910f939ca30e5dbc68deb714223111844c100020084c8f09eb0364c70911a,
0x192a9f70dd98e1b5f4b533ca15a82e886b1bc0a00800008508f05bb260a4f1807a,
0x355204a9813584c49bd72ed66b1cf504c96810991210002000509719ebb70c570c0fa,
0x8c200bcdf99a173eeed662f981280a1e02c000401085494ed528325478b09a,
0x1460e198d685b9bab66691204a11372e10040000549719da0346088b0ba,
0x81a356cda25daf0ade50c4113ac0b40e00042000549f19b335078c911fa,
0xe5a651d6e848c835056d4c2c20800108025c27af1b314a7cc0609b,
0x4380d06824aa2d91b855616cc023c43408020004284b82f9db662b129e31b,
0x85cb40d628d6dad4687003190f95080000802a4f84f5b334a88e1407b,
0x986985bb976244b8d3e68002100021527c274c54192e4460607c]

set_option maxRecDepth 4096 in
private def certLLRRRRL : BTree :=
  .shard [0x93dc9f5a58e7c18605c5cc45d99bd908e66ab7158805cdcbe5db9bf109666eb745892d261a90806c92f126470a186f5e12085,
0x2c507e8d32cec42e8af659ef1a5611a6c94232a0642c08f44fda1adc00168a637249a7c0fb59f39d154ab4caff0965810f0a008840384680f1b9f316,
0x9275e345ad3c707a8728d1d40cca54932f1e2d49e283dc39068ca076524cc9b0cd3c22434c9fac78b9e4f59738475502e107b8822042110d44e70c0a076,
0x44e51811402b99c418a21ae45488822472040be9a6c7fe17971cd5deacc739d55c942001a160800188020bc6eb94a6177,
0xe98ef31be36255b4d1507b4bedffb1fe52114e6ad394e946700291b8470840001025bd78ad110137,
0x111ad5394196c91a079e4d6ca91d528b85e0be945b872b474071683e76e1719067,
0x62438b9e8a408a30d530546420c93a281d5942f3417734a4babf15e9ab3338880919f07084003002a335c90d91217,
0x106301b0141005883c1301d02e20128017a0fc4c6743b8984ac0102d80d62a4784f592d567,
0xb8f0c82d5839306e3ff4daa40405a001a7e53f6e19aa4e90f0d128,
0x469a998d5cf7b3490facf852312b89d5dff405a3f228bd1769784cf572a440316b030021080411dc2b3e58605058,
0x8421192516e632de742b7986b0ece63f0add7f6aa145080d5c30400080232e23c6cad118138,
0x80c17a2400ccf87e855c0e8483474946728dab0e0f68e831521414b800100c01323be689d00a038,
0x90e8419db5dd4b5119ba251a54acf4f7a351ddfc7a52e2ef204a1444430401090014213d70b538b118,
0x3367eb879dec317e0344adcdaa91a1e517313b9eb76ad07108518419438000080614254376c561a0f8,
0x8c754bafdc1d82ab33aa0e5e04f984ccbdea27e676e17c7822c829622c04200048151ebb64b5015078,
0x244a1e10fb610909c54a46412d40c5f50d7852ba7d946d523b72c50689108,
0x1ed286c0be392cff568a13cd63cc1d5908254ee6b040000421525c6547088b0b8,
0x38acc0af682fe9700c16b3f36c3848360e36419b598bb1f17bd9ccaca8140ac23040008501527c67aa0e8c058,
0x91e02087bd15f296ae4f26674f5d9d94088a20895c0008001088f9c335c88d8d139,
0x11126e82c4b6496959348191ace96e41f6221498be11c2000020096f1b294a40486079,
0x85231e11c9160ce67b423c1fa06275e6b6b5828406188dc18a1000010990debc6e9908c0f9,
0x214092943bb2d2e319c557756861210a21dc00080010a1059a73258a08059,
0x1c6d28d4b447dcb88e0354d0282cd84a63d2ac9944314a62400080010a11dead447ca08059,
0x5279d02e6d1c66b77ae43959acfc2a8f6702aa123281801000210a12e0b864bd4a6059,
0x231c6f78b4a188e9cc0c0cc823423d9798575a7aaca182104529820014010a905bb252a109f099,
0x3d9cbd6fcb7cf8cb1ab66782fa961136443405c20000010a91df3b64b520d079,
0x42b80986ae00e28ca1809f466284a1152a50a92e13d6cb559f349,
0x3ee9dcca5a8132138161ed5c7ad8a12110a6a9820004010a93e0ba4058805079,
0x7fb2a3020c26670f0d1a117575e35bd7450142204189820084000a93e53a6a8498a099,
0x1cc992e73c6d6e6f708908813620c108001004884fdc2f5274d1709a,
0x68e77acb6c2e2cdd2a65ed191604152168e008020004c8cf1bad3c6ca8e17a,
0x2f775605bd479a35a50f4fa974b0910295000802008508d059a74268a0d07a,
0x12fc17e8624d969d9a831eba215b44a1f03000042008509709eb8568c70909a,
0x5f1f6b93872eeaf9e0edce588404a3888e00002008548d05fbb62b92171ba,
0x6d0b2f51b90bb9e74bd403121222ae0c108020005497095a64664c090da,
0x1da1104cecb322373675e9454418814754e00040100549f09d335a5898d09a,
0x215299cc69b10c762c3b10ae28d0300020004213f78bd527446068909b,
0x24fcae68e95b5d0b3431135445f0308020000284a8aedab2283c58805b,
0x11b45a0559da83a1b056d40d2f843004200002a4b8cf59ad4c8501b31b,
0x4aee8060b16d1b0c6ae3d0040108001420bb70b91192a4c70709c]

set_option maxRecDepth 4096 in
private def certLLRRRRR : BTree :=
  .shard [0xe2c3d4cd89c6068b7544c07a6580081d940066980c878f512f891399b575ada85a1927caf40005df8a382b0b4aa93deae445,
0x1c5883111517f7ba121de44a3226599181e81ba0e026183a84754860381f069b074205da2d63324da4c8ef191a106,
0x16b01661896c48948258ca6650952c44a67c701376dbae8111d8853db0e99a507a3e7b9c5a571ea1024a1f50e10008110549e34508076,
0x22ed090548a7c9ea6a933b32f354620df6a915f81c879330d4010f7b4b9f67476548204181572002008063c070b5396197,
0xc1a1424a87b2cf172e6f4173a9dc454b666fa15b102014a07607ca6435648486087,
0xc9c0004ee38321fe62968fb314728a3698e8a380de31480eb001b104459cb437c080d78dd9cbb1aab2f99b288310948609442088284776e0b0f197,
0x462756953acd499ee6063fac9a568ea6836a89d9ec3605b7065ea435490f1b027,
0x191f3785449e289625922a68d447e900d61f151e2b62b5270cd82a4f64b4f1c167,
0x180ef3702a179d150aa72f8356026e68e323485473ae8d1ce87a981088d9d38041000210da2b4678c940d8,
0x2741389824c1611908bc014c7328c9450ad71e84a9bc6e76150e084f4380000046121e335488d95298,
0x4a9c9f6e5170534801c1270205cde02f74ea887383529868f78c80202040132137607cc890f8,
0x126753f6d9c611392bbf55f815365e03632c198280200040141ebb70a9309078,
0x31ccccd27f6a881f610310376ebc102cf55e3d54b898cb0058ca802100011423436ec57231b8,
0xb0823336851ccdb63f0a073f7a77c56a24861cb8b4b1539d7320590803ac800008021425c56898e8b0d8,
0xe17113b28b9824128eb89c4891992c01b4206b5f1e1558f204c40cd4b006100021521aa4e88a90198,
0x103043cd7a9dc5cdbc3c86d06e7c81d1d7ce6ac7735ac10913158438c2000001525af4c8c68a118,
0x4c7f01d792c438a57a7d29d6ad2a3a9527be6cb5599288,
0x9b8c76307aaf49c44c1118c94132e89b4ccd64d510420b9c010040007af1bb25a7cd10199,
0xcf43ab643476d9c422c69020752021eba91529ba6e18c507c390210100108f01e325a9c605079,
0xf633f2c3c04caa441a71880b988afd8f6b108884561582000021098cd4a23a5498e099,
0x52a65898918dcc4f6a127cd996507a53e3b958d00d1079ba061004000991e1343e68b0d099,
0xf761b7894002f1806442d3d567e6eed1aa840212a621821080000a1199b04e78c98239,
0x3238fb233e6fd04281ef55664aefdd84370805885000004210a12a2bb70c948c079,
0x87282d18d4dce9bd68740c429ab94dd8361188c0bea5821004000a12e33d62bcf07099,
0xad1c0420082611230ccd57362e49de8484c066e1c00080200a90df375299090199,
0xe507858669b3ae2119717994b9370c5cb3b678502316a96a021100010a92db223e50687059,
0x14caa173ca0908c93855ac26e85709cd930eec6d66440a12e05801084040a93db2f4a5c80c039,
0x8d77394a0dfd6ecd479af6654bcd74bd3c584c025e22021000010a93e33a5aad4192f9,
0x16a81524be7681b39369089b23bd87b35698a020e4322c00880108437cf1bae446c80c03a,
0x1c78189b408eaf5bb72d8b398129423022e000001084b8d11ebc365470b11a,
0x855830c6d20bcc4456ead32b21c1e6a8100401005082f9bb24678c9521a,
0x1a93014641b7cdd9b742f3afe5640a88890172c10802000509505fbb6ad11130ba,
0xd5760bc87c6ecaeb9cee6b590818823c18e100000085482cd5274470c120ba,
0x1a6903500eb7cd86874cb04ac7aca432217eb08008001085495161bb5470b941ba,
0xff76aa2b5252515d05d676b141aa1920e7010042000549ed99a95084f110da,
0x66f46d83eaf5eb4a233d9d2a1511102c10040008549f2613a6ec4c0609a,
0x1a9063229e1ede3031b254ae2fa5108400000264368a93a23a4868709b,
0x990ca7a3b532d0ba097052e85080000802a437ced7294474a8f09b,
0x173052b68a9ee515c6e10304bc2c5080010002a4f92f9d315ea0c9211b]

private def certLLRRR : BTree := .node (.node certLLRRRLL certLLRRRLR) (.node certLLRRRRL certLLRRRRR)

private def certLLRR : BTree := .node certLLRRL certLLRRR

private def certLLR : BTree := .node certLLRL certLLRR

private def certLL : BTree := .node certLLL certLLR

set_option maxRecDepth 4096 in
private def certLRLLLLL : BTree :=
  .shard [0xd21690b491a48d326993601b000f343980000000fd43e801800c13945c80c00602007f8bfc5c60d21690840110000800404f117803201907f9fe8ff47173491a4814a46500f00781f88014009c50d3269907820a10507083601b00d20690447e2,
0x1be106120837fa0de41ed8237428e4f80b117a04a44ddea3e3e3ac59e8f2968703654000d8a12c41945a105a03043746910d2a93e53a6a5,
0xa93322717cb90ddaf9e0440130fc862f468c284ac83cb9d733b26f4a159989da741a12e899d9dabf2088315ec2484a0005070b9385096,
0xb8066c5021e9330981aa08fa89b852b2674f7c56c7569651db5049817d49ecd40e0a6,
0x109184af256437195ecacc6e0c7163845b98eec768b449961cabebcb392b04864540006100423c264bd409117,
0x7343669e48fbf8732b262b281469139a06f27cc8f1909d26028103639226437ab960f187,
0x2c284135effb3393db412ee17992851206e89d0710ef13b89f43681eb0fcd283f57be133815681465f02610441180284784dcd96297,
0x2a28f00d00506085c4c6ac64fd809cacc3de73f34b8eea99d3482856a436e78d8d087,
0x83c084156eee14d5367cc440031a5a83e5142953a9160c667e95bd11b1dc50088b327000410062a4f6e78b0b0b7,
0x1ba03f3794b2de744e1e6c1bd4740c5d3567d9da28c0858530023080010debc6eb8d96198,
0x7d78cec1ef11f4da061a23489840e97d602afd11daa5020dc6e95ccd9538442c5eca04000844121f2c508cb0d078,
0x8d5b034940bec0038031fd607d4192d5cbae9ac6d0288281f038000080213213c6688c91078,
0x4dc393c249354bb532f23f101206b50aaec172de97e15e728262054d4388200002141f385c8c989098,
0x1e70cec42c2a89763daa4c9f2c98f9d4a2deb32b638f1408056163002108001423b05688689058,
0x825b10813126e1e82c1839a9c5077bb68564f6a095439ccded5865d9fa16959408854d438440000a1425c65eb1195198,
0xf0ccd0bfabf101b4a2a0953a691621e6a5f7ae7d4c0e14c0e8bc44046008001521b76480d18038,
0xcc25f53abe6580900843bb52d5d1e12846065408d042008001525b25a84f1b198,
0x22a937b5df275ccf4b0c711560cae65add1a608056e8c040108001527be74dce8c0b8,
0x22502e63c084ec8eaa184552a463b708b7961ccb0d2231420010800107cf19a23a6cc0d099,
0xd0d59ea9924a8f3e2b355aba64cc204a0f02e0000840108f05e325654990059,
0x66496871b817802c23d72a1db13617c719cb31a3a2954153109c8100020098dd6a6427ce0c0f9,
0x70a38a4ec4e103b29d9a184feb2d03f48c60690991e13764c13243e9,
0x1cd242e2da6c911bc652e66bcc5c5201486735c20000010a119dac2a5070b039,
0x1664b615581c34619ec4f0195d58f9b9a9a8c2028b885861000200a12a3bb6088a90079,
0xc852f9a50e626716848f509757c563d26755c8168903306001204200a12e34162b0f99199,
0x73803e932075319594aca761786ac27bd0077ef83af15ab86442846029821000204a915bb25a992141b9,
0x796f08248408ca94a511eba92c7fb1ce7563df9a28436640aa1860004010a92db33427ca0a119,
0x128f32ea9453591e84f8387a5626f35d5089961a24e0a001000210a93dd2d406090d179,
0x117f403ca1164ecf02823356c6ebd6ad0660c51107221800004210a93e33d6eb8a87099,
0x4635e18c4fa076bb994a12809952e10800000447ae16aa4e88e120fa,
0x6992a216fd643310bc1736306ad846a4651d4ce500400004b90f5e2d4c7ca8709a,
0xc6802d2a100a8100a3c5d7356309502943710e008000085084dd82a3a6cb0d11a,
0xe444426af9348e82c1698197846a00040100509515dae5274d1017a,
0x7438d654109ccedcd39ac20a1102750e000020085482fdda94c84b8c0da,
0xb5937391b1dde8dccbd63dc50818a15f40c1084000054951ddb25294c1305a,
0x7aa2619b6c86989559d19ef56321292a21908e00802000549ee98af506478a11a,
0x18a8da5d50f1570d6e4a465922317c0800042100549f296ab485c68609a,
0x914a40f76e0886351368d59c108400000264682fdbb1588cf191db,
0xb81934c0caa4cae555c0b843843c584080200042a466eb94a33a54a0e11b,
0xa83c6e1f8886a6c68b68cf1a0080210002a4f94bd51e385460703b]

set_option maxRecDepth 4096 in
private def certLRLLLLR : BTree :=
  .shard [0x40ca2c923594d051c1872e3957c4113491e90d2ca225a61893a03371f82b292b43d4a4849607a7aef9cfc9e790e11992c5,
0x3c8a5d89bf125aa41faaac31ad0d9c47c3713711becd28ec87ee1a82530c8a7f14770c909a1a6,
0x5e83003e697d167c22b4e3355e43c229503ce71104705781228ce1402345c1efe6709ac665cea0823620c1200201854569cb05096,
0x374a7f195ccd802acc90dda1ae24cbadd4f000c3540dfe7cbef44accd1ea822c1358808820006213c6ec918e037,
0x1468d4786d44110f4fda2e5219d45e47b47cb88cace0f40ed8b2242d6060040308025c178cd318057,
0xc069be82333f5ee30066f49bc8e108fe71cc0657907f4acdc42310f95610400084283f76a890d197,
0x1efd2c6ea783536b8f50b844cb85a8bbaf922f504354907ac1dd3d0c635d1db1e442409a846004204802a3764a0e9a2b7,
0x234004875cca85f71b4608326306302c0a4e48b0c2050aa4a7eed5283a7,
0x29a9b14c3800088646d4fba95c1a9d15d19a8161621c800008020f5c333a58788058,
0x385e8e2851b8af557e4be808d4958e51415bd7397980a08f1630021000291dc325a80c951d8,
0x5a804586d6f010c22441a0015a52b8ef6b91fb869ad8da08908fc0b0422080012e2bc6698f86098,
0x39721771104a51380050f977484140c8847480849153772becb321918012dcc0a046000401323c178bd112118,
0xbe3670c78db4f16832529f53184647edc9b24034213f76d898d088,
0x1d4f909d524a10207528f54a1ab4d7c0c3240d4a0001004214254776d5708038,
0x307223be54422c16bc46b27c8b05b863e9946ae1f2328c9e333b5c242500d7b00008842151f3764a5315078,
0x90ea82a31abff76090ae53e73f389352ce36bc572ebb266ecb1e29fb697be6ccba0510446303006100861523b75c98806078,
0x4b048adf9723305889e4157e83e1185621286a1305922fa3b227df3f3cab8b2108229c83046018003525c666b9324098,
0x4bc7a02abc1689f40fe9990a70d50758405eaf192bd12202346eab800008021527c97474b14078,
0x3b049d6a145161ba982a49799437f93d8cba835af2f58f8cec298ed0a20f38086310020088fdc33549d21e2d9,
0xa88f2d9b71317c793b151776caaf5444084334e5c0000420096f5e36568ca88059,
0x3320b814d407e14816a0d6dab6698537389865223e22000080210990df3c66a5111199,
0xb4452d9dc496e7600eeb1de2ac397a14bbdad95866103d99500080010a105db25284f0e199,
0x7b01f418952c01d31732b55ad667b5ac384228444435c00084000a11deb768b911f139,
0x1b0a56c85c2675808168251982e3dafb9096665a09906846401000200a12e0be70c9595259,
0x97613c60571278e0bfb83bbb971af30a104253445c20080000a905fb75c8868b119,
0x75d10299e41283aaba96b8f5558363d11c202b029800084200a91e0bb4464a08059,
0x4c95d8e1371ea3888c3ae0ea92e2b65a5068a0e9,
0xfbc6764d5ca5c2181fe2b8541787767eac8890847ea5801084000a93e0be5e58785099,
0x888c8bd350fd469d455931982f2ae596039223195c00080200a93e53d5aa898a119,
0x2d95f9541aba746f19b85085c2aa10c100021004886f99ae52a0d9623a,
0x54b8b7daaa155760caca886b3206e628008021004c8cfdbb1607088b05a,
0x7f320e9778e6aeecd77ac4fa221b003022c00802008508d05fbb6c84d1809a,
0x34a46c2234428b3d53ce239eeb66cc329064146fd200840000509715b345ea52a237a,
0x9f1171897a4c611b9a4262a98ec058dac6a00002008548ec96a8325478c05a,
0xcfc79574412fcbe8abc28bae90c6532984741600042000549709b2d4a90d1407a,
0x9bd5f63b09722d4ed57857702a42a1070ac00802100549f09eba5a70b8607a,
0x1acc014956eeaf16c0d8c1318f98500000084234378b95a7346068909b,
0x5226202fea36aac2e4691d4a000401080284a8eed6ac4a6078a0bb,
0xa4aee72e6a7dd0971a0e8094d422080210002a4f74bd49d3854a0705b,
0x1106b96a0388c29d31e558002008401425417eedaa22e4060505c]

set_option maxRecDepth 4096 in
private def certLRLLLRL : BTree :=
  .shard [0x42d9d4d0ca75d96098255f05509b0c86581085a3a92190eb92c03042be4aa336090c3025e38e0e19a304a618f2a7040d0980931a16836431a9fd2274a7a5b9c1d02457022400180e35138c0d4,
0x873079c0c5ac302f6afa3282950596c4c075a9a3691b5c2ab4eec2d89e8511191706a10800201427ae19a7496,
0x487603c600aa057c8d622802402d4002301490b30f264379dd4038d006cc0ccf974d1957320429f2ac10140110508ee17294f6,
0x1ca09521f338fd23905169813b9ab0e153f8e7a8ddda9d4a4c610c83384008210041ebc5e9cf16117,
0xe2763a2d89d082034991d215a68f91b4245e28872611026ee9f5c7f666c59d8884018b060840002c244260a4d17217,
0x14ca816d3be0c6fecd68baa0e1f721858c339bdcc73846b3888b62f3aa79f21758434c8578810400084a833447c88f097,
0xbdc97995e6cd6fc4e5a58c9ab8bbba3931e241373c26a15e41815fb8bdd9cb027a9e54050c29600421400284b82f9b302b7,
0x4cba64665132e3f888c554423924daab047e4a56e441f676609d1548506715599000300802a4686b5385057,
0x3689ba4d293548421ab267906c20d250870aa320c52d887a08f820624d2a4f84f56aa067,
0x79c9e1df46f394021d55cc21a85010d28b59e97515999848c08cd4380010808111fbc6664b11218,
0x9559240bc10a16523f8885baa55711a733441d7deb7144088dc838020080012de2a366090d138,
0x41d0cd0d6f4483e5d884ff32248c6e8e6b73711401447b130001080213233d68bd3a13d8,
0xc005ecc089f2078a8dc9e28d8d0dc46d885088b47650f6b1a05028fd63800100121420b35c88c95298,
0x6cb145cb1039587003189b515f0fcbd4205f423c16ec5826148,
0x466a5b80595012f1555f0bf592c344af6a9cba10d224641c04210000151bb23a6070b0b8,
0xfd63ca959829ee203e5aad8db50df77ea451995f375ba26f04a10461530421800015233b62a9317038,
0xf996041bf2f5a3667568de0b9acf8b1b3b728fd19850c40ca8b140100401525c15e89019218,
0x1e72e7092344f123a91163c0c588faeed4bab10b15ab8d6d4bea84611059c3800100403527c574ac98c0d8,
0xfe43348128e84ed713701244fe0a57bd326fdfa560942142029d0008020085019aa5088e8c0b9,
0x3681e3edfb441973a06f5577bf0650841511b9c210000009105f38529cf160f9,
0x8b639806e42ac2d9411e319d6269ee488a1424ea9c000802009905f3c6ec94a60f9,
0x1c0a58e5108ae1eb4cf68ff8ebe28668b9d8537b5e14111057d1c20080040a0f5a2d4e88a87099,
0xbff37c7d73b0951a73768d37a488399f94e32aeace831c06715000004211a11a1b75aa9190199,
0x2a6934c2bde447282264e8da9ec1633ae6b1312029c1c00000210a12deb864aca92119,
0x1f3b3c21aeb8971a17a156ecd9cb7268121084799800084200a8fd9274268910039,
0x6bac4d23c699678b965911a2b019da6992cb5739ae65d16b08a190d8d1401020200a91a0bb6cc52a4359,
0x172c2853080f864b9041558fb6a92e0bb6c78e141a9,
0x8c9864054cecf7de1c30bd85d1da7b4a1081d2889820000210a93df2e4c64b89119,
0xc0819ab488f350510a0ad8e47ac48f5d0d8fbc81150472a5820080030a93e52a5078605079,
0x3cf12ad01e29b8c5ac8f200b650bbb50008420004782c97a9506890f09a,
0x110c0707e10446516a535e835cdc091a889c62e000020084c84b119a2c4460507a,
0x5e3813e0660bdebaeb1a15100614b58e10040000508aedb292e4460607a,
0x70a30786250d372d434b3123b0919f08000401085096f99a94c74d9809a,
0x131449249c266ecd7e762d4f2109ca11304c00040108548b0df3b6c78c9809a,
0x220260366c7b9290b297f793b01d087bb08008021005496f9b22364480c0ba,
0x253d5c0da25dad49f05b314a8901826a,
0x16ece931ed6647c9794c50117485210040000549f29eba6e80c090fa,
0xdd065b562b8e05e2e072c542dc3200021004284682cd8294e84f1807b,
0xcf14765ba96a90d6192180e54080000842a4a8f05db25290a9005b,
0xd2048ea4f9505d37629521416b]

set_option maxRecDepth 4096 in
private def certLRLLLRR : BTree :=
  .shard [0x24400d096000ddb043086c81a670212300604b4004ed9218c3600d138082b4030ab026a95f414203455e12e4ae0fc2f69cbdc46dd02c0b21fd1407080021a89c508075,
0x24d817e7a6bfb0d6e6792ecb818c5235e4cf3089b346b816bcda12f89fb29f0580aa86443e34b78d91981a6,
0x219900c301dd27259cbb93905c51662d41b141108f1febff1d8535848d348c9eab1394e5486a8d92026,
0xfe972d79225601e9b2a2e205c4ce8275056f0346f50ca8f1faa953c43808ddc50040000c223f78cd7222b7,
0x11c1db4a8400b8c647c951495a0219e483783aa47f80263b12495d2371631f5398ee5d5a884409a62610401480263760a8f16037,
0x570bdb15125b98d23ef4a9e2ac3f82808744a95381cd6443a75042d1cc3700bbe4d758dac89042be2700820404284660a939d257,
0x293185c81e802915ba7d4049b11e6c241880e6c144ad63b304ee35cc44481dc87008010802a3f7668a0a037,
0x78e822cf08600863a9fe5ae52b8b93f89bf800002d457bb2e6738b0a0a4443f06084300002a4b84cd4a6437,
0x34541495153f88bf1e51c006e92743c58829d752235e722e0eaebe344fd761062444c8304800042101e273c64a09078,
0x1afce3ac4c8362b5a6b0a664d523ba279af72b747e104065508c0001180211e13c526098e098,
0x5674cdb7a5e0cd2a78dbf1915e35b4b531ecc240a69a61da227919a9898dcfe15a2a284418b00001942131e335c74d93198,
0xeb65fe8bea3787cac0047cd8da136aabd5980230e21380210000141c2d4e88a87058,
0x16a13bf062145c2c1f16a292efbcc962ef719d956282a440cb83882000021423345a9c707098,
0x13185112392d804e20ded5b418a7734484ba77edc6168b0850cc802808001425be5ca5314138,
0x6508c7d8a8ead96421689a927c2d11dc9abb4af4b5a399080508a63840080401520bf649d09a1b8,
0x1399c6979562282d4803880cda4b03d9ae4ec69ef449437294322503338c2000001523c276a8e96298,
0x5500b3def63b4121cae85a514367727ed1fa6c6640b36ae5df870625772b09487223040008025527b662a0e971b8,
0x4ed0dbc4dae057974dda75e2e81a4069df4b7b292c40a205c63040100021527ca7ac9421078,
0x17fd157103aca54a69327a98e6d6fe6bad5da7d5a70044c23409c210000208d0de33549c80c0b9,
0x6664add1028c31fb4d18e7998ec62e4ac28604455801000210971a0c078ad321179,
0x1fe722934b95092120f44381b3a8937a3472e2814ca63346000080210991d92f589cc951d9,
0x55f5290a08614b7a13f0f148beab7a10ddad5898c8f049,
0x20565e86451a3b2d4b960d33d2d4ca2102f0aa001080010a129dac44606890f9,
0x455b8f32190e99b98c08ea320cc0a17771701b621a6b9a29867ac2402080010a12e2be6cc15a2179,
0x463513a6f12db0f03db470d3d737b14e891114c42c21821000200a909fbb6cc5297299,
0x4c485253219d61a219102bf6b1d87309323aba021080000a92a1bb6495217039,
0x1ac6b6226706d01962213f220a435dcce8d6bea024a82635821000200a92e3415690705099,
0x10a92453368e1344f07672d4aac04646f21821080000a93e2ba6a6070b099,
0x20661bf37b392009e5995284512bdede9e9aa68190822205801084000a93e54574cd69c319,
0x7388db09daf48f5dab610a4a0a428d0c100401004b8af9e335c98d9823a,
0x9c0071432e46c9ec1d81d7d18ae4611052e00040100506ed14a23e4848709a,
0x121680107d01e5637bea5a78284282538a0c00842000508f09c2f5488e8d11a,
0x2d417929c04e32be15fc535aa1b3aa58cb301184a80000210850971a0bb70c571a1ba,
0x33547ca73d7f743da441084d4ac0e100000085494fddae4a68b940ba,
0x1922ab776ef189c2021152740e00040100549719db6283448805a,
0x3841ef4f0958fb4e1d66f5397b67661db358888911ce0c00002118549f19d33528078805a,
0x51138f132d75af241c0642c8bd940000108425c57cf1b334a7ca0803b,
0x939669d3286e21db1a098c84200420080284b8ad97a93c4480c0fb,
0x5ca5c105e6f65434a1b05221d547080010002a4f8af9b335aa0c8c07b,
0x578bb062c29b294989730040100401527c682e9aab406458805c]

private def certLRLLL : BTree := .node (.node certLRLLLLL certLRLLLLR) (.node certLRLLLRL certLRLLLRR)

set_option maxRecDepth 4096 in
private def certLRLLRLL : BTree :=
  .shard [0x1c4000800438500000006253a49d201b21550aa45622b02881446a2b51607f03f54baa5dfd2fe96a4352208504254aaa55fcefe71f0a7e53f24c22613ba1dd0f078b084,
0x51879d3d082329a4050a8721d6ea01cfa8e49aeb1120607e49c80c17e0955222c3bc927087c28feae3a98b0ee8e8bba2143a52e318006003e78ad390176,
0xbb05c324a52822954a325793f6c140619428aa0da00439488af4dca41b2f4e973bb08d16aa20893e0c118020405082f9db02d6,
0x96d8eca23452331b91ce2b8cff3e6a59cc3a9388ae832cdc62b630a3338dc0ded68d549f1950c0a6,
0x112d9428c51edef273ce3d981110752deccb99dc97e68cccc0c54dc87d538d861fe8b8c41e7bc2e6a6941087271844200024335cb10130d7,
0x12376127319b212cc651fc3e62ca1a34748a3283607f478637db2348b408ea980800008c26476ec901a2b7,
0x10d23a55d928b8b5330c4bc4bb85b523a66ab17545e5bc483a03c77d60e551e72dc89042d4c608824004284b6878c90177,
0x2f1435a5b864b88a03464daab08f203287165477852af672cbcbca50506111e98082010802a465aad399057,
0x9a636b80c1acca3600928659d007031b40b0da6d5d4d11dbea4f7ae96921e7,
0x1b55271bd58d8a617a40a0439ec3495ebe615230b1b54f7a9064484e3384010080111c32529d20e078,
0x1c60b25055521a145c41217506b53582372e7a94110503ab8000080212213d78b519a1f8,
0x3333e5856ca2d7d0c54cba62c8254ab33a53ca8af4060857233840000021321be66a4f09098,
0x188d265844311556e7dc951210970d0734ad3d0664c675ad66ae2841286343040000c2141fb44678686098,
0x1238534917c06e4c879099fc77c1f12f421e582a2bb075bd6108c08e8ab800108011423bb6c94d09078,
0x1ce4a3a2ee018e02ae7351d97740c501400c23e97a3570af8b7a8064414e73900008021513a43258a090f8,
0x5af2141374dfe4a90729756e47944cc8e874671ebf4a5948c404c8b140108001522b74c8ce18038,
0x33a13083f73c5a560fd90f6955caecdaa8dc5ab048408c54040008401525bd66b5522298,
0x1a42f0a5c738f40c8bcf7c029b96a0e4f4989dad099527c26ccd018128,
0x36c11147567b62dc0d79d95c39ea8428221681c0000420082f9c2e569d115199,
0xf7e78c096a1e4f933581e2e0b60dc6d6c45a29961e2a00008420090cd729507498e099,
0x26a24392f3c8995b6bd99651f915c213cf4a758ddc880a108d99c2000400498f97274480a88039,
0x37300084481e12382a82e7924c0b91a39ea2c60d531432b1820004208a0dd8aa4c8cc91079,
0x37a31281c2260c1d27e94f55911aa3377dd1e91144808fc182100c000a119fbb6c84f17099,
0x8d6c04c63c009430a94655ee9065666d34482310e000080210a12db2d5878d95299,
0xf754f30499b270b56a4819e1b61fb29ac60b612218ca001000210a8ed8a63a70b8d0d9,
0x79f852e152a909430a3e5d6679dc53880310a7941820080010a919db6484480b0b9,
0x14c95323b12a632b37d07402ae14cbb366c9d8b144380ba2615441004000a92df26487ca07039,
0x1d514c9dc6d1e6cf4b316174981a9cc43a9a06f66401000200a93deae5690e8e179,
0x4821eb4ce8a7149c4c997b4c53a93e34174c579c189,
0x41a16d178657ce1d4bbf0cec10a08c5aa0c100001084686f19ad549cf0d11a,
0x2bf8798c4b6e38cc55c903ddc42eaf04611623aa2c008020084c7adda22365470b09a,
0x32cbb345585c0b1daa953863a4062ee8000420085084fddb6688498603a,
0x9b1000aac5dd4d5dd189eb150cd2046318a008001005096d97a94a6848709a,
0x42b2cc52e966e45e1999db966c9422a0c1664e108000005486edb283a5478805a,
0x6d35c5c8a23fa549aa4cdcb03631017ab08008021005496d95a8345458803a,
0x40a93360a8a39478549ef992d569058508a,
0x5a095330ee632b6c726af3bfea9831100a850ac00c02100549f29d353a5c50507a,
0x11762161dd1b095a88c45dcec10802000028417ec98294e84c0e17b,
0xd7760b96aa65192ec60818f4000010842a4a7aed6a54470b8c05b,
0x1dc80178aaf56f958216cb108ef04080000842a4f94f592f505c48805b]

set_option maxRecDepth 4096 in
private def certLRLLRLR : BTree :=
  .shard [0x28a93fa8ac86104b27243521bca76cd407263132fe989c35623d1b64cc07406130e418d04a6519b40d49cd1e37a8174d4aa3599199a72a5,
0x4ccd0ece0e07c00445be3750a1a305b2e0210440d587d821a52c16b4c48912723bdf800607a2d0485e68507086,
0x8659f4eea4f70db57d8a35727147597263223d9a94862e184b525783df028075357cc0b0c886c547cb939c286,
0x26a8db108b30d80618383af7079264d0533515b82be27a5da4b51a5e1be2a3f7ca9d650f450b01916341000308461c068a919e2d7,
0x6c2bbe08bacff0c3c234710d7905904459a2bf73ef9d965c682f1721187,
0x231afcdc73424340a3c8409f48f5c9458a013b85fb61a5b8a974b78eca1d93a1cf7aa999b9d85080a5a561000118c28427ee192f4f7,
0x10e2091208c33468b2d3c81958023e0e30ae848445e1c30660cd654a72ef0b300f9d4080030802a3e569cc90157,
0x1acae7a5724b04c0b0ed0fe1531ef91a22651811be18acb18fe394f9cfa1ef5cce35b9744a0408d506084a00082a4b6c94e14177,
0xabf6080591aec00657c9e898a72728470d348753b30fa1d58b0a21652b802008100f9e376498c98138,
0x65a349cc753e6b3c423cd38834a872baa31fc56f619dafd5c2a02864430423000011e03452a0f920d8,
0x13b062979fb0ec230e1979b26d5992a8d1d69d50c1ae79c769d1405005752b0402004212e44278ad3232b8,
0x1f3d39d7e387c5d9c64f01089486b100668111a5f28fae415ebba444446943002200421419a74460905078,
0x3bd1a40df1677b741b3cafc32c261defb00d607bb26b88acc9726104ce08c042000401421bd5678886098,
0x2208fd44f28712988b4445cd460944b6e3fd425b65ea529e208,
0x5ab78699556ded4a8e6becddb095f0b78d569546734fcd36221b587c1c84000880151fb3549c68a098,
0x71eb50113ebd71e23a98dee58c11207d22ee3cd5c6eae02a040ea43000108821523be5e88e8f098,
0x3625c44c72628af6d04a85c3f09a3de555cf57297a4052200d0b002010421527ae5688e0e138,
0x147d9fa2d001a0f1e390b5c97525b07ac5372b3858f216b35e83bb9050c44798b0c0000421527ca6e84c0a0f8,
0x1e60ebb3db31512407cc1b0435035ab0e5d7168951012e318210000108cf5e374c74d95119,
0x89ec723d01a35ee11f9017cbd8859caee95e2828410beb1c010000109709e3666a5298139,
0x25e8a4d67e049314e5a32da468129837d624010000109919fb45a9ce120b9,
0x4898172de5bdae800c1224d339caeadaa641520060d5c00004010a1099b0547cc98239,
0xbac8089431a802da5f2e9a969905302f2e400080010a11e0bb70a930d199,
0x53a638ae8611c3294a0085c343379dcbcb1131102cc5801004200a12e13b6cc4c110f9,
0xe5893829e55d866d318bf0c2b96179395e37ee4051181681c02000210a909db2507470b119,
0x3c9c0620c011a1e8c7785aa1562bfe69ddca525007031804004210a929db15064888079,
0x205cfb8129c4cc5ec2677f5a77045e1765ecfd8cccac1422a7c5c01104000a92e33354a0a88079,
0x5cf68ec40d1b83bdbd3cd2a08a07781801080010a93e13a5690a90039,
0x2478ecc6981eb8561e3abba0ceb91105142c09c00080200a93e54166b8c981f9,
0x6964960cfc29c5d6fed128143403e64c100400084b8301e366688f9529a,
0x26822e02fd29481a020e8d4053376909b706906d41f4a4000821084c8ef9bb2609921507a,
0x149c5ec9aab0a9c2a442a04ddc79cc6d8910551d1cc10808008508ef5c2d569d11519a,
0x62af8d75497d9c6f4a191d3ea9b94d2189838800800108509719eab4674a8e11a,
0x2362de859830486a82ee427af1f1ece852c0883f52c00042008d48f097a83a68b0f09a,
0x57f87f4eb49dcde15eaa511230910e0c0004210054971613b6498e1119a,
0xec2e8a0f996158392955d0aed163018197de0800840008549f161365ea088c0da,
0x18a4c4c6aac2654e4eca4331883140800100424437ae19aa3c70b0f13b,
0xed1aa6515795cc180d8c8398500000084284b7aed926426088b09b,
0x103e390bef2ceaa39804e2ac43004010002a4f84c97a94874a941db,
0x3144dae1eaa4c6e245f8708420000015254176d59283c64b8807c]

set_option maxRecDepth 4096 in
private def certLRLLRRL : BTree :=
  .shard [0xd603683574d9a3f51f98f2c79245822b3570d983f41f90f2879045922b8fc47e03c71e3116c8b518b8c546222c31608af0ee9a8c1ee707cea8ca23d5a0290006407ea8c98095,
0x91f32c38ab7c88d6df35793244b5e837494ba78938bf89210415ce4f2898a172d11f0708162539eb54c98f617bd9994085310c1000450a4468bd49c256,
0x11924d6bc240a4e882301108a34d86435afa8c14bfa608b49541f1a128846b0b9c58d0f3911081aac2c30240008509719692116,
0x3175349118922a687925a2f6c7c096b0bcac486b5011c64a93190438042613d56e606668aebdba88222bb861044308020303e68c0f157,
0x5e3f0a451e2442941a9b0e448968306887c174e660a33ef157e8af51b1a424437ce172b2e7,
0xd836b1b4fe074e1e14b2f808e02d942184d23e8a742ef467433f672d665cb3852001d15700424100283d76d0f0f177,
0xc939d6cce5b149cd6494eb2670d8b4e62a423dcfee60914f676285eb4680228bab8900c010002a234068b09077,
0x775c6edce64c429e07d0df50ce4c7cd8e2f4c122b192ad52a4c251221dd9721207f33ba6a477cdd716067,
0x16488e8f47102aa59ec65c03558dc19b8ac61891521f2459173b2cbca4622cf2baf6b54608630c18e95008211082a4f94e8e0c077,
0x3a79a8f1803978f94e8e425110b3fcb008b498bc0f18851aeef9b40ae7622d10463440401005031a03c6eb5526318,
0x1212c3c268c40e0fa22d8f5296e71ead6b0110a08f18b8001004012e0bc64bd315098,
0x1dc005870f037810554841a77cca31aec4269484c2c5e2d4800100021323b75c98c95198,
0x4fb0b01007f350e94d50021d53b5395b355d1acc7376285040c18b000018421421345474b90078,
0xf2a0d33e8dd78129752bc99d531bf9a8331c3b4b2e55a009615c840020080214253b6a68788038,
0x1322241f9d50e4b54af9438ad0a39165a64eb4b5706eec7a909184438304200040351db25074b8e198,
0x9aebd59b695f260445c65fb4b588d27c79181d4ed14c399756ab21c08ae1d002101401523a43c64989098,
0xfbb3023e548721d2daa7af9d992cc21d33a13fd53be6ea94e8d1a02840d3b800008411525c276c969a0b8,
0x1ca82571d9b97d01d1ec3ff2973bab66a981802466e43840100001527c66eb8c91198,
0x692430cc000f805339ac1168a3129182c746be6b7ad89ac7090a942c0580110420088ad4232638508039,
0x24bdd0935619c388533cdb96df21e218d91763398af5c1220c8a6a1841084000910dc33548078a0b9,
0xec082031aa8d982f3425f42aa0b6c63cf58352d3c1435422e09c01080800990d9b0527090f139,
0xfba2de2292d6962835ab85dd6668842143435c01080000a0fd82a4e5888b0b9,
0x3ae9e6b2eb2fec178000a7f62ca89e1846b930b5fda3a505082b509820180010a11dda6304c686099,
0x4c0c2e84d10805b29bc88d8a10fa88cfa12df3b6cb0f19289,
0x1e490e494e44462885cc58305e64d6bbba3ba5ad3c0a2600b405ca0004000a8fddae487468b099,
0x1917088edc23819b37184782761e932b3e74de584880eac6420100200a91ddb6484c80a039,
0x74ca3349c193017c4b81944845dcef459c7ad86e650882230a5801008210a92e13b648501a219,
0x2d59e4617f3d10019ac2e587d5bbfae71020428645c00080011a93df3a5e94507099,
0x26a33ba74204a7d20f4e318372eb7388c20247e35801084000a93e53554a1093119,
0x17d0ad55b1256d29d2bad6cc1af10a4a843884e00002008487ecd4a23e70a9405a,
0x5283d78fbe0406b34c86f5bad589901b04a,
0x257c9f25b6aa783c0abb9bdf3aa428140c0342c10800008508cf5bb04c84d9105a,
0x2339aa93f9a811ebb4be172b4082906853210040000509705f3260a4f100fa,
0x922394066dcc563d5fcdc3708542024720c00842000548cfddad4278b8d19a,
0x22f469a7bb42be65a6cd64d0ea82601ad16335200800100549705db65284f0b09a,
0x1cf8000fbf18fbd00960ead758ab5f03197003f40800840100549f05f3662acf1719a,
0xca22bacd9000a22ad8953dae46142107eae00040008549f2a2b35a8901907a,
0x1182a53e73d73b1022c284fa0700001004284784f5db8629888807b,
0x20345a6ca6485b3652825b80b60d4084000042a4b84f5dad4c84e180fb,
0x3b261a83854da3298d65c80001080212e2be78d95a2326088b09c]

set_option maxRecDepth 4096 in
private def certLRLLRRR : BTree :=
  .shard [0x1ef82a177091e2d39144a4cc3208fbb9ce468da97700c9006e0316cc81218ca32863117dfda8e87eb824158cc0855628da184a36a91df375c5,
0x21990513ed87a009c7666c03d69c3231f647c0d1d264ba6b2a8d5448a9967ab411f80d6b81d35e8dfaccec8d6b3e05a0095908e020029044c7add6a6436,
0x25b8bf976615e42dab022b5cb757f0ecd2bc05b160656a423a1183ec1780bca7d80c206022b115c12d0818405496d9011206,
0x968a731a7715861db3b62ab02442f04662bcb665a6032dccc8458b669a00d19a81040008423bc546cb10137,
0x55185a4d526f54b1c964290e4431934fc43e7030ffc68a16139e5e91090deb39aea93f29611808d07700481008263f6ea8f9c0b7,
0xe1203562c4bb55453a914d1ae54b49606b91cc66948d8454ad3656b3fa9be2d5c2122c060e900001180a847586098d157,
0x133039c12d55844eb3253f001851c809ecca565e5ce08310eea4276c90a00e7,
0x1714c843f817d933a6023e469d9bccb2b30c99a4e764ee8efb0320a460bd07280010002a4f5280b090f7,
0x2039a8c5dc04b16b94fee01830b52a169ea25dde92a20a2c674480010006109eb8669d01a078,
0x11b378c4dd6170f5c1fda6adb0a2362472ef157806744f1208b9698b67059ab41121e214006008021219b03440505078,
0x268889c60f0a4b565f1a1052ad3285f5e89e14329193bdeb16829cd826c48418b80211000131fbc5ea8f08038,
0x3cf0910f2767618c52a6a3806eb295d2cef47a825108616380010040141eaf4e88a88058,
0x1fc98223b233d28f2fbca263cac7a8cf0ed67575960cd39714ca00bc440023000214233f6eb0d18038,
0x8e07432b41c0a519e172f83c42eea3aa3e82dc23653f6b11eb97999501054383042010401425c266a8a09118,
0x26d60d950b12320472541feb0f0ee0cb485bb1e7335d5661366e830a40c1932420080015213d6ea9411118,
0xdaf5cfc1ae07b35487c2cddcf0d63b1408a04d10b0020080215254376d5098058,
0x415d040a564f4b0fcda2e4d3dd00add99527bd6ca0d11068,
0x77064c1cc98b47396309c49874d956bfb505ab7527ca8add925488,
0x153175b00d4664f2dc26a27591357e93dd8d0b4ad340867a060220040108ef5c32569d01a119,
0x3358d043af501b5fe09ad8353abe8335589b68dd2544450ac21c200000109721e3662ad2a23f9,
0x34cc388e845ce89560fcd6c679288e500b0137b38aeb70f86a0c7112d38be84402080430991df3768b931f399,
0x1198f196af42c889651b61e3cf611acc1469d6d5ba8c042865c9c20000a00a115db44c64b91099,
0x83669248f07d13d73736b5951021032885821000200a12a0bb7084d0a0f9,
0x5bb91721d22ce70d19da043ac37b0f33f451131503c41801088010a12e3385c84d8e199,
0x12c818f274689ab674b857080918be45821004000a90deb35a9d10e119,
0x11bb1149c12649211c88342e7747f7aa131022635820004010a92d4a83c5888b119,
0x58054b99e4b461b81f72c1986df3899bab96619ba0949407e81860080010a93d92f4838487099,
0x34a0d4a591791217169e6304ceab51613219a2000084010a93e3315ea890d119,
0x1f848ed2f7b6352505dcc52e6ef2a818a10b40c100021004278dd926466488c07a,
0x588acaf67726240a105520fcc100001084b8cf5e365a84f0709a,
0x63670ab7adc36758f2647ddd08584a9e20e10040000507eedb294a68b9015a,
0x40e1af928d9a133b9bfde3684511044a90e100000085094fddb15478b8803a,
0x3150cd0ade2698d3a68c3dc957d62572d4324310c7832810840200547cedb254878a0f17a,
0x1de4d102ba8065666e2bb58f4ee850a2421c6ae0080000854950debb5ca0e8c0da,
0x8a97f035fcb3e66f35d2bb0109a2991507000800108549eb9321264060603a,
0xd02c8783fbe3e5e51fcdfbae88035440c381ae00800008549f1a0ba4864a8709a,
0x822bd921d074c6e2e342b4a0574208020004263c66b94a23a6ca9319b,
0x9b2bc4680ba0dbca544d9a998751004000802a3d76c96a6427098705b,
0x964a84a61074dab31d498154c982084000042a4f8cf5d355690e9417b]

private def certLRLLR : BTree := .node (.node certLRLLRLL certLRLLRLR) (.node certLRLLRRL certLRLLRRR)

private def certLRLL : BTree := .node certLRLLL certLRLLR

set_option maxRecDepth 4096 in
private def certLRLRLLL : BTree :=
  .shard [0x2d104b4b5812336c07a4f6005120014801305a309616b42446d90f41ec40a04012908264dd01f23e001687e051004a1bb83c87c60260fd8a2c0a21680b800c03481ac0962a27143,
0x3511bc14dc8726453288f1a7c90799d8cef6f0c7a4491d0dd22f42b52e621fb2e6f4eaa0883828c008430403d5aa1196056,
0x98e47888783ca1da3b253d46cd031b2441cb2e70fbb12d6fc1aa985a2e7d5c52b8f62a9002216ac5004000c507ab93890f6,
0xd84dbe7b71b31b60f60bbf03cad1c0031745dc01f96800068c19b42419203090493a24311692cd49ef9b2b506,
0x5e2174145aae025cc6a4ba4a3057112ee3563d886d5063d14b8588ee112d8cca90800002423c27af0709097,
0x404b10232c4f20e49485abe41b01319d8ed8961535cba262a05932dbd35ebcd7b953574470a00a1a260880188026467ea9399257,
0x53081496be4f03ccc25d5bc4aa7698cfcf44d8001617689193169b98f60ab8f82b2f5eaf222c66080a875700c00180684a8eed82a317,
0x1dfa5fa5647a282680bc14a98416b62f67b06190b68c707aa85dbb5ea8f5d1c1d0d1da534486708080200892a437c90905097,
0x12a8bca093b3b67421132f121e18c5133993896c59d376412b9f2976a9bc6b80c081a817000220802a4f7474e170d7,
0xfe153fa26d43ad190ad140dd5e6f74c74b5dbf73735e144b63d994523041531401080410e0385c8cc8f198,
0x3a7064649507c8e83275cf6cf85861c588dfad5694d8990cccc4f5a00010802321fbc5a9cf16298,
0x4be63cb30e4b60f370d4ac86ba838844a830bab394552e6f205420e883840000403321b74678e0e138,
0x26589006a9a758cca3618c51b80b7cab44d545999e947acd5e4e8242845d0304010022141f3b6c88c890f8,
0x2cf926c6783640df06000d03152c417d5cb8eaf2f5d8e401028a303044100021423b83e6890d118,
0x1ec28ee21b0dc92e0cdf0eb47147b019058f97614365b967605302d064e41c022008021425c67ac57aa3b8,
0xe9421319cd6349b04e43a8c2fae1d2f2a9a57aeb98bfa3a282a1414c438c0008001521bb6ca0a8a098,
0x3b5daaa96e395be4c9f069981929d18b8509773159e321525bb3c70a0d068,
0x445db067f95bb9a7926cea82f5c2deaecd2eea2049080b93800100401527c2529088b0d8,
0x1e66d8707317e560c79f0b925f93d77333bd562109084585c200002007ef1bad548cb05099,
0x5d93292095626424309c6f15d1fb46b9c68a2440a0e58000842008f11e324e84d10039,
0x8515d002135a4aeba3c87d4a67c71ed65d52080274a180308001098f572b4680b13119,
0xbb90726c97b5016c47f5708776a0a89183529821000200991e13d689ce96079,
0x8f001a36828561dae02443c2ec9f2b591fd6775cd482102b885801004280a119ebb68b4f141d9,
0x1d533a9c827938ae31491dabbae5d78d2e60c48a06621c40080010a12d72b4474a0e119,
0xf704b0b874b922292a59dc130e4a9734356efd1081187d19881004200a8dd6a64670c05079,
0x865c27c3b0da02e9ae2658e35a7bb427e3da18810bc29c01002200a9197a94e74a87059,
0x2d5838058b39fa3c1b0124801c843c9dab9dac8aea3cc4369323ba2402084000a92deb63e40607059,
0x3ed06a85a0908046e07c4b51f389a055333a88acca961a23766400080200a93dd335a94b141f9,
0x8361f4ddd90ae6a439e6bd74cb5064aca0434f82a020004200a93e34162a931c079,
0xb9c584d913eb3d4cab42c1ae000ea810040008467ae19ae4e8501a23a,
0x115048e6ac5abeada41606c138468100400084b9105e366678c940da,
0x898341804eecbf2c1e7695203111884c108001005084f5c33548878909a,
0xa518a966cdac2999c0899550b90e0000010850951debb64c0f1507a,
0x6272664d4216115ed5b9eac3b344511085a10c108001005484fdbad549921f0ba,
0x9bd4b10004acc738dad2ca15210239cc1000210054951e0bb62b911929a,
0x481949cc1866bf6a8c9986995402ea1210040000549ef5b315e90f1729a,
0x960354b1fc0fcecd5eaebd0086244238a0c00802100549f299295084f0b09a,
0x7bc80ee98d9585886d223fab50002000426477cf17a94e88e9209b,
0x1e90360c8650e219a64d2b0aa790b833004000042a4686f59a73a68a9019b,
0xd9a783318d03d7515a84c4d1cbd1000000842a4f94dd7254470a090fb]

set_option maxRecDepth 4096 in
private def certLRLRLLR : BTree :=
  .shard [0x24972729570eac6ba297966cc264e92b01d68d7c5332d09862d6c06646b03dad0c0124410499d88de66a59719ebc2a5,
0x51e2a80d35af4f160272c2e4d41ff7d296ce4be8960763ee1a04ffc438cd4fd53a9c68ed298401c66810202008c784f151d316,
0x524a95e7266991ff1370e273205ea380a57c86d04d975526ee80578bfa8d05562689da90c39f42a03040100546e90c92076,
0x3b61c2849c5fa2d221013ad8678ef07c206a96e1ed0964a05034cbc1e3a2777b44793e4404a56060a001088214078c94a7357,
0x12805771b6863a4039331a7162c43016f97f4eea9233a72427ca88af4af22e5ca1280ba060050208425c584f1926097,
0x12f2023316218504f2f19f8c6ec475607c51c24c6c90b04d8a842569cc911c7,
0x9e070d595935de648971089c29f9918056a3eb66a5d64bf04500c9f488088200042a3b6c80d0f137,
0xe2426832a5fd4b419d4191a3b06f2008108de7879565093c97a64c5f87315eb42450d38710420000aa4b5298d8b117,
0x4036d0ae6c252b0715d1055b94ba220bbf6eb317626b5dd99109096423840008008f9c325a9cc95098,
0x19988ab3f900fda3ee256512449762cae61cccd1c8bd0e6b9a772440309d430460000211de37547cc98158,
0x23af2047fe2ec9a6241d6b5c0e97384374d4a5c0b174b41d43932613253eb48003000212e34078acd18038,
0x22957da1711e4b56890ef2532c56ab859f739ac052081c23002008401323c27ac96273b8,
0x1e6e5db78629c8acacac349af30d4c9028d72c4e03e47bf512c5f4cdb20a446ed4042010481421b74c6cc05098,
0x59737293f6fce1c4301d41c82007b4ea26ce25201c0cf0a36d8882bfc5953ac641626a42040228021425b33e50508038,
0x257b0692c403607bf3947380d98a2227182fc359529dd31ec577029480cf8384200004151faa5064b92198,
0x9a1891838025d3e1c92559d31048091a484b523bd5688f89088,
0x85c404828e2ff40e92a0af4fc822fb77205af9e8c4aba8ce0f0dbbb9851de69424215313002304401525c682cd31f058,
0xb9f741391e5f6bbb709ad94a94fcb5d3334244712f67e8f7161fd74bc2e51850c28197b000108411527c98ce97a92f8,
0x6013e758288727bbb2613e613eae8ee4acc5c058231954000002148b11e375c98e900d9,
0x93c8ca2532b44a6730dab768a095026cc18010040109705f3c64a5198079,
0x98c9f025ba8f537d18859516bf5ade84200c2a0d5c200002009919ba94068a8b119,
0x9ac0994088e4e49ca3beb9ab51bd4dd0222207029820000210a105fb76454910199,
0xeb61bb9168344cdb1bca6acb58b6adce6b0285004695801000210a11e0af5488c92199,
0x41842002c76c88510dc6d25d616d17410b9ae001080200a12e13666a529f199,
0x796bf787d9f8947f04567a84f267e3b933b8575e88c2102b1a9c02080200a909ba43458a0d079,
0xa8877db4263b0bd102e2ca55f8434335be8e5a62a1122899800080610a91e13b6ca0e86099,
0x101a18b56c8174342ed1dab765450903435820080010a92e32e3a6ca90179,
0x130dfa03ee6031e21beae316548db8def2337b3f22f756f951a121c76263550860004031a93e136445c80c079,
0x25705ea97c58a16b262b32e30fa4183899ddd866abb390d0a108445821004800a93e53d6e94c0b099,
0x10f35dcc011f1044ce25795b5119b087deaa008000084b7cf1b2f3c4480c0ba,
0x2653816634cd7703748da394085310cc008401004c8ec96ab486898509a,
0x9584e635d1977539deec5be2a50c4c1310c10000108508ebd5274464c1109a,
0x168e2ad031bbd8bb558542808b52c00800108509719b2d568cd1511a,
0x39c95892faf1cc4b24857e77d7369dc20228847c0e00002300548ef9bb252a0f0c07a,
0x1aecf639ac1ee60d68e99ad31ae521915203d72000020085497159aa4c6480a07a,
0x39a946b4b770af3ba15220511320c00802100549f15d2d4064c120fa,
0x9b70ad8b64328cb809a1df8c50800008023c478c97a94e84d1121b,
0x1c846cd2aac67c41cec0e509ad18208400004284b68b94a63a6ca0b0db,
0x3920924c7d2c51b818eb132d3911d151000010802a4f7ce9bad406490807b,
0x415ea05d8150d51c29e2d0800100021425b25a8cf192a5070807c]

set_option maxRecDepth 4096 in
private def certLRLRLRL : BTree :=
  .shard [0xe81aaa388695ad88da018a4d00e85aa83896952d8cda218b4d0a8913d02d43c20011e083f31f91ff123691a8ea0f24790814478a3c23d87c051aa8d0d21527ba304,
0x2fa9780be85df37c8a74e0a2c423311c898a4e332391948e24c6272191713d8aa870e0fcbba6acd5920a1a2ac0084602043785c705096,
0x23c32f70bd20aa08a31736549c89828cb2ab9025ba25e516e928c10e7f429adf0cd130bdce3a3106a3b84e400420405096d9090036,
0x19c90e13548c087f0a5f299c6b631f21896490055fe5c177065c9774b3bd1ea80281e2c6084600001fae508cb05097,
0x35403585883b910ebbee41246e0212606598ba072c2ecdcc4ccdb23c88052d60608c20000244366a1119257,
0x4b2a0741090739ebe499325950c42573514488b418daea3008b511d7f5ec772b9caf1850088831618000094283b5898c13137,
0x1be5c80748454bb47320d763326232b7c1f1c344d07574d083e90688546ad6b1d872b03c13448dc1800003084284b8ac930c0f7,
0x7f124a20613600d93f8d2530319b086cd3d69ea0128090d5c6af1f90fcea476484e181a7,
0x8dc07c105eafc7942ddc6b66c601a85d5d8921f237466e76c78695c442281c857004204002a4f9489015037,
0x1690cf870c15b1508876245a6efd5ee8d8d1eb522a100cc4380211000119ebc569cf10198,
0xff38d9a481a5ae373444e41580ef014da51a2a7342cd2b5993421089f34020080212de3662bcd91158,
0x13af1770110ceedcf6d9a7cc5ce9834dc3921774d7e3bb4cd281100e10b046000401323ae447ce151d8,
0xf04644ff6eba1e026d334398321c8df592dc1fca309064aeec04010c001420be6ec94a60f8,
0x69cd2a1db2330c447ec02a0808bdc6ab416a971ce26c821337c0021020214253b60a5118238,
0x68d9dbdbea40e7ecc275db32bb7ee13cdd5ea8f5d3e8e844128198304000043151dae4464b89078,
0x3d99f3d0ce4f20c8bc022741527731a3ce0ae860ba3b926102cf774800508001523414e70a0d0f8,
0x2fd48d9771b208659d28de5cf6a895152f1722dd8757738b02a200cc2b0c0008401525c26490e87098,
0xfc88780a6529b3717a5a03d150ce943a4259d47527c65aad21e088,
0xd624617fbc4bc720a5f4f4c25137d0acf5373833a1445030fa1c0018400086f9c335c80b0f039,
0x4391a35a29a00f5011a866a0317c1cb0f21afa94c608582feb10030042009109e37547cb11219,
0x264a17f345b080bae1bbb756990888202d18000802109909eb762b131d179,
0x46f02f91044e31faa464441eb9cacdca1510235e5801004200a0f9c294e5888b119,
0x2d09802d998820ef4d79fae5d7470148108459c00084000a11d7a94e68b11199,
0x139867f3046ae8aeb34e6a66ceb02a0a146981821080000a12df3668ad11d1b9,
0xa54aa628312db364c6f4baca5e813448430aa420000010a8fdbae5288e981d9,
0x89281180141aa9db01000223ab43d99a3376a8a0310c62e5c00004202a91a1b34e74e15299,
0x5e904d133bc8252211e84832e861f335dd19d4ee91144c006a5801180010a92e13256a0a8e179,
0x1819b3861a6c12101a40d986c2d5953d2c773c0c29023405820084020a93df36567898c0b9,
0x1a5874789d3f5b99d2b42129013281800084010a93e5315ca110f039,
0xbc920591584766adea462dab1030598f40a008001004788e192d4e90d120ba,
0xe120fe964541ac9466cccd9bbef54103084b40c100401104c84fd9b05490f961ba,
0x24b13f66c655b921ae9018c163bc810040100508cdd69e325470807a,
0x6137d601d1881037adcbf77140c11118aae1000200050970572c4c7cc950fa,
0x74f2c5dd1acc7acd686f18908503aa0c10040008548cf5dae3a68c0f17a,
0x4486a034f05d4d240dcafd508b464170b1bc6a100020005497059233c5470807a,
0xdf3726b17e5705afa6af8af2a604445858c10002100549f05d294a70c0b0da,
0x3cc4494152554ced49f2a0ba6ec52a030a,
0x7f141d1b023eae28cd8d1d6100040008428477ce172b4474a9319b,
0x120ef286653b53f10148d341dd503084000002a4b82d97a94a90d8609b,
0x112d0bfc1d176a328ca93968b88d1000000842a4f9515d335a9501015b]

set_option maxRecDepth 4096 in
private def certLRLRLRR : BTree :=
  .shard [0x3881c4410a08509684b2ef17783841c252eb4c9a64a996c036025f92fc9614b089c04e025b12da4912483589ac5d80ec03649b25d50ea813b46fcb4ba84c5866459620ad083284023a90cd98095,
0x1a88378c5e1c5813b0b420eac148ab8899780e68059efe4ea6a2070b176b178b27ab3290581e328308404004b90f159e1b6,
0x39f3670d716f262c0d09b95b2478b613bc2c94e69f2b4004c24d198171a299f48a7c6aa409282fd70ef99b1676200a1152c8080a008d48cdd215096,
0x92aaa2c326dfe3d2bd76276fca9cbc9f108cefd2cdbb3dcce903573b114011916084000c0234178dd70d177,
0x1e11f663bd35ab6454e46744d740d874ce18347884d1941631d1276263e66b878c027,
0x212ce70264b08446a84e984ad28760afe91798f5f6cae978c98b99cbe95d8ac7d668820894670002540028467ab139d197,
0x1f81502e64fac3d899709f6cd18c10c07650a21d386b599accda62801bc26004200046a42548c809077,
0x1686196fe016d16da16c8203bb116da34c9262895858b71682fd2129db96963393f9c088a0a3a07001011802a4b8cb541e1d7,
0xd23750970cd5f9cbd1ad8acc3f1b33e115992f7164c0c71aa00200802109829507cd17138,
0x13a03ce4688241036efb3a28305baaa611192394e4297f2725bda8022729eb0400004611e22f506878a0b8,
0x10fab6d2063858f8826337b2c466e08d732924c859931f335cb0b111e8,
0x18017c58084e0305c6804fb1a473184d9d2dc1e8ea80948636384000040141db25278887098,
0xcad65b9f78d78df865ccc778e86ecdaa250815e830420004014233b5278a90178,
0x503c4f62b721965839794067db6a9312a7162d5d2e101647c6a042008001425c164bc905098,
0x69f18b0e8418201717e1f4c688f0f211b4dd7d6bd34681af11622843c3a00100021521374c80c95218,
0xa7db9c52995f8ef566a241653161a398fdf141af31c0435f2ccf3ad1d51421802f0b8021009015253b6a78e140d8,
0x1969010510b5654c0fc555518dcd468f568a06c40e543802008001527ba2634486098,
0x101942879a93a172155013e21168f9565973a1eca02d204fc1c040100401527ca82e898d198,
0xbd998d28e98023f97c301293acdf0579ac214a507405c000042008ee17aa4e88c91119,
0x4213f2c9085d031931ec771b5b721a3ab7a0c5cb084454a6a1c01000200971a23d78d98af319,
0x8ec0f112516f5e352977ca4294871ecd5ba56880212b589820080200991deb04474e12079,
0x133275e7194fd9c6d671f0eca9e1812aa32c21c20004000a10debb644478c059,
0x58cce414310cc944137ae61ac6372dda941181421820004200a129ebb3c549900f9,
0x1a216fd3433e69c26279fa7bdacb10408845c5821000010a12e331568ce8e099,
0xc183464bf3a0ce4939733836b4b0551107115c01000200a90dbae4c8d0192b9,
0x54b8dec5b05b835a40a13de975edee8ea86009121611800084010a92a2bb6a78c93219,
0x95421fbe396e4a117f0c8b8dd4d3bba3a5eaac212c383085422080000a93d7283458988039,
0x16b61ae3b7032d05ed749068f6e4b45d95c85e1a6eb8a88460c9c00080220a93e3213c70a0f179,
0x204612450be518fa9c59cbc3bb132c0521a90c008001083f68b94a8467498609a,
0x45f1c02dd5974d55ee1ad7911191199842a008020004b8cf169e325470807a,
0x4880c119865d766dc32d214c850b908e00040100507aed9304c74a9311a,
0xb9522cce00b46caf61cc6b9a0605543858e000401005094eda2d5464a8f15a,
0x265231794137d0b4625bc4ba68b22c86816727010040100547aedb20304478b05a,
0xd36cdd2f7777804542508a60e1000200054950dda8443448705a,
0xa0523782b97ba5502a8b1b7393074a6111cbd000040108549719ebb5a78a940fa,
0x5044d870834e3de03391def0aebda284144440acc10800100549f1a0a94280d1207a,
0x456e208aaa2c6869d472e80a359497220840000425c682f1b33527ca0805b,
0x1c8cf205a6aaad5ace0063301358408020080284b8cedb345a84d1407b,
0x3658230dc5a52d9a956a1d261103d184080200802a4f8cf57aa484848709b,
0x72c6061ae68d88c29d470800100021527ca7ae9bad508458805c]

private def certLRLRL : BTree := .node (.node certLRLRLLL certLRLRLLR) (.node certLRLRLRL certLRLRLRR)

set_option maxRecDepth 4096 in
private def certLRLRRLL : BTree :=
  .shard [0x37d0ec04c0345e0c111104b8b8132fd48be04b05a12381a44dc0b6af41404a4486206114c51122432c7a978b548122c75798384c240a4e3382c98f5131baa364,
0x1f0eb1c458aa71e204343ea37d4312f93955b09d8181a45d83b5d94246c59895bced42651673f78ccf06086,
0x68a4124868ff00c394985b16ea45f8752eb9bc02210ab2281bf27df1cd4584cdcbc535622a16850b98f11afd7318023ccae008843005086d139a156,
0x6a12e4a8a4d405c85140900b4035e17307190e035817007010ec6f037b228105082e4ec549f29d37186,
0x11221d24b16244b436fc22b4e952d270c2fcc536ff4962cc7a3575c5e8e51aa612061868628020404243d78dd911097,
0x1e80953874ac0e31698f925c84a56937418914d154c49850b26da64784f5bb2607,
0x9c022c58b0c795788cfdb423396d3b925c9f0992e3970684b76e14a60c7,
0x40020ae786ba35c5cc0d4c6a416047027ecb842aec9b8c1a88c0f9004000242a467ac5527097,
0x19b65f63c637483d4e0e64b813db263f77bb11ca1563f12364a90d209d52dd2c3ea4f7ce97a4147,
0xd6980af54e868870649353851938b288ee3bd533720ddb3667c2600903a384201200111f3c6ec8c92118,
0x2aa53b31f22ce37355424a6212663300237068eacca635dc25dfa643443234006101401221bc6e98d85098,
0x2032d0024394d1d2a98d8529bfccded5c4b19bc4ea82965cc5f3169940f15c0420040213232e4e64a8e178,
0x8a933840754d8bff21a8ce8f0ee2418522cc2ef337d7bcba44504419ab04010440141fbb5c99091178,
0x42c4b4c5b29ab3b5e3ec2d7104c7a4b5b423be64b509f188,
0x258acd0930983c96514d766c9ee52d299314c5eb9caac5a973d5822405782b00610800151ba33848686078,
0x1010abaf4c20c1505ee30dd42ec305085598bb386cd5a808457063042000401523314e7888c0f8,
0xd084494c303e9178725a714f2003484db5e4f6966f4a6eae085044612b044008021525be5e78b0c0b8,
0x2078a80e1ec710126c1408102ec5055bb7547b3e73a3392894a284a43806008001527c27ae9018078,
0x77e026e6089033c53acdad167776353484640a52182008400084f5c33483c486099,
0x43c8da230a0ef46648862b79382ced585516e63ee6abc1020a934a186100020090fd7ac345ca0d159,
0x3f654c4bb40e2c37b2954333ba5cc04094eb2240000401098fda2f3c64b8e139,
0x4ac609e2192a6b0ce70114764330fea9e3b9078e6a1a088b721801000210a0ed82a3c648090f9,
0x31aa727f53cad1726d86f631349d0c4df356f71dc8c30223545820084400a11a0bb6cc09900f9,
0x6f2e444f5c019834e99caf3a8180a434a9c01000010a12ddb2604470b0b9,
0x11b418221281c5f6ab23354c815632e79d1e564048953d81c00084000a8f99ad4464910079,
0x4ec379334cd245224cc1789e5a3b9d7ecc8184a008b1801080200a919fbb5a990a01b9,
0x3e50962d05286264a064aa19ae2491b9025563b06466b916816017a041004200a92df3b6499098179,
0x3fc46b336693698196b2ed658706ca09847b06001004010a93deb76474e14059,
0x11ef1db33ec4470014229861d0ed7957a43e020a411d1800084200a93e4c674a1093119,
0xa2d38591437ecc9634f726cd7ac80a4202b9ae008001004770c96ab4280d0d11a,
0x194e4cc44e11bd1119c154f1ec6979205d14152008000084c7ed15274464a9209a,
0x121032445e239655c9d8fe7703508485e0cc108400005086f99ad4464c0f09a,
0x28078a5e62f34a789ab45a08337070100001085096f59ad5888f9219a,
0x1d23d41c77462eb995120213952e00042000548aedb20346088f15a,
0x28004b18d11daf6ad3dea801848450cc100401005496f59ad486cb1405a,
0x2554afe9dafb5b5ce42888022318c00800108549f058ae4c64b8609a,
0x8b4f1766c23a05d4d5ce998372a3605822660c10000108549f29eaf4a8080705a,
0x52643455f2b203322d8e1ae140802100028437cdd92d4c8ca9411b,
0x156503d12ead2bb2d5dec422405980e4084000042a4a86ed8aa4a70c0703b,
0x42d5727d1352f7685e3286d00a50f42004200802a4f94f5d356674e0f0db]

set_option maxRecDepth 4096 in
private def certLRLRRLR : BTree :=
  .shard [0x10224aa9d9a213418b28a17fc1a30011fc0f32475322cd6912c3f23331aca39a96908bb435be4098a109bb2125,
0xa1c85e326a47cd40089e91324343e552809c6040cace12ae6f16e411085abdb7da037b0a57b0b41e7acd6044a1cd8e00804208c884a9017076,
0x87401f9d489d713f07d8e16ba163782a4f0887489f3e2174c1f5548ac98362e50332547edd4a82c6,
0x27724631e34ecc8d23cc25b7184045c5d0133de33f4c8df730ea80c650c14b00000085223c2e486890d7,
0x4d368349bced4d646bb103d2310569b7106dce8b1726915ec4c5af17e0d8188a1f470880100026335c90b05077,
0xe246d807ba5889e92283d08066d0675f002c87c58e3fcc6aeaccbbc6c4c11091b8170844000028437ccd496197,
0x8c7c1b01623958e9c2b221aae1287045e3664370da3f86aa195b995c0a203e6a9480010002a3e7690f0d137,
0x6f9b46c6dcfc34c6c53522b3457a03630e149f12e924657a2c4987845a1655719f9ae0d56a13018786000610812a4b7ad8d10197,
0x3581700272597133727be1df70f4004ac4f3a83366ce1425216a0b800108000fde3764b4605058,
0xf177504c8631eec862630595cb0df3fe25426312bfb77453a5d1a09905029c0428004111e0bc6484d121b8,
0x1696bf83679a61fc931e7943463386b63cea210315c2304200040131bad5490c96178,
0x11870e52038b1a4e12ac3de3b183440bf93e971cd559a34690b0640cac04000802141bb04c8488b058,
0x3230d3edc721f3d09b522cd48c347581fd639a844a445c23802008001421be76a4b14138,
0x1338087ca2a5388598c41df8d423c92d24d4215682deb96ae4454047d43000108411425bb62b930d078,
0xe9a4ba50f9afdb428cd32c44204bb1570e4032bd34b303522c109ead4840000401520bb5c88c93098,
0x6fe3f7c1f32a712e283d7483380193f4d8470f716b4b5c29030694b042008201523c16ec9321078,
0x235c5fe61ab2ed7ed2407b183cccc84d017043d9fc56b330cd8f115440d813880108001527b25699215278,
0x11b52e60b2b6e40206293e58d79ea86185460d3df57527ca74d4c93048,
0x2500dbc1fc3d286f026e8dac8dea8a2440a6358210000108d01c314e6490c079,
0x4b04ee0d6783309a1aad5d747a1660a420a0c5801080200971623e78d9799119,
0x5d034f94aa71c1e19012151a33eb634afaa8e31022a8180008c200991a1b768a93190f9,
0x1e3468d09b27dd8d74cf86ed85081226a31c00004200a109ebb6cb10910f9,
0x124811193b09c0df3718c0058b485d32b9aca3ae804c223c5021080020a11e138549d10c0b9,
0x178270b0897594ce96c0f3e11702b8fd97a2f652cce1a81a4343bc2020184000a12e13d76c8d07099,
0x23530232c0c4d053330cbca6b4a88d03c59c00084000a909eb25e9d0940f9,
0x2dd47f80726e68cbe3241c63f049c41e87bb8beeab1e10204c59681801180010a929fbb544c68a099,
0x52608f4b548a08d28e69eb8abd95af4a90e1c31923421020000212a92e33b507468c0f9,
0x485112f6885d3be56767e4255ed6c4cf5c1ad63a62108471a9801084080a93e13d5499010139,
0xbbe0a28510f3a7b1125463d2b7576fc676766a1188108e818010c0010a93e5455a78c8f0d9,
0x5eb4090d989c172afab4ffb9a20888438c0e200001084b8501e365688f940ba,
0x1c0a0101781d0004ca3d5aac66708610a55702e008400004c8f09524365888509a,
0x4ab881d0d19212138a2cc2d63b1dd9844c4881a52e10040000508ef9db26064c0f13a,
0xfbf80ab5525bfa877e233ed28450629ca8e00040100509719ebb6cb4d1519a,
0x11006e555d28bd5c55378d9aeeea84008c5302e00040100548f09eb7406cc0e13a,
0x6acc66c21a8bcebd5a1340695103ac0e00800008549719b2f529521a21a,
0xdd3ae10f80d6e1786aee35c2814229950c10042000549f199ae529909407a,
0x1bcc6a88bdc50a7181a9db50577030002100025c27af1b2b4a7c48609b,
0xa16b49ab2ce6cac46c6406298c1408020004284b82f9b294654a0a07b,
0x223e0b9128dbc42e05c499b19c990084000042a4f84f592d4c84b8807b,
0x4168df0bc98ab68e8d3c50042000401527b764a53243a5480b05c]

set_option maxRecDepth 4096 in
private def certLRLRRRL : BTree :=
  .shard [0xd82d8d88c360e23c0c996407a0b9c5c873c478057a6543fe046c59664a4050434b802a1998913fd1eab5665466611035e9c2000440c86b94a80d5,
0x1a80d2c12935e9b2286ba75a2806d6de81c1b80f8a0b10d44e2671129a4670ad39c0a6,
0x2cd91e16a131f4d196688f2b5198f268898410807502b898436684c17a7f0dd2e6960e82142b50c1080400c544e6890b036,
0x19f4aa11313b6144d2466e38b6d7ab12022835c5b3730594c7856a142deaf4a54042e35640401080203c6ec931d1b7,
0xd57846b3ea24261c3d52a3441ccde6ae403131ed901eebcc25bd7898d94047,
0x485e2fd34b82e454e1a84401844c81f3eec7879492e2d51135e2ad3772b39ad27caf2688500f60600049084283e76d9490157,
0x1b9d1c4e812be133655085c33e1ba9510cb1777bf85ed2d01553167e63aace70ee5d5c795251880f307004021806a334e90f16077,
0xcf835f8c0015caf630e86327b96c80be308b43436e00002d47cd7a679d322a424011aa7000018042a4784dd4a6437,
0xef2555136dfd8a5e7e0069972845f51abfb2668aaa6f907d5cead15a83e5c70a088,
0x4103361cce5787026a28d9c5093416be178deb0cd7d8da7a84014618138401008011d8295088d93058,
0xff39a240fd326e9d7a48224a6ae2f6e29aea45c2b7f4097ab7b3165830687a0423800012e13c6698486078,
0x275000e418ae92a9b601264f7d51a9e8572fb95e875b1828809612b041108001323be5ca511f2b8,
0x22c30bc585cb35688eb56638275cd73b2bfac6122600898830023004014213b64c13171b8,
0xdb403079004d92529f64db9bd17f71eb59ebedcf79dd3bcaca1846140aa23000188401425417eed88d0d8,
0x1f9cddc4c54b313553f90ae28d84b95cead39d5e72830a0811a304014002151ebb4c74a88058,
0x76613a97e447c27abb0d7fa4734f7a7a04b02888734458060700dce8f0962a53dd3228667b02046010c01523b2507cd121f8,
0x4eb0e8e3b99cec8d8af325c800a4dc50f182827236f036a982965cf161164709c800208401525c6507cd0d098,
0x13450cb1720aa0f56115281d0788510219211d2b58ce5730e0508469c23840400401527c67a74a93118,
0x60dcc04d311a44014e261bdcb7689cc420414f26202100020088f9a2f52a0b92139,
0x28e3d983c8c4a7e64c7471a7282c733473767d414a023285c0000601096f19a94474a92079,
0x23c0bbd1a0adda0c620564148d18837991af4b532d007546001000210990deb764b0d95059,
0x127d3839a19ac4686563a81a3ff1c1a86feb8b0a0a89531a9821180000a0fddb15cb1317299,
0xcec4f94689a6cfb8d13576949617ae79ceb83cbba858442a909c80004010a11ddb85ca4e88079,
0x3b91ed90144f98c45175e786b5f5110a182cc1801080200a12e0b45ca5196079,
0x6ef1ec5558db24948cc4ee6ec99fb2eef268900c43029820005200a905bb14c90686099,
0x3543cf0ca4f920e0e6b1686a9bb8ca3f8d954b343b3a0b68141d42420000030a91df3b528880c079,
0x94e24a752410c3e2b7d1cfa67e659a7ad7aa91102123915800084200a92e13d6688e15299,
0x82431605d48f22233c25adeacac799e6000d8a505821004000a93e0b74878c96299,
0x4d889cb20d6629fa2b4e67a6629a0aaa223421c00000210a93e53a66a0e8d079,
0x1278305081de9e9cef56a6af4421280246ac000420084884f1bb14c8c88607a,
0xdce2a1acd00b45e7a51accda12928a014ae008000084c8cdda2a467888507a,
0x8fe243ad2855c5a15bd2cd5e29181112e0c00840100508cfdc2f549d08d09a,
0x1630b570d91e2d164e5b93cc5c9c0898688704e00040008509709eb35a98f8c0da,
0x58f71c1f8b7d68e87750618814ac0c00042100548d05fbb487898e0ba,
0x1a075a00098bc53ad57c67a57a585220a00e8c00040108549705f3b6c78e181ba,
0xec36a8a139f561ba6f0d49f09d2d566458608a,
0x40bee6a82ae67631ab2c083f3020040008420bf66b9628447cc8e19b,
0x138db36288d29c9cae0ad07d0208001080284a86f5db8647848709b,
0x1c7aa2782935528c696193984004200802a4b8cf56aa4c850100fb,
0x2b502ed4285b3144ccce8800100401323c27adda2d54990a037c]

set_option maxRecDepth 4096 in
private def certLRLRRRR : BTree :=
  .shard [0x1b0cd329a04931b407fc6c234c268524e6d11ffc1ba1311b22c136a1b532d0968b791bcb30c986cd3a0eaca0b8f54e643103350600a4002a93dd15095,
0x121e4713e50d487c4a9399949cd44859a2e79ee14c22b00250832354109624bfc5e0ee9f273cc86f17111c6,
0x9ec83bcd1d4770b29c101686e00731cd9fe119e7668e8053d91d08c0024cd0fd2e0c7b4cc74f58df5796549719b33066,
0xfbe783a0381b4f7a647869465039a92f156950a89e9165948974ecbf7285a21079080800118023be78a490f117,
0x196e48237c4372e00c1c3df6f0838435f30e48037a1b0f31782800426427ef17a94e7,
0x46d4cb852e6f543f921a7d63172568bbe9e61769b75791095189b6c92c695ce3ba4f53fa56090429f0700c60100284770c8f0f117,
0x66a5702a0c9862ca01656445605de99d37200d9bc32cc3fa3d76a43526070a087,
0x137a6133181729d15b04c453d4ac2c9484285783224fac6b6aea640448f957004100042a4f6484907037,
0x6b6a196773b40a341fb84f40a06f2ebe374b5f4a6362ce7699b9fba0281110d0b0028004610a03c6e88c981d8,
0x3b8d1cd9ad5735f530d6b4d4ad440dc08e41d00010840121e333c6488e078,
0x1f441ed964b1624e70c654bcba41c09032efb4ebd522dc7b359990cb4462c400020842132134549cb090f8,
0x21f13082daa6543243e93180c945d2b2ab0a60feb7caf22094243ab10010042141ebb6098b90138,
0x4c8224dc3c0914498fe0e9ef0b88e455eb4e5a0ad988280fc0b040008401423436ea4809058,
0x3d5bcca3da88d2124ae989b0ad0a2a82c24e6a210f481a5eb54c3d399a968505605c802800021425c27ae192d2b8,
0x47fcd5cbc6e825cb909213c1a607208ee71ea4e853341e1bf521aa283c508028,
0x7526dea72e2601fd772cbee15201d323bbdf14d50e66f5be188028cd43082008401525ae5690b10038,
0x48a1f9d22f7e4a10153a8475552b65ecc7f192706a56ed527be6cad29e268,
0xe1c72d25712849bc2e0c2e61235769fb9e175921052044c58200046007af1bae447c707099,
0x48cc40a6ed3a78cc4c12e434ced819691073aa4000040108f01c2d5688f920b9,
0xf7ed9088c4438d1200f4393ba8229e96bc3564c0428a7d5c0100020098cd120325490f119,
0x352b31d27425071b9d82383c269d8f6b74644210461b9800180210991e132609cd08039,
0x1aa15b7aac394de05229248d749c2cd45eb62d9b81050d054c1821004001a1199a73c6088e079,
0xb1b16e0ca2ea7575e8dcc35aa128044c41821004000a12a2bb6ac8a07059,
0xbf31aea7113c82750df3ba13d1def441ea4540a86521821000200a12e33d60acc12139,
0xec315f7c3213f17dd67511cb0a411c2c09801004010a90df335a80c961f9,
0x19511821c41f6a0fb53ddc9f7a5250821420e9821080000a92d92b5084d08039,
0x6b04cf8c9ee7449f9ed43f13b4f9d73cefaa1014068c5828004010a93db29508488a119,
0xc550c66698a922d04377779dce3b6646240105085820000230a93e3375c90d0d179,
0x5eb2d8c49e29e85af2eae5a106312b2f428008001084280f1bb24c84c0d0fa,
0xccf5cfafc1a615499e41bdea2282a438f0e000021004b8d11e335a78d9521a,
0x11eaab6a43bc0e22a3c76273dc378da04c0a9da02c008022085082f9bae465880c07a,
0x1f94c836940a4de7e2656f59dc897040c89796800840100509505fbb62b0b940da,
0x8fe14d8d0bab19d6747745522408604c00802008547eed928325c88805a,
0x1fe618600ac820db6a5d359663d96830814317010840000549515fbb6aa111d05a,
0x194333060c5ddecfabdda0218884264e00002008549ed96ab505c60505a,
0xf100260785c6ad46758c56b4c8204d981ac10000108549f25f3a5aad09c15a,
0xbd05047b74cef4194ec9c713a02c2c20800108026427edd11f384470c0bb,
0x8cc16206e594d1d6607487ce4080000842a4376c96a64864a9005b,
0x1c6d17faa2cf15a2108ad8a65c195004200002a4f92e9ba1406070b03b]

private def certLRLRR : BTree := .node (.node certLRLRRLL certLRLRRLR) (.node certLRLRRRL certLRLRRRR)

private def certLRLR : BTree := .node certLRLRL certLRLRR

private def certLRL : BTree := .node certLRLL certLRLR

set_option maxRecDepth 4096 in
private def certLRRLLLL : BTree :=
  .shard [0x63831c18e0c85642b2158f6c7b63db105882c4187043821c0d5c6ae3571aa4d526a92da16d0b688acc5662b2d26693349971eb8f5c7c5d22e91746903481a40b895c4ae263051828c12d416a0b508e047023813599accd66234503,
0x2e302ec1755c42ea833c1935b048712cc8053610da46d2cb511aa891ca03a51d287ddce7089844b456a0f8e146,
0x5a185ae113359850cdc568616b51413edda69fe25fba5d3400213680bc48b20295ec8be48e20535f88c8dddbaea0c7575b8a95003602e40805008507678c97076,
0x120c484c89124313a1591968d0865c3434d6a6ae9db8da96c9d7cec00f01801d4cea80fc549ee97a0026,
0x1fbcfe21296394cbe38b35d0a88a25e853318e44d802a828c7a2150c757bb4e468e0add3ad41843829510c2000063c27858990197,
0x18faacb6d020282c6f792b64a063c68422ca4a9bb3695366e88140818d600400484264662a939c037,
0x33165d0d9a66a0fbd3812e280eca014a329447ab22067325a3dc38a3f8d836aeb512048d48600421000684a7688e97217,
0x2bda2fc48b66189a939e5f212482614948274dbad9d739d736eda06a84210db307100018042a436ea931b137,
0x1a11a040b43759a84a060d0ae99cdc1f576a1c5866cd3d73e1df01080f13b6d20efa3f632df84d53681054b106284020886a4f745078b117,
0xeaa273aea03249e4697c0f59e49ac34e800e100e7bc4d5d55e7a226220238380000c0230df3c6e88a920f8,
0x1e80b10043099147200f036af9074ac5d26e04dc17abd3714a7aa264084cab80210004121fb0548cf19218,
0x7f05e2bf6a5bd2b874b442df8e4010892cb1a413213f66a4986088,
0x1f6e3f6643311191c43896b44de565ba37302424091ab80200040141f3b5cb098d138,
0x48665ecc056a547158cf35266c2134743574ce9062447c6b800108001423b76088885058,
0x2a7c8291211b03469a0905253eaeb62d0ae014ac9281b0ce34edd33ae23ecf9c401089983002118803425c670ccd8c058,
0x23e258e0aaf645fe817d1b823913b8c376a1ca7bb73580508464e530c0108001521bb62992140d8,
0x12e44d3c320388289638bd8141c5f6010277476e8d4b98288281c23840000401525b65294508078,
0x4034f6d0639cdb111c7ea4c8aa82860786e150812daa9f4577ba366865101119c800008601527c17cd8f15278,
0x246ac2f01214993972e76539f9c86a5cd9d7162200ab3551c200800007ee11a02c4c689059,
0x11c8162bc4431644d3ac4abd2d7d7ab5efc63670d111088998010a40008f09e325268a90199,
0x97a1c23482f68d88ee40d265298f55874bf312641560a65e0640008020098f119e325888f099,
0x86d3f54a0d68121483cba1b382c9468eac5e45846f42020084000991e13c64b4605079,
0x224b643e1641d66bdc90cbedd95cb3e3dd3dab445b22306505420000011a119db64a78a08079,
0x53e36b8d63a29fea24e8ac85e4b5a5865d93ac1498207d6001084000a12a3bd76a9090079,
0x9a24e01906c5905103788aa8ce9cdcd014252b4e9c01000010a8acf972434486099,
0x1be497cf4b2b44b48c72e9d6af58436102b056001080010a91613b6c94e0f199,
0xd1d338482b36453a7c682705423b59deed2a81161a20e42001080010a92ddaa4c74e0d0f9,
0x36e25b48482c547dc4988cd618b735b2a0602bab1c01004000a93dd314a58a07039,
0x59eca90f8f0d09b2bdc18b9dce212e72845027151820080200a93e33d74dd695099,
0x1a55a4269369e00840060bd47953d216ca14a1f2b010802000447ee19a7485868905a,
0x58e7435362d08ab95e7d7cd3d2c06a2210444c000021084b90f9e325ea4e9525a,
0x101e212c16c7acb13f5d5dd220132435dd10000401085084ed6a6424c80c0fa,
0x19c724c46aaccc265a5831af4ba545061a2c1501000200850951ddb14a6850803a,
0xb347a1ade54b3abb4ceb0812133ab12000001085484f59aa4e70b1119a,
0x2394d8b5cc1775e0b1ded6addd31a104611f04c1000200854951ddb5304c50509a,
0x1d3cacb418bda491cac946df5b116132982ce1210800000549ee9ba94280b1005a,
0x21d66f0c884e0eed3f8a67694032d100f5210040000549f298ae4a70a0607a,
0xd86627b86d42a634e42d1c6a00002008426477adda2d4c84f9c05b,
0x11ecb169d6b55cc83180e1f815004010002a4682ed726483c58509b,
0x1b04009776ab5515d080cb10b1cc5004200002a4f94cd7294874d141fb]

set_option maxRecDepth 4096 in
private def certLRRLLLR : BTree :=
  .shard [0xde35f135a0af21a41423df42e056c769aab26d83a43ef1d1dc5e4e4345a1ca214f1a58f9f212847e2576b365ce088b9701e2e4c5,
0xfe116863731a0400ce767083262310ca928c14cc5511e86a495e0ba61c844bbc2a15fc22ae7696ba16411182830006300477cb95a8196,
0x21be2fa54ecc49a2c61085e8e5ceb2b60624cc0235b11f43886f12e0f3734a84f44f47a86a1546688c89106,
0x86ac2b7dabc9461e3e9179a9d47d313e50c3c68178ea435632d51625f1ef2c796e4220dd28700424002213f5ea5217137,
0x52c2738c93e1534a4438c8a930b94f8812f378ca5e6e534286be5c278bd31d1a7,
0x144d152334a31cb890634cd87b6444fb977fb545a3e2718fd12b39afbd2f983d1d252088990628020080684176c8c13097,
0x4bb30616c67da95a38651a81955ff4bb5a889f32f8bbd6b8b6119ba3973a81442c607080110012a3b5c98a86037,
0x321a3cd20efbf8b483281744fa7e4c3a60a4a32362c06bb33b568f2288220de2600c010042a4a86ed5242b7,
0xf4b01a10f22ed3a89f2048bd7dcb328c7183af772da165cef7a13024450a3a00008400f5e3764b4c12098,
0x124d6c1cf499c34032b4869d399708ac55b650c42a1c0000084211de2e4464a8f198,
0x5b0cc021422d5340b2d96a09199b30e7318d59ec8cec2b21941509c0401000312e33c5ca4a8e078,
0x31ad8d28b04f422b53cb06286d435eb728ac0f044c6460d5800008401323c2785898d138,
0x826496fc4237bcf4c7e4e21448a39bd8ed693fa230a130d33c4d377690e6b9a11140fd53806110003421b0546cb90158,
0x2d32ee0b088203f0931608c4f80e63dfb45f2ad3b1e974048440f4b000100423425af4c84a08058,
0x3994ab4aa9292aa1112afca23a0829a8837348dbd4a0b1ee2f311fcee9522428440ab08004842151f3b6c95118098,
0x45d06d888ab5000d2e19a10f5b72ba91ad69ad4673c7ac289081833008108401523bb5a99088078,
0xcd839399208ca971514c0d1d12aa67a98e0913ce16643b56207a5b98ca1f6308941ac6c040000431525c67aed6aa178,
0x6376e480597feb1c7d5bc6cceb36603414e64205d99afbd64282447ab3000100c21527c974cce16278,
0x281c880bc66744ac166d508ee13cd31a886930772e0250800008af1ba63650588039,
0xb0b9cb168d84ec6224a09363da215dda4a590d206a2202000420096f9e325ea4f10139,
0x3fc9c344d56662de4f005b5ef029f5e2e5736a4281223cc980108402099161be6ed131b099,
0x4dee33e9762883896bcf5116ceb88132a06205820080200a105f374c6ca90199,
0x148548a6fa5774c8891eac20cd47222020084000a11df385ea5111199,
0x1e44166cc476ca6efab6619b0230c43581c01000010a12e1365e64a900d9,
0x7631d334a037eded5aec284d67879d8eaca088627441821000200a9097a93a70b8e199,
0x6243955d642ea6e4cada22b767595b54c0a023dc1801080010a91e1325ea539d099,
0x1e9c31b4120809d99d22e4dcd10b1123141820000210a92e326467468c079,
0x9273f0352c68ec3345930e2655432f574e19560c51183455800204210a93e12d485ca0d079,
0x6534259be0435386c5a2211f771a33481a4293ea5820084000a93e53d66a909e219,
0xbd0b354a99767d1b475a15410942c2e008001004b7cf192b465490803a,
0x1578a9021c34842f214ccc972b236515dd3b052e03f108018400084c8d0d9b04e78a8e11a,
0x2016b9f6763520d9cd4af4fb7a18511348588ac10040008508d0ddaa4278a0f03a,
0xa1f94534859accc8f5743da1a102a23854c100420005097161365aad2980da,
0x3c00e547f39c8eba36d590a141194a0e00002100548ef5ba63e70c090da,
0x65d3801868979d6a7d77eca96ba59940c964307e0800880108549709eb6667cd1019a,
0xe790134c5df5f1dd18ba1c22a594d0b815010802000549f1572b4c6058603a,
0x3160120cc8d403dcc30f1266ca998ca10800008023be78c959e325499019b,
0x1c092b7459daad4d2e201c622d05208020004284a8f05db2604c80505b,
0x16723848aac2e7f446b81906560e5080200002a4f7ae9aaf3a70b8c05b,
0x3a06b900f152b2a33665088001000214254776d17294a6878909c]

set_option maxRecDepth 4096 in
private def certLRRLLRL : BTree :=
  .shard [0xeab2699b5ce02b8d5a886d42f26a64fa1bd13b86ef685b2f537ea3b4f6a7753f06ef4b3147537e69677a9c1d3204f34eb9b01d9603d84528b542b52545764,
0x4c4d6e12a02ec2b909830c4171ba31172ef3264834da324a96279cc9b3640739c2ba794bd5e91a428c8827e0e00040380427ef16a7456,
0x4daa0cb200676b3947cc0c24ba38d813d0ce37e93a032a8ac4bf9f29f0d2669c8d096a8f11086,
0x53104924740a506f4c2e738479728a90e044c683a9c1fc9585e104a1f8e30047d30b3b973cd0a51284f626084411005f38405c508077,
0x8eb328831e10ce6e80fabd97532794aca7ea7565b32983e264433c5ca0e0a7,
0x6725bc8a6a37884c97617f07c47bf46622805dc5b75d567d089def2d6e84c0c1b085004001042837606c70a037,
0x3acbdb60340683acd684d58ff497620f35281f85c04e05171ba9d5a2bb4743b93908281360700003081284b84c8d08037,
0x91f25587791749080949b3cac6618266650343464f2c45579fa2a47545888c067,
0x1a6b1ee40c4374b3103f8e2b5c81225bc51acc5044cdee729ae6c5d01c600d1a66a4f8cbd51e387,
0x245b05431105c5350d5379781a0af48bf418a0e95cc3973b8cfa94420a1d0380220800119e273448605078,
0x6b789823180112101b91c9855a7649f15675d136b1ab1928058e10b8003000212de325298a0b058,
0x9025fab9e84aa18f58e23a89d04f71250e641c9d5339e9c1a809a179ab043000021323417ec5527178,
0x38bab309bcde68ffc8c0d4084e2aeba7ccaf571cd5463045520cc83800208021420b768a910b098,
0x1ef0cea27b35c1d7099a83985449fe907229b1800a34f7e9903cb5d6068b442f84000008471423c27698686078,
0x192d076dbe8082ea4b7273a803b894d45da37e10d0a4ea0c84010000151bb25280a8e178,
0x9eb2f826e201992e0b72f6a4812f8352546c87a6455233d76b5521408,
0x6f89739f603fd4c342fd722e5e1df3365c6c442433b8f9d460231d5b23d9461ff3528808fd0b806200441525c2447cc07098,
0x814456a5a8d4f97101a656c7840c2b534becce36b2202209d43800100021527c64064a8f058,
0x7d9e608f8c30895ae0847356b5e75853019432a640000021086f5c324e74d12099,
0xc2f31b45a14eef5f7702de49507caf593035bc152842bac1c0010021091099ac506cb130b9,
0x19e4848071c2734b5ab85d625c821a2260b9c0000021099099ac4e88e8d199,
0x12b962ebd7d40288e94eba4147f33447aeaa284222e05800004210a0f95a74464890199,
0x296a9098321e0525a65d59abb339baa420ca23322021080000a11a1bb6ca5297299,
0x454587ca65266c70439988d5bb565428085539821004000a12df293a6cb14179,
0x1031a540a91fc0b0468507e0bacf5e65029183435821080000a8fdba33a58688059,
0x2afa4bac170c803453e293d9ac440c2dd8bef352e23574220c50295821006000a91a0bf76b94a6279,
0x29065dee9880c4758cd6dbf6e92970134d439c615b9e961450238d5801084008a92e0be6cc52a3159,
0x41711609083aba22599668ee2acc4309067542001080010a93df32565480c039,
0x4118ef30c5c1edc337d3451aaf4deab97688060320c5820000210a93e52d5494e14179,
0x1b023b9410c604e009d65844784f54223a6ca931ca,
0x158c941014a9e0200bd67223ebcd57f21610819852c008c20004c84dd926487c68709a,
0x394a159b0862eee6b60ec40a1c99f0ac10002008508b0df37689919403a,
0x4300a445a85c0a657dcb1adc8c037708000401085096f9db44c54a0703a,
0x670b2c87d8b088514cc8c9afaf06d1a085907210002000548ced8a43c6478b09a,
0x109855a8be3339160e2773b91b9a1211111702c000021085496f9db2525491019a,
0xab67401c946aad40f5d8baea860212981ac10800100549f05b31568068a11a,
0x8ec9485c825ccf97abd4095240c382ae00802000549f2a0b35084d0d19a,
0xc5e02f29eb4b3b1083903aa2ba0308001000284686f5db8547888c0fb,
0x4589a59a8bb5449cd40e581aed02080010042a4b7cad3243e4450509b,
0x1cfd89e0ba426982ab2b4b10c6197a95004010002a4f9515ab23c6478b09b]

set_option maxRecDepth 4096 in
private def certLRRLLRR : BTree :=
  .shard [0x1960703436b72bee50a4ad611aa11f741d65d403015b2d3f1f500de012904180c2ecfb73957a6e36b91ad5cbb959464004771001094028a8ccf0d075,
0x4fc46853ed1a41b1adf162a98a73a337cbdc4404642c4d318e7167117c087c8c547ea8b0c1e3fab62eae0d3a08a3354e400449004b88f0c0a036,
0x11d333c60030c89747b8a467742228bc22ab23a71f18b81e6c483533498c611aa445d486dcc12026,
0x4b69b6008c2d9431d48cf3b3dc9c7588e50276b89165dcb17776a19048d4b4080800842338569d015037,
0x47582b2d823158eee0c0f6902802d4a08a2f151959c756b94d4c41900bc2c508041000263768a511f057,
0x2393e91e7a49c68ab8d5a9c77c273962a17d34c10daf76ae295c1b564028ae6071040100028466ec4c0e077,
0x259932d33c9b61003de1f202206ddc59e4c91a3926055ee6339d8ae81a4403de8004010822a417cecc96077,
0x14fa93a8701f8171a9826e9b4c922aca490016c148cc1558cb50aa4b84ed91d2a7,
0x2f214a6b744ae1231a52c0b6862fc23e5b1255d7769ce68997f00444ae223940100001059a95088d95198,
0x1e48eb832b6fb311e4ecc4d5e23489e015f9d39ead190206294b8401000411e13c569d1100b8,
0xc5e19aac722e523a4ef4135de01874eeba70a956e6d5c2610860a380200040131eb76490a87058,
0xe9d9549e4d14ee79878863a45ec0b7ed332762c3be56b3fa98544055030c000802141dae446088e178,
0x819c37a364f2f8ae834485a6191c00da13bc2cddd13ba531120610b000008423423375cb0f8e138,
0x2654e485fe1d683d008c0e42c99a37389a3a58fdc1d11108894b800100c01425be6ccce9b218,
0x46b07ba3976b5aa90608e0b7dd38029c917b4ad8b7088a10cc3b8400200215212d4660785098,
0x4428af67409f373cc2188843c5299269066eef1d9bca1141121f54c8022080015253b4068b89078,
0x982019348a5c89f81cd84e022264e1e13baaf694cf352cce914a008d0b882008001527b74c7068a0f8,
0x875ace51049e6336ac301f63747523411ea10b704aa87daf2ed4a6c599c40c286a43800110021527ca8278786098,
0x4d6d8c21a91b2c401e06e787d3439488a5cbab95adc6662408862c18210004108d0deb8569d20e099,
0x18c0c34b2704e10552a64000642455c12ddd3663ef2b561d7a5690885ba0e81442104200971a23c5e78c0e0f9,
0x83f31ebb9d2952e739a0221d4d057a96d5d9ca8180c422c5860084000991dbb24c90f85099,
0xe4f8eeb845e4014f39f11f9dd5c3b8729a865022e142821004000a10deb35cb088c0d9,
0xfc923b3fcd98603053841a028e6ba6a22289a184f566421000000a129db45a94d0a0f9,
0x55225f9452223418c09c66f5ea8af78623002aa85c20000010a12e32b3a68a92099,
0x248835f27b48b8b0c5d9df74710442854d5820004010a90d9a94878b111f9,
0x5ae66e03093c42fa03334eda25ed03b2bd624090b4a1820084000a92a2bb5ca4987099,
0x100b55bbfe1e06c284d5a5e2959d81ef5aa89884238d1820084000a93d4a23a5498c059,
0x31ea7ed76d33a1cb9aaeb59fd6e8c544288424631c21000000a93e2be6ca521d2f9,
0x43357e3a586690ac7871d72a5464443f0ae100020003d70b95a43e5c88e09a,
0x11136a9bad6182ea9d8c22d8767ca71312855846040400084b8b11e2e5298e980da,
0x9cf42c3359e879dcd721bda89644502620c00002108507adda263e5480705a,
0x5d37123cd25de983abced7a40123103742e000400085094ed822304c68905a,
0x138294f0dcd1b6f4acadf3ce88903489510c008001085476a921e3258a0f13a,
0x3c4077c426ac0f3c77e99b109423f02e10002000549505db1548098d0fa,
0x20a2afe54110197401faad7f97d25d502e320b0660800842080549719ead549909b17a,
0x959610eb549b30d90095ecc2c5eb59424a214a10e10002000549f19eb65a4c60705a,
0x1cfc9e0b96128b83cca6a284df1910040008025c67af19aa4c84d9411b,
0x20164d3a59ba19ae2a06e80d2c14200420080284b8af9db26098c110fb,
0xe9a0edd38a760538eb511c541000200042a4f8cd94a1404458805b,
0x8f51adc0231c6d2266a50802008001527ca7ac5728345c88807c]

private def certLRRLL : BTree := .node (.node certLRRLLLL certLRRLLLR) (.node certLRRLLRL certLRRLLRR)

set_option maxRecDepth 4096 in
private def certLRRLRLL : BTree :=
  .shard [0x6d00a8170c4125cd1079a25b102303349a681a06a406b2081c021b93d02010c1acc85f896d8ff46036672fdcb608180349a044c11d728124,
0x8364360060080506b69cd3928639fb3a8b5f2c84b1ac058c12ba371acb53786601cbbf5ea0d12026,
0x25b14dc9a85434c04d3af9736cbebdbb0a6e7cbc3904ba91c45684b07ea8f2462851079663a1b5d084ed49d346,
0x4cd4d925a35eb0228024bd804600518b4c5c5f12f924241d41566bd9aa459d3a1ce960203e5032040008549f2959c136,
0xcda5feb9aa4e4c15851192090c46f45eaa0a2945de5df04a59f8ec897eb0f56d8f163373a7c6544029c5720002084243c6658a05077,
0x95e47921a6f96621b3a59fe9818ed9a6c81e1974403e088f8ffe5334e926477af1596107,
0x54791a23b442b7e443e0d58c3b2559c65522b602853c2d3e05ea268490e84b7078d8d087,
0xe5578a0f011b4b1e9b935d14ae7267568bd1f3e4908f38cc6a467674e07047,
0x264914599ec501beb33868e894e10eeef650c99dbb318f3741f036bd58e9cfe2e2a115003e06100218802a4f7cd8c8f157,
0x14e0a6e4212101df2ef75ada790f0a783605b02445111e2f5478d91208,
0x7eb146ce523713b7c9444946501f4211a2305f73c74cc9b25221b35c6c486088,
0x65453d22dd16f27207d48682b200577522251cf54cde76760860415133040100121322be6ea530a118,
0x243a8a93e8e7b98515b950610450d28e93873b0d774cc02a2216a2380202040141fb86688a93038,
0x4cdcc5e3e21596e12f919dc29f7083efa3bd423bd6e990980c8,
0x1f72f476c22b08a32cc55fdcca15761f9b17fd22242a10d0b003008021515233c58885078,
0x2d31e3ed6e81c482447010001f0db475c50b7e7cd21de13d4466ece406941650b042200401522c27edd926298,
0x8f490da2a9e3613625816751ab02a386a7407f3525bd7699011068,
0x84f24342e4ab453dc2f5bf263335c9b6c2c7527c27a7088e068,
0xa9b2678a6d9ca225835a1e1c40f85aa855da540165c6358544100400084e192f4e90c8e0f9,
0x3dcc2c63010e728882a8269d9f4d4b988a5008e95c0008001090f5e335c88709079,
0x1a7119f47633ea0d0c810e5873967022d98f99ae585878c029,
0x27114b8e2a0b12ead941e37397e6a98088a6a1801084000a0dda2a4464a09079,
0x6ceaec9d9bd7f761168156113141c01004000a11a0b762b931b219,
0x27a9d8f2b404ecd3dc343da3b7470a21109615820080200a12db345a84d10079,
0x3d2e6d074e85387bdc10badd6a8f5db15498e181e9,
0x95a4158490a0846745be367a0b7b9c57a3c50488321e9c41000200a919fb74068c11179,
0x7ba50c9d0f8f6b4c1f953e2ce3b98d484418b899801080010a92df366294f140f9,
0x9558181470e2b32a9a41e7939f5d6b45cd02054231a1801004010a93deb662bd29a119,
0x10b701010d2aa8fb22919c5427995745db3b3a50122220b9c00004010a93e4ba6e84a0e119,
0xd2b2f30383c8e608ec1ded6e7da2a18085884c100020084688f1bb13c4470807a,
0xc8855090c975860085bd3b6b78bb3ac029a4283a2c100022084c7ccd72c4e88e8c07a,
0x153d31aecaa67f57703014605910c000420085086edb29446088709a,
0x85d426a70da37022f4ce9a869422852e008000085096eda2e5274d1607a,
0x41a9e3c7b6835bc48fc0690e55b9e29abf406b8018f408208400085486f972b4e8880c03a,
0x13b90b54781ff35d53453108b017ac28100021005496edb1a2a4060703a,
0x631205109825306f58cd8ca942c3222a9ee00000108549ef9d2f3a70b0d0fa,
0x8bb05912011367bd9ab82b08b015702c10840000549f29d376290e9007a,
0x6f8ed28ae29838e61d962a84dd830840000028437add722366088e09b,
0xc7c4ed5b55566c80646448464080210002a4a82ed8ae4a88e180fb,
0x5ac0db52f194395c6b82b60c6315080200002a4f94f5aae5674e1319b]

set_option maxRecDepth 4096 in
private def certLRRLRLR : BTree :=
  .shard [0x2002d406097ad72768b8944869302ad8f322c31d942020ae3b8abc7dd336d3c200403c8079cac1061282351517cddcc2157a735642047c5c4000e201a0ec70a075,
0x40e3c3a1ca38226c142b2198d063b6e50511dd403c1f60565e048a44ba42ecde9714696c68ac11c3c8500061004878cd4a7256,
0x9ee28030b9adb40e05ceb49d486608222165589a1d65abee607be5259877953ad47eb919d386,
0xf9c3f82cec9fd28885415a9adaa0b6101865e1907254a631a0ec735c6bc44450ca8618000084222f4878d8d0d7,
0x157a8f14d4b8e7f4a2c411d1c98899bd128e5d541837b108efb689ea33a6274480a92027,
0x5037c5c715aeca5012e2fd0448ae577ba08a1169fe18bc1d5c07eaa2306aae6430e17ee41040109028436eb11181b7,
0x9a76124d448060f54d80b5030d2c58f9066959eb565009b975aa36b99470b00115c4004001842a3e6eb4d96297,
0x1316b087db18c14fc02c5dd11b18ae0316361b3c7b3a98872a29888eb06084000882a4b7aad324157,
0x124a6e03e296bf21c7eca299eb5050175854607257c7b9e97940848ea8b002108800fda2a508cc93158,
0x4de51e2bba96043b43b86062d2bff4d6afcc694b97208c054d438000480211e03c5ca5118238,
0x114b19f2f6ca693416289d71e7cfb470e3928c7cf7f35a2400f0b276760c770469884deb882100001318242e48486078,
0x50d1828dd2258428061333b3fa42aad2115188cd2e9ca57664d7bb3520841684300212040341a2f4e888900f8,
0x13c6a397c239620b015a84417057e4ede51b99b8d9ea7f237373406005743304010a001421be5ca4c09098,
0x10baa4e067151d98508a9ad1c7de5312c54f927b46ab53075ea7111206622b102100021425b86298c91178,
0x76ce7cc5e5e6ac4606a21b90c3838b0126e1699d2cf633a7363e8a894a445ca300000942151fbb6cb54192b8,
0x4914c7b2e5536460dcd732701cc2f1a8e5b94673095991f3aca9eb9c401446a83040100821523be6ec949b198,
0x10dc9c93411494afc2e7493c1be9f91b4e0a52eb8e6bf0489087363800100021527b25298e940f8,
0x6f45d44f696d28c1e421a81025cbb4560acbb58d42c320ea22002108001527ca6eb5521298,
0x3ee8804db1ff119f61415dd17632f676cc804488b4158010800108cfde37548ca8c039,
0x5fa7ab1268e0e5396c24a08847bd03d5cb10a82277b18010002109711ebc6ccd0910d9,
0x93bac217a6a186c43e15d4b5775f2662121207e11800080210991a0b75278a8b119,
0x26c1fc01e2a101cd25c2848a998260ce7d6d04f6b1580913ea9c01004400a109db66040586039,
0xdf950d32c5cf40d64c22f2b3aef2b3b0260e95421421800084200a11e130547cc911f9,
0xae25391ff65813a731ca38509f415dd7281a29923176001004200a12e13d66b530c079,
0x1aa007c2d91024f1ef099242b38175c6741ad68e80a0b551c00004200a909ea74470a94079,
0x7cdc86b6722b87a59fa0a9ab533b1ea6208903eb1c00004204a929ebb4868890159,
0x15ca2ce6f64c5c1b1574673ccf2a8ca1106039800084010a92e336627cc90199,
0x107ee8f0f7c70d456fae33947602a89c9f3af6bd851104a130a5821104000a93e13a6670705079,
0x508cce599c50e980b50434eb8466ae9a04a920e95820000210a93e54174cd28a099,
0x6e14bb237058a76ebdf99a7a889030910a0c102001084b84f5e325a84d1809a,
0x348f2a1e8a04542393b3a15ed6344c6085c894108001004c8f05e2e567cb0d09a,
0x11147ee4df5820e2ce5776b1844c4102750c10800008508ef5db85aa931315a,
0x26e8532120a185c611dceb0bbd7111280c3902c00802008509719eb45a849100fa,
0x12745be2ec9b11157931a999c36a2841f02c00040108548f09db154992191fa,
0x263b0995646b7ad7aa7a28610111844c000401085497198af5490f1923a,
0x1261658bd30d79dacc539bd2a8404ac244ac10002100549f19724345499003a,
0x2088326776e89a319428dcac2f1030000108025c078d94a33a68a0a07b,
0x735955592bb1a232c48c8cc8400001084284b7cedc32527848807b,
0x924862359d31981aea1626d0c222004010042a4f84e9ab34874b0f0bb,
0x50df1b8ab19557118ce460002008021525c27acd6aa4c8501807c]

set_option maxRecDepth 4096 in
private def certLRRLRRL : BTree :=
  .shard [0xb306483273f79fb03597be3e2a6900896681e6426ccd69d72a24f3e1306684ea151e07e03c4a9e54231882f1ba6045,
0x1e7add7384b018e42bdc5a03ffe0762d66ad8c01a870a57a0a7f03d8a261146be7d2aaa17a3d53240083300004011a447cbd49e316,
0x3e245a5e4ef4452fb8d1c3e7c58b43c99e8aa5e71ab879ee11b80e045486607aa863542e38505086,
0x9a037988ac6a93342dc66191be38cbe50666fc5531b81a5422bd232ce1bd0a1abb73814211d4a600441080203c569cf06037,
0xc8c12d2778dcc6d02805aa5be444c51e56d50e39c762694ea5d690072a7260802208025bc6c64c0b057,
0xdf0bc21b1cd45c63a18009b5060c7b784b128d243333c7c10542e3373153545eb0697735ba31f9cee2a8a80899061040248c283e6ec9318097,
0x4e0255c9864252420ef85102c71538760637354ab491c84197d93d10f5d3b32cfcbabe0c05082e7284400002a2b4e89018237,
0x24ac9a02fc1d2023c46d210371a56ac8904bab8933ce918b892488d3670c43d7c574288952f7004012022a478474d930b7,
0x87043861c90f2000000800607803d01eea4f94e9ba8127,
0x27ce00f1f8786808a3247b13d823d8924dc06f692854647ebc9e9e3beec446a91d088a343880100c411a1bc6ea919e298,
0x1f98372b1547f162586a90df32d92101a2a6545eb0f4e8d5a0418b41f31420004012e0c07898c8c0f8,
0xd392043bd9d4d3cecdf7152cace4513e3db27b8c6fe57222e5e82dc306f4200010c401323bd6eb5526158,
0x82b440bd9349d6a41f4a04463bae39cae1412047d4300200802142138529d115078,
0x1168ad4cb647a1b9621a32433e4a055833b2c0e6d5825208cf8b8020180014253b7068989118,
0x2f560a24db0234aba0e462c7b5adbde568d1fb3ecd224894434384000044151eae508cb0f098,
0x3149d7cd845edbe5dbfa2ea1e196aa865cb4d406c84cef44042008001523ae5088f8d138,
0x225d08679235d246512f3f1d2f571eb37311090647c84040008401525c576b931d118,
0x31f49e0ee138c07f1c2af6e9731f15bd2ba80cac3013b14b9bbae6d43b1181044e503042180041527c674dca8e178,
0xf3532c4d612f2489108673721855c2a4f6b5a3beb3bb084142142182100c00088f172b4674b13219,
0x1fc02e4aef01da558ec12062c292b266c6982e0cbcb9de227afea50992070a9c40008211910df335cb11201f9,
0x27184d6243c1e82c02152ae08702e505d93b63d26a094c143266421000400990de2e568cb08039,
0x21c678164ce22d9d8a8a79da8acd35cea81905828ea2021000200a0fdbaa3c44585099,
0x22e650d6881e98a351882da0ef01b35c8c6bbd75ad102a104645820004600a11ddb45aa930a079,
0x1464ede9c8470471954c34ae6c634d12851710e421000040a12e0b2427ca0d0f9,
0xa6f9d6b92440ce7119a8cb6c4a3f739adc0968843322420004000a9059ae5270b14079,
0x268c2491d40d5a8322161a81f40ddc4ae49d2c1620ce15d577b551960c83ead042004211a91df2e5690f96299,
0x1ac8c836a9b2116fecb0a92e13b64a0e95189,
0x3ed90f92e1ff4c2122cbc864d37277378cae5d0240a04e11820284000a93e0b25284e181f9,
0x11e59cdb85556f5f90aa6860ad9221c1400004200a93e53752a0d09099,
0x1fcd2550c49930c6c55ae6cd5cea00c2889e60e000401004884cd522406ca9003a,
0xf9aa8e97f35293cd1352fc2c9b10eb29117110000021084c8cb93a43a68a8709a,
0x271cd954dd457426ceaaf3dac35a84a0220708c00802008508cf5db660949890fa,
0x3ad04f86b7acf837a282aa510344e00002008509709c2b3a68b0c0ba,
0x7404a0a751d170bced71ab318b0050216ac00840008548d05ba94c84e0b05a,
0x7ee4f90c44b7d73df9c1c4fc14a2ac0620c10040100549705f333e70b0d19a,
0x26d029c7ea2be5368de7767d639906f2201b0aa322e10002200549f099aa4c80c1107a,
0x8527e118c4671d08ecbbe7736522244211822e00800008549f2a2ba4a9099003a,
0x274a89442fd6d53640c7080d9c63408000084284a7eedab0545c80a0bb,
0xddc9bf6b628dc2e32b41c8d0f052084010002a4b8cd999f345480c03b,
0x4175e1ff414e96b450f788040000421323be6ec96ac428090d07c]

set_option maxRecDepth 4096 in
private def certLRRLRRR : BTree :=
  .shard [0x1e3c78218710650c3c24184f2a5ff2d3e5480b066e04f894eb4c3894919a2478a4f12588c2ca711abb4a5f8cf09a93d30f0c5,
0x486178286c1971a64d14a4a47a3ba8e2ef9f1ff8e2cf3531080f390946a3a6483d476ca394bdeaaa020330b0a104000184c84a8f971b6,
0x77a2645e95cf8a04108ed4885130457e77d00da71d9182d235d187a10138a8488de6672456834d496f992f306,
0xa8e07af57248ca796887587134dad834af25b5336889524842946d9f2add11733b7261180198271040408023bc6e88e90197,
0x1216805cd8c8a60e276947286f427b6a7a5094f6c16484a60225ce006c4cb1cbdee95d6570ecc1405142570040180126426ec930d137,
0x1013384ae79d1258f7468f057580f4034cabe3b89650880d90ee52c9163322684768a911f087,
0xb6e61c0356de12d8adeeb88e4a4bd2064835e390c478605d1d258d2d34ba0655e0b688c588080208042a427aedb312f7,
0x6743af303d68059830e085a3989d15a427ddffad2e0a7c8922c8c310b140c6a4f5688c8b107,
0x3778e0c2ecb4e3292d3c2eeedf28341ea859cc7595b1720505099bb84010400109faf52a11911d8,
0x478a46a600a32046af9e328a4b611036a35aca8955c9711746acbd64cd22ac00cb8304210000321c274474e12178,
0x137c24d420b3653640e0897a78dcf3ae0ba051224510b000108021320b7647070b0b8,
0x1df114b559aeb00a12eb2a9a40d31fe87575f992a4440cb8b04010810141eb75474b14118,
0xf07663b0dd20d9caf785264a02b444040000421423416ec571b218,
0x166c80939e4e92bbafee15077062e1fd484e6b58df466a051815fa3042002021425c26c84c06038,
0x7f9eca71333c69f1979aacd4065589a0c6d6a16b35ea421960fd420401180015213f5e9ce160b8,
0x1561c2acf3061cd240649191af9ba0a8dcd6c0f697a24308ee2c004100421525a43a58807058,
0x4d3e4cb13871884822a00f65cfb670e7728b246bd7d8986b31afeb5739af5cca3004a680b086008061527be5690f17298,
0x1a88354be6d4044103d03babab78dd8a63e64890049,
0x3d1a286e827341f8d06f052eaf3a6108a834358210040008ef9c2f447478c0b9,
0x10d43764e58e8257a315c29d2b65783e7ad2f3b1188033ea182008c000972213c547cb10039,
0x3149282edd2a1c4e445ab756d5991128403d39c20000010991e0b75cb111f2b9,
0xb0a7c1455582e85a086b4a289a4b81ce74d104357266400080010a11613f6ec96a6319,
0x6c17ae95508506d46f934b77740faa799b1b1745105cd23421c00004200a12a1bb6a74d17219,
0xf0c00c2e630a5bcb21f985af4a2b814d72d0ef6c6194c843d66004084010a12e33b62b088c0f9,
0x4ca3ce8e59bae6e07211951ab739768d8a5408a07405821080000a90debb5498a900f9,
0xf64683063b59898412b59e925a5645c8339f5ad7ca83082b215c22000200a92d7aa4c8ca94159,
0xe74cb0d7080a1b38d0923f1c620fda4b00b508d9957f27d9787b4848190e8180110c600a93d9aa5078b13119,
0x3162b03df342d366f7d7eb0eb46a1438c77a8933b1544128e89820080011a93e33662acd13119,
0x72e1114729da14d1ee31775cec50220c5422c00842000427ecd828345898d13a,
0xf6092878686c428c25b26bb56a308b44819170100401004b8d0603c6cbd29b29a,
0x1820d2b5ea18710f4e5c1daf599c4a144108e0c008021005082c97ac4e84d1219a,
0x5684fa27394b4fd59dc52ce4a5c0283a108000420085094fddb55888e9319a,
0x1337058a9246a708746f5e8f2222111baaee00800100547edd4a3385888c05a,
0x6373c95f8ea3775cee7042880943462c10800100549515dae506898d09a,
0x57e4b3b35033ec46a8d7d79c20a844591ac10840000549ec94a63a6098709a,
0x17503a65ab7f826b0a82a12b6ab59540cb044633a810040008549f25d335a4c70a09a,
0x2fea6b018a6accaf586643b6160cc0c500020080264178c939e325470b11b,
0x4ef316b0bd4e341d0252871ac1a2000210802a426e88f99304470709b,
0x15ec318c2b23158e96049bb28ed43000210002a4f8d059aa4278a0d07b]

private def certLRRLR : BTree := .node (.node certLRRLRLL certLRRLRLR) (.node certLRRLRRL certLRRLRRR)

private def certLRRL : BTree := .node certLRRLL certLRRLR

set_option maxRecDepth 4096 in
private def certLRRRLLL : BTree :=
  .shard [0x3661bf00000003681c00008004d626b13631b1885242948aa4543691c0800c006d636b1b635b1a853429c8ae456d666b33641b2085642b48ba45c05a02d41a20d05078b104,
0x2178f5997480661d11609690ac5adac303a29ce55b8ba86beadd11133103c8c07a02a4b196c3f3ce071854f598b7e91c791242014cc310821803e66a0f161f6,
0xf0432f588cad95ab28c6dcc9210272603fdb76480278f3e5a7e01093703144b581813583324c91a7d3e3977aa9ed0d93310845790e51080008d07eed81e316,
0x1530aec9244f6192547461f872133a026eab54aaafc84406b6b68f5005ed310a758539d6561aced282d01a85020802408549f090192f6,
0x29186e26d272ea644f2a8ae743997454837032a400058cfbc4bbad2dd1f0b17656a1202e31600403004242e405c709077,
0xb34e74d3a35e2bb26e08944d58ffb852638af31c1c390c104ed1ae43c953e66abaaf67610ee9084813e060086008466475880b13057,
0x37710dee3021e28e1faac55640c9d473cff11b08b9d8f0de6ad58894403a270002000c284b5cacc8e197,
0x77217088ecf5c6c76a52a483ccdfa9c3279e5c00244273abaa4576c9318267,
0x5a4ca2b461c3000a54aea40cfac689b6b706ffbd60fbf3200100bdea4f7ad969c287,
0x14a9aa4d57184a91805d36dc80105c021f6424381eb10e03c6e98e941a8,
0x218714d0961d152143862cb02eb9b4a5e561099085f94040100021221385aad19a1b8,
0x4e3e58aff27902d395c40004f9be69dc0cae071a8a60f7bc84bac8f10894c278c802000821321bd5678b8e118,
0x988655b0f5aed0da955404d38ae030f885c1a3ba74e12e6ec28428694304210000341faf4e58488058,
0xcc45e4d5d37c09b0dc24b87dc0905ecbb16989ed5941484580b048008021423bb6074b0f0b8,
0x4912e3c82afdc69fcb95a409eb6b450abd03b9dc64212217d0b000008421425c682ed729318,
0x3309fc2beb85c3ac9b3c0ea5d38a0d7ac5b006a083591b57639f382844a08a9eb002080421521be66a53a23b8,
0x63816c0b10c49fc26607e09cc2162641525bb5088e95248,
0x11c748645b8072b6f881aeb9e0475d593909fbcb4bac7472f140288d8430c0008021527c266b50161f8,
0xf782a53fb22c1177031e77eaa108c4309582000021080f1bb24668a92039,
0x110209f4ac4d057aa67f2760915957475b5b4a8144422cc1c000002108f11f3c6ec96a1379,
0x21b6a513b402f98345ce8e901ea88568f5966a182ca4332a40108000098f599c2c4478c059,
0x4b51eb9e565ec6002ff1d2b0bf372d6602142a609c20080000a0c982b4e48689119,
0x3bb9f09b562f016d1eddd01dd5c573c6230207429801084000a119fb7527ca0e139,
0x4448c668150d92d6138f09ac956a8900b4f522021004000a12da2a4674b05079,
0x206705d5932cf9beae0d1af8eb6c4b4a34761cd104568e0e020084000a8dd92d3260707099,
0x147505a08fb02a0d260e116904da36276ee9f415ea890a0472a5c0008c000a919baa4c8cc05099,
0x18606b23b3081c2ec591741a295f119c0d4caa162e001002210a92debb4474a92179,
0x1154188a75258aabd72722f5918d88acacf0d607c5b550d0c467cd5001088200a93dd375a90507099,
0x19cb1c0668a4f950486b693ca0a2166bea7a66c148120eae020004200a93e3416cc57a5219,
0x2260a59978e665eaf7d5899228890522c4c000421004682e19ae529d0a035a,
0x6e7577c4f806e352d5d729708d111911a34108000084c66c14a7444470807a,
0x199aae72f40fa043e53ceb166ce888a8503a50e008000085084fdbb25274a0e11a,
0xda5edeb06311b8c17464498ef7eeb8e71c41044c0b10c108440005096cd526426cc0a09a,
0x8d232e3bc0a565cdddb9c3742804621f50c108000085486cd727406488e11a,
0x17fc431e7265dec99d5310130ca39a10008400085496c979d386090d0fa,
0x8b9c6a86d2cd6ad190986891dd3010040008549ef5d2d2a5078a11a,
0x8c192e82f31f39bf46cd5420311a6a0e00040100549f29ab35c88a0f03a,
0x6255097adcb1f034288e2c2b308000080283e76d96a5304c50509b,
0xc18341116f896e2c2d0e2cd42080010802a4782f992b4064a9211b,
0x2afa4e985cd0aa3702d182000210042a4f94e9aa8324c48705b]

set_option maxRecDepth 4096 in
private def certLRRRLLR : BTree :=
  .shard [0x14d89506a3962961e8234a882a116d0505f40ce4db42094dd1f1e1704c67e79969488f0b9983764fe12c662848c9b9c4d998dda2e3e5,
0x2a25f6ed6f4dc4accddcb3d8c1951474afc2335aa91aaec20431129a488db58bccbaca9ed8f020c8507c70a0e6,
0x361245c85c5d12a956e4a32166c84d41412a8579e8927f0c591e9ea1d60c1c6ac63ea5287bd4e6ba10117f310408c200054765898d196,
0x61dab44df5387367bc7cc26b6a436a1855771eb809975574d25b490b8f3b573d2aa856f4e62048d08600041084a1bc66b94981f7,
0x1cca12e29b19a639421c4f4b01069c76f0071f85d1ad2f8c6a106517ea98002000425c678c4e9b1d7,
0x52928ca7085b655367ca02a5b451305a3e49df883403ad0cc7954f4d2d609440f32700c010002842709cc96077,
0xa895da3d7de1635d98b1facec2b2f3e8847e43c94a34088bad04d6e6e98c8450c6b8004214002a3d6eb53100d7,
0x31cc0739686ca70805f6e98de1846e7651e8cae1c128019497b5119e95c7d3b7280940152e6104012802a4b5cacf8d117,
0x19ea9366871c4177d31f8ae38c48893204f1882d9dbe2ee96382805268f544042000c00f9e335278d98098,
0xd10dbe3fa1709cf305196d340dd05ce477049320ee6c8000084011df2f5088e8d118,
0x9aa4d409a0fbcfbf39e0994fb6fbd39cce4af723cc5da2b1044d2c62848800004212e43e7858487098,
0x32281c39c33199cea5b2c44b2c4721227a49e641996b1d8f0ce90a2244bd3840000c014181f346068a0f8,
0x72e35a4b4c96c224042635e357700b3b11d2579ebab109084297943840100003421bb6498b91118,
0x130e01008d96a8e1e3fe854028212b048b92c88b475c3aa7a20a9047d2b840200021425b3607cd16138,
0x673169a238cfa42781e542228b51ac8817381bb41d481469151faf4e80d12208,
0x12ae62b4d6dd362ce7368ba12bf3638ae0be416b35ab72d87084a406a63002080421523bd76c53110d8,
0xe113d85897f01cf0f2c125fa8f6b674c50433a1cc96b16bc4b1160b21cd4a845008001527aa444878b0b8,
0x6feb56c53c6998bdaabc7323c436e47d84c7527ca5cad01a1a8,
0x4849fc40f4d28eceacd786e61dc2026a8b981c200800008cf1bad4c7cc05059,
0x71a2bcc61d28d47ec1bd301eb2bd6685220347ea60000840109709e223a60687099,
0x4e789086971134a78ab4a9ac31cf76a83098246764000040109919eb75490e920f9,
0x11128027482d01a44017470c7a4ed4f1dbd9c3b9f90a28222889820104010a105fbb70c8f0e099,
0x192ecd44748f0972e271611ac10ecf3d4f59aaa0b6a0390338c580008c200a11e0b73e5880c059,
0x9291c892f3040076c0431a411c7d5573ab328cebc6241033e81800084600a12e13b4c34586099,
0x10f8a2b965130d562aac091b2d0e543c7775aaa40a026715c00080010a909bad4c84e18079,
0x43587011e44934c911b5fd33acd40a10447899c20000200a929d9e3834486079,
0x1c40d3e68e9eb42babb83959c6288142739c01000010a92e3315690e941d9,
0x4cb0b207250a98e2cdc448420ba93e1375498e941a9,
0x3e4b7a9e9d31d0cb9e716d0f2ba93e53d74d57a8049,
0x21a8a1c02022b12c79a15eb1ecec48830a02c2c108400004b82f1726466480607a,
0x9c0010db40eade17e6eea1622802262e000020084c8ef192f4e84f0d19a,
0x1a8739e023ac89a3e73573abc859b5ee8440e98750a11000008508eed726304c68609a,
0xe5257c853cd80a11a5714bab448cca1731000840100509719da6324480c07a,
0x574a08b025ccc7aecd940a94611560e00002100548f05f295088d9309a,
0x3069d9c279729344d1bf1dd55f2bcf18102119814c00840008549715f364670a0d15a,
0x7fc2e354c2835afcde96094a04a1ac2c00802008549f15f294c80b8a07a,
0x118333150ee69af0d004e2ad4b83308000004243d78dd7263a5480607b,
0x3a970a9adee971519603a0c3a0408400004284b76b9626426058603b,
0x22752c531e1a8b469194d18535f50000210042a4f82f9b31569511319b,
0x9691a8c84cd325d523c500420000215213f76c94a43a54a0e17c]

set_option maxRecDepth 4096 in
private def certLRRRLRL : BTree :=
  .shard [0x8440e914670861d128d9ac528182e2ba50a46819210dd5df8f6b2861ebe6511c36e2155ddf4f692851eb664d1c16e1155555afed785c80c045,
0xd2e11a36c37e00d123e5570b9cab637e2311c747c509617f0fc261c52f711275a33cb4e50da7e794e78549c9a825a06e1218000008c45e689090f6,
0x10483e9f0cf0925db8ee592ec71fb2d45954ffe6ddb1b5848dba1909a44baa5241d9a5be2d6643302c5b56d68ed97774bd715e66180233d0c340821105096f9818256,
0x4ac9bb4674eb473125ac1f8a0d490c8555a8aed14f9d65f3312c273a1a2905589080001801fbc66b8e8e197,
0x218d02c2063a45aea8f9271156821916143a90c125f0a800f3a5fd52ba0794a44258f84410400084244370a93a22b7,
0x162c0d423d5a4116618c5018e4bc1d89ea55454c2ca65635350d002e83b6888e85067,
0x2a8019944e8ba6cea04428c79269384249af2988ba4cf7b2a2f4f63c11088a5060c020080284b8cd8e8d077,
0x12ecbbf64e000519a3ed00db3857709df7f9993a0d53a4978aafaa477aed91a087,
0xae80e50ea3253b50f45b508246ed9e8a5c530984c3443fbe5265ed62c2c8d2b4010010842a4f94cd40d137,
0xb783f9498853634cb9c9958fbe1f923663129419b5eea9a9e99c31004681300210800519fbc66a53a1198,
0x19d46fad4d129a245ae32da2802dc2176e886b0d8f32ca4015840402004212df3c5ea531b198,
0x5c3a864af13e0243ae10d40352d8b953d6c1b0759851426283042100001323b24064a8f058,
0x1c8133f3cd3dcd73f2f261a3759aee51072a012c1e7420bf76a9319268,
0x3915183603ed7758bf8f8e54b86b58b2962d5dd0300b28e6440421000014253b68a4e9a1f8,
0x241709f0e6a19ca8eec88238248dcee7f98f38853b16364f84ddb21174119c04050040151db23044585098,
0x42261aac5a1619ea479a4c9915ac5104ebd7399f828851215873802020021523437670a8f038,
0x22245f95890398c02368224b960a924232ce3b7bcf4060295281943800008061525c27680d0d0f8,
0x21739902f24ad6c29ed483e3117fe0221e33dd59cfdc10454065113842000101527c66cc4f11218,
0xd796af98c06901885bc06796bc9ded63a1c8442d223af42102008022086f9e376499195099,
0x11f28c038ec9f490f80429a255859666b7a8b29821e064010002009109ebc6ec8a87099,
0x923ac61080f6c5fa21691b5e116b2cc4264a637620010040109909fb35474b0d119,
0x1690b4c025c9019d2e6b7e60d7839ac224bb3ad22c1431aa400004010a0f9db2527480c0f9,
0x2bb13b8774ce47759bf695ee8f5d0460a253a3e62001080200a11dbac3c64486079,
0xb4882c9c27d6c98d9ba562677380a54a214c1c01004000a12df3b6ca4a8c0f9,
0x23c82bd542a525836642b99fc4204d514d5c00004200a8fdda0345c90d139,
0x126595a1c117f4a53292017a30b61d33aacd9d80921a0b342001080201a91d5283c5888f119,
0x3af4a5a15f8a0a264f13635d4d7cba061945847e62422000200a92e1366690f99219,
0x8f91988749011c62c99a366ece72868187056519c01080000a93df374858a0d139,
0xd0319c86a47b8994c19e2eed5c47564411222c41820084000a93e5325aad019219,
0xf4b1311a20de6d56af976b988542102468c000401084866b55284464a921fa,
0x7db1ef4be2016b41e31196aa557464c6086fd88000c21004c84fde2f4e68b0c0ba,
0x8448b81f899d529bae5906c420c7e02a00040008508ced8ae4c3c58803a,
0x8899702f48eac5cb99cddd788904443aa0e00002100509705a2a365858509a,
0x11fe8ca46548b0bdb474d67c825732258437706a10001008548cfd8ae4e6488e17a,
0xd9885ce51737967698f42110ac0222e00800008549705daa4c5480a0fa,
0x2621581a8ec8cb5ecc7a894a8111ac4e10002000549f05f2e5298e1807a,
0x2ad9f48eac59da3b5a13885210e0e00802000549f2a2ae5680c9311a,
0x10747ebc66649d2eb54883602742200021004284784edb345288e8f09b,
0x1f62cf7463c72fad3150e00d4a1e2004210002a4b82f99a6425068807b,
0x4a2fc30b7186269b50b58800200802109ebc6eb55223e5480c0fc]

set_option maxRecDepth 4096 in
private def certLRRRLRR : BTree :=
  .shard [0x134e110245b9d9c4c00a24a268022ee7171080544c4e806b946d9e7410f88335f6362f4508444059512580a80041430828a91d91b1c5,
0x762270570c7cf2b810260653344f288f497ac624b332b495e8c31392d31dba4826c8913d11dd7398bb114803ee4c108022014c6e7868c076,
0x21f664813e8df989c7208a78b041e087601885406e2f3101c9c74c447b7187b0ec6b80208250bd9ad81fd96735c60e2a6e23503622e11040214548ec8d93056,
0x2b913bca34ce919780c42c90c634dc3e4c7b10850f85a3d15b546d2b8fe84121288e60206100423b45aa0d16097,
0x1c19e0cc2afe18d892e8d0096a802ab3a7029ae2d3cae306bd622cf5ad4c891089a9620401004663f64b13a0237,
0x142a75889c87c476935d3fb87fa4188fc04125dc1e307729a049284682ed09a087,
0x2abb70977f187350310d6c2e8306600920ce4f314ab9caba676c8b760940842e7081010002a426ea531c137,
0x28d3531e6b6f9672a8f0d24e4267a3130b51f956eb0b992b2122a4b8d05795087,
0x1ab3ba4c925242fdb151374ef6467a6b590a57c6b9d4f240c06652b04210080109e2f549d118038,
0xf856749b24808b084461dca756634f5d60444286e138400080011e23e789ce961b8,
0xb6e62d05004541206c3582a74356f5f13f0e13106869744400200882131fb35c88f8d198,
0x8ea41fd4fcf5b7ef251943a6ee3a59ded92864835593d1fc3a5783b947d9d64a5008a30300204042341db64a68a0a118,
0xe760f57504c05afa8ca469d2b3967585d290826cf7848001080014233d6ec0d090f8,
0x1ade35913609cc78b297474c35c75c92257cc7beb5e3aa1d90a210d40b802000021425c17688c98258,
0x31f3848c0090d2ea77e41cd2c49c322d9ebf1bc7d20d6655d4ca2c70d40020080295213b6c90c950d8,
0x3b4873c8022060c284118adc626db8d03f52bc739aaacb17044c5054232400080215254176c90a01b8,
0x4001c9e14ce445f7b519640c4808fca2e2a5ce4af308828278c802000401527ba6ec52111d8,
0x533823c1951e8f50814bfc8506db817d06cd3e77d53b1e12c281050d2b002008221527ca8ad4d0a0f8,
0x9190471840bc009e8fea466b8b9afe7aef21002441c98200002108ef192b3c54988039,
0xbc33c3a1917e8bd48ec316d4e308ef1bc676e42230232f598210040029721e314c64890079,
0x1ffa0a469453c3e5da44b80991df375ca4b11109,
0xd5d7bd982a3766d528323c21b03eaf5d2b303d0a4282bc29c02004200a10df375c99199199,
0x12ca9c869a8af1ad01d90daffb9dac4d73854440461c1801184000a129fbb6288a08059,
0x1f88e836e28728b500f5533107639d5955e60e19d8a150d0b58180000c210a12e33662b0f18179,
0x4634b151636610b45853535e99ba810a2234a5c20004000a90dda63a5478a119,
0x44692a91c889db792bd73c9cce8b0104a50c41821004000a92a3bb549500f039,
0x78740110f1b4c6f90fc887642b44f661316ee688442b3ac5821088000a93d921304c707099,
0xa4aa5f079196991ab97565cc812108b589820084000a93e32d5498a0d0f9,
0x22e8e3e67a13fa3d7bba2111a091662c100401004180f19ae5288d9827a,
0xd490d17a800d40386bf7375e94090a4323a20c008401004b8cf1b2d4678a9007a,
0x15a0320c1236638f5d1913f43d1ddac4882818750c00040108507ced92c3a6090f0ba,
0xe7ed0d5ff1bb149b4b8f3c34751151a509a20c100021005094f5daa3c4c48709a,
0x2e321e292a3e4ec535d2d1316c128358a1000042008547ced7192c4480c0fa,
0x1e2603a5948356213fb1dda345114b073121000010054950ddb15c80d110fa,
0x10bda8e35a68146f5e4b9a582a7652ca5b85814c081000210054971a0b64a80d9805a,
0xb505584aa93f7597a9d9a15a8088559940e10002000549f1a0af5268a9219a,
0x237c9af19fd6ee2c0cc654499aa100800100425c882f1b314668a0a07b,
0xbc0887a2c0e7cb165d891ce9108000004284b8d05db8427868b09b,
0x4ac56f52ddf5896a438c162118b5084000002a4f8cf5baa427088c07b,
0x6416f70d0195b50d654668042100001527ca82e9bb14a80c0705c]

private def certLRRRL : BTree := .node (.node certLRRRLLL certLRRRLLR) (.node certLRRRLRL certLRRRLRR)

set_option maxRecDepth 4096 in
private def certLRRRRLL : BTree :=
  .shard [0x49212248be6eb1779755ab30eb2d5b50622a8cd691151cd2e16a9319b0430524b61a85b516285366597e803c23605c23e8d9e55110f03412906e72bdc8aa207421be5c4,
0x4069a7b36b0141530c922ff85245cc6fc9f4669808c5f9244431ceef74ad2e39c8e80504322e20042400425290d97296,
0x7e6053e17c30a5b1b3183540833639cc84a43cd6aaa205c570bc457391827d017698d08ced61a026,
0xe145d22d41c20ba05a64652989560f3c7eb3fba18cfd37f5c30de982638507087,
0x15d02977250260f5cdd659bb21db8c6c1363c88800d05565fc6ae43f508cc96047,
0x1df4cee4488d5b1611d492066c1eca3a101474738a4dfd31b68c874af588c9c86eba1a534187c89100210012830466890d117,
0x86428e547c0788592f4021b0bd4bf0468e8ca183a094e284b7cedb2c027,
0x9488c82fca52458647db11929a2b47b0b53c046eb5501ce8b98dd1511ba11470fa86000011842a46829cc120f7,
0xee091d1d7e4829874bd49ee196a377dd8a0057a97241bd565d205b9d1bac22882f08080204802a4f84b4c8e197,
0x7a008196fe9fe16d033d96c9271a9c1ea3f0e838c084db08dc570567ca826321faca80000844111fb4548cf19218,
0x11173ac1ecef08563f8aad836c9818b2243e1c4c4fb58eccd567220a026a53842400801221bd78dd194158,
0x1c54b4c5f002cc46ee0b3ec2d8c7365dd3849d1ae5def158eba3210125710b840008801323375ab130b058,
0x104284ccd49472f53800888d996e7e0eecbb58855aace331904705a00010802141fbb6c84f141b8,
0x201be2523141322e4e4d619058142fa6ee0040020f691d6000c7e713f44d52a7085981d2c2800310061423be76e1713118,
0xd2623d9392b66576473521c7fa4dc17789e07d0a982cee36b7a40a1280f6380200012151ba94c7480c058,
0x21fcea84b34b9de06a1a5e82b5e0c28fe16f343de5ee51cf7d6f0242847b03840000023523374c8ce9c078,
0x2e343a3684238fd109ceb2bdde1a266c22a287443000108401525be6cc4e9c178,
0x2210c2d41a3ca83bc47dc063ce49ea614ee13c756c5ea4a0444d5e3800104401527c56c88e8d178,
0x2a2ca8a50887a379b6c8582b90ebb508a4c88f32a80108020084fd9a8447498d099,
0x90c77a3761dc4ecc4893700175efe6b1dc422805169582008400091059aa3c6cb0d099,
0x3a9c3a006e8083b69855690ee26ac205d2b9d60200840009905bb24c8c605059,
0x40612a509602f3d26750af86febe687b03d3ea790d56263220726ed400104200a0edc324c54607059,
0x924909183acbc11a4756e7ab9bd0e5d0845045085820000210a11a0bf6ec551e099,
0x87845a1c86f7b7c2393132ca0ea12ddb84474a92189,
0x417614eb9a7b81b8102d27b4ac816a5993071eb9a668c40aa150545821000030a8f9db2524878b119,
0x1cb0b1671883a63b9251620ef9b55cb5422143d81820000210a91a0b1549cf14179,
0xac86bb28516b302a6f5cf4a61847866001080200a92e0b34064b08059,
0x8623f3b9b20044950c1848da335bf52e3c8880a0b511c00000210a93deba66b50a01d9,
0x17280a50ec28c7564b350966332a2661aa9921dc6000004210a93e520325480b0d9,
0x1a19d9411397bba7a16b2843dcce50f7af22a55011704c00046100477ce192b3c7098c0ba,
0x9ad784440c79515ac758d6f42b40119c1cc008400084c82f9bb2529909c07a,
0x2696adc410e7d6ba96e435100442aec100021005086f9db65278b9109a,
0x6bacb8a2d4d5f93ab19951210c860cca100400005096f5db4548890907a,
0x8a2034ab5cde75ac5cb9bd00891a853302e10000008548b09bb24c90c8709a,
0x1c480531ecf0503f987abcaa22c2843722e000001085496f99293c6ca9411a,
0x44498665ec3d7e99c290b022b8cc10002100549f0592f4c64a8f19a,
0x26348e99c24de1c70ea9b22de62d2840ac3302e00800008549f29eba5074a8f0da,
0x17b645c166bc5e30cc98d27112be008400004284576e192d4c3458805b,
0xc58c90749d8dc21b2a09b11a1943004000802a4a8afdda95074d0b09b,
0x14bf254331f8d98d91301d6120ea2004210002a4f9505d315e80b9015b]

set_option maxRecDepth 4096 in
private def certLRRRRLR : BTree :=
  .shard [0x721324a1fa11e24c77b8b112b8af439019210ff08e126bbd858a95d57aa521854ae06e12d00fe04561bf5f3b3667d681b3aa84047221823204080a870b921b5,
0x9c7986c9c4b4c26916559e241c7daa479ae84792404d6507ec428e48c3cb92d775774886ccf19126,
0xd62364c8f05b96c5d146369b6b73468297d6ee363448d07e09662b431db337e50b84813f50c309000085484dcd90136,
0x1ccc741704ba140f8a5639e9dbdb529ae8840ab8f18f0e36641dda607a40c322ee23e78cd729107,
0x3e61f2ca7c53d466232a8e206da0b9a1c830688432e59f2d13d6da8a366fa0b334c84c1e3380402100426375c98f8d137,
0x6d1841a2b23213ccb7dcd446f52a62ba9818dc92d3387f666b7394bc11090ca8608401000684576c9826077,
0x1e0d01d4ee9291708d423c0b06d9741a30dcb39172ca0b1a381c2a3f5e9cf0d087,
0x2a767b373e51693264b33b8e385278ec24d868a9ad837173bfac66a8f2a81c010b56080010062a4b7ced919137,
0x1186823111cc8da470e63e33719414109f64ec18e3c2e3ed52260a05ea148021000010181f34486890f8,
0x11cc178c5de0620dd2b92a062d6b0837ccdecfd0a7b476c7740022575430023000211e12b5058985098,
0x3094afd2bb19d3674da6cac92e99e5488b66737bef2bd04f5eb0cd514d8442384002008c0131bb04c90e8a078,
0x36ee57a27a0cfc6599ad03b1ded2f181bb35af242108e81384000800141bb44c7468a0f8,
0xeba6d7931d68e35d4d6bed81bc6ae3be073dabf591a7777094080b4c43802000023422bf6ed1314158,
0x3b2c6a68da3858ebe0288991d12df4baa3eabb9c8302b140e883002100601425bb6cb4a8b0d8,
0x84e12d2f008b8c4b1b039053e2ad05ca41bcb417c2bce2b3420aa0eaa3002104401520bb6ca4f150f8,
0x1e6648375d87359884871b835b1b3e55d82069a20de0c000108021523c25aad10d098,
0x1faed2260b84181aa4481d7b77c83a83563a214f32ae7e6355ea02c40cd8c2002300021527b334589900b8,
0x236a0f24c42e763e8da651b1fc591d2a57c53317da6b1aac585020ea13002008021527ca74dd4a1418,
0xaec9a627f8213a961566fa1166a112d3630ae0000802108d05fb8669ce121b9,
0x3e9172d8ff18640b35286dc5dc9719ebc6cc519a309,
0x11ae15d11b9ab31ac68f268554133181c01004000991d6aa4e78c96099,
0x24b0a28613c0913933195b26a532190b506001084000a10d6ab4668b140b9,
0x367c959c8b276493c9c0bb9db33d584a008c24689c21000000a11e13b6cb52a2219,
0x3fa8c0d948cdd1a54b0cd7b970e5a368ee64244286f85c00000230a12e2b65e78d900d9,
0x9a4879eae33267c4d15abd5afab8f5cea88821110e81821000220a909fb764990a0319,
0x6eb541588335654198dd4afc6e8ebd0808c0b111821000200a92a0bb6a84b900d9,
0x91a6aec0d4fc0e9d01309c8344c45ad5d86e6b1026220ea9c20000300a92e33d7684d12079,
0xb5d5151ae8d593299cfc77597345401106851801004010a93e13d74c4e981f9,
0x6df494a0a73316c20fde901a79cd8d92a208abe89821004000a93e5456ab8d14179,
0xe0b07ca0416d0c2a1e79d5aa3102641352c000401084b88f9e31569919121a,
0x135d3b8070528c6d44269edd5453dd8d5db06c0c185c0a008001104c8f09eb7548901b11a,
0x117253db20549733d44b329a82d32530551200040008508f05f3b529909807a,
0x1556eb2b127222f9ababd582a11103f52c0004210050971a0ae5298d8b11a,
0x12153330b74630c5ed6fac4d9ee856188114c0e000021005494edab24864b9005a,
0x1fe05f5966cdaf3e34b9c44a0a02b40c00840008549719da9487888e09a,
0x2fc8606ecd5759ae68859a207c8ca10000008549f19bad5064a8b05a,
0xf6674288ea49836ac27444a3b8330800008025c47cf1b335a7ca9015b,
0xc3982b5b55c2d4810b8e97f1500020080284b84cd6a23e6070509b,
0xfad472d46b944c88698d89434080000842a4f8acd4a6304478a09b,
0x6106a33c2c3526622e5650042000021527c57cdd9294c80c1117c]

set_option maxRecDepth 4096 in
private def certLRRRRRL : BTree :=
  .shard [0x4bdc20884882a2cfc166f6955901611c2ee34e449cc58d01405b8e7186c2634598ef9a9c4b699c63b5f7e0634d5963c81220e980320401488f19921b5,
0x2d000002761a30a286b5e42b10878884825421c09a3aa147316871a3c34128e2a781828b046fa5890e7729724183c17201040208c75ca0606076,
0xd59054afe8b4e4a46ac02a17f65a625299907283583140791c580043396accaa3266ae6d506881931020041108544e88a8e176,
0x421219301b52ab36daca52c6a53df14150348aec09daacae0930a2e632bae2536a002d1c2a8484000042129485c486097,
0x29ce538e0d41a9f8c7670987e08d5655448a3bb2ded7be94c712a420c11cb90040300025bd78bd522117,
0x48465125251f811a14029292bc92866610e4752a1a3d61d3568d610888f4c600401082283f6ec9685057,
0x3de248ef9e9493b254f4ea314146f9c565437d2b33f374d2b195681842ab06000210a02a375498e8c0b7,
0x107f9c0c760cc2bc38458508a9f0ab807189972095258d06a4d5e8ebd054122483aa6004208042a4a76a8e971b7,
0x25acd869d33771ffa10d2029b80da46d2f1baa4678c0d128,
0x4dfe5a637766c09020327f4313238bc16aec7ac88140fb030021004011dc2e4464a8f198,
0x5941644a173e1a73bfb0158e819858580f96669fe34fcb80501a54b830441004012e23d78c8d100f8,
0x809bae47aa186515106c82137532a1a3929b323c1447cc8f048,
0x17786506e60cea4ef20d2160c01c9a9e92848963776cce654ea23442218e540001104214213d76b0c0e0f8,
0xe7b12abb4a75b0d32821e7e5cef196dc8b69d444d400a1aed2fb425437aeda9d1e8,
0x1f8e0c42a0afc57872fa26f332d7206f59cb22a1b0d51f334064508068,
0x2e310c8e4a74a00841e66682f13494dfbd4447541b59494c8cd3f840c0108001523b73c60486098,
0x48b9342fcd261a87a4ec0136cd8535717a2b7b18822473ab800000421525c66664709098,
0x1c2d992c1960e314189c86d437e46c8f7c2c4b04c962f744840100001527c682ace120b8,
0x25f8d906691b8c1acd98a57a86eed1d4a1811061c182018020088f9c335c9d11c039,
0x1e886004d2cd702d0ed91ebba5d47a5ee2bb189820b406a600108400096f1b33427888c079,
0x4f2927119211423eb753339cb1e7aa84529020455800004210990df33609d11d1b9,
0x49c247a9d88cfc035f4dac63b87373ea8c54108889801088200a105a2e4668b141f9,
0x168ae8408981459be6a6662b250c6ce52e0f3b5410a230a9820004200a11deb23e68909099,
0x4464e1426f2836053489d97e0f5bcb4113a441621801000210a12e0bb6cd12a20f9,
0xebf45f1945c9274c0f1b5003506af6ae0e89b022a635821004000a905db65280d18279,
0x12385a006d2df8d0bae58df4ce5f5e4a940982235c00004200a91e0a2406cc121b9,
0x28c3f2b6d20f61cc2d1bc21a81bd2ec9cb29481231a1801004010a92e13d76d989c0f9,
0x2cf55883d417eb8fdd19df5d98bd012908b151801080200a93e0ba62a0686079,
0x1cfae7283ec1c95d77c9865fb11a2143c05800080210a93e53a6e94588039,
0x12d952e80c47500d73eaabc1d4442889d4ce100000084884fde334454a0e03a,
0x11bc49ac14e6a29c2fd736c1d114051b852c008021004c8cf57273a68a8c0fa,
0x2e783a21fc237e677695a22044858aac00802008508d05db662c0c8807a,
0x2546052cc164934b8cd4542c7395f970a604ce40b57a1210000048509709eb85aa931511a,
0xb767d2a570094a5e5d31ce36143ca9419d010802000548d0ddb14c90c8705a,
0x20b4e85f7f991de3ddce445032842c4e1000000854970992f4674a8e09a,
0x9bf8b34cc0d5bd69a3cbc0c9a0b0740810040008549f09eb35aa932429a,
0x21826ccce91eadf12e3a220e28b820002100421be78b95a7446068909b,
0x2fa23ca59ef6b482138a58c2c22300400080284a8afddb45294d0a09b,
0x469ba3a373d674382211e2004200042a4b8cf5b315e74d9809b,
0x571c180df15519616d23f0042008001422bf76c9826324480b05c]

set_option maxRecDepth 4096 in
private def certLRRRRRR : BTree :=
  .shard [0x1700cd89e83c17030502ee9bf029e9e25cbc010bf06d40b2a824d226ac10e33494e65f77d90085cc6a896881784076f9771b9fa8f572a5a93df324c5,
0x8b095de2c84ab7100ee16b4aa9603328c3c52674bf8aa13168571b21d9dcfead9206d06678c8c0c6,
0x470c6946a53523254ad012a5850a15a48aeb90d2b6140c62459c486d56a69c3b79cd4735b133a0b984414a88e10804080549e98e8b056,
0x5303e2c005aca1526e0219df4a8dc737b8ba2c84e4888b575ca4cd5716a0921806348042008023c164a0f1b1b7,
0x139b3bc3fddc52658573bdb1f9c5607b546ad646fb2033d3da136ae4a754c82d0f8290880100026436690d16237,
0x2176eee901af56474f352803ff6440c072800164a961335b629a1f8eabee19d852c23301f884000201c428477cedb13037,
0x20360f61b50878aeda251854fe27a1dbe43b84c9f0e3c69ef8b309d56a5b9747aa173850211d286080820842a43569cb100b7,
0x88bc3ee2050e54dd1904bff0e077580d09fa09e74f801c97e0c601c89c018a0871cdec57bcd5e68ca880a1332701c600082a4f66a098c057,
0x1a646fb3129603dfd5a04378351e2098ab965dd4b8ef62645dddd9a808885688b8c00000210dc335c8901b038,
0x3431bb638100dbdf00d68de3f0a895b5a80896a044512f18872e2be8ceac58f2282847d0304601040321e375478d96298,
0x266cade8e511864d88e79b18e2232a8829c0caa188b551d5eb8f110a046b0b84020040132137649921f1b8,
0x8bc9b9d4fb2d499fc9cd6a72ae0a784c152f7763f9c0522450a6b0306210000141f376484f92038,
0x1205855023447721904503adbbe4d19d61db8d7098a35146847fc1dc9ebc14ec8f42aa2063638001048214234376d929a2f8,
0x8deabddfbb19a8dfab2a134142462d654cee13556160a21ee84800008401425c6548ca90038,
0x5d6a22590e2d0384a1c52021dd3c8229d9a265758db1b828150cd53840200021521aa4e89011218,
0x8862042cb530723d60922927180b02c508d4afd12bd36241482c6b802100001525b14c7068a0f8,
0x25805dedac830c90d6a0d5786691b50cd6aee9d09508cb209d2a040110401527be7490b8a038,
0xac07a1cc743c117c71989024c25fb43fbe8cd862350432818010040307ce192f4e8090d0f9,
0x78a0de5ccc8c9622a17b152bda8753e8a221127a18000842008f01e375498e940b9,
0x7568ce9bec85a987bd660d572a05087a1980108020098cd7274864486079,
0x1956d536a291708b85775631654881894f9820004200991e1345aacf991d9,
0xa1abcd5e881b40a41b87609459a58eac7572eecbaa040a12c21820184000a119baa3c6c588039,
0x238b9d1b3c40c99d96dd6736362d688434c3479a2020004010a12a2c376b0a0d059,
0x533aad4c707db24bb13e9c1e45bf6e28cb040bc41821080000a12e341527ca0e0f9,
0x10b007046d35c61a6b9e4dc3884ce2458ee7c2c75622b09427c9c00000211a90df3b64b4e140f9,
0x45f60d606b5bdb924b4ae6f5b19860432226a1801004200a92db294668c09099,
0x154e60098081b4aa2079cb5e66cc1230109635820080010a93db314878987039,
0x16faa7e783c0a4622c6756013b2b8337b58e950d08a80e41821000200a93e33a6eb5219179,
0x316cee41bb7859ecd6ced5c4ed587b625333086c8c740800840104437cf1bae5288e9b2ba,
0x8b297c5acd11ba1715da04c846b19d12000401004b8d11ebc5a9919505a,
0x189a5e5662d4635cae6ec28444c188ac008020085082fddb26068c130ba,
0x82225f205497216e0b4d0950ddb55c74d141ea,
0xd190d20479d2ea529abbd358ad803190ed9ce0a908000005482ed8aa4c5068a11a,
0x71a96f4c615bf53cf22edfa1504141508ce008001005495161bb6aa8e0a0fa,
0x342f4b0e2c908daa98a32d55c8b30072172e2800840100549ee95a8423458805a,
0x2b0447afe77378ddcc8af4d7575e21a3040a23422e00002008549f2633a527460705a,
0x48b10a4363356a633f51034d5816c23300021000264586f9e375ca531d37b,
0xfbd6ae08ebbc51d359818d014004200042a4584fdbaa4c74e1417b,
0x565198d4e25cc6e15c414a1a1e22080210002a4f9319d2f4864b9221b]

private def certLRRRR : BTree := .node (.node certLRRRRLL certLRRRRLR) (.node certLRRRRRL certLRRRRRR)

private def certLRRR : BTree := .node certLRRRL certLRRRR

private def certLRR : BTree := .node certLRRL certLRRR

private def certLR : BTree := .node certLRL certLRR

private def certL : BTree := .node certLL certLR

set_option maxRecDepth 4096 in
private def certRLLLLLL : BTree :=
  .shard [0xd986cc3661b08d846c234c1a60d305c02e0170013009804c1b34d9a6cd3619b0cd8669934c9a64b825c12e08264132099002000000000000e006003001807a03c01e00f043a21c10e0870015007803c01e08103d81ec0f644121d90ec8760a8048024012046822811408a056427613b09d8a81,
0x6eaef128c9b24de6a313e38829e8ee3a5179f14418f4571e1b9080c4032b0a4b925719133016ec7200931c68e3c74a348a93e533485,
0x3180fc0950582a6717800434e12bbd416b4f0b62aec702b3c22f20acb7e69037e506e98e95146,
0x35cc58d39f547aea63766476510b89b843f064533518cabc48f332a07752b8652156963da7ee99da1a9a02503c4ac01832008549ec8f0e036,
0xb5982d4370da072d325b338daabf03a1c3e63ae9df450b40fd614ed93664008ad5478000108023c252a0d8e137,
0x863b4752b2a34203137c1d8ef22fe82acb510a800f40cbd15c63b1dc42088d62600c20004264368a93a22b7,
0x30582caf918de315ca88dc39a935a566d221319ad6cc8c83999047b99f2cbafcf409d2502141a2700020980284784c949a1f7,
0x3ae4f98ed918c104c08d2bb31d34f8ad80a4979a542404ab09ca0922a436688e9b087,
0x6be19c88cf0431caaf80a484ea779bb36402a5e4173e06a4f6c94d13027,
0xfea951887023ae1d2cf4705dca3a69c5057089d8bdc21a4a6c7ccc0420004010deb43448789098,
0x2738bdb79c99e2c839b88b4bf531c0c1c6b3a94a746b020d11e14a84000800121f294680909078,
0x2042f8cc13891cb9fd5ed458f8dc44f58bab329ab209601c2a0420004013213c529d115078,
0x1e497130809ca5a2a712c62d48371eda6602d627beb53059a0c114f8b84001800141f38564c505098,
0xe023313279782fd217584d475ef84399b3a327b330d75ccbaa1084422b002100441423b0549d1180b8,
0x35e8c6872a8825b90480ff67b479722da26735e50967ad208666ac2844008001425c65cad199198,
0x62960f833db0446e5b70654b9c39062daa7df5ac7f583bd62250214a0b040018401521b24e74e18058,
0x255476d6651b6579d2962791b321662be76f059c17033dddaa7ac4518068ab040100025525b2526ca90178,
0x4c844460643b81ebf155b08e02978cddf41e174c9cad294804c3ab040308001527be74dce0d198,
0x410597139742ca8f1ddaad748a407d179d32b99ea1028888695c000802007ce19ae4470885079,
0x7c40af4cdc1a987d4e808bee864ca8c820d967e6a4010040008f05c32529ca8c059,
0x68a9a47e716a6a71395deab0e7cea968d595b9f4541935cea45820ac200100061098dd5243c6cb0d099,
0x44e8f167b49adcdc9a03e575ab390b70823435001000210991e13764c0f992b9,
0x95c37c2c0a72c2647746b1b6998b467a20ed709422c7285820004200a119da13c44707099,
0x30593196283cadf39814c1083077b73cc2ae7c22301294e1c01100010a12a3bb604c809059,
0xa28ccadcb4ae385871a09c4309ebcefa13f928f5a56919a4063585400080011a12e3415ea919e299,
0x67c25621406ce51b032a66359742a6ad22182d116021004000a915bb25a98c0d079,
0xb8051844f5fbaf6532022795997933971458a99018c6021000200a92db315088f99199,
0x16b01804c87440214bd24b1750804063878478e67bbee537940ee14530ae0a8c22008600a93dd182638507099,
0x4c0cf3e6626540acc64f1af696b9110802bd85820004200a93e33d6278c131d9,
0x8e7466c94e4f6327d6be4d9114bb0b14c6a100000084478dd926426068705a,
0x6e368f0fc54cb413845a5f3341b2684fe50100420004b90f14a23e4048705a,
0x8cd0a1357e0501a571b36f546402d89a98a108000005084dd4a23a6ca941da,
0x4a34e3b13d6099a97266b441188b000800108509515dad5478c9017a,
0x282b439582d0b36adc0e844c4323742e100001005482f9ba9446c91019a,
0x5391a3649a5017229e7ababeb1c04150a06c0e0000200854951ddad5084d0a11a,
0x249469810e5af73cf352a94408902ccc10042000549ee97a94a4878c0da,
0x1c719bcae1894a8c771ba3ca5cd828d0445940e00040208549f296aa446078b09a,
0x5cb2a614638591d50b68a7ee108400000264682fd9b0529d21a25b,
0x1e72609762d4f071d03b634d0eb03000010802a4666a93a1404868807b,
0xd829f16b2b9697542364810ba604004210002a4f94bd4a8345c88a11b]

set_option maxRecDepth 4096 in
private def certRLLLLLR : BTree :=
  .shard [0x160a14823484408615a4d42db844cb5c18dc82b0c88779862c6841a865c3b0c375a00da01d22f062059ebee6172ef28c4a5027029c302040048f09ead515,
0x1271635417e0b64e03ef264a09934912b30960ea54b7bbbdd9f7f1f35c55c9b625de15ad7a20511f03012042004477088e8f0b6,
0x198f35b50da5cda170d8206a63a21c5b855e2abd91ad926c02cfc5aaff17a5c4189a51b41c69e99ce867f7eb3079dea57122403160e010c0102d4548ce16296,
0x33017a21e0f4c4927f95178aad08e6866a2ca926b50ff54a449e0fe957799b62dfd76b11ae0cdf411868811740001004613c6688a09117,
0x185c0fc40ac6157b4a688a44938bbc53c8012920e26dfe64ecd1d914fdf7b2a9cc8a0c10cb007cbdefd46e5c41a90f5463046000465c078d9594177,
0x8367de1821cf62ff3ff2a396e05042e6a58586e6d222bbd2717358c3d17d6c688242b10708440000a83f7688890177,
0x2613a04e4a6643cfb52ca2cb6176e1e6002112d1c351d641c5acb7265c20170d4284000042a376484e11077,
0x2892750b0eb0c25780103792c974044c60f064235d1d69a467a95c599c69d16a5ba13cacea42089c860040048c2a4a76d551c197,
0xb3f649b5701428c04aa47447ad99d9912d2042c44000008420f5c325a9d20b058,
0xc7526ca3b50f39d448e07c4b0c845f48497871bb9c86be8e961cbb250220d1a39001004011dc325a64a88078,
0x82e3da1fdcdfb8449611490dc44439b4ab88eaf26e5f8282140e80b0021804012e2bc5498c91078,
0x12911c866cad84c465ca8b9a499dba716285be86b8e0cef97612b44a282384800008501323c164a4e12198,
0xcfd954aa121522594811abda84e864b0b6b277b06af6f4d55508209543000008c214213f7668b0c038,
0xc238b9378861111f0d9acac9c6a2d983c5ea975ede3c6a89a84500c5838400080034254586eda1a218,
0x53d1b0257d1f787d4625d2725334c0727d51b7289b2210c7d4a80200040151f37648cc95198,
0x81138149d60313891fc855a641442aa7b2104bf09664eb453246a5c082100021523b75478e09078,
0x1ce0e6900391d168253366938ae89ecec0e82a1215c43802000401525c666b521a1b8,
0x5d1a5a19730b419f0e6ce388168fa3ea4dc109d421cabc2f9ed5c846a99aa040df0b844000401527c682d900b058,
0x1b535746ced786901a4c4bb0fd13bc45c001182bea739464458c18dfd54a000001088fdc334e90b0d139,
0x162233a6c98cb47fd395e93395ea8825040e1582000021096f5e363e6888c0f9,
0x1ab83886fd31d894d06f074740a88641048d283f8d1da93755a321a88311d80c43080400990df3768b9323399,
0xb0665c5719b4c68931544e3aa83b5679d1a1f0988217231c20080000a105bb260a509e179,
0x2a65869c2404618368b49dafb3ae90810a43511800080210a11deb764b4f15199,
0x991323e4deb9063e12ae35bbab4b58c5080a87035820080200a12e0be6cbd1181b9,
0x415a2208147228348e79dbde614aa11082a541820000210a905fae4e88e141b9,
0x17b6302a4cea41e242815c0d977e32325cd02996304e400084000a91e0aa5088a8f119,
0x37b16be64e5a09b2d9205391a706bb574144287511821080002a92e2b34c6488c079,
0x3c91e50179e2189a32c3bacd418902b155800084200a93e0ba6694906099,
0xc348772970dc402e5091949013b764c47d733658bb4b518122344180100c200a93e53a6ea4607059,
0x6e828ba2e32839b42e8f416c0895f14c008420004886f99ad5088d9509a,
0x34e4444c1020f81625bd36c702faa7a3b5a20c0223352e300001004c8cfdbaa484858509a,
0x132b48d212562b63cdac257ad10c2114322c10002008508d05fb768a509221a,
0x3d88659dd4abd60c9d5f10cc7603302a00840000509715b3360a4f0807a,
0x13733bebb205940ccb54ea9706642407bd6800840100548d0debb548488709a,
0xddf10d8c41222b46ce20b5c94d6c2c36610750800440108549709b294674a8607a,
0x2058f957bda671610b1d363798da52ed50c40a13e0c10800208549f09eb764992100fa,
0x55a34eaccce0785882f0620002100422c47ef1bad5498c9817b,
0x21baec135eae9c67cd411501afa0300000084284a8b0ddb04a68c0a0fb,
0x3694380a3594bd491a628589ca9819a3004000802a4f64a531d283c58805b,
0x3808b80d7351392a25ad480001084014233f76c5826324480b05c]

set_option maxRecDepth 4096 in
private def certRLLLLRL : BTree :=
  .shard [0x4a0340246899cb2ca2c96a2cda248a4609d094868448f132965145d2d659a44994881382b60ef28c1d0442683d157977c3ae2882d18a8c5880e14c99b2150e07044,
0x435865351d5dad735b8c1944cc0892ea3374acc5b42811be8ec93281baef11f19b6649ed6020861ea9000c010842788c98d0d6,
0x400201df0ef885742bbb45da2c9b64d93f89fd2289140c1860d24792389844c286843443ba1dc88c446046c23709f84fed4defe43bf0e755d142c02e10852082418d08edda1b296,
0x4435bbe2df92e8975254ce1566109e5eab93881a20046114785a347d68ed2e753804281c2c6084280001eb866b5522397,
0x8fe848892c68845993c1f1dadafbd97fc7e0f327ca61f183d39486f5df368af54aef612bd2b409302f84701408004244166a11192b7,
0x2188ea62dd0d4be218bc127771b7ee66a50729e104cb9302e87680cc7a6bd62cbc2fbc6102af1674800000468325ab139e197,
0x200381413e3ccc8d5ae3cb1a806993cf8469b724486eb438684b82f9b2c3e7,
0xc7d33337d821aa22791a634f027ef3f43a9a6225976ba8e32a4682ed09e107,
0xe80b1c356350d7510559ab2b6ce771f80b52941a1b2824b19dd2a4f84e9019167,
0x3a6d78efe80873345f528e87452f59c19128069b5809f459b1b4eabc6356b13c4812318ab80601880111fb85ea93a4158,
0x4d8753bd1900296e17c88e412273e569844335eb13bd8eb6429704510b800100441221be789cf160b8,
0x6c9cdb994a835846b52c0360f47c9a6253f1d9b5333a9a02140d0730420001213233c6eb4d0d118,
0xe58d3579a1aed0f0ddd7269315c52adc0091030dc3115bbd44daba5828c814f4318210040141fbb7064b92098,
0x8de2e30d0a16e5f3c1f1bb47458a4215eb4e91e6aa80108fd0b042100001423c16888705078,
0x1236eb14aa84399223fb0883059b8a20c4391f5442b1ae0994baa6484c1af480010006151bb23660585058,
0x1f3b2455d0b5e10c814390fb3ddf4cb6f5fd248e3abd79e19c5644882468430002084215233b62a900f178,
0xcc04c348565606c61140f00ac065558e9a84e6944ede92bc2bd5220a304c538400001a1525c15289015118,
0xd24c449a5107ba160fc76e1b6a5b5f12ec064588e8bddeb32f5dd1888a00c0ab842000101527c574a0c96098,
0x101695ccc2599c73b06812d5a34fd350f3b12204466a182008020084fde375450689119,
0x458ed9ec252e21529c4ab58ba2b5dda3e422210a645c010800009105e3764a4d10079,
0xb3f20c1e01162d6b99e9831abacac86e641142636605c000840009905f3c66a510c079,
0x9709b057835c28cee7946c8d1dc0ab5084a11c00084000a0f59304e74a92179,
0x7d9725909de38fd57e8c11250d796eedd3b23a5404641681820104010a11a1b75478a0d119,
0x141611b7258c6350a583110d4b935ece766a0b482232a2001000210a12deb83458488079,
0x361ada08b698259206163943d994feb1031505621820000211a8fd527445490b099,
0x100e6cbaa422b41c64fd8da0575ede87a590829108e51820080010a91a0b762a0c8e079,
0x74f268a592c7354d9dc487702cf5af67602428888af05c03000200a92e0b6668901b219,
0x4cc40cbd6248050c13d182d942bd6e8de911052234a1821000010a93deba6ec4a0a079,
0x10088d86a32deafa52ec09344c045517737a5983a0a28152e11820084000a93e5293a54607059,
0x49e19210ff2868821f835e730cb53dd40c5489102c108001004780f1bb25a3860507a,
0x9309739314eabdb1acaf18a640838c0c008021004c82fde37649908b05a,
0xd993a93b94a459d6e8c2b6b4671544421b918c00802100508aeda2a4c64b9121a,
0x3065966c2a4d747bba1848121670008020085096f992f529909111a,
0x132f02a1afa7331aaf7cc696a2088a22750e00002100548b0dbb2529920705a,
0xe693b0c43d7b71315d794d2a848e785bd0c100001085496f99ae44808900ba,
0xda01b8af50aa2d1e9eb03da9b108511740c10000108549f05b2f4878c970da,
0xc384e26193b14e2a9a5365549f29eba6abce8f04a,
0x60e77a0d3b86d5baa1889022d4c70040000428467eedb343a68a9017b,
0xe8671bb1b952228d80a39423000200802a4a8eedaa4324c80905b,
0x4512796a4f9505d37629501816b]

set_option maxRecDepth 4096 in
private def certRLLLLRR : BTree :=
  .shard [0x11ba19d07213bce5010909515953a48ab7f3a3703380e52771ca421012b2b2274d154fe615e1b416746066244a99eec9969243409e81c4c55fa0aaa99ba5e850221dd8a0108614a890f9a215,
0x1e737c98a84564853db47ea8c99d6237c79853785991110d2f8642437a533c84223e276d99b6bea94666f4b31f580504740c30882040cb78b9306096,
0x62602a26303fe7c216f178af569701f14bd25235f128b9d1c8a5669899e6924a61d78ff17d9e9734feaec421009508ae402041085486a0c92196,
0x85f4205466366204b03d1ea47751b284966327563ea4d0e323d0540bdfc1e8a3630702f223f70cc988047,
0x9767623610350e985cb3599f159d878b541afbe4d0d0e9263f666375cb131f1a7,
0x2df10d8bf64f07df7629e1852c59d8deab201f092c8d94e554f62a2ba06087297855024000042846529d092097,
0xede62b6a3a49849f0b67ddc4663130de1fc0efcdb5086122a44cfd5ead7ad8a64d02242d107100040842a3f6ea8f940b7,
0x344b72d7129f0ca1cbc84d9d32e263560a9797c7d57a6673b14a88088d487000220042a4b84cd31d217,
0x414366c300e4a98a1fe8f467be8d2a8e97a68ddd2829008d18b80200040101c2e4e74b05078,
0x1b0559c36b8f0af6028ecaa27ace5022de96e8e615a24208fd2b8408080011e1386474e0e0b8,
0x1e7a1ca1f1841d2a619369a49081c827d47e19add530b14af457141964338408200802131e333e68b09098,
0x4c2d9806a943cb754a66d2429737051cf2b769e822032be0eb9ad99a284284fab04010040941c2d4e78c96098,
0xf50848aca88d9b25486c203e3a2e08d8c0a18dccab98e9ca677d7a088220ea130c010800142334569cd15178,
0x20de63e9b1c2c655c1dd5b1830438a0ba0dfb8a6af1b7485a21061614c800100401425bd6688a941d8,
0x7712fa6f0049a608de60901825d9542cce0699246754840100001520be64a538c0f8,
0x228426d0d82d340bcd5c822caae61ddcbab2061507383800008021523c26ea5321098,
0x131308c37d113f099864bf01e551ea54f9e7503b605e60ddc74aea212225f8b0c200c001527b6344c507038,
0x18d01a13bba7317c201442321b896b0ee3369394ae1dbf67087521082a7ba300200a021527ca7ac5725198,
0x3db5cf43655203933d713c8dbf440b0342c4c50200802008d0de2d4e84d100f9,
0x5b230e4be88e121f2d08fda66823efa1798dea29c5280ad5801080280971a0bc6c94605059,
0x11d51747a69b05fd879e06195d1fb863bc475e729d9025440459c02000210991d92c4e80d0d079,
0x1ab5aa9328326db9235c5e837d776b3eecd6e84405108445c20100200a10dc32569c90d199,
0x47751d2f5859340ca1ed3954ee9369ff4f9aa6af597b64046205681c60004000a129da22a50788059,
0x1f54afbaed9acf96e5f390545021681800084200a12e2be6cbcf19119,
0x6a85711be41a17b19312aca9a252f5af6223a5442047ea9c20104000a909fbb6498e181b9,
0x36f3b499f1068ea42082b203b13940773da944a10cc9c20000010a92a1bb5454807039,
0x251b1ed1eca308fde6dd374c12890c57d5652b5bd8216c122b81020004600a92e3415498d94179,
0x11f67e1960de2ee4376b1be1e5747f32a8681b2206911c00080200a93e2ba5ea0c911d9,
0x58a3e71f2f0bf11240254f281091127f0e2acd1aeb2beb391101107e89821080100a93e5456ec949a179,
0x15bb2650e234bbac9dc5084b92b0fd28008001084b8af9e325e98a0d11a,
0x10fc662430ceff738f7bd97a0a8a8110540c00002108506ec152230486890fa,
0x972dc23902b754d189a5f754194c820e7010042000508f09bb45288e951da,
0xfc78fd97f57aa5d5ae80ad5394b10b1f0881000010850971a0b6687880507a,
0x5a0197c08863fafcd1b9a121a111aa0e000420005494f5db5548098a0fa,
0x10d8741b9d05c2010e8d2d0cf3b35811b111370c00022108549719db13c6488e07a,
0x340971313b2f4a70c1ace7739ac08a1085744c00042100549f19d2f5294b9221a,
0xe9241c8b6442f32b1ba40a630cd40800108025c578d99ad446c68805b,
0x115eb05cc13b1b0351215ceb3200400084284b84f5b304474a900fb,
0xc1247bb9bd1e35ea143485028117004000042a4f8af9b2f324478a11b,
0x3a370b51758c98d18d1eb0002108001527c682e98af4a5c91019c]

private def certRLLLL : BTree := .node (.node certRLLLLLL certRLLLLLR) (.node certRLLLLRL certRLLLLRR)

set_option maxRecDepth 4096 in
private def certRLLLRLL : BTree :=
  .shard [0x5c2292949415eee777398009a64d30463b05d8257b2bdc5fe2fe05d6903480b8e5c733499a5fc0fe01b88dc41960cb53d29e8042d5c6ae3eb1f58a5752bc1a20d0b100f164,
0x4a6e53239e1ce0da49ac4d41f0c848360a0a677a6498eea08676a6418ea75c3ea3f29f8e6c90e13e70ad39c1a6,
0x227538cf9709838dc3e03508b3a83658e2c14bda514236fd31fe800dade62a377d082dd5263e6,
0x1d81ec2a34645a1864d02026a412881c075c6a52c820d63ec2b43b089cce1712fc891c02698670d49f09eba666,
0x1f5259922fccc072073f2c802023e4fc1293074dc3caa31ff1bd559c2f47a9a22011fa0700460000243358787890d7,
0x3c22bb8bb1af0f6a8ea61b12ce5c70df5b221e6264f8909e97f5832cac1c9cd66688a818b1608404104264768bd111097,
0x109e51c227789ce4c48271756cca6cce917e21b86208731088ba09522a19acbf74876e9f46a1440360608402104684b66b93140d7,
0x13ac9ea9d1000b279a6ac09135b261a56c0f12ec4639ad7e1daa652001fa86084200006a465aa938c0f7,
0x7563964cf0c185e231d9bbd1581bd155a19434a28141dc29bd6cdacea04880c9c2b9086000002a4f7ae9595057,
0x124566acde125e2b39c8cb3275ee06339212cc2ef8a54ba509bfa2ebb3e6fb0339a1122243d380041042111a2f548ce0f0b8,
0x8118d95ac026e2c4856219a36047b0f69732e8e0ae6a7225a016ac40023004012213c6eb51941d8,
0x3a40f62df4941af883e47261dc98a981883f91f0ca4272bd98529d5c460282d4b800208021321be669d2160b8,
0x9318fd95a707d85726ac980f055b9a186b9e6e6f4f3b2840950608b84240000141fb2589d08c038,
0x75a7c97208bb087c4940ec1fa83930d6c2de96e8fea9a040888993002500401423bb6c74a8f098,
0xf5a16b3899eb02d4712557296e4fbb90d2121854e644002100401513a22a50707038,
0x8d82418d4a8900eb87796dd04c1779555c57eb732ec53222044610b880008401521be76a0f16138,
0x12b0c125f3b77cb9110c42a896cdab81b57204c447473040000421525bd6698e94058,
0x3019878f5d72a9a75eb00bc1281b9cb4b57bdb1bf84082266b03841100001527c26cc4d11078,
0x2b86e12d3841706223c819b1ae72b3ae7c2c44a03a11c0000021082f1bae529909b319,
0x1f8cfe03df1f5a5152989508a02551cd2acce12d81acd10690a00008021090cd7223a6ca93099,
0x19b885e0bc170daaf58b58ce614a502318180100420098f5e37649919d059,
0xa60b5854c90903acfba5d508116634318a820000210a0dd4a33c4470c079,
0x36586d6312dfc2680a8468a438e636c7b3a0ae82074a9801084020a119fbb68a490b099,
0x3439c25ee625b51d30218771970291c804b12b4be74bdf4a0891140ea1c41000010a12db2c4a7cd180f9,
0x452afd8250fa36f4092cbf42bc6ddad60e32988fa98bba562540a07531801084002a8ed7293a70a0f179,
0x5c440980208cc3e2472956cdce7c2dc2225442621c20000200a919db14048688079,
0xe80525bb50d1437a9fd061e79cb8d8a93020ae31800080210a92debb6cc4e900d9,
0x153ae3dd666ccfe857b5d2756d5f16970c5c24569a17722421000020a93deab386098e159,
0x1afa0c19ada84a15af2f2712cb9a3aafb772a711009804d5c00000210a93e34174bd4191f9,
0x1564297057710ae6e210a360df14e008020004686f19a73a5068805a,
0x125ce549d761d5d7b05022a110e0c000421004c7add9304c8ce8807a,
0x71a4aa2ad64c62ceb451a007bb32008020005084fddb662c0d1723a,
0x4d5097a4e97101ca26d27d694136890b1b0008001085096d96ab426868b09a,
0x262cdce0e0c88e27d5aa1ecfe6aa82144c1310c108001005486ed92d4c70b8d19a,
0x4462720dced473ed6e0ea2218815a82c100400085496cd6aa4c7ce0c0ba,
0x7cf5dc16519af8c5752b4ca885c05b1eb0810002008549ef98ae4c74e130fa,
0x263ecc694f4eacbe85c437e2ae694b34ce804b03c6810000118549f29d334a8078805a,
0x5cd840baed4088b31c691cab10002100028417cedb30425c68a11b,
0x2688c82479d51d0631ba1541c7602080200802a4a76d551e38609890fb,
0x4fcc0d2ed272ba1c234eb014c142000210042a4f94f55a83a68a9315b]

set_option maxRecDepth 4096 in
private def certRLLLRLR : BTree :=
  .shard [0x6a6351a22d11a10b086c1adb06d6e510342d32aa3b362b5c1444d0d4c9a8f4d86a1a67504e82708ba45c23cd92bc9eb8bf5284081e15402404a009915ba6095,
0x1b201301de26e4d6f1cc952a768c7054b54b4d6e6248ad6c82a99452d901a98b914be10e7a5ddaace14111d60c30044208485c8ce131d6,
0x4e5be25e8513a208a729f10f4389d904072a3946d7b6b853e29e91433719ba630878547ca541b2e6,
0x133222976707018c41c72c195a64283ec27eb5279ab545ce3c51011d4870040104021be7878b910b7,
0x14aaa539c4a86a1d8f1c295bd6a716a1c8773c64a5af5c7b48d08b5f6afbb068f2b10441c2c70002008165c680f0c09057,
0xffc8288ebc8060f30b566bce2a176a06689cd82122a426dc4b86177b5b573095174c2104316080110a028427aed6aa2d7,
0x922a44868b5244c447291a17b84804b825aca2892096482a9f7cf28f868d5bc82a3d76c96a1187,
0x133914099f16e1b949720883f317da0ba2b499060d38ac60dbb3982441a546004010806a4b66a0e9a2d7,
0xbf774a062cb5232c0134a97b85ccad298c031e0ca802100000f9e376298c0b038,
0x29a1c350af08b0b9bc2c0fa36f173cb7ceac579dd328e94444440b30020404211e0305088e8d058,
0x3b33573e4d44414693649120a63e548084479cfbce636c68031521052b0003080212e44178bd522258,
0x68f2979a1c1c61e7a7b55fafda308bcf9550c4f130c2d028cb993d64ba8442645c8c0402004214199e2c50488078,
0x1ff4853e084029f737abac20da93c4b1b896ae6fa876420a286a43002000421421bb6898c89058,
0x1ef87a70f947d47ed39c74130ec2bc79e26f275d1b142bd1c5610891a3002100021425b65694805058,
0x119123099021004b479c2bf3cc972e6755d72840319617d058c010000151fb352a0f16118,
0x46e057804e3fa227ca588b370a2d395ea09033709d8018d392f99b2a2553ea9b83160ef42080110423523be5c9d114118,
0x4510aae1607748e63744a96aaf47e87837968998b3579a25085705304a000021527ad4464a90078,
0x408086a2b298a38486fe1d70f309569ab114371ad02c2c5c840008001527ca6ac908b098,
0x56563688859f1b1b410fbf5764c1a21346b460010002108cf5e373e44607059,
0x26e079b3722f6d26c4a37c9c4818c6983a3b62d70809099685fa4201000109709e2a4c6ca94119,
0x3328140de38d1497f539d8ef383c60290884e98010042009919fb35c9d08d119,
0x3fca2910dd884b964aaf59ace9bc1284903c19c00080200a1099b0527cb0f139,
0x40da4308e08ed5f081f655a5a66d538c24c10462e021004000a11e0bb6ca529e119,
0xf377dd09fa47a8309c73cd9159946c6373b2bc5411046c21821008010a12e13b68b4806079,
0x302dc3464906515e816cea82aed6976b090c170ea1402080200a909db2344c68c0f9,
0x11989e116f71f1b5de234aceaf468ca50422a1c01000010a929db14874b86099,
0x2f9c2a469285f108484c9047b99ca89232eb8562d64eef5c6eb550864c618c544008c400a92e3335490d92219,
0x170eaad4f2c8254471f666c1d221b7d4a537758f6105290339c1803080010a93e13a5650708039,
0x5806d3409e6a0c9c577ab06b55c0f0a9dcb424a821c1821000200a93e54154a0c8b099,
0x11301c60ff50c70bceb94ece90823141a84e000001084b8301e2f5478b0d0fa,
0x2b054c5b5b418c6e2baf60e2af031132a1a22c008400084c8ef9bac4c4460507a,
0x14fe174600cafa4e59c59995d7b4a024099484c10042000508ef5a1b2c4c80905a,
0x9d89372c653ed41ddbb59fb42942140a7ce10000008509719db668506890fa,
0xd843c40125daf4af2d18311011ba04c10800008548f0911d365498e19a,
0xef71ec4bacce58bcd5d5c3ec409116022ac00042008549715f3b6c78c8c07a,
0x5177d69f15c474aeda9b6aed05050c0378c00800108549f161364a90d0f03a,
0x58d22915638d6e6b038828f220002108024427af1baa4c84f9121b,
0xa9519ead7d43d5dc5488a220988608001004284b7ad9a2b3c54a0b0db,
0x2026fc786dc69c66a146838d0cd02080000842a4f84c96a6405c68807b,
0x1788c04cac792aec64d8b8040108001523c27add6aa4c8501807c]

set_option maxRecDepth 4096 in
private def certRLLLRRL : BTree :=
  .shard [0x7fa304db7ace66f3b3f8bfb0a696fb23e5eeca712e99e264c62a9754de4dda90074d8575b631734743ba4266d998ad83c871222ece79c550bac1f444b07ca12051040317cf179b2f5,
0x2fa0c21a4a2ee2ef34edee44827ae11121cb0fb6d33780294c9100f027851cc4601c09e018d0c21ed0f016debac790b46ece90a21282e920060004468a098a036,
0x91cf724b43730cace703090369e5e12e16a2fc11184b4ef801e8662420b4c117aa38360bbb4d8d09709db6686,
0x3286983203ba02d0cf88de3128c7b3401c6773093a0aa4620060e615ea3ebd630e6d02448de06080011042030344c68a0f7,
0x26fe34242c47f183226e41eb6ac9bca8f8a718a1c6f2ca872aa0c2f58ba5fbbcc5911448d2960042001c24437ca51941f7,
0xeb8515916db50bda803acd994295a492cd6975e0260aa0da698e40f3bb2aef250508ab0648080084283d76b8c11097,
0x9d945384853b08a609000018e0a18368339dc6297bc752107105283084100002a233c64b111f7,
0x1259dba86e27d30464828fa1e2b37a09a42d09a35c92948ab66c283c0819c34a0feb5c8f9c6c4028b0618c000882a477cc979c297,
0x100349e1f20a68581428a9ea635c242da10a1d4442c17d865d727946c2208c998000200846a4f94dd89e217,
0x140d2169bc2ee8746fea000acfbd51d7476110048d2238000004211a03c6e74d921b8,
0x1929314d2485e9ea76816163a47d72ba3bf17c12b943dddf62f1a389080c8b9000088212e03c5e8888c0f8,
0x14ace1e27109041f48f5a0f06a6678721456b544142704d4d1d879004e9ef5159a84c325a37c800110c03323b4569d016058,
0xe22961a2f92732087bc4db439930c26729ad70de965ddc77040944686b0481004014212f5874d970b8,
0x73522ac4c4ba479203c872604b3d55dd89cd4cce9d5848428718b0401004014253b6a64788058,
0x6c8bf494712c5ce88a3169459c9224901058cf94eeccc6af7a1140c467d4384410000151db24c90487058,
0x10304f59499ae0a5e43e198b771ffb0423c7b232f126366be306a6404d668c80a000021523437add1a0238,
0x4e99eb6b639d0bd316d81a54decbb9cf29b20cd39fa5d2bf2de2c5b31d1c54a086a23002220421525c276b5408078,
0x10487906b805362e8b100d60ee5e7276913e2d36c4f4aa3d46869683446a44004100421527c66e54807058,
0xa36459426dae2db46b6b708bcf9d6ef026842ac06c0982100001088ad21f2e486890d9,
0x11805e338823e4e351402f613dabf2b5bb911009084a5821080000910d9ad447090f0b9,
0x19791e0f7c78076593543c0178e1b9d0ce5af654a88830898000882109909fbc6ea930c039,
0x50dc0151eb2b104825a2a399ed07ae88584c0be81c00080010a0f9db85a99097159,
0xafb9589ff45f52145553bcab59dfe01b4aa145a061c2801004010a11dc32427c88c059,
0x2d412610d582929be5111d5016c4281f52c889b966cf9ca1eff475085207089861088400a12df3b6cb0f18179,
0x4e9417049ce8d3145d0091a6021d8f51739cbd0848c40a99800084011a8fddaa5078989119,
0x165240f3298eae60f2537d8bf2246157c2e39eadcaa181028f81820004410a91ddad5498c0a079,
0x920319897ee7647b0a5e95e85a478e85a0d507e0e021004000a92e13b5464a09079,
0x4ce2103024695a8459916350efaab358982014c666422000010a93df3a5e5478a099,
0x60486dc76061a71e87012361c05855ef2e0ddc144490beb1860084000a93e5355490987099,
0x4cde750978043802120eecddc344bb50d20533823000800108487cb9623405888507a,
0x1721ec0b7ce9fac7c3db90a5111422ce000401004c86dda2d549901b0ba,
0x1f2e8b446511b49c0c412dd34a7265a213191b000840100508cf57aa4e788900fa,
0x631558e2ab27764691202e31a90a00002008509705c32568cd0d09a,
0x71f8de4808b3af674bb911108143052e00800100548cfdda94280c1217a,
0x6e600da2a66bf3b3068b40f0687200002008549705db24c8468c07a,
0x4ac26d09e2f0970f619f73697a328009e4b31200800008549f05f335088c921fa,
0x1aca28c47dc075aeee3e8aebae9a47496834404317200840080549f2a2b25294f0f17a,
0x1ca6214b162a9d4bcc28e0a221bb300021000284784f5bb45aa931f21b,
0x18c33031ed6f37381270242b2004010802a4b84f5b2f4a70a090db,
0x4ad6380a34adca896a6e500021080012e2be78c95a6326088b09c]

set_option maxRecDepth 4096 in
private def certRLLLRRR : BTree :=
  .shard [0xa1934cb4a17fe9be23f9bb8d3cd9671811e4400bf9844c2d06be6e24352802484cd0552c895f9a84d376a6f662bb0ae1295a56cacc812b310a0188600a91dd96095,
0xf24b7424f0fc4a22a7d67c0aa636c3a562b8ad63f47c09949b1c8c49306f74e6b1ab5740e4a7168a1931290000100cc6ec8d11096,
0x98b8f1497d10f64640a8ea0a04947ce407cc37f6634e4120881e9b3213616472323dd4969919c0a6,
0x234c51959a82be4b241a3f9b4a17953804ef8dc63f0efd3719713972d2bd2b20a4401ac70002088023b8649d09a237,
0x1ce2f5666c49e5b4a9464cb0c45f84cfd5c4ac439a9b3395ac0a0119f5704001080263f6ea511d257,
0x2543ed9c1a11a52e42289250334ba2ae22c6b00494474754c97acce8ae4c822509a860004908428475478c11097,
0xc3d20a6ba4769bda6bc2559c408f50a47f92319731dfa49f3043b96852cdd979eb29412840fa16084209002a4276a4d16077,
0x1fb6a47f222c226001a5a0eb76dfa264af2dde478ab19b1cccd7acc11082f81600c010802a4f4464c0b057,
0x356a068121453c3e84f83b034342cbbb3b0672a112208b9380000802109eb05690d17238,
0x4c534c18266bd367193521a4924c6267c7c837c02042a1480d115c5b1ee24c6a7f2149817d0b046018801219a03658990058,
0x16e03060068d3d0be3010010d210b1200932c9c8199eb2ac5d99a222044bd384020800131fbc547c90c0b8,
0x412503b121209393d5f6b93773c5e8c68a948fc1850f0dd9957ec4f031020ccab90000802141db668b4a8f098,
0x4be2ae931259d39c10dbecd26c6ac8e422550fbe54bd1876980448cf4b0422004014233f60a5388058,
0x50ec4edcaac1f3d22cb80305a1170acebd3367096a30208d063000108401425c264bc885098,
0x17822223389301fb95662b8f762121d0ccc5d2c5aa0c328d6840420080015213d4658989118,
0x2586be0511fb8d200405d26225be2d5a6192132148000004215254376c50190d8,
0x36b1f7445a2c31c2e05ed59671ce42567bb98b5e8b2208465433002000c21527bd6490f141f8,
0x4de1c0ed2c81d42f660e93a1f2c2ae9edd9c84321221dcc4800100401527ca8add724338,
0x14a6c11198aac0fd29e8fb1062eb595855f94c4461d234050000844108ef5c2b4e78e0e199,
0x950aa284132b32b6a6219069eae5d8e76268510a234218200808109721e36628cc94079,
0x36606016b64a8219588b8c003c01e991df3768b8b0d129,
0x52ec93c7b68b3154a0856cb2b59d2e696bc50094231a1c03000010a10df3b7088b8d199,
0x9ac8394650299abac4f395e411b0123085c01000010a129fbb6aa8f18139,
0x3da9b48016e6a3d2893e374c446e735d5c70248104d99c20000030a12e3383e6890c0b9,
0x15c6608979aafd6c8f225a0ad84172caf51de3d85622a602b581c01000011a90ddb65aa0d0f159,
0xa546af9bdc2f4d8f2b3177562221407741c20000010a92d4a63e60486099,
0x5347516fd820a6d640b39c84705f5153f478cb05c886d047562001004030a93d92f4278e0f199,
0x1c2fb00f08ad5d6c9c6b56399eacca882025b421821080000a93e33156a0c8b059,
0x1b3632ed8959849515946b59d8eb1708722215940e008000084278dd8a63a6c58609a,
0x1ab89d18c970d5a2117d030108400004b8cf5e315e74a0e0fa,
0x4e052449c2a6eee339d612d38a05b43a3010002008507eeda2d5478c9621a,
0xc3817785f44a0e5d5dadcd805210912560c100021005094f5db564c109e0fa,
0xa9f882a714289737af7b58e050a05108c0c00040108547ced92d4c80b8d07a,
0x1de62800e7ad2ded070f9aa594cc8d5322d3046706a0044200054950debb5a78a8f0da,
0x5d35e9be189a99315ecd57395288503282c00002108549ead3192a4c80c0da,
0xdd4122e879e97435d06048a0b42c00002108549f1a0b66278e0f19a,
0x4c81496b14ac89f53a9cab6a05185a020042008025c884f192f4c74a8709b,
0x1130100129b9f180f126ac661cd11000010802a3d66a94223a5490f11b,
0x4484530696749f89d3582b515418c142004210002a4f8cf5d335aa10931db,
0xb3ed70a1aa6465a88e3d8000008421527ca8ae99ad506498a11c]

private def certRLLLR : BTree := .node (.node certRLLLRLL certRLLLRLR) (.node certRLLLRRL certRLLLRRR)

private def certRLLL : BTree := .node certRLLLL certRLLLR

set_option maxRecDepth 4096 in
private def certRLLRLLL : BTree :=
  .shard [0x7283941f1cf8e7ee3f721850c20008260130e51728be3df1efdd7eec30e18600004c82664005b02d84758bd85ec86101680b50f83c91e49fb81e40f24380fc07e07c707f03f8e50069034aa1f2e3,
0x510279872b0721abc26514c1e04480499c2011046605311c416200306a17001bd5cabc6ec9321086,
0x4bfcc7a0291818c15cfa22b8e7476a61f0ee4d38cfa2c89a309b43884851027435076c981e0a6,
0xb582bb1228216284e740084ce20d202a81c35a5f8410467a2a6d44a88529016561c6ef912d47100c108f9af549ef5d2d426,
0x2788b68f803b4058fc2d2c0b838900a0a474e329e976cc267aa614409e466004000a423c27ae101a237,
0x221dde126593fa66836abb4463302985ead533605b54967428963965ee7e95ca868ddc81211aa070044140026467add82a3d7,
0x6b9880c1cb15846e9cd956107b67e3e5461ae19189d67668cafeb58860091c84700400081284a82ed28c0d7,
0xffe57c7ea60c3375e3919880b3f602c1337885b3e6714aeccabc42009d506004220802a4376c941e0b7,
0x41382f66560608450cdf0670e4021027f17617724b02ca9570a64a5bcbc7ad88d80a0c1d429180000802a4f7474e0f0d7,
0x2719209dd8e5326097c08fd26430c47745446f9da1752200c540000084210e02e5690c910d8,
0x91a3d1183a2047d6110035ba5714e5799ba57a148200c22b04020802121fb86678e111d8,
0x11eb973967257c43c5b79f500b8be55fcc3e3d8c32b5723dad890242383006008021321b74480c920f8,
0x4258b41ebd9b64826064540340fb764b40a2c37175723a890ce2ec00210800141f3b6899087038,
0xb3b72cf406d1973c9d02b2e3c2b297d415f06654ebdaa844444f73042008005423b83e48689118,
0x14d1840b907a3cd88a1003803bb04455d04289c2fe0476e7a1d7d6a440a00e853002020421425c67ac1591178,
0x37d137a740e7a00e4cc5d389c24b729f8c5657b51f386205848bd44842200001521bb6ca068a118,
0x806872a01d13a03aad6178496661318ce0eef3181a2e84400195ee735611af151022694b8400000a3525b662bcd90198,
0x17e690898b15587e2c9e80b0801179eaefd9411c089a86b03040108009527c252890151d8,
0x21e0eeb5f619fc05ccbf72f177015aa581ddf347bca5221438c58200040117ef19ae3a4c80c0d9,
0x65335327e97fcaef40c9df62f8a698bf507b5714211a3d058000802128f11c2b4e64909119,
0x3e30ec2eba0bd98da538f126b91eec6527bd838cd9bbb5088a222a1c0800021098f57234068b09119,
0xc0a2add40b7f1323db0d75c2f656748e80506641801004010991e13d5e9088e099,
0x7e462910e1741fb9bca350eb45c278d2cc864dc2001004200a119db85a84f0e079,
0x89a7f9ce3845c78a067373cd705f933ab585bc111418ae09c22000010a12d72b3e4480c0d9,
0x11484a8b8bdcce3736603b42c38cad6866a19ac20b04e021000010a8dd6a64064a8a079,
0xfa02cf2fc8a1dccb78ee7518290bd99c00080200a9197274864a8e079,
0x88f31c3c709fcab42329581282fdd3576615be5048981711c80004200a92dead447ca90199,
0x48727fc81ccfb4ee33040006ce89a8a6070266733bacd4281169825616420000050a93dd3352a0e93119,
0x488265ca6772727750dad9a3c2a8c144266f66020004200a93e3415ea5315219,
0x11371549d55916d54ee95d931c4201a278d0000401084678dd8a6365058803a,
0x47214f8242464f5cc7bf46ca95100c4222c108400004b9105e365e9519a0ba,
0x231a4500600b25bd3181d03533b4c4b064199d1cca8100009085084f5bb45a98a940da,
0x2c94afe1692b1f3b9cb3294940a1c1cc1084000050951debb5a94c0f0da,
0x1a4b1f6066199de46257ae7a27644690111ce4e000401005484f5db662a0b8c07a,
0x15bd24e0be2838ae49088a9cb2e8f78322d2247886a0004200454951e0bb6294d1315a,
0x100004f2b98a0f1dcd3f702f53220142720c00800108549ef5b315678e0b0da,
0x2740fe715dc35a29aab97a5977c5c6b846c4302888e00820008549f298af549450703a,
0x7f1531093f32b33b017482e840040108026477cf172b4474a9319b,
0x1bdc6282ef071b8e8a395b090c142004010802a4686edb29507878911b,
0x4fd0a7b9e0b50a1b0c6d1a731000000842a4f94dd7242a4058603b]

set_option maxRecDepth 4096 in
private def certRLLRLLR : BTree :=
  .shard [0xd7a6fb841b5726a702c1b42724ce46f91d10df931e68c35f8ef074e05a58994b252715c56c95064b317151bc2c20ec6909719e334c5,
0x1b1045c99ace8c6f40ae2dc0600d2c36809a868e0d85521753a087983ac9900238e4801032d4782f941e2c6,
0x20810702fd20a03183d323a169c4c05e3401b895b6638b6b24e4cee832a1335dcb706ab3961ee901150a0c1088a000546e68c05076,
0x821cb05764e83ce4f8027811d48f8d1c0e47e6831cb9bc66768850450c85610021080214078b5196277,
0x3d91838b8458837b071006354f0bf078855b3bd4314d0a95312b39ede2be4ec12b7b52442129a860804109025c47af192b317,
0x4bbcd4908422446700900f041aac7206e495751433c6513866dbc3368424650789107,
0x1000c64239fda6486c434c74545a13f3bea1220baf486e6466d4c6d668ec650242c226180200042a3b6c68585097,
0xbb8c5e4ee42d8d812105b38f105398fb1a836f98e5516be069d88edd4acd0ca56c8908e734080202802a4a8ef5d9d297,
0x4e4e36afac8ecb441fab1e42ae023258828e6d835cc53d39ae72e641220552f33842000200f9c2e569d115038,
0x9482fb0746a395568091eeaa2744c9f3a21a5ccfcb4b2805a21d4cc0001104211de324e78a0e0b8,
0xe3a22a45b262a3515473104d1a20679f2c326792e33c6ca52a3348,
0x12a788f1d10d2a37b219b2fc6a641e3af1aada172d889e2c095ce178de98d41bb31aa0214d4b844020401323c27ac0f8f118,
0x2d1560c0014ca0488b78d2578e9b68fa6227398ab95681d9b2b3b7a820a447b0b800118001421b7446c910038,
0x9384b4a61d2de819a2cd9ac4924efccc0fd147beb0baf0a5200f153882000401425b33c60886098,
0x34f3d69c5ef0438d171e0665e378338b526cbd2537b12ef5d666b9b8b5888c054c0b84010004151faa4678c90198,
0x21b2475595473e624258733bb2e4ce16675c2110a6053800108001523bd4474c0f058,
0x82c7393c38ec32b010415c87bb02c499895dae6c15f1a109281eb3042000401525c682ccd05098,
0x378649d13b0dc2131f3c1ab0d7819488d0c96a1a665336bcedd1a834408257133042040401527c984e989c0d8,
0x3dd0ff63b7330061706ecd566f4a14051229898210002008b0de376498e90059,
0xa06c381a5cbde1fc3361a4a1ba02453ef589d12e654c42074158010802089705e3662bd199059,
0x3ab474914a394c3d2b518df3b1ea514840662180008401099198b04e90c8e079,
0xae67d91aa99cc46c494b8f1e9175ad6f5443204878a5021080000a105fb75898c8c059,
0x6fc53e8deb3f4b1aa148b7283a185a7343cdcd56a8c05406ae1c23000000a11df3b70b8988039,
0x3ecb587a79a744be81d39006a0dbe53af5d694e671022046e81c20080400a12e13666a4806079,
0x87b9c38a4b1d84ac2f4a5793b1e0f1a0955483205c20000200a9099aa4e74a05079,
0x874ae2be60348dc9cd848a959cf8c76a60a5403341dc01080000a91e13b5464990139,
0x38249c815d81cb78f26efac637464258446505c01000200a92e32d4680c90059,
0x121a8ee340a3a058c51994ed49cc197473094ea424990f50a40000c200a93e133505898c039,
0x19006c66403ab90fc2fe6b0195a4d1730f276cd9d04442147231c05000200a93e53d6acd094079,
0x35002312ac159366616c155519912100400004b7cf1b2d568cf0d19a,
0x4a143201400b4941421d167f676b11440a22c239ac100420004c8d0debc6ec571d19a,
0x21b0af317faf7653553d5d0f1d7a0642a21310c00802100508d0debb68b490f09a,
0x1fb46acf2c8a89fd21b485fc6f4e676e630a603123384e10000008d09719b2b4a7cd1809a,
0x61b21901d2c848f34bd1bd54c783518055a20c10802000548ef9bae526cb0909a,
0x2800b12805ba6d44f3b85ce9122851148cc000021085497157aa4c64c0a09a,
0x11c33b696c127331b6a4ab6b15eb42032d9031aa10000028549f15b335a64a0807a,
0x1cea148aa05765f2a5d863203cc140040008423c464bd6284278d911db,
0x4ad889cc4170dc61d0d0804ebce2d50308001000284b68b55263e64a940fb,
0x10ad55bdf252a708668d01d085004010002a4f7ce98ab4874b1321b,
0x511fd451ae88991169ac588000084014254782ed6213c6098d0dc]

set_option maxRecDepth 4096 in
private def certRLLRLRL : BTree :=
  .shard [0xa0450124b125440420127ed3ea92348e8fec7ea9f94f9a4852363f91f9a7f93f89264920ff87f87f03f69f88fc0f707b6bd89ec10a8852c26a131527b64a4,
0xee725c37457e2dc07d28f3a1af13c23d123c9622fc06d42be60e62242d08c068459062fc370ac70c0a6,
0x4a49b911706cc1c2e5721093008a7019cb451101df169d1fd02937e1f9ccf59a1341185d241324b0ed9795716782eed4da54cb44109830008c4408d096cd826376,
0x21d1236918070c36b1d48f107446d056985c2dbd6d2bf85ff18e1f3c6e98d900a7,
0x216666b53f9608a823a33a6485e3ac3d5888332074cfa4768b5c9d2df19835683411fa890046000024435cacd11097,
0x2b73f9903c50c2862a2b990eec4b707c3d25ea83718804e2e2eaf0f994610741cd1910020004283b5498b89117,
0x15e856680a0ea213c00063e27eabd226ca563062410f1c4e413a40d284b8a98e8b0c7,
0xb705b54d3e362aed57ebc40c4c53a77ba824c10a3a5c2859c1bd5c264eb94e6540889f06020211042a475c89019217,
0x1ace15168acdd23a6910362aaf58eebd10503bc55e932082526f98f3d99ea7a77460a80ab117004011022a4f92e8b8a077,
0x787330422ad7735f8ea12830ab89d33fd95ee42662b7a950c284c2b80200002519e375274a0b118,
0xe809d103f094ce8abf2853ad019ac3ed56c2165c5dee2d28298283f8c8020080012de335ca4b11198,
0x6f5cc4da8e6e316445400de33f85aaaedfc7323a43c64486088,
0x1d50ff24c8a4b56e7259455e88bd23bad4f201420fa0b040000421420bb6484d10178,
0x15f84e385634521c2a3a3bf908faa65add1c60320eb1a000108021423c276e0d0d138,
0x69600280388014d5d7e41450b54f5ec6721ad205032e30304210000151dae2c506890f8,
0x781d5cfb391d20707b4b010a8c39142a673977164485f5233f76b4f0b088,
0x39300e08c24a9c628d1cfd63091555ef60b5e89cb9958025408b802208001525c252a0f86098,
0xf051883a063cc0c9be27f71974722b3f472e77262a049424583802000405527c656a088c0b8,
0x8b8fef5b121499526156c01cdd479d11dd5aca22411352180108020086f9c29406cb92139,
0x1c18ea9e98bbd0a1cd4553a56d4d5ea40282327c1c210000009109e2f345ca0d139,
0x8f60d20d3865565b9b8a659dace19ca5052207915c000040109909eb7609921f139,
0xd20b503bc0439a0c2fab4aa0f9bae4c7cc91209,
0x1df213d2eb31e15c8a8d0fb8f085b129dab9a552e6c220a21562402080200a11a1bd76d151e299,
0x9da229352d47814a5c74a99b2bcbda3626bdeb414444ba81840084200a12df366688f99199,
0x20cc62d870b8b471604139a802533c2ff31ba55350d04416cb5a420044000a8fdbad5488f99259,
0x6871d021052a0a978432a199b2e7aea636113100b409c00084000a91a1b15c9c887099,
0x3457710415250540a18b48142289eb4f1c1d563ca0869421c1c00000210a92e12d4454a0b119,
0x27003a11e4025860895f37a57290480beab53b7ad1b380d3102b405820084400a93df3652a0b88079,
0x131128926c25f64e83c8bac69abcd1e6c41407051801080010a93e5314a4c606039,
0x19a0bf56b3414a190c8bd39ae66b33e90823609474e11800000478501e375498d8d19a,
0x852c1556c856e184d2ab9c0f2b1ece988ca102818e100400044c84fd4a74474a8e17a,
0x26ed508d43a5734b720110d16353200002008508cdd69e325470709a,
0x1a43184e7cc292575096f9db85c98c9108a,
0x820d39e9e5c7adcf072c2885022b0ac00042100548cf5dad4c84c0b09a,
0x42020080b78dcf47eca11460554cc100420005497058ae4c90d8609a,
0x17a3ecbe5122216dd2a3455915c3183632800042008549f05baa4c80c8807a,
0x2d84bf24379a773c1cba44454484688e00040008549f2a0ba6accc8f19a,
0x169ae1d7ea6e3130d26201f220802000428477cdd8ac4c7cc9115b,
0x2416fa94633b1ab53100ec11a19d2084000042a4b82c97a8426c90d11b,
0x10242b6ba9fa91106d40d4a1c3000200042a4f9515baa4474e0c07b]

set_option maxRecDepth 4096 in
private def certRLLRLRR : BTree :=
  .shard [0x115865692b4a492c09460c40d10658a761358b795402b918d3d0605a63883689e1ef2e96878c3e9f22ed2896c3894de70da9097aa2e5,
0x22381bd2d23c6da7ed1c91c30a83805a178eb509a352366160d50ff03c96962321f3382d796f5844a1f0ac100020494b8d05e140b6,
0x58dac94590a42526094624ca4e593c97cb651205242c864b25a463838c5e113299d03338cbd79a98da598021dad4208481005486f99a9516,
0x840cb784294c572034d71aceb552719f5dcb3a6ae4666ab3a52040b9060042000c233d78dcf9a197,
0x8091e7c5702af6d60c39ed07d08c7175cdd824334ccbf207e8b72a146154f4e74955e95cc20450f46709003000263e667c788037,
0x15a16f21274d20e89848b509a898a1d4d4d1f224312e4caf351277dcaabba4d29c5b480478988600408184284676d9a25097,
0x12db7980110e29878b661270c1071182d7f2478958acc2a42525c88e067,
0x2ac8b8c4164261a60310e5801e7b0a33430064b84f2969c2aafd74d274aa4b84ed928187,
0xfe1900cb28c6a8b656e8c026523683ca86782725cd0abb9a9316206b0b800100501096243a68b940b8,
0xccc2376d10d990813497ce3d80a3e45e21d0e617cdeb742e3372850084a0b0024080211e14060ad40d138,
0x97c22006f0bd17f3cce4662a651baf7b35ce76c703da8412261b0304200c00131f325a9cf15078,
0x1e6426f0f13dc9c90db0f8348cca689ba1684c489ee63f075177d7a1812845e8380000042341db23a6090b098,
0x388ea7325ccdcc8cf58466c5c51f8952882494e537c7ae19c1614882d0cd40402080214233b526890f098,
0x1198ce242f91249f2a2a0774a800f0fd05f81b643bf57eb41cd89424442c63040100481425c15688c95118,
0x601a938c9416c44f47e8a684b3093ac142da76431c8afd0cc37963d758d53314010d54cc800118101521333458a09118,
0x38be31ae99fd0107a2462433e390bd61b8ac94e8f571ab599b05082151138400008215253b5c74e06078,
0x39406e27fa6822fc0154ebb5ebc3f50fc1d8830c51cf4282ceb53aac6a7e652c6090c3302006208061527b764a0d12198,
0xe2cade1614cf66a45386dd408da44a232d02d884f56d2aa8fd1b941646eca0020004a1527ca82dd28c0f8,
0x62175b8a9a67e77b448869caa2e8f58a1c996450b7624200002008ee171d364c686099,
0x5c893044787f2c9685fbb36a79b97d971c8c00a0b111c20004000971a23d78b508b059,
0x4c33df9958f3822e8e8d9dd56683737af596120a40e81820004030991deaf5488d92199,
0x1d6b1f409e9c08f3f1708f0a2b5b8678a6ed5b52e61480a07789801180200a10deb8565c70a099,
0x1e6503455c0e481e6fd288dbf7906f419ccab348852171b1c00004200a129db862b8c911f9,
0x80948ed442ac97db9bd469c6d639eaa8b0582ab46001080010a12e3313c44708079,
0x5829a633391b63debcf440a880a7c19c20000010a90dbad446ca941d9,
0x101a7021763b981d33234e2acc84bcee9357b3b1308832846205c01080004a92a2bb64b541e119,
0x29e0b457227d58dc027117f38eadaaa40911226a1c01000010a93d71d2c5068b119,
0xe6a14b7b91c29114fe32a41e7d96ccfbadcd8d2b311054090d1c01002200a93e2c26cb498d0d9,
0xda46ba38a891aa366cd73b9a8404889852c100420003e78dd6a6425050807a,
0x253957921a47419417de2a100001004b8cf169e325470709a,
0x39bc8d8cdcac77bd983112a01a20e00002100507ae19ae4e74d1607a,
0x5e4131060c52625deb7356b40508891f22c008001085094eda2d2a4c80a0fa,
0x23c458d9049e5a7de3ae91540423e0ac00042100547add7264654a0807a,
0x1d01f000710f733776750bd82a23210454e0080000854950dda23a3460705a,
0x32fdd385e7e661d99530208d2858c10000108549719eb15c98e9b11a,
0x82b48905a760cf47c27a9420aa12be2e00002100549f19eb762a94120fa,
0x3cc4602c0d52e754c90d083458d9cc150000100425c680f1b33427868c07b,
0x86f871373c15684622cd0208000084284b8ce16ab466890d11b,
0x25952f061b061c70b2e3156c38907723000000842a4f8cf57282e4470c07b,
0x7468c5d456a62a168a870040108001527ca7ae9bad508450709c]

private def certRLLRL : BTree := .node (.node certRLLRLLL certRLLRLLR) (.node certRLLRLRL certRLLRLRR)

set_option maxRecDepth 4096 in
private def certRLLRRLL : BTree :=
  .shard [0x1248b6c4942d98fe47f6471239bf59fa6d9524a96c87f03fa23811c9faefd26ca0fd87ee46e237bf55fa8d921b02665330996508a84141d31ba6124,
0x232c1b89061ef43fcd125aba814c0830e4e4bd8428298911a16bd0e43366ed9bac788f5231cbf70cd49a2c6,
0x51d98cbf78fd47bb3deb0b92fadf1695c9443e87575bcc1b9754845032bf355e452b2845086c150a0e6,
0x4692b289048dd56a92361c848c51e941162a5115ee120d4944fb59114597a62b85472a244809b64d8d49f29d35146,
0x28b19764d36d6a00d9cab020453f0959841c20db8b7d1e22ab8b8ac408129600400284243d78dd323137,
0x883847a3b1de06972d816e09309c43f21ef01feb0b2bb8080db686b4e22c2e64784f192d187,
0x11c0ad81d3937c7404d84682b2072e4cf1c8132152fbf31d5d435844411a60710004084284b76e0606037,
0xd68678ce165586d09c9cae8dac00103c2b3c7b774b316b51400e706004200052a467ab5527197,
0x59a54b929993c11c58ab8943c83ca823d46438ea45f8d5f932c636b1f35a97b590ba0c4105317004209002a4f7ce8c8f177,
0x252d37927a92924e64506c41cd14ad10a51233cc652372dd991cdd9f152828232b84005040111f3c66b911d218,
0x63395dd53b0837ad208cae05a01d8158a2b9e16cccd93221161660c802100801221bc6e38507038,
0xb788b005451e479e800864c9df37f1af217636bad7296c7902411191aaa020080013232d549d09c1b8,
0x749e76462b2188ac87681010ce82e9431a967ca1e3d6bd8545a0448579ab84011000141fbb5c74b14178,
0xa8c99025f251861f6cb3e742593068dd3709c337a1a35ed5a221425c83880100401423be6478a941f8,
0xf2e28ba3982250f85c736ccdae10c5e38f80ab2c2f8d1b572b0a044e3304000042351ba2406c88e118,
0x15c1d8d05f01b1131fde70e08899443926aebf9e82828a409fab0020082215232b4e8490b038,
0x6e47acb5e8e8aaae5240c01996e3f87116834761b73f847620c129068c840300001525be5cad40d178,
0xfe5549bef958032f02ec05d0f00f66a4a282086d71091428e11377896d7a901f5c64334031a800180121527c27ad98a5458,
0x28e947e78f0a2901c1bddc9ea64c620500d68ec0100001084f1bb25284d91119,
0x49e64352a089ab7193b856e5d3e6a02a9221c182008020090f9c324e8500d079,
0x21ce534b948cb9a9dcf98592b38479dc82a4a832e584108001098fd92f589cc92199,
0x810ab5189eb6e50b9cca988ea1ccf5701544472e1821000200a0ed7262e50689119,
0x20485230d5b90195acadad7460a88823095c01000010a11a0bb6cb0a93059,
0x129d7b1ba08f40efc4aa320635a542cd63cca60a23522001004200a12ddae4474a88079,
0xfec1a4621456b184fc0caf5aaa37182a5f8a6b547b54c830163ea1001088200a8f992f529cc07099,
0x6a8ba495d1e1841c73e1a3ba6f5a9caf1e2231004ca1801884000a919fbb5274d17259,
0x333ccbb81faca5a99304dca773d4fd2b90244047415c00084000a92df3b5ca52090f9,
0x6721eec1705ed57bbef519f63da37a1c1d415a60450c5801084008a93deb76474d12079,
0x5792ab168935108a023347cdbab5ba983f9d82234940e11c00004200a93e4c274dd09c039,
0x7b90167de990a3f425fac66893268358827272100001004770b559e385898c0ba,
0x8a891bba5da7b8332fd5bbb21110223614e100000084c7ed15273a5868b09a,
0xf8a29a63286f0d1e31d64b31d5264861a17a72000021005086f5db66884d1109a,
0xf85246c6f17c0b59ae5607332a82427c170008400085096f592d5884d0c0fa,
0x16b4beb2e9bb297511aceb337b1846a84218d0e008020005486f9db65284f1c0fa,
0xd4467a2e81e819d3ecd706f2101a8c4214e100020005496f592f4c8ca9405a,
0x72922d84b01a4cbd767658142085ac2c10802000549ef9d356684e1403a,
0x8e449b2a603aa5d195fb54a38682237bc0810800100549f29eae3a70c130da,
0x4e6836a2f1350ca50951b3eb10840000028437cdd8294474a920fb,
0x4c4ccf0ae21eb49cab11a8848fe2004010802a4a82fdda8325498c05b,
0xd8042dd92cc54446e5301ccc5084000002a4f94f5d335a8500807b]

set_option maxRecDepth 4096 in
private def certRLLRRLR : BTree :=
  .shard [0x2096d5f81a4c51a88a66797102c48144d048826aea1f345cbfe37057024f9fc0cc42ce09e8944f4a222a105bb14c5,
0xa4537698f2e55d94ed3300037e0a87b030caf123690cd63c281548c3793424c2138b2ad08348b6435e57f6ab3d02f0d5602c87032a20880700487ecd01a216,
0xc7426b3220974060c096078bc61c035c3bb975d1463523b8974515a3188d4d7f05338b5a5bb90240866ea10480100547ec9385056,
0xe12ea90672b3c2d2a221ddb8201427266da3ad4824e014230dfd332d2f4ccd82bc2240ad48700400180a2386678d931b7,
0x6e971e5dc62a82d8e61097001a771952deb988f51e2e28efca6b484011a961800100426335488f95097,
0x124099e4929b008df925b6051bd006018021810f1527babdd284376c0f0e027,
0xb443cd4b600e20829c412b243d3788cd3f8a85a240c1b30c96c5dcbe1639ac2ee6520818397000810882a3e7680c05077,
0x72608d44ef1164ec4301f80f673d529761bce34117bc6ebdd94b0a66880621947000110042a4b7ac96a6477,
0x8f78650776043253458d740375087310d81d79cd7a111442373000100420fde335a68b141b8,
0x171b1996f2ca8087a01930fce08fee118823bdb9ea4faf3a6b1308a20545830020480211e0b86484e0c058,
0x17fb7c9ebcd97686cb3986929e567c61772a86a68eeaf142220cf438c000002131bac4c90e8a0f8,
0x12550764861952e608019ef8e5aa19e7e0b2981264f70504000442141bae528888e178,
0x298a1624b51893de0214a916abb891466e9a33675530480f0772040110401421be6ec530a098,
0x373d98e80209c83d529c1b276da463b22e843d55ef2062304d53080108401425b864bcf19118,
0x22ba7756f782ea4c04cf4fd9566aebd1eb12041447c23802000021520b34e78b0d118,
0x12a59bf1435ed97a48680b33ddc139f864d236f8a8d774657d99b25737f4bf92048421503082008063523be76d911c298,
0x216a3c46930160cd820ea5d7e2234d312b3b4a1b528889586b0b840100003527b25699015058,
0x433bec82fb0df3f68ca034e7253754695c7f527ca74bd4a5208,
0x1ac9cd15124dd0bf0eadf73397957ddc34a4404c4aac1c400002108d01c2f529cf0e199,
0x124ac4a028fe856e03d2b928d9cd54ad204b232220200040109715e36528cd14119,
0x4d9c4551e27d83d922601fb95aa6f9505c0e0267c5401180000991a1b760a521e0f9,
0x246671c9011d38ae28a93a30514d829e92ea73526a5840169d06403000200a109eb7687c707099,
0x3abad752cf2833f59251392eaf6e53a812240ae05820000210a11e134527cb14139,
0x785302817e2d612fbfc6525dd03bb4702a8a216e1800084200a12e13d7688a90199,
0x2234dd34e92a797e04119238b1e51ddd573cc532e6a128440c19805080010a909eaf4680c111f9,
0xdea6458ff0040c794b958ee4c110b23ea1001004010a929ebb6ac8e93119,
0x4f7a8f5eb4bd038d5cb4a0a22221820000210a92e33666a4e98099,
0x60c421934ef6f3558c3133c9f85eebe3a13463f2e4639b0a1a35067216001004280a93e13d4c90e95299,
0x1d57462b447a07362743ce96eb6cd079e72976cc22282071b1801080200a93e5455274607059,
0x2d418bcbe64dfc3943bc19f85f5766b4a102e52c19ee0a008440004b8501e32568cd180ba,
0x779ca10518d5d537a72f21098054342e008400004c8f05f3c6ea530a07a,
0x12a16ed04bdc84cacaa98cb9421d2c0625ca00040100508ef9bb45c88f9503a,
0x129063019d52635acc56bf97408a86918c0e00040008509719eb8669908c05a,
0x1b569973d9b2641c044b117c95c1e52cac906305eaa0004000c548f09eb25e9ce951da,
0x5b198ec60c99b9ce737a08550815858e10800000549719b2b3c64a9019a,
0x18192677843b3ccbe241766a7776669a10a300b110e00882000549f1999e384c70c0ba,
0x5460188ad46b725090e06ccce840842000025c278d96a13e68c0709b,
0x129db12b852b65038cb344cc8400401080284b82d9a21345068a07b,
0x73a33b566708a1508f156000210042a4f84f57a23a54a0e11b,
0x3168c2ec2989c29a85e508800008021525c676a531d2a4060705c]

set_option maxRecDepth 4096 in
private def certRLLRRRL : BTree :=
  .shard [0x3a96a40dc5a22bc5fd8fe24042fc1d8530d3769591fd8bf67664c6cdc655a7f139e5ee12599484e9fd9f95a50d333a110284582400829085019a9515,
0x29c5f3601291f31290c8720921917dc013264372f8400127b3bb2bf59390743726315abe910b3668964071d08108060804578dd30b0d6,
0x4d826b23027ccb018370e909b84d24624f8960b06a1d0d068bb03122dc5b22c41982774457aeac208582cdc832802000544e5888b096,
0xc4995126b586453384107ae296c0a9c99794eaaa666c1349e03c6ea91960a7,
0x2168c456c7cb80af92f780a8e390c0e7285884b196ef9340ac77dc1cd2a5ac24b083c8880840008825bc6cbd49a117,
0x3d13acc7aa612bbf9caa5dd0e22157ae9e8d04ec990483b5a46f01151191b65650b9a9a5394a89618390908020009283e76d0f19217,
0x12628bd2dd8f62ea735b396d3c8f6f0d8463c228d408babd15332ceeaba3d660102d13988004130042a334e88e92077,
0xdc67c53601b88f886c12d816c4b605b214f8a7a73861c0b00586664b504be244aa4784c97a0307,
0x81b4c99eb0ef48412f85c32ef5841af81c30a119e325888f188,
0x1f3204b10142041d84620118380d6478909aa4d666b0b73fe56ccf3af8a7040c2a69438822080031a23c6ea8f1b318,
0x2e5b93dc4766cb58571550b4010804bcce628d2e13c648ce95288,
0x482e1745263771335dea2d435db4b82ce3d856539ad28c08182b0c0100021323be5278d93198,
0xea42e320933238760d9fde35a52006b08a42b26aea7388f227008cdcb8000085014213b64c0c91118,
0x1608f199d82585fc1237f0ae3de5c51846e3eae0835a7275d658cb5b38180438200210a0034254176d0f140d8,
0x14fd03603f358a7d44b67d281286e5bb4d200439242e4d3b9e12eb1828c21198304100802151eb764b4f87058,
0xfdb12623c910cb645376f44740f751b95679865ab076758e57b2851014c0b002108005523b24280888078,
0xe5a4284508f8afe7738c4e5836fba6c03095eaae8867637a940885210b802100801525c64c80887058,
0x1c2ccba2461cbc722e1c90338b57402ae990a3a0eeb3b757087a408a08fa23802200401527c674dd89c078,
0x5e2328b123b49b9387ea9a521a9a6a993506330602008020088f97284664989119,
0x74811d4fb69142ad96fa2cf416e721a911c86ab2202000420096f16ab4c8cc05059,
0x3a50521a685b7250ac89f38ed87d8f3d8d70240284e41c04000210990deb758890090f9,
0x4895b002ace4e4eb26fa6c2c6e7da3558b5140427045820004200a0fddb15898c98059,
0x18bb33a4962f40ef87e632e1499e0c661ac68bc3ba8414c2bdc9c00004600a11ddb85498688079,
0x1050fbe82e402cb4f5577ceb822061426a1c01000010a12e0b36088c981d9,
0x1a224969168cdc587d906d1ead228305666401000200a905bae4480c8e0f9,
0xa1850a433812aac081a0eb083021774d7bace8ca40220fd6422004000a91df3764a109e079,
0x12e28b993842550563854eb19b480ea92e13d5458a0b109,
0x3ad0a02ed957d260a3cbcb93d25a4305323d42021000200a93e0b63c64c07099,
0x17427d2940fb3202b5734f6ae581184143405821000010a93e53a6694e09079,
0x82f350589eccc63bbb1a848c12a3950c100400084884f19ad5488f8d09a,
0x41c412c1ab94582b7330370918d8a000001084c8cdda294678e1107a,
0x34b44a23890433984ec41e55bc68d5e8415141622e00040100508cfdba63e64a9405a,
0x2572e69a682605a67eb731a85214a03350c00802008509709db66874a8609a,
0x83108f28e462d333071ad77beb66f5a2210445062e10040200548d05fb75470c1217a,
0x4cbe6446692ecc4b5ac0ec7f5fa377405220140e4c10800100549705f3b64a4f1c29a,
0x1929432f0bf571ece844a8540a52e10800000549f09bb24c7088c0ba,
0x115421f35d4e213813ac2fab3080000041f3866b53a2385490c07b,
0x34e2a5d89561c2271862ace8308000004284a86f5db45478b9121b,
0x40603221a70a7c86b7550865c3182ee4004000842a4b8cf56a43e68a9209b,
0x5106aa817468e2e3853470802000401323c27adda2d549909f39c]

set_option maxRecDepth 4096 in
private def certRLLRRRR : BTree :=
  .shard [0x2d0c3060ab2d4ad083040aa2d42d003000a82d341b20d306873a39c5ce01f60f987c80bc05b02d6e0bf622bbd354f581904f56481020018a93dd0d135,
0xc706c84209ca447726bbbd5efa3f81cc1ed62f46ea8fe98565608029c7cc84f1927126,
0xfc64a03d020a16a3c8e110fcaf4a32443a2a51ea9286f66219c211a7d1912a4d4971870b026,
0x3910f90a267e381b8494e545769f304660a89521ce4b9a7a90ecc88842b1060840100063be64a088f097,
0x3fee31030f1d5b28590ac272141a9190ca154a43564d59d65732611088c2970800200426427ea93a0137,
0x165830f039045485484d1ef6f62798e800ac2d4ef1635c76fc9cc80448f41600022084284770b8f86037,
0x6231239ab33247f475b3fb1de22261821711704b6c28c3dc8c6571be765ca16ae60c2109e9700c00004aa434e90b14037,
0x3ba7423e976fb8e9b1ab9e6879c42750a17573436046e6c43b29809badb57d2d48e9d4e7d19300b0840082208c2a4f5ea0d0f157,
0x19cc500246221a2d660b3e554280ac38c7c3cd5d6215420fa1308010042109fbc6ec91981b8,
0xcb65a5b28673c88e4358f045780f6304b14b0cdd10dc3377a314284a8b0c010040121e325e9c90d098,
0x601aa8069ca5e81a095dde2d46685b29cd75ef4e55c2f210280e113840100101321335888c951d8,
0x2c7a5326ff4e44378e66c4c4cb3c1cba9da372a01028d50b00200840141eb85a8cd16278,
0x1b2134e5566bd2cc85bc3b938b881dac4de521c2b91da5eb445f399a309084c1300201042142343609ce92118,
0x110d34b76d07be5ac5151c60bf1e83cc2cbd97d044a94294b800000461425c276c5310178,
0x34261431dc72c74e541c2cc8246e00dac80c298afc75915cd5c21681643f8400010c0615213f769868b0d8,
0x332466ef122f20be5e922e5520809d9ab7aeccc647a242826943042010401525ad568cd16198,
0x2ee46fb0819b09124ca23b4221aeecd19527be6ca52a0268,
0x4e4657f125447494d2c0e577c4cc81cbc5cd57739210882b0298200840007af1baa4c74a88079,
0x10ea0ad840a372f377a3b0d4ba2265f4a2c74cc8a65303ba64010040408f01c223e6488f199,
0x1c10d1d6e4e1f381302cc9a1d87356acf3f040614315dc2000500098c96a74868905099,
0x208c111b56c3f5f2a82196e6d7952e2c87d0315c27781420000410991e1304e90c96079,
0x1f984e8039ae117623f50d09b56b58d6c672cd1545103405801000210a1198b0569cf19179,
0x20eb3800ce2d2c3da3a745ebd4811221585800084200a12a2bb6ac878c059,
0xa34e7c90a3a784b11fcaea888186062129affb93cf0a4285087ac1801184000a12e33d5cb0d180f9,
0x280c191d5cd7d61ab3653bc724a90df2e5260789089,
0x4f92929d50cab274b40eb37187bd9da8088a82641820004010a92d9264660689099,
0x414f1e786116d3fa78563fa8854615769cd73674a4052943421c01000810a93db29304478b099,
0x2c937ec07586f1b84fd038aa61eade3ad85481046119c00000210a93e3375aa8e180b9,
0x1542574324381abbcc7bd7aa08c0818540e00042000427ef15274454a0b03a,
0x10e36442901de215d2c3abf316ab4811de32000420004b8d11e2d5684f9a31a,
0x332d1366e628c1fd08f6138ee74c73059520a1a1ac108001005082f9ba64654a0807a,
0x1ff93693138a341f0f8e9ddcebb76e0844c0a45910e80802000509505db45484f0d09a,
0x3741ffbe5e4931a772fabc1828c80d5462e10800000547edd92d4c8500b11a,
0x2f34b9384dd9a1dd9c40a1215e94c10000108549515fbb5478b9111a,
0x146e7603f8b659c12e5973ba0d2a2c221a2721000802100549ed911d2a4c60705a,
0x49202662ac1c76c7aece1882048591ac10840000549f25f3a506498911a,
0x3064ee72a891c0d226ac3c4450800008026427af16aa4e88a8709b,
0x1230c290aaf96b9c56185860d9994080200802a427eedb2d427098c0db,
0x158e6698afbaadac4198c1701e1e5000200042a4f92e949d386098e15b]

private def certRLLRR : BTree := .node (.node certRLLRRLL certRLLRRLR) (.node certRLLRRRL certRLLRRRR)

private def certRLLR : BTree := .node certRLLRL certRLLRR

private def certRLL : BTree := .node certRLLL certRLLR

set_option maxRecDepth 4096 in
private def certRLRLLLL : BTree :=
  .shard [0xd206921b4b4c8702d801ef2418d803f648f1a59a865be80982587c09083610fe12406986a09702022098006017465a0002c587e1e2b1bb7141e54a7a1e07b1c5b5c207e38341a4e1be783,
0x9d14e8c83e41e831418b51da8ec1560a922c91683c41e482a4140c10609bc4de2e327190830418e8c7461308984049024b05690f97206,
0x9d800f3dda5201bc9982eb1f08b7d3efab55532ddf0d5b8c84366dc4b8ccf99ceb9d4accd020c1444c00006128507658a07036,
0x2d7a2d64f971416056bf16a27c38a4b010803ec09fc4fc26313111508ab06a8358f8b546b31cd38ab2211f4a800040d08549ee8e95116,
0xe813703a85d29ff5624a2b5b0cb4d9e836558b3ddc252a4c0c729f538f03cae765732135682209d11600c2010c23c270c95a7097,
0x18e4f602bb88204b4a32dfa217950e4b3228802e85386dc73b1cc12081f05700c00004264660ad39d1d7,
0x71f02232ae382d7b50937059a49fe943250db2a4544560255b49046839cbe2077d623a9f336a42888d0a6000a10a0284784f5c2d097,
0x188691236e28c91dc2e8253c644f92ca052ebb4193410e2a033314d6ef504ab62e06f4e0a342831708c021002a436ea110e097,
0x5454a032bcb852d2785bd68c627867fdc4389a2c69898c21453da7753346a6a0b408f958004100942a4f6eb4b0d077,
0x1a803a24c59bdd8f07145cf07799224fa74b1c6d33e6ea2f25def77ae073050d40d303000308c030df3c5cad3a2318,
0xb1361a9371b149cc84b3345afaba251243f100ddfb57e676110244eb0b800000c2121f3c6ea511b258,
0x41d1ad2fd857887830d19e13f12600f1a8543cf3213f5ea539d1c8,
0x1f35ca713373e1e4221115e8c489b15b0b1515daf3983a42eddcb50f332c05210e12b80008a02141f3b5299091158,
0x4694871db21560aa9e85fbeadd10134c956256b971ed60c11444b8b002308001423b76078b10038,
0x6190f687bb317963a44525e8aa02939b93e5ea6ea9e8d4050060d2b800100061425c66cc4d14178,
0x1c742243a22cebc2c26f15e3ffcaf53c6aec7a4452042c43002008401521bb6298e11158,
0x15b493e4413df87c935592db42dd60d860d626fc16ae4dad33b29810244b93800008409525b65084f0d098,
0x1ae11f89341e72f25810662012ba3e5589217711522c6e8c800108001527c166a11191d8,
0x12b4b0f20893f49da3371796df30904b728deac6a4c00a8b745c010040007ed17aa4678e0d139,
0x44581acbec1f966e3cc103e439746f18c5c82302a6559c200040808f09e32526088e099,
0x6c715458ee2de27c319956c2b2e7b56444540660580008401098dd9294680888059,
0x31f87958342745aacda06b377409f385344d43b46420004000991e13c647cc91199,
0x90cf0fc27ff09c85cfcd94c5b0889452b989c00004200a119db1586090d0f9,
0x8a11c249de68c3dd25dd946bd73ad4ca081106615820084000a12a3bb70b4f19119,
0x9c94ab037339395686e22ba2ae8d14c5322b23066001000210a8a119e325888f199,
0x1540996a1410f9e1ca6ee39eae0aa18102ae81801004200a91613b6499007039,
0x29aa4c0ac697c0bf8bb73999b9ce0a1102b441801080200a92dda64260586039,
0x1985de098a31e22ecfeecee614444230f5800004210a93dd314a5878c039,
0x1dc10c67b4332598d0d01bf176221edda3a266ca01128eae021000200a93e33d74dd68e099,
0x3ce4f706de73608f535f135acb9a313e0831d1a90810840000447ebd6284678c890da,
0x1e3cdb20bd1baf6be0aba2540accc100001084b90f5e365688f9105a,
0xebb961c7bda6814a325b3b7c3032cc19d28008001085084dda29465880907a,
0x4885bf015a64fca6cff95ac935351ad0c830c7a108108001005095161bb70a8c911fa,
0x11813530bc41b49fea5d12f7a9d6b8f448844088eee008001025484dd92d4280d181ba,
0xd6449002dcecc9ed5e4a558c20b14462c2a0080010054951ddb25a90d1527a,
0x200678b592b038cd4e9b70cf4378e77435200c4ae0c00046008549ee9ba13858a0b05a,
0x39e4a9f5e7f0cfb95141430d0222e00042000549f298aa448098d0fa,
0xf1a52c1aad724c8a5c303f8850000108026476ec96a13c7068c07b,
0x26c69d355e233517b6330074ed084084200002a467eed6aa5078b8c0bb,
0x1b000092a1bb539528481b898b982080200042a4f94cd7294874d1321b]

set_option maxRecDepth 4096 in
private def certRLRLLLR : BTree :=
  .shard [0xd9025a13b37f084d06c3663d1b2553f666b6e6a48dd6f29a67546158e51fd7a10d9672f2bf875ca4de801b091f03ea6ec02296f9e26205,
0x1b40b1c5820023388030ceed113cec66da6f2b63d5c635a632b01203356d15563d732a164015c0802800308477ac15a8156,
0x183c9a24b685be702fbf50429a115a4e88cebc80a892bf5503e25de0ff7600b5fd45b0bd1d81189e13f59fbbdcd1aaf156101110a0c0504601854649d21a096,
0x2484d201e9923af1261e90c1c1a7c01384209656788b14597765cc9640f60410421000213f5ab14231d7,
0xf625e252c33ed8951b31fbb4e158c8784cde3658343eb51ea5a05078280008108425c180f0c96077,
0x13582c149a35443ccca50b6391db6ebed351ea9c66bba5d9468140118c62002100428416ea5307097,
0xfb00b181086c26e226051ba729c02a660c5b1c5d60dbc61327857ad05855e278b574463acfeb3525404286a7404600002a3b5aa9320317,
0x1f2affe3181ed3f29434a251f014212c8f9310d0703a56b2675dca3288280d447000030802a4a86ed119317,
0xab061bad64ba31c3387cd9422119a9323600b41902a5e0def495e21a447a1c048300020f5e374c7cc07098,
0x1884da26e1224bfe829e24e738c445552d37167c4bec71aa3cc1e7aca512803930000084251de2d568880c0b8,
0x2148d5f838ab9249936b4ee61533047aaf9d066282e638020000212e33c4c8c689098,
0xd896c5b429bc4d086f05d078f451eb4234941b444040108001323c27834486078,
0x4b95cb0659088344cc229a0981b7d94a0b0b180a05e5072474fca7196a331970613614c810c4300021421ae4668c0f098,
0x4ea4c1ccf52f4c8c440155175d2bd59b23b6c0fa3ab9f576419140e88b800018021425ae568ce9a218,
0x29642a813c7cc7cc6074011feac4a0d2109d10dd9b5735ec02a1414c2b84030000151f3b5c80c13038,
0x60c9145e207f43c9bd9529abd03d318910d63d559ae5d82c830398a802010401523bb3458a05078,
0x46667193f1ce82d17ed406de04c15993871e973d444e90a220e353040008401525c67aad08c058,
0x1bed10c8154b744ec460e2052b3f3a42d22650d32cd4d6cd73164c8b211099c1c841000021527c974b558b058,
0xd866a634a9aa354cfc2869ebe11d584594200110401088fde376499198039,
0x3750a405c83da62f300917734e68eea402a04709582100001096f9e324c34487099,
0x10e2bcbdd679b3bf56ecd13ef6a5006206141c0000021099161376498f9c039,
0x1bb5798454c8cb8481d1e55a9b2b8f787bc2bd5408a04e41800084240a105db65894b8c079,
0x3412756d438798c02402ad733305cc46118840507b795e8b9aec6a10460a545c23100020a11df376078b08079,
0xbd841550eb1e99a81ca8b9b8dc7c91d2738f56ae95400941621800084201a12e1344c8ca09079,
0x88557cbd5a000ecf192ad759141930bacc996814fad6021000200a9095a73a70a0e0b9,
0x240326052867a5042080232c94d2659b94f33a726e6a2a881078a5801004011a91e1325084d8e199,
0x33c60c9d019acc4cfe3378cd00c554bef7626bac70145047e81c01088000a92e2c26ccd110079,
0x1f2205c33797ce73e6593254c59148f2febec5d5cca188122981801004280a93e12d4480c981d9,
0x93c6c3b4a1ba221a8d3a3ec695c7b56a84843c9129e9820000210a93e53d62b9214179,
0xf0c0dda08406ac5d6395ed5848130a0744c108020004b7cf192b3c64a8b09a,
0xf2275598fcd6caebf645d5ac61c20884468008420004c8d05bb15c9868807a,
0x120064f915516a9d976484b9320d7032660a00040100508d0dbb45c5480703a,
0x5af0cc1a511ad1ab5acdbb323e9aa210800e8c10002008509715f3b6cd169917a,
0x3ba0908fc41ece3fa8f1a04ca81511ac10002008548ef57a74474e181da,
0x8b48ef0ce92ae32864ef3a890d0b817210000008549709eb3549909109a,
0x50e89f12de34e337aef5d13085144286f8c00042100549f156aa4c4c50709a,
0x66e3965bb711d4302fd1454a65cf8d10042000023bd70c97a1404478805b,
0xde288e4a9f7694330b0e01f5500000084284a8f05db25284f1407b,
0x2728e1d31dcb5278c2368551cd423080200002a4f7ae95a1386088b0db,
0xb0fdf0e34a9b8912efc88042000021425437aed92c4a68b9413c]

set_option maxRecDepth 4096 in
private def certRLRLLRL : BTree :=
  .shard [0x9aacd8cd3220001882021090924b438c46005a93771ab8d20731823b161aec6e83541a58e6f04162f35c010252934096a22b03b005c27a13b151f2e4e4,
0x15e14000340212ac22c0ba715cae8457e2a9144053d8bcfec04c05258b0fe204f2f84f0c57a5a74853bba0817bb5230080208427ecd406096,
0x26eb0f884e171838e2fc44f37ea57e32245ac8a09e8e1d47b9785ae491e8c119d665e7f3740d09678c0e0e6,
0x8a33679360de339c7dfc7404ac7bc45f38a19cc6f94bf0f12f9c95e15ea41488d797008010801f344664b14077,
0xe88dce6ce5fc11e0922c118704b104b0d9c51b430a4427ae16aa2e7,
0x20d2b6986d8b90a0c6258f7c7584106b7308c8085964146fa26fdfa50c9dae666e862280d6060002058428375aa9310157,
0x8a4136722a6c4aa284926f32326102d583603844d8c8583a2dfca73cd43ba53946c2288b98908000104a84b84bd199117,
0x5c1bf2449087a46575f36b1cdce9c1f69596ccb21ea47525888f047,
0x13015d5b00ce7715c28f034873ae0778d1b5016f2ce5a7873e723d51d6c6500885716084220002a4f8ca090f037,
0x7129f49610fa779637425d898794708c0a72e89b92bda8052246a8380000442119c33529cd11078,
0x38b4464787651ac88f1f09e04158df116aeeb9988140e08b8001004012de2f5288a92098,
0x88fa0c13612f42d68cd1c6ecb1399c4e3786b9e6cab7a940222742ba02000401323416ea509c258,
0x24b8e164f652503061d510a4f9c46e6b2b1a9a82e120615a802100001420b764b11920b8,
0x4c0dd3e6844f9002d57436494229b5fc0c0763d0fd1ebcd52141cefcf4317729690a47ad4080308441423c2706cb13198,
0x32896217f4e145640814d5c62f36ea860f6a6ad6b13630448b0e94394000800151bb2508c689078,
0x125233343640372b117d9e34a3a495649bf81ab95233d76a93211e8,
0x13612821949c1e1c72e73b9a2b938e429430084f878679a22577550911294b000308401525c23658588038,
0x2151c1131635385fc6e891ce7223e9ad965f527c57ce9b99208,
0x4ed65920fe3e04512e9bb75d39503a3465bb384042b47e7620008021086f59ae5088e9b2b9,
0x30230f87d4e8c870bcf5fab9520118569582000021091099aa5064b11079,
0x370bb509c814654a427541c77e598b3f59e6b4b1dcae12e84305a4466640018020099099a7444470c079,
0x25fc981409cc3c155eef6b2c65280047eb1c20004000a0f5db65874b940d9,
0x19472bb0861c035222dca3dd11ebbe713a8d28032645821080000a11a1bb62b0f14039,
0x1e174c3601a411d2f6a24956ee96b98381139143421801000210a12debb6cb4606079,
0xc52c7545f1c7d0304819cac5386a68d75660f7b450ba6503071000004211a8fd9ae447cc0e139,
0x4aa4a5245997a2fb286feb1dc99a6208407445c20080000a91a0bf7678e15279,
0x7af7793d5c17f17d0ce91f547769ea77345080884635821080000a92e0be6c95194079,
0x17347bf2c0c5082773afc736a114602b4a5801080010a93df32505478b039,
0x48bd8ea88c5fbb5141f89c8cece5abd622240cb035821080001a93e52b506888a119,
0x17a1bc42d37f841e83649d772bb9cf88608521310e000420004783015a82c4c68c05a,
0x158cda2098aeac350bd64e6afcc1dcea31030846c0c008022084c84dd926468068807a,
0x13f23401d426e69b25dd079a4407533010002008508b0ddb63a6878a09a,
0x154b1e93cf9daa3c711d535a37a83282a11b8ac100420005096f9c335c88f9923a,
0x26153ad6a19d0b1aa57652b3032589ee0a10000008548ced726324c48709a,
0x37c46067c2914f40f656f4b4a416606252a10002000d496f9b2f4a6050709a,
0x6a33024fcd1aba7d637aa060291029cc00002108549f05b31508898705a,
0x5bc8da115d1362ace8c5e76152a8111e62e00002008549f2a0b25290a0705a,
0x381b19cb6348f1075c622f82300020080284686f5db45a9908709b,
0x1da4483c6e168f06c5c89a2998bb0084000042a4b7acd6aa445480c07b,
0x1ca67b2427d355754cc0406e139d4080200042a4f9515aab3c64b8c0db]

set_option maxRecDepth 4096 in
private def certRLRLLRR : BTree :=
  .shard [0x4f2393c43e9da7248865b0105015ec514597153998b826160a018444d6073c0cb24897cd82239806a925cbfac17a8cc505065,
0xcc25a4e379c2c9c9500ace56acb51c7338393a2a095a0ad80bd27cc03044185241f31a27330ae32d6890d530008441024b84f5e06096,
0x9945c558c29948aa3d76ac291d18439d3490e285f0c876c03601b208c637348d5f6ea593dccde9e70b5f6185486cd018146,
0x73863141ae560b2e01e2dc0c1a19a0744314936c1d0090b9cd4a3958a6ad80c1f8c5080000142338529ce8c0f7,
0xf20368129c8d24e26376f4046213e3bd065c1412b107c9968713566d63d50654041c0d610420004263764c14a6477,
0x432210e3f2d0a67e92640d0a584eeb2982bc3f084d4ecd4f2c1d973e44211c2a71802000028466eb948c0f7,
0x47a87d67b479c93b88571a34f180c0310aa87eed73bd3ccceaa3a882800726080200c02a416e99199157,
0x21063216b702194ba72d2f63c90e58e6b4b7ae3c5628ee4d813b6a4b84ed69a287,
0x11e480a2ea0a8e4bc9c126488c0c5c11c57f27aa54be92e3ab3dbd7514401245830c20000a101e37646ca0d178,
0x245e1be4f43cc668cdae94db171ae4d5867deb609122459830000084611e13c5688f95098,
0x102f84baaf0842e7b7dcaa1062c8793d6477f872e81c3ae7e9414282d4b00610002131eb44680d121f8,
0x139d99cd535ae88fe72425c7162c5a55c7e06cdb9a42b99b34d754da0610143eb84004040141dac4474a05058,
0x374cd0807d1ab3a890ae2fd6ccd72cca63aa72b21a046214000108401423375c7cc91198,
0x1c8a674576b87dc6684493303b352cd81499adea62b20de84040300401425be6cc4f94118,
0x54415c50425d609ca5997b09a121e35271f6f7b0bdc791510844e130001090215212b508ce8d098,
0x11d240bc5283e0b896680eadb6904350e40bb1a1996ccf0fe045068e7d40801004215253b404c487058,
0xf85294066c87803836318c37d04124b996e45dd1ceb99f973a510a044422b800010421527b666b521e218,
0x6c93612240f557a58a64f947d4008000000d527ca7ae9bad508,
0x155102e7e93a456670c60fc3df19fa1196649dc16ac9818303d50410040108d0de375ca4d8e199,
0xe11321073c79a99a1b0f7b74984c1158ca401080000971a23c5284c0e079,
0x137d71da284e060c9872b24d073b0757ad888684466e6821004000991da293e48486099,
0x661c9be056a062b70f624564b7a10deae569ce9a209,
0x52a999d4c4e671b84add3073ba3ae5d0048942e85c00080200a129db23a68a0f0b9,
0x75c1e8d8eade90f74baabd8b63cdf44ac242a0a11801000210a12e3294c74a8c0f9,
0x409cc465c00ee986232987b287a3b5ceecc1140a23445800180210a90d9a94470c121f9,
0x1418ca2ec61b483e5146d239c7c29ce6f5cd5323d0115142c41821000010a92a2bb5ca478b099,
0x46f5fc2ce8cb646c9943b30c1bd9633f5c9a04b4356a401080000a93d320326088b0d9,
0xb7a02ca454a7081806111166213943e0fc3af7ab15cd110540b055c00001210a93e2be5ca531d299,
0xa6626e9ef685b866b94a74874d1608a,
0x26cf1d6b2a6ed1506021c60fca008000084b8b09e36526c88b11a,
0x74a22ba08107a25ba19eeba20536427917000842000507add9304c84c110fa,
0x40183fa9af36447b42fa0d04eeb9a091f6464686b00e8a00040180508f09ebb6cc529a27a,
0x3f4963cd12c4b0770dda608b4d1055d010800008546ec931f3254a0705a,
0x8602e89e41d4f8357cf6a605088568e10002000549505d992a5078b0da,
0x8ea8a356e479c01469f97353156a1dba3464425f0800802110549719eab4c8d01805a,
0x20ee03e04ece0933c5862e4fbc698a81119354c00802008549f19eb6485480705a,
0x18ccd29762bb50ae5032e46481ce40000108425c588f1b2d446c68b05b,
0x181c5b0eaf6a6067d49d5472b410dc5200001084284b8af9b3360a52a211b,
0x91b763596bf040d86b8c83b84080000842a4f8ccd728344460507b,
0x460643578331196a319ab0040008401527ca66a4e9a2a5050807c]

private def certRLRLL : BTree := .node (.node certRLRLLLL certRLRLLLR) (.node certRLRLLRL certRLRLLRR)

set_option maxRecDepth 4096 in
private def certRLRLRLL : BTree :=
  .shard [0x1c40e747263599ba429000736a84d00349622a0744c4a267d06e02613304ccea48774ce20d005a26d0981d650e828c0a21de111000034839bfbc9ad6a9a76c446900cc42014120c610df34514,
0xe749b425809c018587791b96ee8180c9259c9cf0e8234adc103ea20177289c5d33303f83f54a11960a6,
0x1280b58f343c5af941822bf3178eb22146e54ce3c7cf6ccc04ec8ebccec2ad19ccd23003f52e200481005084ed4940f6,
0x15942ff9874b955c08a39a0249a040d5910d489df9e4663ff45e50666d6492b6de5982d8753549f29413046,
0x2d154a3c9035b6351848a6953993e1ad0e335d344caba5230370c7a47b8588d80e5316e6a88750a8b808403008643866b8f8e097,
0x2d725bd60a49e3ce318ca14d6e2d183b244f18f60bbe64d5dc4c735681012d5070100100426477ab0f1b137,
0x116001632e04d56343d5c7f2724de3e815b82312c717f936419346a48d3b8a39fb35610850d48610020084284b6cc088a077,
0x5ac495368e508d490194030788673abc3a24cf61ce0bfab4d5bd1d80a0483ec6000200862a466e84d911d7,
0x4939ad255e3113c4d5445a199b1014010f7572caba95d21d05c8968ea4f7cbd21e327,
0x15882fb00a015248021a97293498707830e82cef038d7d0776b18521054eab80000840911e2e4e88c90138,
0x2e8f246751f528c07f92377ce42556d495547a2f8d613c75c17656108a21ea5c882000401221b35a78d96098,
0x8cf6b83370abad650ea32fd7440f226b95ebbca65cbdc35a9a8480c343004108021322bc6e98588058,
0xdd934703565c067d61a1be9b290fa1a9d387b5f71205610e5c304200044141fb8649c605058,
0xbdd79f0e276e102de5c0fe930479dcb4d63669081112a0b802000021423bb70b8c96238,
0x1dca0863023b841046000005a01a42aec39cd5a9a868808f18c800108001514233c64b111f8,
0x2f651eb351127097cbc4a396a79190cb2f8e3dbb18d88ab3a39ae4e8511206f4b002018401522be76d921e0f8,
0x243dbceeb154e84399a83429b70b5b1cfd75a78e92c441405883042001021525bd6cbd0a00f8,
0x23680ca42da3a91026a4939002d8c23ed1ce9b130ea52bcba3c2b408657acc802200401527c274cca8c0d8,
0x20dd09888943a15798bf76664628450b111c200040008301e3764a53232b9,
0x13a8082c8c8260ed40633efa1fcac79cac5d5e81428a2340582008041090f5e333e68b141f9,
0x5a2cfb1fa36c72d2623bad57f389eaf144522280685c0008020098f99ae4e90b0d139,
0x1b49f394c12a64820c3a5d99563cee810a5423941c01000010a0dd9303c64890079,
0x5691c3ca1dee4a135db3ca891f5afdcd1f736a0a211a0c19820004018a11a0b7628cc92079,
0x270b7e442c9a026389105393b63c3bc610a2066e9c00004010a12db345668a0d139,
0x1d9c45d98389bd4d2ec475b0bc6363b1b0f61af5ed4189407a11c00204200a8f5dae3a6078b099,
0x50e5168cc57e4c89c0a6c78d9ad6e7c22290050d5801040210a919eb15c9cd11079,
0x3b91cf61ee241a2a51f90856eb341a34f677af57318ba5412109621801088010a92df325e90d900b9,
0x1ec840c2fd6fa8a514c849468399485da6b8f0ed677cb0a11027281821000014a93deb64a88e18059,
0x266f4a07d3c786431814d0c87434f5b32c1baa122028eb1c20004000a93e4ba6258807039,
0x3a5607153774d1fb405085912262c10840000468701e375284c120fa,
0x1fa4a3d8b1a0d22b2a3a734f6aec00c2128352e100020004c7ccd61f2c4478c0ba,
0x1c62bd829c91851e45d52e672d5334410873e08008020085086ed82a4c8480703a,
0x42c2e035baaf4f40063af5ceffa3bc14118842214c008422005096eda2d5478b140fa,
0x5280560af06acee8e3b7089120a1c68e100400005486f5dad445480c05a,
0x9391d283bbf4d4778bf5942c8822a90c008420005496ed7294068b090fa,
0xa24cd715bb19e3514ecae7597308614851c28c10802000549ef9b2d5694f100ba,
0xbfa5cd87a5442a3d1b0efb352214122750e00040100549f29d355e80c9815a,
0x6cf46635f1ad3035026a6d58300420000284376c96a63254a0705b,
0x4328d802b55a97b417122c4eb502ee03000010802a4a82ed729385078b0db,
0x98098a273845c3392d690ac22000210042a4f94f59ae4a90d141fb]

set_option maxRecDepth 4096 in
private def certRLRLRLR : BTree :=
  .shard [0x48b4a3e4f556e4c996552ea07825d9388f0478e14ba106cd82ac41ad95d2c57d13f7a25b0f1962cb75194f966f196a1b4e5d2a06c705085,
0x4ec4b89ba614077d08220730f404c891091c897731942da58e275fb8aecbb0fc753a35c0035017169c8705c905086,
0x70bb1aa1871d77e811b9d1cce37f50fde1fd04987938811706a452897356ace265b2b0f0f9aa99ddeb1d11a204a7931230000018d47ea919e216,
0x2f287b0c81c4024455699ad80802437621d60483343324ad87ceac82261a1b1f5bfad2946e6a0880a88560840c00421c070b8c91197,
0x7fcafed4380ab47c1891e0e4b9044b3096ec039915c2d8f96c5a93bb8a85994dfbaec394681408e7460042440425c688f1695217,
0x4d2941e664e45b23ca3cd09448bd3ee4ca61126f13dd8cf63fabb32d6e823611051501600c81004284364ad385097,
0x46cbde67194dc497148515b445d74cc43f3177d0d49d36382ae60decafacfad05bd5a884211a607104010086a3e6e88f92217,
0x25b3f1c08835addb15743acfccf643dba12e4209e151a4ad50f47969ef850448c606184010002a4b7678c96217,
0x6db9e8d3213691c4043184f30f1dc49d1d0a6f42b9f72a208508873042018000fd7aa508c90c0b8,
0x1d8a30245c3064feec953212148a4e72b683450d5e5abb582e69830a227983000108c011e03864ad38e038,
0x9db7bb1ca93eb0a311b20a083a75748095a0c6bab42da17111782b042100001317a34058689058,
0x2230eb5eeef3b78f2e158340f68f32e844932e014900042012a786a9e8939e974184460a10211002141a2f4e48487098,
0x2eb33e8dba8cf37c0d404172bc94d05626831ca6a44bcc64fb0ee46cd5c28a02286b042010401421be588cf0f038,
0x354574caab73b8bc267671410ea4c717652ebd9c972050440993082100021425b85e88707038,
0xfe2c4834ea28d21121c40725e54353275d73f881ef389dd4b9282885829ab00200046151fbb6c5c68c058,
0x37648644d26a74a363927c58eab56e6b3babb2c6fa02a528744380200c001523be6e98e95158,
0x7e67964608b20ce1328a85e96e2b58382d068e744802100001527b25298e93118,
0x77d65b8b148b901f601cc31eda8be06b1326c238bde2d47a188214f5a3048008021527ca6eb5215078,
0xb362fba10c7143b1251bed83af0d4f2aae7f584404465c190610000108cfdc2d4e90f0b099,
0x116374983b80d31789ab076d1406b8eed2972bd08092075098200006109711ebc5c6cc0b0d9,
0x88d92f054f201e2ef14745f77c5a196ad858d00992cbc24400800109919fbc6eb918e0b9,
0x90f0af97fc0a45c23bd10905083f90db2089726e74a9daa04095973181440084000a109c233a68b13099,
0x3b84750eb75f30b722b2ab8eb1e8434182b306001080010a11e0be7088c93199,
0x11270773c621307ba5f8cbb18babb0ea23d1025069632c20000010a12e13d66b4d900d9,
0x612bef58d80fb4c70b80261eb9d7a208ca48521d5821004000a909db662a0607039,
0x2b3175508f0e19da08f2b4594403d9fc41ddab5af15e90941407285c21000004a929db25aa109a119,
0x4ac4a84240c906f0b9b8baaeb969543032c863c19401000010a92e3365e8ce0d139,
0x6acb2004831a796f45ee3e45b6a93e13a6664486069,
0x4a617fc94006e2bb130f1c1eaec9602822b1b1c00084000a93e5417470a86079,
0x3d1e740d6c8cab55a56e020336108000421004b84f1b2f4a68c0509a,
0x68c9caad20b4c3451665768465542d86651eb2a010021004c8f05bb24878d8e09a,
0x126543925639bacbcc074a745cf695c44a8803bc0c00840008508ef5db66274d1815a,
0x607860381c8b75aceb586ae4284448a44ce00800008509719eb35aa909e19a,
0xf1ae98e585dcecb8ba1a8015314344e10800000548f09daa4464a8c07a,
0x4618d0a3e9ed95c4f57a5ce886220a1d60e008001005497198ae569900d17a,
0xd4a8690fab5e9a3b618ecd753062106534867200802000549f1613a6eb52a40fa,
0x2266d178aa1a9cb350bb2c058c5840000108425c078cd5263a6050507b,
0xf0c563535ed60ac5a12c4358ac1508000004284b7ced92c3a6090d17b,
0x7d794e550fb4460b196c81f34000200842a4f84e96ab4280b131bb,
0x3468e36a3429d51370f9a8800108001525c26cbd4a5486c48609c]

set_option maxRecDepth 4096 in
private def certRLRLRRL : BTree :=
  .shard [0x6afc0a0780db034e0f6d654836847117c424b3c4864ad65be9639acc8257b0e4d959c88dca258142a089a36c8460664864bd66c080c141f1c5,
0xa93418b8405d0d538f83f91ff00010fc88121467c77b84d69cbeb630d1362203ab1292bc47cbd48f146,
0x27616801685a385bc6903784b218d8d283661b32628c906ba1bc2700c306f01a434c9b0cd3c834509719db6686,
0x1e7ce7937462bac5630450d76b25d981a83872f2fc540e44c2ef86060385cad3911c7,
0x16e0dd8ab07d80951492cf128c99c545f1db3e704f86d67fe4f94e7a280216bd5f3fb4a84a416c172e51040010465bc64bd307097,
0x4b814846f83c715e58da27683cb21df620aa978bf820267a0882b62683e68bcf19087,
0x70e384a040f4804c0278800e1d709c085e9209904f9005b08d925c032e2a284678b13187,
0x1b32e49009b1762a91175ee05c5cf6b9b41b84c120cc025649d4aa4782f9913207,
0x69094a22b0d20294c5660d106e15c0af86911408a31862a4f94e9ba5087,
0x414fd01750a111eeb6a55c097254ecc1e3ac76348140e6440401080411a1b8669cc92198,
0x6e73462efb6022507c82fcc3d14ef2e0bc6cbd2a2308,
0x20001071cd405073318bc2d4149d0fa18284ac00223e481b0c2bba311eec0a5cac0c8c5b3420c4000461323b76880d8e158,
0x69811088e225c5170fd141178017f42138529cd11068,
0xdf4f5a09643111307d612f059ce68fa45350938629399fb35ba06d206044d18b0420080034253b6ad0b940d8,
0x3836654cb96c0152e4c17deb7408a80fc2b80010040151ead4668b13098,
0x66b05b5a32555d3059e0b9826c654d7ae0dcd52850841f2b802100201523ae447cc951d8,
0x42f21303fd06afe78f0832c3d43ae042c1b512cab76e344140d68c800000421525c27aed6a2118,
0x5bbb051e7d36c74343390da9f3941409caf3d92e7a539b2820407ac042208001527c674acb88038,
0x50736d48369a651b8690aae6aae78b81020cabe81c0100020088e19294e90a8e179,
0x6a01ac17c13908631198bcf0b8475e45531182509800084010910df2e56a0c91099,
0x866beccd3ccea9963224ef82b4fea7472e6504ac22cc5c04080010990dbb44c85007039,
0x45695c2542c80970888aa7eb8f651dc5220420439801080010a0fda2f549cb0d139,
0x4ef25d00760684c9393068e5d54d7468825842b46421000000a11ddb04c8488f0d9,
0x13515cac9c407cfee4ff8f92b5e32eecd6a1150813031800084200a12e0b14c6068a079,
0x998c0a1c62d4a76011add4e6badce16842110b111820004200a8fddb66288e941b9,
0x37a751ae49a235ba3d4f66240c0a6a1820080010a91debb6478890199,
0x13fe920501a4716facaaa92e13b64a0e95169,
0x1682b6210a8449a982c6733be34feda877b88baf6e1406142c45820184000a93e09e385898c0f9,
0x8150d0507d30b0fc9df5ab66ced79388884220631c00004010a93e5375284d0c079,
0x30cd9f30582bb8cba1c1265a0b330000021084884cd4a2406ca9321a,
0xc5592a951e3729d59fa33fa094c2122660c008001084c8b0dba63a6c68c0da,
0x9023fa4e92c472ddab5984509090754c00802008508cf5db66084f1707a,
0x1e1ee30098272160e995759b24698c031b1350800840100509705f3b6cc562229a,
0x1209678145637a70f57722218115c8ce00002100548d057294e90a9407a,
0x955bd613c6cd7b4b566e21482621320c10042000549705f325e90f1909a,
0x1914e7b3c81d206443ff8d6c2e57d7938483039432810000308549f099aa3858a0f03a,
0x220696b985b46dca443ade95eba0852051115cc10002100549f2a2ba4a70a0b05a,
0x22b83dad46229f77c6b2145186227a2200021004284a7aedc315c6878b09b,
0x16285036a9d6fd9551821c80bc604080200802a4b8cd97a1364480c05b,
0x2607a7503671d89c255d08000100421323436eb561e325470c0fc]

set_option maxRecDepth 4096 in
private def certRLRLRRR : BTree :=
  .shard [0x24b8b2833c2a886b8f9d1d2c3154288693d9a3a1e4664c23b1099e16cfe90ab0312283da3dc8d3ddf650e078000e2cccbaa6e7a6af9300831fc10a200c030a93cb140f5,
0x115520e79b9b780d6ff28cabb9483808113e17ea42aeac3feb7061eae202e11c27f1d2e6ad58b20013eb52008011104c84a5396076,
0xf5c6d619d270ee422c5877870ea79131c6be58edf80e7bf7519efe37bdc47d4b286f125d496f5b15166,
0x1d18f9312dc5a189efe12540419df2c931641cf4cc66af1d7ce363bc64b559e087,
0x3a7497423970fc9a83d0e6e57a8d21b7d2e16d42e40d012d71db86fcace5674cccbab0a0411f606080a1008263f78bc505097,
0x163445b2a8b14a2adf1eb70a784a1dac4cf0f87041b1682a76578bc50111fa86080030802847689cf0e0b7,
0x35b9a88fa253d3f7956c3713208e6ccd66921c20bdcca3c1e56994b210eb19004080802a427aece9a317,
0xa5259b1a195de4ac0fa3ed30b06822a431a5e6685c7a9fa3411a10c3a7008010802a4f5688a94057,
0x24c12ea2ea63a4e041798a91ae84586fdc3b573dce2a5821188588304600800109ebc6ec880c0f8,
0x21c6913800ae95a308723bd3becd2b2014c531f102ec39bc5d928442c14f73080108401219b052a111f058,
0x1d9a1265cccbb88b6f8680b95f1af714c12e2d6cf14bc35b138f550204afa300000c421320b762a931f1b8,
0xc3f43007fa024cd1198a796adea6e70091121530300010840141eb74474c12078,
0x164201a013b0f07bae40469986d3f86ce1e900f5d867685d9976044c436813040128001423416e84a0d178,
0x7ffafc1d06dbc7b80c705c261a93ba22dc47ea23ccbb3220aa16943880100401425c268b51900d8,
0x551c82933c86b59aafacd7e9820d6aeca1b9ea5616e6e42220575030000184215213f4668b10138,
0x4713c44b448ca6d40a9151214c10f15b3bde9db52d6afd8c408150f8830420014015254776c5419278,
0xaac8c018f4b0ec045e3874a2531043e72399585527bd74b558e088,
0x2658dfa34ca3ac79a40209e2329238415499b641d51ad3bba00e894a256a43044008021527ca8ae9b9c298,
0x5b81f17e1a8a0b9121b890d79df5a51dd0c042070898200002108ef9c2e4e90b0d139,
0x120c6fca54164abc44034a7706eeab372e80a84222a8582100020097220bc6cc511f059,
0x489a5f21481d193317773cdcb66e212102a1a1801080010991df3c5ea5111199,
0xa132cc8149c687064892b68b63bc6a5d3dd4cc582034aa22481000010a115fb76898f99299,
0x1491389361810a7013d82ae6b8d67c06242521821000010a12a1bb6294f18099,
0x11f23b42af03a54f90272eb0da18366993769681226434a9c20000200a12e33b4268887099,
0x27db0916dc3c365d1f5cfd415dacdd18e6acaa5060f62080080210a90debb4c90b91099,
0x1616c3446e85cddf6e32799857a3c22c4e6beac1bc5085087c39c01100010a92d7aa4678e14039,
0x27e19bcb8c0baa678b5b0fc0620965a8f043670bbd4d70983af0a5450b2be84420180021a93d9aa5078b0f199,
0x11c82d10ffc5550ff3c4025520f666f4b9a78d80a880a5421c00180200a93e3365e78788039,
0x233064b9c715cf66290445543502e00000108427af1bb15498e940fa,
0xe4aa9176fdd59b1e5f44108683102c100001084b8d05e333c6ca9019a,
0x6fd88acc402ec299ee2b382141ab4b1bb5200042000507eedc32527870911a,
0x7c9b52e62363947ba2ba169a20178a10008400085094fddb45c68b8d13a,
0x115cb4b1e1b89ce7905b88ba6f634812d06b17010800008547cedb29508848807a,
0x3a38cf0dbeb5c5bdfa8e50a035100f8c10042000549515dad487898d0fa,
0x102743f99b49c6c2a5f82dd2219a2ca1f1b000802008549ec94a63a6078b09a,
0x7188115a7425c9e7776ad2029090be2c00002108549f25d335290a0607a,
0x49e01f2020aa2876752cec029318c0b40002008426416ec53243e3450709b,
0x6920e7c9e46ad0ba04645c7d5000010802a417eed4a64280c0b0db,
0x229c6d69d4707070172d6351a64cc8d0004210002a4f8d058ab385068b05b]

private def certRLRLR : BTree := .node (.node certRLRLRLL certRLRLRLR) (.node certRLRLRRL certRLRLRRR)

private def certRLRL : BTree := .node certRLRLL certRLRLR

set_option maxRecDepth 4096 in
private def certRLRRLLL : BTree :=
  .shard [0x6c0d8c1a435885a0c8a0001d886c2d8d1a4b58c5a2c8b0009d8c6c8d901a635985a8c8e0021d9800000200181680f007a03d87c8b405a22d1b8881200920498900b705ba2ddb9c0d20692349c1a2a4f743,
0x18024860000ed9bd116c51e9cf262e681299b4698e601065c90b92a27004ebc37a2dee782b0de9df1104394b08318801003e5c90d97296,
0x6cb20c1a6c8925be3854c62720a82f37294bc7d3f218b71903c000712f44c957e20a8c32a3d07ced729086,
0x7412c24cc929b8e618dcbde801884055648cc7b72f80704aad1e34936e27590ce8702d147604ba38c549f05f325e6,
0x1e3d2de38b81b8666c9e323278e176cb407fa5b414a2f309d0aaa3c47cf111b027,
0xf02d8c62c3403301891ba854a385d5a0b9645c75ea642029c160842000826475478c93197,
0x5a800e434c8844931355d3baccdbe4b4437ce9d79651957d820388d41400441080284b5aa8b140f7,
0x2fd1e6cf0730e87c4b921c069146516194a4ff323549ca3f2440957488ea437ced729387,
0x111ae960e998d008712421fccdd7970ff155a14506e74e5204340d5cd63d51888688c139084000082a4f74dd08a117,
0x677cb75c2cd2272ab3e17928451c5cd3d442f0300d9a01eb2f99af58d5906048c08b8000004230e03c5c74d940d8,
0x3e349627890b92b3a4fac9d510bfe7766c4dede3b71021092b03880008401221335aa9422078,
0xf518173135cd4aaf7faaf8946073c679b5d0da7798f3be35ac7a8242446813048100821321bc669c606038,
0xc8a7390a229d2940c525ff2297233f229523b8d6347aa28440e9c300210800341faa4658990138,
0x6692b54065c36dea3fa404d3dc7b472e1be992d423bb5cb0d05068,
0x178a68828d06d4bec93d016536b0f0d180bb1050f3d7c0bfa54dd9950a0049f2b040080421425c682b909a178,
0x67a6003c2ca6a31770c9170a4c6ac8d74e4455f521be66a4b09108,
0xa3b4d39b41a288116ef47ba6030df36828f572656e8882d10c614c802000021525bb5088c95258,
0x6dda08ccb6c60ada13d0ee24b330ca8dfa6b8fed64042088d2b000108c01527c264bc88e118,
0x3a406fa01988112201d4d42058a1baf8c4d05c6b253418d602100408080e192d4e78c95199,
0x430cc92d3545b2cac38e99ae8ddd0244a032358210000108f11f385290e9b2d9,
0x2f1d21a7e5938468015a961c7add1285103e95c0008020098f592f589cf0e139,
0x36689f4e1cc60897b50aa8ecfa2c44a81ad82b02e020004010a0b949d345c80c079,
0x193e3fb8939178ad6ad00151e48a82abc25d63516af224067e06021080001a119fb44e8480b059,
0x3ea9bf4a22872c43cd626989071ddd1821c70ef7612ca9a2084f2a6401080400a12d9305698c0d059,
0x239d17040b09c516e6e57813a4d3d1fa74b5e61108c42521c20000200a8dd8a6385068a079,
0x8e983b01f056078a221ab2635547ac9b1a434022c636021000010a9199ae529d21d299,
0x3ac4df8f922aa2a9d039d43589bd0134c43cd5c01000200a92debb4460487059,
0x6c1cd0ffd74d3275bb1709c8de35acaa10d307266823000010a93dd375038488079,
0x491702acd621b18e7f6ac843d9bf60b63ca02510a155820080200a93e3416c95210079,
0xfa9d6c8c4eca585b3cec508b023814c10000108467ee19aa4e74a9209a,
0x11511671d058dca3b9eeabb9084a02180eae100020004b9109e335288e951da,
0xfe872e45294e912a9d4c6f447b584c54a1a10c000401085084fda293e5c88609a,
0xac698544665626bc5dafbda41024510b08c100020085096c96ab3c64a9411a,
0xf8e001a472caa195d646598016ec08008001085484fddb64a8880c0ba,
0x33f503c165accab3bd51eb90643b203310a100000085496c53243e6450709a,
0xd66644c184e902b63674f794a505018b18c00840008549ef5d2d2a4c80c0da,
0x36f0b4a169b9f8d6b24208e122d6c4a810800100549f29ab2506878c0ba,
0x5dd33306f5a5c9945cc08760d3b500420000264784dda2a4c80c9507b,
0x14b05e952cdad94a6810d8191995080000042a477ced926406448807b,
0x6a02a9d39dbdb4351c01a0e62004010802a4f94e999d283450807b]

set_option maxRecDepth 4096 in
private def certRLRRLLR : BTree :=
  .shard [0x36685424a4b74827640946501731d20c01ee4752307061cb9d684354a22ec663712a70506b84ce497617424271636698ccb0d125,
0x8d8468da41b3a60a532e7e0154310e3e1e81b525fe536e7c0164308e3a1e68760c305cb2a50a9b6316b6a9d5a7bea2073ba7444a13e0c10810218c788f9e16116,
0x5ac619156a5249163258e89aac5e22d71bccc128ad99404b1cf8fce4e20bb5e8a8b91139cbed6075f2d4d4a3021788e0000a208546eb949b316,
0xd59999c7b40f8ff7948c79255016f6632629f560fc6b8d5def63743875c91050c2160040118021bc66a4a0e157,
0x4a70a3ebd75493b3d60cfe62394225cd221f1e124007aff99bd73b1280a04885660050109025c678a4e90197,
0x82ba306134a6023039261420a1584b5dc8129e22561d0dc12dcfe11ca6e6122425a160800302428426ec8a0e0b7,
0x119b9b0020ce902d0c74ba00af0000e54d562bab746c821c9ab5002000842a3d5a8cd16277,
0x8e8c1edf8ebd4859a15009ec13492b4a648b3057ce4eae6af95299cc43048cc85200010802a4b5a88f95097,
0x1f826da081a549056300a4e03e2680283504cccb73aa2588646a44040100400f9e32569cc95098,
0x30700d24a89e020852d3d1210a4060afc5ecd77571a2378f2161444c138000084811deb8647ce15198,
0xf27107539aa8d62cf9259811edfee7ca84fbab2b5d1ba99980850e10b0401000212e43d78d98af0d8,
0x45e4a926fb35fc6b58c852ed6321205ea44800008401323c27adda1d358,
0x8dde3286d7938fd6606fd75244cd29cf1adc4ee97440a045813006100401421bb5c98c07038,
0x22b91ff2238302116eea2ec13250704df58ee75145404686b002108201425b35ca5111078,
0x13bc9d8654b2bcde06f6958acc0e0151faf4e78c911c8,
0x82d288b2e539c14e6a2a218efaa2d5b3bd79767d71eab4d514010609ab044108001523bd7668b13118,
0x1f9ccaa4db083144cf448359053ad5a98332306af410d18d60ddcbd9ea908ca7b800000425527a94c74e181f8,
0x3cf89025661d68d4d29abf95c6bec13d7bb5e867ac111218f80b802408001527ca5674a90178,
0x5ae416578c4c35fead5506fc175ceb88188908cd58200840008cf17a94e68a87099,
0x488a2942b57a91494d9f2b19d7e00b0d287342821080000970603c6cad2a2319,
0x98f4dc0e1e02c554aa2eb916b8d9a541b08b210c60200002109919e31569c688059,
0x4ef8d191866c863a168028a498c3ba105fbb6cc0f13209,
0xf81a511acb07857ad691b33af66a524542220799c20080000a11e0b45c9cd161b9,
0x4c7f8bab03def2c734869217efdca12e13864bd19d2a9,
0x4a5d7ac5b40819210862e75e67588c0a10b589820004200a909baa4474a94079,
0x716ca0f5de641a439fb15c2845f5aa7acf943191410f415021100200a91e13d64bd3a4099,
0xf2d2be2d27a984d5d5e539a7a8c88b0447421c01000200a92e331547cc07039,
0x10bccea70a9f54236d6aa93e1375074d0d089,
0x7a22ea7f09861d34f7c84d44dead9779465fb29010848f1800084010a93e53d7494c13139,
0xaae503bed9620348aea74bb82d02d315950108020004b82f1522364858509a,
0x9b977d910acbf498c7a8643a1158b10100021004c8ed17a94e88e0e13a,
0x150a81c68e26af4cfb3e9411b221e94e10000008508edd829447ca8e11a,
0x73c15c5bf405c6a35399bc6eb5a2042a20342e10800000509719da1344880703a,
0x5cb12c65535edebdea0e28488295014c10800008548f05da94c90a9015a,
0x21a3bf8985fb69d7c5666d1e3022854740e00040100549715f335c98a0803a,
0x37a9108ad660e30141611377d8f579222050903eac00842000549f15f263a5068a07a,
0xb40d10f95cb1b5c859118a5840802008023c47cd172b5088e9527b,
0x4a92ae68ac69b8e91895a0c2c25200401004284b70cd7294c7460607b,
0x161e9d0a66272deb31a0ea120c133000200042a4f82f9b315694f1719b,
0x416818695ad1972948e688000100421425c682edb30426068b05c]

set_option maxRecDepth 4096 in
private def certRLRRLRL : BTree :=
  .shard [0x97d6b81a4e02905033f34d06e8b076f39cee5432e861dc30a18516e8fc3a08b1284711e3050cb039d2554308d9836968a941e2e5,
0x90f20817c81be8af34ac088bbad294be028428c5ca0663eed57848443cc3f04babc909139ef2e6b7ad5e0ca00c5910c100023014456a119e336,
0x13a9757c3789a09d830a136083e8bc071badc296940399a7966e10a7655313221ca08140d096f5db65a6,
0x134c05f308c44d92858f13ab85dac6f509aba96510c86d465c3b26ed668df6c1b3822089b086100a00841fb866b9019277,
0x168d46ca380884653807626ac2309bbb32e854208a5cc8990a148ddbd20d6a5d187df1762894a0946610460088244370a93a2097,
0x270574bca8e38adc2c1b43885c99b77b331a44ee3f53f7d1c751ca6b5e818288a88910020004283b64b53181f7,
0xb2c3a4531a90641a27848bb6d41268c66280d5cde0a56050c3819bf4b95ce66cd011062c22708502000284b8cd8c88057,
0x416c4973b1c21444cbe65ba8f47140ab34296a1be2eb825bcc02a477add696067,
0xa777cc842d12b28f584bbfdaf85688cf14860850691f8b9be0f3a6b9355114083506000010846a4f94c540b0d7,
0x694635c08875af6265dac4076c5970091b8a076e2deb0d7a210841685308200802119fb866b9395098,
0x1f208585f8cc6a446c8c985b5b93dfe6652d3a3080aaa58438401100012debc66a911f198,
0x31a5a2f3309a0a38ce90db140905a844332935534ce3217d45d1a5a9119643faa8c0100001323b0567c906038,
0x1619e063520ea3d20460626b3b5f95c50703f68de62ae879b956971888408d4b042010401420bf6ec981f058,
0xf5772534d9896c115a0bf7a398ad0096b679af6c796758d4a044314c430001088214253b6878a0f038,
0x37a264f0f61bf36548da17d97b90ecdb85486d9c29d675cf4ebbc0d82a2214c438c000800151db15c98c07098,
0x6d43a19e7a16e7aa3329985fb01503ee1d6cc62fdab2e2d6405008fd530421000115234366b539a1b8,
0xce89c4300270a3b944d2c0d79c1b40574c6ee3fc38496acfa60b443e84040108801525c26cb51a0218,
0x44ae6f038669a3df4c7b3699b492adb382b237acc247761d92ac7f55d612a8f4619247d42082000c23527c66cacf18098,
0xd4069f4684a6ad2059a4a28d98d17a2a567bfa088e91261520108020086f9e37649918d139,
0x355b83929ed3c8bf46e5abac6b3a3e6112218a621c000840009109eb85ea919d399,
0x23867597e496f65d889d48cb71509562674ae7ba0c1a45a06e220410800109909fb24e90e9a099,
0x1e3103a3e52ca85c8c7d9135ab59106ca23e0a820004010a0f9dad4464b94119,
0x71a813170855b06ec9b9413561eba3481a5112e3d820080200a11da2a36588900b9,
0xd3c024424b95602ae8206414c8ccef19ebdc111aa047855801084000a12df3b68b91192b9,
0x96384264787d32f71dea05af40730b572e71022a339a9821010010a8fdbb24874a0d179,
0x7d485f1b161c849208c3a8e6e026a2cf56726653281a296a020080012a91d39e3860689079,
0xf4528f1bb952a09d69cb2e01b9a21f75696152807e89c00004010a92e136628cd181b9,
0x3e5a2649da3b94414c643ad8c83b342c23a6f2ae2535a44cc8065c5022004200a93df37385868c079,
0x5c5a908d172d080c987d4235d5bb8b90a2108b8d5821000200a93e5325a84d13099,
0x1f36111266365044a9acbe3ce3aaecca0488158b02e300001004788f9e37446490807a,
0xfcd31d2da8cd15373e76a9990a234100cce008020004c84fdbb25ab119a1ba,
0x88baa816c89819abdeb742540a11f52c00842000508ced82a4c5499003a,
0x99afb084f3a7023c9dfa5ca65db21c04523cc80084000850970592f467870c0ba,
0x1424a3243c127ac5746452e11bca810800008548cfd5274874a9217a,
0x3f5062cd1d2dce3f722214085858c00802008549705b314a8901007a,
0x233cb2d195a07b2b5564c0447bd0800840008549f05d37406070a0ba,
0xe32e68fd11df53733b5c5a91905083a10e00800008549f2a2ae5680c9017a,
0xf78bcc46fd59557c21a218c3998500020080284784ed92d5898c9319b,
0xaa8f1ed2beb2cae044ec1b0b0cf5080000042a4b82edb294a90d0709b,
0x6945670d828a970a8ef45884000040109ebc6eb55223654a0b11c]

set_option maxRecDepth 4096 in
private def certRLRRLRR : BTree :=
  .shard [0x11d68d26089b95ba11f76a721f15aa7b264fc5e21c82407dd9a660691157973cd0b8cf5392d3ac5b005a04c9331942abe9a91d71f2c5,
0x26d4a26a1619547e1d5318e4eaaaa4a7cf3a940c6996712f97cb47c952504d86d3fbbd2780e2d94b54fa96017ac6a218820004c6678786096,
0x8261d4e29849a3f8ccedf967d42bea1b914a6e03779f013d47bf8901b41924c476eaada3e372767d1da39d190911d40c01006108d48eb941b1d6,
0x1540ab0441c5fd0eb179098a86111288f24445aa4a915c9254dadef24758558230587c850006000423b25ea0605057,
0xeb8e3497858d4ad8aee67a95f86c877a6cf71025d520201c5f338347f5d7347a9626a89082b117000a2004263e6ed149b177,
0x7953e2e394c5838a3fcce54a6e343439d5a645564b446eae561ea54c88222e16700800084284682dcc0e0f7,
0x98731b2610c6288801861a2f4796242b8e92bd07a0cb4a15074f5eb10e71b05ea3c3e81ea198918cab181000042a4266b5528097,
0x5f7235c1424773b91a24b8b10d94f370c24cef96f2c830848f7f21bb056fcf5fe0c7355d88c01180a6080070042a4b8cf541b197,
0x2028a29a90460304b1049408519c1bef0face8fe12a8e868158fc8400240042109e2f365c689098,
0xd901a40d38c3261f03b0ce80d60701a201d59e3392dcb16f9410224d530422080011e23e64bd628038,
0xc0521cc189b750fe28709d252840b95a3be2bc1e9568c5b9840931199304000806131fb3528898e198,
0x9e54eca6bd11871d158196a09107a59e8aacccbe9cda206a046f0b80010040141db6325c88c0d8,
0x40052fe4eb5581b5a20b14c14367759584f49722c8440e8c0001004214233d5e9c890058,
0x902aba1ed0d7b7621a14ee8994299a5ef469dc14bab7a2848284a43040208401425c17688c0e098,
0x70b9c31152bce0bf469450f0614f0a9ae0c835205433a40687887223f56beb5c789881016a830460180035213b6498e13198,
0x1832a655600759dfcd5833bad752e26cd6c01204720be8e3ce6c9d12d282241b030001182215253f76b8c8b0d8,
0xa639421f13b0c188f6a79a11e7a143f21b59a9527ba6acd20f0c8,
0x7b27832ed88c310f160870d8132c16da3c2bd676e654a84101550b040000421527ca8acd728338,
0x96cabc9665c58a921a255a62f586b283433420000042108ef1929427888f119,
0x88f8c5e63911a4fbad1929c1fbaa6ef9abd0a3080a6458210082009721e2f5498d940b9,
0x27915d2dde965cd5a0635fd837d68f591122a07c41820004410991df345678c96279,
0x2396b2394b0bd837e101101270c362ee92fb8e91aa9808b0462a020004600a10df335c9d111199,
0x5831231b5946b0d834ec2bd794cd59db0bb9e8114210be81820084008a129fbb5495117139,
0x511178f5e883b514d36639587efd8bb1108853541801084400a12e3365aad188059,
0x4e43df464e6116fa409d32ee998b1ea8830a0a5c1800084010a90dbb25aa1088059,
0xc7185dbc85334bc9e8ab1abcc58ee51044c07189821080000a92a3bb52a0e9a159,
0xf8d4430de975c41304fbd3816c32d9d9466faa8c06204cf5c01004001a93d91c2a5078b059,
0x27912a6458994d2cc40994a068592e970c5d8d14102f14e401004000a93e32d426090d179,
0x9a70a725ce555703968d330560d9988800840008417ef1bb24c64a9417a,
0x593c8213a95eb03edebaa24408c40a8c008420004b8cf18aa4c7468b11a,
0x3f426e0ac89eb82cad2c885c1886810002100507ced6ac446090d17a,
0x14b2e720fa3d01c3cc71323677af5b9c01428a17e0c008400185094edc32527898709a,
0x65417fc460f8ed477ebb58d890a4411852c10042000547aedb2d4480a8705a,
0x403d33f515a5ceef282ca6015f3120004000854950ddb14a8878c05a,
0x1c462ba0c04e15262994de94f7ad30031042e8c1000210054971a0b3526ca8e09a,
0x41f5d0e14c8b643c8444d1d69cfbd2a10c2805a88e00800008549f1a0af485ca0505a,
0x4c6a02f9f85c8e9551ba110040008025c882f17aa446ca9209b,
0xa22e7166626e368ce20848dab82208001080284b8d05db4548490709b,
0x13651caa5e370331ac4513a13c843004200002a4f8cf5ba6424480c07b,
0x735b8218231c2d9aa1d50842000001527ca82c571c2e3460607c]

private def certRLRRL : BTree := .node (.node certRLRRLLL certRLRRLLR) (.node certRLRRLRL certRLRRLRR)

set_option maxRecDepth 4096 in
private def certRLRRRLL : BTree :=
  .shard [0x6eb4dda51483b0a485e42e211c00c386b0d4090725626802806878116d0c11e0311e14b1d9e15cc8f9bf1dfe1b0ca79d428ed3db323ae524,
0xe3717bc805f76aca81520140dcc7f7d64cb62a82354deabd9a963a780bb9cf9733dccabd602104354c0084a000c170c95a7416,
0x113916b9b45120d1e40bb5000a6633181c5844f2cc7581476a530ef72af95c90ca2872df35b0be13007175086ed71a0e6,
0x34b1b08d686e08448da618b35931cce543babb50e3ae7c316b630d0ade5e376499195067,
0x1f5d07046261ebb52022e0b44d119d41cf923a62c1ccebb8459d840489a54610001084243e66b0f99257,
0x10883d0b429e729ec54202d9f045f61d19cb18fd2b5585bf0d1ac5bd03ea97c23457ab0d61d5bbde88a8089c860004118c282f549d118097,
0x288ddd90a59133f483fc7ac7d636382710fa0bda789b8a9d36db4e33d655ae0c4681262bd1718020000284b7ce11921b7,
0x6e4108606f7671793514b007d847ab4d3531951ce0cf5a0a7927aa3c463c0fe015d1475e9ebc0a2509517180410082a467edd018257,
0xc03192326cb68cdc37f42a2620fb656aa071ebea6487416e60da6e70a14d612f329717cd07ebc75862088ca86000230886a4f8488c13097,
0x80099514f63492ac01682a00bb3d0a30b9785756f0522246e2b00010042111fae4874d170b8,
0x49888102826d6a4897fbba9b1e2da310143f18f569c8ee1aa841285503002100821221bd78b919a1f8,
0x129ec7a951a1804660bc6174cd18e70f93d040143bdddf859d2e406228685300200844132333549cc88078,
0x4219da493a8aea9f884c9f753e49fd57ed4675884fca6d41fbb64c14a1108,
0x243bd6b82a20b6b40c598a4a89e8801c920040021ce9872000d1d3fd6e8f4e932221484153880100c41423be76e170f198,
0xfd907f201cee089846116899f6ae709b2b382e53c2d78eb1988440cfab04000882151ba94878a0e178,
0x3030c26786ecb3c6bacc8e5ec08311d45e4f56f726a43d98489814e3380a008001523373a60585098,
0x30189b848775ac36c6cc1855ae27907cccb5487ab3c6cd525be6cbd29e368,
0x3acc84ccef9604b7928cac19873e29ac6e9bc7416b14042ae82b840018001527c55698990058,
0xd2bb113421e585eac181cceb3ba25c16450657ae02008400084f5e375a88a8b119,
0x4d0267455f3a44794652948a2739c0108000090fde2e5274d17299,
0xccc4c50cbc7ef2371720706c7f4b10bb18996194304602008020098fdbb45499019239,
0x19f83bac511ae0e46630e767172354f5673d6079ccefa885012a509c02084000a0edc2e447470c0f9,
0x212203c1504524fc11b58576eec70aca108117435801080010a11a0bf6ec519e099,
0x169cbc1462a5255cca521f60dad3ce9dacd1a6a026a021a1821000200a12ddb8446488e199,
0x1bfed502402a9543539702b95f1c5e5da5065c1b29162e22000080210a8f9da93c5ca09079,
0x1b36bd92eba325d22b9abce6a6208a06641821000200a91a0ae569d2100b9,
0x1a04db35cda6c345a5ae46b5c8304a22b22020000210a92e0b25e90f0d099,
0x81119ac9cebfe8f43291a0c6ceebec70a40427531801080010a93deba5e94910139,
0xeb911a0b3282d74c6977c086d89c26b99c79d131b54042454c1c00084100a93e4c674dc7090f9,
0x69534341deabd1d63fce108d50a0740e00002100477cc94a83a5490f19a,
0x9f0435045d174d1b845aadec64821b97408108001004c82f9bac4878d960ba,
0x1bd03a298899cdb0c070be3736a1eb5a2222429c62e000821005086f9dae585860703a,
0x213a8596b389dde000beee6ccb3284d4305ac4e000001085096f5b345668a9415a,
0x7b0c39c80665f62b364b865c6481c3c810002008548b09ba6406cc110da,
0x7799d62b0f672d7a2a4c2804728c100021005496f97a6424480a0fa,
0xec079738e0544d65adcfe5607212190650800040108549f0592f4c5c60505a,
0xc50cc4a540ed2e823d6a2c32885dd5010002100549f29eb15c4c80c0da,
0x1aec46ac80ce296a1764c8ccc843e0d50000008428437cedb345a88c950fb,
0x5682eebf18ce01356581ac223080000802a4a86eda9d346050509b,
0x14085a37be38d0ce91509c7501153000000842a4f9505aab4278e0c0db]

set_option maxRecDepth 4096 in
private def certRLRRRLR : BTree :=
  .shard [0xa01d36635a5a5a8ad09680100386cd6b434b115812c51234d93d0d847280ad844113e519007a1849d8a84c70a0e5,
0x508a5cd043ccfac79895bc86a9e31534a295a6ebf454c8503a08d97cd10f06026b131dc886c1186026,
0x45807bee5e377cc5c8650670874ce0368cb43f18a8c39642e32a0799dd6de97b1df337a5cd426caf040a1102c1400a10054849ca0d136,
0x1311974b77dc0f09a904c1ba3e685743697f50f68eb37a852108942608001180223e78cd396037,
0xc544a1b131a8817e420313daa136f83022cc91939d6961ae08eed1db9988a088ca8700c20000263754990a0177,
0xa4e50f1dd0e8986056f2ccb408b5afdd0b03468bd2f8f09b09701df7d4475e8d0b0a44156770040180828437ced49e2d7,
0x1b8c5986b859dc8de5449b389ea621044c453b50079d1c4e15b0868065a4b9f631b13a8c081979700003080aa3f5e78c90197,
0x3b045b86ea0bc15f1c9035b7478af18be2751e23844bb57cb1a3842091ca57008210002a4b7cb9409077,
0x1b30df8da07fc40a00104bc2888f6c7545ab0e7888b619a95018182638507028,
0x54fbe620186ae89881341fcee93483568d6b3a0d8b6afa81420cd438009000211e0c070c92121b8,
0x7865610bc022997b2e7613c961104dbe55635a2276e85dcb95c3cce845026533300011848131bb0487cc960f8,
0x265945d3b813185c4cf94621ad6de389ea269637aa089056a4300210002141bb2527cd18238,
0x8ceb5230f16952103401a09ce2598f8771dc247acde5758ceae4088445063008008421422bb7098687098,
0x3ce163870a389955dc170f85372a690f114e2b10bec1d2f9e3631589be39475d40a80e8530c6000403425bb68a8b10078,
0x730799999a2362f70854194eace798434ccb4ac59b4acd99328221ac44000508401520bb6c5480c0f8,
0x772d52741086d4d0fee1942fe0f6e0b11b540ed09f523c25474e0c068,
0x2a954bcdcd4b94a15d362221688946b25d5a8f22c1281c9c002000421527b25ea4909118,
0xb485a02fc178870438456aad2846fd1b87200e2e5800110021527ca74dd409118,
0x1d9cfa60770a18cd7419af34ad029d06b424200002008d05fb84e70a92179,
0x4df5c7ee837edbb3c5878575633592bcc16810ba3a0050002109719ebc62acf91099,
0x12f9f4c1a82cf3ea8cb4433eb5e4ee609424435e9820004010991d6a7446490c079,
0x4611d53fe450a3c935ec59d9593b8d6e5d01508084d5820080010a109fbb64c1497139,
0x3f0b1217aef8c7259cf9b26dfca11e13864bd39d2a9,
0x5068dd5a90b038a33de827737a6ae88a10414b531c20000200a12e2ad5898f8d159,
0x4061ae446d5e19b31a84ea237825c8965b15c2ade85eb2928210795820044010a909ebb5aa9321079,
0xf223a3270a481815a1ac6b16ea7acbb170105440551c01004000a92a0bb649498c0b9,
0x1ff45428ff382c192cac0af8bcd2cf53f9dc1a2edc621042a039c21000004a92e33d6290f11099,
0x16ca7a276b600a6501522a91f2159a833b5e96224143ea1800080210a93e13d6e992150f9,
0x966a221bb3efd8e0d793712ea0dd014f9656c790918ac825ea5021080020a93e54564bd01a319,
0x8ac44bc4f09fa557958ac2bc346640718e8108001004b88f9e2d4c6c68b11a,
0x1e6b1b74ec37e0285630f3b26b99b1144040acc008420004c8f09eb24e74d1519a,
0x4369cb09f30d1c6d538b5ce64a864835898c0a10800000508f05c32345490f19a,
0x4bc7478be8ed429acc59ed58508b085e64c0004200850971a0ae3e64c0709a,
0x8aa4a52b61c829d9abd2bcc108531220e8e100020005494ed8a83a5c68c0da,
0x11370f9cb40768cf746db395ae5f30630e039c0a00802010549719da1344880c07a,
0x237083e432c0d4b5c65466b560b07617017bb0800800108549f19b335284d1019a,
0x982cac42e621186b4ca9989ad0b10800100025c47cf1b2f5294d9813b,
0x43817eccc9a61d313956e51584a0c13200020084284b82f9db662b12a229b,
0x1b6037e2a4373b89cd0b100d41ab2080210002a4f84f5d2d565458609b,
0x775a3ea344c94dc4662a0802000021527c27ae96ab2a4c80c0dc]

set_option maxRecDepth 4096 in
private def certRLRRRRL : BTree :=
  .shard [0x29028815c08320c41a41a240482a8374a456a2b110bcc758ffd09a92c2e2d5b01b38e81fe214925e5caab7837b2a95c02ca43513a192fbd6657702f4e10467a584608522086f9a28095,
0x9617e02b24e910e399c1e90d7c18353434d9fbb1909719bbe6321776ac012c6eafe884b41cf5a6713978cfdb9aa4802394e20880008c754a0d8a116,
0x35884c4278e70c601acc26613e739630c1a20dc0602d80cc01110a84f4544e78c911c6,
0x241f28313f26b06264526fd1b023685a6233c3d92805402ac92e267d2af72ee82bc0846294164844000420c0788cf16297,
0x4990b69f121e65842f42d40d3aa5425e1395f388e00fb803e5bd78b95a63a7,
0x3a2d19936b9ad4704c930c60950f2cef40370d18ac5b9316f039cbda83f66a511f047,
0x22ce3917c14b1259ed8230a2bc216ccd7366cb1189eb703d781657c40ae6ac62ac6568819ea6300210802a335c9ce181b7,
0xa931a3ac65b121cf13b14bc4f92df3d20915ef24aa4577ba3ba39795ab4508080b96104010802a4a76a0a93057,
0x230822a8d408189784bd1128890da46d2f19aa4e78c0d128,
0x9052ce61cec8c84ab52c65a4290b58c627ad7dea61440815ea38420000011dc2d549cb0c0b8,
0x23c3098f04ec38aa107e62ef0a3db98ccaef576373615210a04e9438022004012e23d78b9196078,
0xaed57800cd4be8006b780d54c27fe6b904202fabd81674ae0895444bcb002110021323be7848488078,
0x36360e42157228b6401289608b18d3ba075387680846ac2b8001080014213d766088e078,
0x31c3f0ef50923fd835708272ca8ee99753455865904606a8400000214254376d5908038,
0x25b6801894c30d8817cb859338be4380965e3c7d59ab442b026311de1aa4000800151ebb6ca0a8c058,
0x45b5d84d418e60629d571ba6ac068e36a62a33cc616380ff1b4a94c2b9a90ca05f46c906008001523b73660909098,
0x54898092788c522b5322aca867e6f8a65cd2122a44c13800300021525c65a99198098,
0x2a8846d35568007326d90fa39ac4f5a6699a76321200ea44802008001527c682a8e130b8,
0x12656d4a4d4a9106560f43f00cd607f16f7b8170046254c5982308000088f9c335c88e111f9,
0x14f213d81d01b14f49840fc10951718d5ef3584d48047415c0000401096f1b2f426c890059,
0x104d98c87cd044c765dccd4c3d71825ed5f5f581580847455800184200990df32569cf15119,
0x66d67c1da4bf136d4c61db4fcbe96ceb467a348190aa3211880004210a1059b04464a93119,
0xd3151b84e4562715c0c57e1bf9072bf9bbb4a1108983435880084010a11deae587cc111f9,
0x40f16dae3209b8c2d172ecef99d811211434a1820004010a12e0bb6c6480a0f9,
0x7fc8db20a24802fa380c096049cd7472ea404422f1ae000084010a905db64a40606079,
0x4ea19007c04b661f3801ad747d66c541132c20ca1c20000010a91df3b6cb52151f9,
0x19849e642e2f211e2f411b198855110baedfbeb0a68424440651809004010a92e13d6cc521d359,
0x5f96582765090fe0bbab7b873590840a47409820000210a93e0ba565480b059,
0x38584b30e00f3af408a27236250be865daadaf40ef6270176320b81020004201a93e53a6e84c0b0d9,
0x12c612dbea84c8f4ce58eed5829404a06a0c108000084884fdc325ea53a135a,
0x11399112d155dec4aa41b476e2132c22ae32000020084c8cf56aa4e84f0709a,
0x4506a5965436e3b213b93d74f5c20a80a0758c10840000508d05bb0548cc9521a,
0xcac9a20868072f4d606fcc990a52a90a90e00002100509709eb8568cd0909a,
0x7399d056534baf39a6b5941044183ccc10002100548d0dbaa3a6ca9209a,
0x3053ca064dbc6aa6349f6b0d7985510a112a2c008428005497098a63a7068c0da,
0x2720f4a452734e2cc6b7372a3018823710c10840000549f09d356674c0609a,
0x2720e68949770c71aa57108c2598200401004213f78cd6a7345880c0bb,
0x1daea94bce4d4586ecc06d119ce0500021000284a8afddb0346098a03b,
0x24f20604e9d4ec8b91d0146a81e63080000042a4b8cf5b2d4a78d9417b,
0x583054617189c2ea8cb3900420004014213b6cd16992a5078b0dc]

set_option maxRecDepth 4096 in
private def certRLRRRRR : BTree :=
  .shard [0x898c4245289f95929f01b9523b4c2b3cd370d1e5438f65364cb93eab67a3fa99d681a9c8788c3395103020d4086840027f53a73560fddda91570823d61001104a21a93df14175,
0x1b0e3a45088de96cce130c7078c0eee3074b880097e36e36e0c8c1c51b30299828b06c1c24e38583cd7e3908b066deccd6321057a70230423004c8ef1b96096,
0x273b07f5da87140006cc1634c8e248dad8a48a15eca7977c53a1d56023f7b61f0899b8d7c625dd6ada05023d4e01802200d49e6070a076,
0x179266b2123e7cce0ba2c0951083c1860c3e1899c10eec13a0e3a16373e8cfa723d67c8d210f1060882400423c078bd11d1f7,
0x10a449eb6607c304061a98c07f9ff439f17b7eb446d3b6ad6373189484f57bcc9dd418812228857008810802643589d212037,
0x3a700e46c891a4b592cb2a688410dcf1f32f05aa8fc0badc2631486372f1fabf147ad02244156060046008228477cbd112037,
0x34d25aad2a96590c0e310056d63fedb449596209aa0a0cedf3571401db2624fc373de9d5f8801119a8608c020046a4354a0507097,
0x12ec5ef71b24a59f70476dcbc19bf0d798b8b841a88bea543325ea4f64bd49d047,
0x15158b6a6a92324de2f0aaf0f1542bc168e577109110fd0b0020004210dc324e90e951d8,
0x1d40ec2f417a8a8e54a68eaf317942321178c90faceb1fd2b19052908ca83000108c0121e335c88f91098,
0x99b2135a8a2ed3ba3030788882401982ace56b1ea5d59910a100f93002008c013213764991a01b8,
0x408c18801a4e6b96525e8be52cb58677466bba14a2204a4300010802141f374c74a940f8,
0x95f95d56e8cf056ac06001e3fa2e8c349f614234376b4c87048,
0x41e1b9b9785b86c70b83e05ceab5c8a7bd22c07879d45ed298910275a3060008021425c56cb55a53d8,
0x5157481b345605fd69d1011482682340bdeaf9e128460a54d4b0c2000401521aa4e88a94118,
0x25783f471cae1139ed5430b3359c3ccd453d403dc12e6a667bb7088840e353000101421525af4c8cc0d138,
0x1013e03176638c019a0037503afd17f846b239ab3d5b1527be6cbd29e1e8,
0x199980126d28d00466e46336bc00d806a5d99416c336ada05163e0a4001800107ce15a7484868b099,
0x474a44035260e4b60af28e8118989df93686e6eb3d4ba418028b2318030802008f01e325e84d0f199,
0x193f3a58768d0813659f8f284612b88be6e7346f50a811146e8182108800098cd7274068b09079,
0x1f0465f11ac690fe6a678428e95439eb4e85be8e7b160412b405800184010991e134569d016239,
0x2ec8d68491060ab1cead24582c877d4b38b4bdb48986424702e021004000a119a27426868b099,
0x4164610088447e623ab1ce9aa8d11510f316401080000a12a2bf76b5625159,
0xfda7e281897f4be503645333a316fd735ab16a020a82541821000200a12e33d76e18aa099,
0x3af221cc9a09f08d291ab4f4f746b16500a830685c21000000a90df3764a109e239,
0x26a814c59b128415a980b593b7adeb02150832615c20000010a92db28426c88c059,
0x1ca6cde4b22f0df3739a101c0e517353f4b9561a60a22fc2420080000a93db314474e18279,
0xfb65371d7ce5d1713da83351af87ae8f4b4a11047cc1801084000a93e33a6aacb94139,
0x11017d0390313230822b0a131a08ca6eccbcd4102b350400806100437cf1bae446ca0803a,
0x244ef6c7ad0b2e62cab5de9adeb07090c420cc8008001084b8d11ebc5a7cd1525a,
0x11c67b90451fd916cd52dd980a6046647d0e108000005082fda2e4e88c8b09a,
0x3a54978d5d2a79faf02889111a02e0004200050950ddb55878c8c0fa,
0x7618f6ce495189c5eb733da98142111a90c000021085482ed726325078b0da,
0x1a70de8c5436ad4bae78b6ac0882a40750e108000005495161bb547888709a,
0xc522822a4b38dc62a5c84999d39a2b41338b1010802000549ee94a1386090f0da,
0xb630c4ce3217cd6cf457a63d8410e980d8810042000549f2633a527458805a,
0x5ab3eab21ae4558cd81e66031840040008426437af192b4e74d1209b,
0x160b000509cca86dd60d1a602ce83000000842a457cedb294a8901711b,
0x104824359cb1fa915c41c6145a02004200042a4f9309d2d485880507b]

private def certRLRRR : BTree := .node (.node certRLRRRLL certRLRRRLR) (.node certRLRRRRL certRLRRRRR)

private def certRLRR : BTree := .node certRLRRL certRLRRR

private def certRLR : BTree := .node certRLRL certRLRR

private def certRL : BTree := .node certRLL certRLR

set_option maxRecDepth 4096 in
private def certRRLLLLL : BTree :=
  .shard [0x1b00d806c03611b08d8434b1a58d2c5a62d3169800c0060033669b34d9a3541aa0d505b82dc16e003001800c3681b40da03561ab0d585bc2de16f003801c00e1a88d446a22d916c8b6401200900481804802401200cc1ce0e7073814a20d10688344c782,
0x28d8da06e886328ccd9a6e586181680e506899c28c8d986e4861016c0e706999c81780ed06c99e182638507026,
0x6146831409601b9188db26964b0a0710e9145908d1fb0bc9ba26e8e04041836b4940bf797aa68cc3eb672d84605350cb080430050765070a116,
0x2c1a0fc8a239538012706fc4da4b1253512aaf263043260ac86607fae08fd2cad010549ed941d2a6,
0x421400a345a5700d0205133d01289c10bd3f482d8fc46c0a9ee16356c519cc919019990880008023c268bd4090d7,
0x2a3d3a0b0e72c94be11acfd85e35705210db7d8b3a4516ad91908684fc6e76b8bea34701052ea060882004426437cc939e2b7,
0x9c82489776d249bd49a1e1a96e1312fd162ee055f8233c579287621a7859331d0beacd9330f4a8140a9a9618060088284784dd8100d7,
0x25e073983b05b5824652940aa6d17e1593c9852619e439184993fcad39aaaf4d59811050d08601c010042a436e98e150f7,
0xd49cf6d8315872031396180b987eae7042a9e5ef021d5080905462faf59c1cf4e428818757104240002a4f6e78e0c037,
0x49589c48aa0efb3a24c25ad4a337dd09281a72acc00e77565d4258f210628a1330400044210df385a9cf161b8,
0x12ab1a34ac46941e11923f2340631e7e167fa910f59763474bba982240cf4304600800121f3c2640507038,
0x106d7bed0173322742c0ab44c59cf9a3c469448c15294f46e2a767402854669430c01000213213f548d008038,
0x3484ef4ace376ce859e165143ec683a3a78196f41f385c9cc91088,
0x3971df8ff0997955cb8477ef484fdca84f7957b50eace40602558138c0008001423b75ca4d0c078,
0x12d850c45f3708dc6dcb3199975962235ce321848e4c4042000021425c662ad308038,
0x1e3239362a0ce42fa1976a60d08f0afb24bf9e4a876bd23dc3b90451809993040108003521b76484607058,
0x110e288e9e03dca2196eeaa75828ee65fd1d97405028622b000008421525b25ea4e9a198,
0x2e902d987e5647799b8c7b0f45828494c7a687667b272989020f5a3000128021527c164a50a0278,
0x93a7f83954e871d464ca9ee583f2244ba6b6669a0d1045ee2010840007ecd6aa5088c95279,
0x33c8124186882183222257ab77a936a22281046298200840008f0603864a5092079,
0x9d8604a82a1b1933edf337c7839b5a518880a88982008400098dd729446c709099,
0x86d1a006f28782683c8d395e6b0d6566284047115801000210991e13c447ca8f039,
0x93cc6f4346cb04d63e3ea8c4ca62f5750311a3721820000210a119dac4c6488b059,
0x780902939c83524a94b91b5e7a5cc2b0a05407cc1821000010a12a3bb6874a86079,
0x2629964ec67b210d401a5776f246352c849a23222401004000a12e34168a93213f9,
0x3b32a9359de5e8e780a1e550bb878c0ebd4c82a2be31821000010a915f375298e9b219,
0x2b19774cdf1df33839d2bd306e6d5d46a08c05405820004200a92db33427cc0d0d9,
0x988b218bb0eff81f83ca95da9bbbac644091044f9c01080000a93dd2d569098e0b9,
0x13a66d33f29320e34525986d78823a555be6bc8e5043061f9022004200a93e33d74a078b099,
0x133b0af9c78c96d49d57a66e83502842750e00002100447ce172b4e70b0d13a,
0x355b271e7266e2bd9c15c29434a17a0c008020084b90f5e2d568890b09a,
0x108110217c84ad833dd7360ea154214311ae100001005084dd926426088709a,
0x203563d1891adaa36b44020e5000042100509515db55c74d1311a,
0x1169168c6588c45a8f47bd7aa0414a1034ac008020085482fddb63c5c68c0da,
0x100c6cd64c99d0308156979a121080000054951ddb25a64c0f05a,
0x21133732603b453b61d95e775cc230108a8728e00840000549ee99a95074b0f19a,
0x6c9232028ad89978d56895d490d88c89b96a10140000549f297a93a70a8c0fa,
0x3aa1eae7e2a8e2bd34dd184d8884d03300400080264686cd827486890d13b,
0x47a56a43d9baa4a51102dc46004210002a466eb94a64674e1807b,
0xc4c61874d38dd953020db9101a23000000842a4f94c55a2283458805b]

set_option maxRecDepth 4096 in
private def certRRLLLLR : BTree :=
  .shard [0xfee968bfa25ae2e001805ac2eb1983404c226624d940cb75e178b7880012209be81f6e8c2c96fd006247470006102190f99ae525,
0x104c6be4129af4cba4f52329d4014a2641c14c7636b04d1708e0e6391b4825cb7f1852aaebf8899a9e3778300626e23611008008477860505076,
0x4400ad97ee4f520c69d0d857ea29858bba6231c8722fc9a75b2300067f55e6ccc533a6bb304103c62e00882080545c68b89076,
0x2720a7e78a09abda9d390f80c70b41bacf09668ea5c7aa62cd738892101a2604420080213d5e90e971d7,
0x5e1842887c62b3204b6066939d5c5a7e13e2a511b92d0d797e164aebda02c948218b980400004a5c178d908d077,
0x3e88664fde17202d9876b38632ac38bfc12e98c109cded3001f59aeb2b9bf66019ae2c8ca889486000a2084283f76b9498097,
0xac609b38fa6dcd8703cafbd8ea0c85c82ecc5a24c731a2a25833d1af31a4264218b9000200142a3b505898d137,
0x28a99fed773f5c93a22d1fd00d46141e5136967637caf5946533488609e83908000004aa4a7eeda9c137,
0xdf36c39aece342f1407c2322fc8b6872a6604a6cfd2ef18cd57a9461015c83002101c00f5c334e80908078,
0x3f70f2241183a9dc46e3e4c12cde97eb8e94cbb09ebb33aa240839d6840420100211de2b3458989098,
0x8cf273e3aaa68847bb0d6c60d2949d5310eccebab4481847c438000004212e2bc6ca510b118,
0xf4b35c0550f492308fb59f44edff8bef93d05103bb323c25ea4789088,
0x7aceb45cf285808cb859350ba395ce194679babb368d280808cc2b0460004014213f76e0e96118,
0x3062352ca57aa9d6910213b4d88a2ca0104f668451df9a55be065ae10da285284880108001425ab4c8ca90058,
0x3cdc29c1aa36ea13017aa627f894f12a0b36648131a969f5967cd8e990040c07304001840151f3b5298e0c0f8,
0x2c4508287f3ce2a4e75f2a96a6a4e62a0e0d7ec1751292ae34c6f7d9b142ccd832a28550b082100443523b7649880c058,
0x20043e4614a84cda06cb551a18511cc33b58d0dce4210452b0b002018021525c66ca0f8c0b8,
0x37c667c734880129d63d1858cd9be11fa24951620f02d37159d9c75429080fb0b040008501527c97490c920d8,
0x3aa602869b7619ae5a994b2fba60c844868dc200100420088fde373a58585059,
0x34e0a393bd7e88c076011acf18f0396f9e2e4c7cc91209,
0xeba98f3a3a28df5aa179d3c28e0645591d4fcc58d900698be81c000800149915f375c98c91099,
0x2d58514610f1240028fe0b666ebcb4a8046123ac5801084000a105db260a4d17119,
0x6d43504d0ed5318e0a65ff9c779315652e92865920eb1080080210a11deb86484d91199,
0xc2dd27a91a91ae0249a32c731d7cab581a21a2310a400004200a12e1325284c11179,
0x11f8e011a2c3108d35384ae2ad058867b56401000010a905fbb3c70b0d179,
0x33b0f04da029827223d94c55533ac814c60735021000010a91e0bb6464c131d9,
0x354993956717e4c7915a0d7bd63f718426804694e020000210a92e2b65ea511c239,
0x8df0e10a3230a63e4c63a90ac5ac35adf47afd18414a8923405821088000a93e0be64acf18279,
0xa52fb35159fa8946a426a00dadd4f3fad58c62228880899800080210a93e53d5e7888c0d9,
0x5a4abf108e8deb08f14a53488c3c1cc8100420004b7af172b3e68b1109a,
0x6f12c3006405d4c873d15ce0acaa1119070000401084c8cfdbb1608c70803a,
0xba89a081d8f6363b9b133ab230a840a560c00802100508d0dbae5874d141ba,
0x3e86eb4899cb161294d9fcad8c30603de0810000108509715f365e8cc9823a,
0xbf8385c6625de8bfaceb45710c4a097660a00002100548eedb2d4a80d1321a,
0x476528c6a6090f58b21728fd04b8c8a670a00042000549709db25280a8807a,
0x11d72f9971e408314e099dba6a4344a1d57000842000549f09eba62ad29c2da,
0x44d90c86b3445c79d742831234d0ce5208401000234380f16a73c64a941db,
0xdb636542ea85d5644390b8c87a1500420000284a8ef5dae346088f09b,
0x160ee0f949f16268d7070389a6322004200042a4f7ab5528445490f11b,
0x3986b70f044516cd711f508400004014254376d591d346078509c]

set_option maxRecDepth 4096 in
private def certRRLLLRL : BTree :=
  .shard [0x27653bea092f8971cb820c904f82653b09de50417c0b8c5c006402781306ee16a26f80086e817126e00246d019826800c013002001600bd513a22a4,
0x2a9155047ad20239342ce1513d237b434e1113f4650a461425318359a72e85535cec8fb20a1d07000840089427af0b89076,
0x24528ac6feea967f14aa744a490b597ea64b333310934d6268274ef31d212e8b623b442d1ec49f6aec78c4aa04112fcc108120115094f5db0116,
0x8de8c29bced2c1bc289d9beb0540498048d4cc083b8996ad4ae657320a808bcc6080110801ebc6ea9315177,
0x19e27b030c13207ca1656fea755512e0f81e989c246a99759bd1e44266c0689067,
0x3731ec82683b863cc28992c6c32d526e11a0203459e8cb82ab9cd7385100ad5061800008428335aa8f96297,
0x3a408f2bea1b64d951d7211450cbf58cef5d899174965920d2dfabba84b84a8d8d087,
0x24ccd9c565967c014ee06f6148885e648107c40a1966e249a19faa4686ed50c027,
0x24647e2cad4ee8d51ad08068ef1381d709fc3ed98d5eb63654ef3556a4f84f5b911c7,
0xd1265d1c18da47566851af99787106291ce998da40000ac753e5150a1af1118a73d0a88011800311fbc6ec9323318,
0x8c2321a228c488a0ae2c42e78443b1b5b461d134bcb7a94084a550b0028004212de2d549868a118,
0x22723dd8b28293148948acc136860d33272bfabb14040288eb38400004013233f5a9d215258,
0xbf17fe379d60132894498f071c5357a9548445583000100421420b75c8cb05098,
0x7c40fd88b48093328151b6dfa64246dbc29cbeabca6cca8ec408a089ab844000401423c268ad115278,
0x28515387480c3cbd573abf916e84d4ceeaebc2110129636384010000151bb23a68a90178,
0x3003d880c5e603bb34559a9594f15ceb80860f05a0401004015233d62b9398078,
0x1f801522feb32137c2ff0d91d257a6ad64b3a1b1d4758eb8b5671404440d63801000421525c176d98a50d8,
0x43d1b024c0e2b1693e42d094467c249b1f403931956faa15b40c0cee8d042208001527c574bd016118,
0x26b2008f1e7530128f9dc0b585dd1bc053084b235c0100001086e19ad549d1200b9,
0x7bd71247192b51fe0ee010e35e6154ba5c8b28322e220000042109105f3c4e88a87099,
0x5e21a875510696a9a0595356b577465006223581c000040109905fb45e9d119259,
0xd086253a74af417449d05a20fc2020000210a0f5bb23a60707099,
0x4b2c6c6c91991a5a01cee9ab3466a140153c55c21000000a11a1b75c6c689099,
0xc7a1348d14c84b7302e75b2e15cb2ec55b9c8d005065606021080000a12debb4c84c06079,
0x121664b213e23406730ec850d1233ef059db23d0a15106c29800084240a8fd92f529ce9c319,
0x47532f86de0576bb224d99aa77569e301408905c9c21000000a91a0bf6ea0c95059,
0x85b2265d224b8534bd9d57f3ca5761d6140840899800084200a92e0be5c9909f219,
0x8a9442aecc926ce92e216cbb174633aeed4370e8a028d0b285801024200a93df2e4c90c94139,
0x97d107b2a5a3c5fe93841740592f26cd2bb9cc1a25009662001088200a93e52a5084f17079,
0x63b6702fc63d19a7d550e95034870660d88100401004782e1929426890f09a,
0x13d8ca432ca84358d6b88930aca5487da30108000084c84c97a94e5470709a,
0x101e9403f3532a65ddd6f05a28445491b84c10800008508af9db86498e9711a,
0x31a08c47e910cd5e2b5062776acacea84232007eae000801085096f9b315eb111b19a,
0x7ed88355e0c2217caab346c4a097742800802008548cdd7213e7070c03a,
0x5a1da6f88667ce055126cf4ec998456b952237443310a00040100d496f9b2b4454a0b11a,
0x5814787dc2a0ef884bd49f05b314a90f1728a,
0x7a5762a1f1200c174dce6d60e8c408516ac00042008549f2a0af4278c0d09a,
0x2a3813ef238b5c9766ee2321d821a0b408020080284686dd7264674a9019b,
0x26aa4f1a264e2cb5a458cc0c1dd95080200002a4b76b94a64280c0607b,
0x6fc8a945ddf4a718e041a15a1ac2080000842a4f95157a24064c111fb]

set_option maxRecDepth 4096 in
private def certRRLLLRR : BTree :=
  .shard [0x1305c620490552669085f28f988b60992e39020828932484af907ce45a86f1aea75097c87946904b8582a89cf0d085,
0x101894ac1be136d083eba150e153543812a3c616fd57dc076540af3a74ee118afc99f5663520432ab3000a031004b7af19111d6,
0xec859f879564e1fd69140b4ae053470a9af241a6f89129b51d206fe75d32fc12eef433548a22877210500023005486b8c97096,
0xc5aa32b0b201791c400f4d4a8b5a002e136e1e25e16d3586a4aaf153d64c6605161ac0b90006100022bc6e98c0b0d7,
0x12ce2b7c369bdc15e44dc238230e1d58f9a254121f2409dcd39955a5735608211c2160812000426376478c95117,
0x1158700b31dd3c2c513c063ddd0ead3bea2b222e0a62653ea6b146f4075641415b88710001004284662c15a73d7,
0x426a20d1da1221c28119353312bdc00c721b81da86a09c4958df98f439b9aea6a8120c8585808001080aa41667cb0c0b7,
0x32e19a50747c3193952b2df7938cac81894c11d0de98cee5f41bac6156bd198abd3808806f6004010442a4b84cd6aa337,
0x11a019b4a3a4211166ebb8e98e70bc6c1cd383dc68d6addb3184a08546300210048101e2d4e88c0d078,
0x7ee6389c84ea3e2c2509ed0ddc773aa54bcc21009799f828420000011e13c5474c05078,
0x8a6406c426e407e1ab4195300e1c2672568e594b982e8845e0a80200002131e376464a92178,
0x7f495811d0940cdc064566882646f1171108544f735715fb8d5888a246a138c000800141c325e9cd150f8,
0x12b71763f1c598e1133115a86b57d85af03b3fd7d406a9cdad6e188a00cf8b0c0000421423345c9d0940f8,
0x91f2ef9cad02f622cc180f23ed31eb0186a13435bc99b15cdcabebd9ab03ba28412871a3012008023425be64c0a92218,
0x2bf1b3a8ee0f79c26714a3767cb89ddac5666c850a04518b042008001520bf6e990a0058,
0xe4d646ac73ffb7f22a01367098b2a4ca68f5629f1a5c354f4164d58651283a8c808000421523c27aad214138,
0x468175c3290f60c6dfbf309572827b17dabbb51e361162204a13040008025527b66680c90138,
0x4b8db86df1eb7fb832231b1f9323c4b56deb7c3451344795527ca7adca900e8,
0x21b09a4320185c71903a5e7325953c5faabf5cf32c66042216818200046008d0de373a68910199,
0x12e113256944b0c4ca1875f0e8241470afcc11cec74c14244f89808004210971a0c078c55141b9,
0x235b6c54e32d197bad0e5791b13d2acc115913705420004000991d9304278e0d079,
0x18dc8c699c8d9694bc6ff786b4832243c19820004200a10ddb65894d17139,
0x9ab55dc9052d0811333a5e823d02b85517ca5cc90d887385041080010a129db0544478b119,
0x47ca6114ac6257618eb6b336538f666832c52b742401080000a12e2be6cc15a31b9,
0x8633539150a41402b63cf34538ee1a3b4e6a11110ae21841084000a90d9a7345880c039,
0x2522852559b03162f58eea566501028651d821080000a92a2bb3a40606079,
0x3dfc87882e5a25478f5422ce8ec193c84a690a7b9821004000a92e3415cad40c0b9,
0x5b9f5cbecf3e2f5021cb0e6ac695dc81302466a9800084200a93e2ba6a60986099,
0x5822ab1451068593263a135957339fb1a910350205d1c00080010a93e54574d59a0039,
0x1185908a34cc20636b2ba9994a0161c3c5ca100001004b8af9e36444480c0fa,
0x15706a5486ee35699ac3812b84bbe10a00802000506ed17294c7ca940fa,
0x3e64d40ba17c75accb4eefa850888c1a10c10000108508f09db668b4a0d07a,
0xf1c2b469e0284fb014132b669a94cb4190ceb010002008546ea9323386088507a,
0x9530cf913ef54ecba6090d0bac83c188000420085494fddae5064a8609a,
0x8b57bb83e1e8944536b25d4b20265a1995200042000549719db63c64a8709a,
0x1ee1a995dbe3134381e9ab7297181885911dea00800008549f19d375a84c1209a,
0x89c84d560d6e557d396433180f140002008425c584f19a6224060607b,
0x163a9b0213bb524eb02898518b9c308020000284b8ad9825446c58803b,
0x24e01094e863cbb514a8cc499f0e0084000042a4f8b09b2d4a8078b11b,
0x237ec04d4545951b88bde0000008421527c984e96ab325ca0e11c]

private def certRRLLL : BTree := .node (.node certRRLLLLL certRRLLLLR) (.node certRRLLLRL certRRLLLRR)

set_option maxRecDepth 4096 in
private def certRRLLRLL : BTree :=
  .shard [0x4c026120d904482240720e9072641320a0850421c50e287743bcb223531a98984b865c30f887c47423a049024843fa1fd1d68eb125892c43121895a4ad2b71808e88f32a45fb5a914ba62848111047015a8174,
0x2400eb075b480240c4b193c49f86332c18949b454524887f5c30dfbb0b52580c62f2641aa7eb716f713021ba0c008803183e78dcd90156,
0x58332f1a204432109071925fe861f80607950e87c41f19fb87f631179f8689e5818a7b447ee174cd595e5096500b11010002500d084b4f97096,
0x8d10a8a208204d326c0b23d37e7673779dfd902ca73ac9d998acc8e39728ccdb269c692549f19d372a6,
0x192733549597222b723625a42ac57cedb09d3bed5f4c74026892602a75a9ceb933e110429f56104200a0243360a9111217,
0x71d37b1b15ec69c905a829e6f624573211752cee8f8153e085fd45a97ae901aca01adcb90904100026476ed0d86037,
0x24424b60a646807883831a678db87cd963445064c887acb9d5a4651401f85700081080284b6cb51940b7,
0x4c58310e5153fb7a5f40b671132911a1626e878c3870f6b1caf5488421f517020010042a46629cf0d097,
0xe802e30b17300c1acca3600934b9ffe0701b34285e1f3703c71dbaa4f7ae96931c7,
0xa241d826d1dbca704efa50e1304ab8849e5340ab1a4cabd5a28030ea7b00020842111c335490f920b8,
0xd2a3891ef8c9e417006a4fd7569902a01d1d476bf35cb0ae428840a3830005004212213f70cd6a0338,
0x197e9ce6619d94fd506b3318d905d67d275626783bfe96e622ba224308fc54800008441322b74c6c586098,
0x147493981a31575d119d80430a762918026007909b81f85c012004a95d9efcf0f5a2840559f384020044341fb75898f940d8,
0x2ab65b46a93c0893c5fe4192d48291792ee265b0174bbae8e0d9be684544440bb842000041423bb7098c8c0d8,
0x12520d3b8ed602f109298699c74b007889d20d728d1b972ef142140e8130021088015141f345c508038,
0x105405d1e780da82819836987123f23481d640ab9d65d5cd1a05a08e7cc040500021522bb6c9478b098,
0x10171e23838d602facc55aa27d25bd525bd6cb4c0a0e8,
0x5833161392be701803f1d3c01b710bc0dc69527c26ccd214128,
0x12ac3ca85160b40c31221c4e74aabc5ebdab5cc2408144631c2000404082fde32529d098099,
0x26162ff281cd750520613513218d995825d1fc5b4480b06a02100001090f59b036488090d9,
0x7200bc7134a89b2651201b98a15c39d4fd5569b57012808708584100021098f97274480a8b119,
0x84657f16e82ac9a353ac25da93056e96664a6c206e06400080010a0dd8b04c74d90059,
0xdef5b52fea899cac3d7145088ca39c9c20000010a119fbb70b4a92199,
0x199a80288ca581cfcd46a12db2f5274d94049,
0x4151a1cb7e73f22858e680e3a6c4298416766d5f8684a123435820080010a8ed92d4878c93099,
0x67a50f18a412addf8b1afddbffdae7561e7ac91222a20195c00080011a919db64a5ca08059,
0x3ec5f5237e22518fd7febd75c8eecf4a504090b085801180010a92df2e506cb09119,
0xfff19411b1fa210372f03a15c255c73573cc592a00c4509d820001210a93deb23a68a92199,
0xbe47a00c10fc00106cef0e1ef38de03ac173a666ca1ca09676400004200a93e34174c57a8339,
0x53589902399505dd7b97ad982908098328c108000084686f5e2b4e74d1509a,
0xc885328ec0f1f11a32ddd9617194421c3d6100020004c7af19aa447490f11a,
0x8340478a36ccca597dd310d0409616b2100001005086dd6aa445490709a,
0x1218a8b107c84a506a3f05d3eab34e944026e10008400085096d9a2f52951900da,
0x108248f83b614f2319ab761af47364025482604c010421005486f5bb2506890c0fa,
0xe6464a9984f363dd4c639706990a918850008021005496ed120326088e17a,
0x9ea954be99fefab763fa6d584488520620e00000108549ef99a64874a0507a,
0x2a752a37d02f15c6318f3d6d5023022322c00842000549f29d355064b8807a,
0x306b88c4e78f8ac89d0d071020000108428427ae16aa4e88a8709b,
0x2ce4974b74689d69da1a837024c41a52000210042a4a7aeda9d344c50709b,
0x942da82eddf5301cd412869ac143000010042a4f94f59a84474a8f09b]

set_option maxRecDepth 4096 in
private def certRRLLRLR : BTree :=
  .shard [0x69da765a7a9dc2404075788d894a88fb61420031d21a32022ecc9233564a3c8561d11a2a026eca921b56ca3885396ab7eda0a6ea991cb0f185,
0x9322059daa0273987944168f38c93864b509e3a7a96c59ded94447a5fdd9da59c0f5962d590503a82c2004a100486678c941f6,
0x10a24f38c81d5ab5c78d32759cca2b2d80b85238faf149c3051e6ab690b86741ac8f61e4d47ced4921e6,
0x50dc054cfc26f70ca5842aeda76e830c88827110d13d2a174d51ae2ce02c1f814080a100021c068b8c911f7,
0x128a71b031921cbd6833429978c6af34840206b4e3689f5ef2ab65c682f1b2f287,
0x6b607c9d74b7b30196ce23ce218b2919cc60d56558e6164d3a6a7acd0110132b40041100428427eedb0d137,
0x1ff03d77ef354d298a7b8801bac5229d26321c4ea3e5c5c689087,
0x4950001957e2c8d775ae8962c2e46f2a9e539000b410cdb108f2c78ccaf4118e8e9caf6296860741c1c4080203802a4b6ca068c0f7,
0x1b40e00ef35749058a4926e49cad7d78ad2c95001929f2c4802100000fd7284664b11098,
0x23b25d110d2d01f0267e94e2621a5c2f944e1d8d7b37b05ad251b55610416d7c149020008211e0384e7868c078,
0xaac9411bdbf3a336e3b43fc3d1fcaad9472ab8970801894a0460000212e44278cce8e078,
0x38b53e46b90882b254590584ef08c189164889e1c1617d9334cb4466ac042008081419a93658a09118,
0x84c544bc093761e517f0e7603e5cb218a32ac0fe6e03a1faa210aa688b900008021421bd669d111198,
0x107d2d9a9c0b211d58c480e9fac9f5372b069596cea1f5e9990c244621c040008501425b66078c110b8,
0x4afdce87b8432bce459ebf48cdb0ad506cb90f61a61aaae675ec4b9c44206684304010044151fb75488f9c0b8,
0x1ff0633ca8514f280a9bac589c5b072a3e34b4b57666f1f4050a065983841100001523be5ea53a23b8,
0x490cbb13832892dda50f0272939bf8bdfbd46ade56290a00ca83000100425527b2404480b0b8,
0xeec31bcc51dac79311c8f35692bb64af8008c4d527ca6ea9419068,
0x2fa04d1eba63c45596b1026818f09ad65dc89822427d58210002028cf5e375a84d94119,
0xae05b9b1ba006a255f03d6092433ef5b0bbb391140842a85c20080001970a03c5499195299,
0x21aca0c6aa64b694290d28dd38efd7c786a81888445858010042209919fb75c98f99199,
0x7c8c6ea2f6d137b2b821b9033a2f75bd22c8950814f89801084020a109bb2586470c0f9,
0x1a8ac6c43424e8bb28917cb323a11e0be64b109b189,
0x6da3f35faa2b523d2f04268c443d9c6bddc1a8d8018ac45c01004000a12e13d5a8cd14079,
0xff87c02082e2a51469ab7dac5088c23729801004010a909db2508488f199,
0x119c8d780f21590a4a939a79cbc73bac4ccbcfd9b88414a43885c00088010a929db15ca1113099,
0x874a3982f2b193ddb69c2c6f5f7377685d91109100c41800084201a92e3335a90f9a299,
0x2ea4172dfc9cd196980050e2d0833486754da3673d6a00ab140703dc20081000a93e13a5a94e16299,
0x1a54a116cc35196793da6261e439248a1e80d43adef0729d0a0540ae11c01000050a93e5416abcb900b9,
0x3e45f5ca6e540b08094ef43837ad7729120610852c008400084b84f14a23a6ca941da,
0x11e841e95e8bb58f49cee97b0b723205023a90c100420004c8ef9e2e3e4478509a,
0xe0864f00ae59053d5971d9b40952023a0ae00040008508ef5dae447480c07a,
0xfff41ac12419f0bbb4423d2b21314a3721210000008509719eae588cd1413a,
0x4bde733538d3c75d5d2222809842c00842000548f09bb24c80c9813a,
0xd6622d1a28be98bb4a99dccbc3a220511be60e00802000549719520325490807a,
0x2e2e204eee0e29cb0cc60491335b29cbcad6610ec07eaa10001008549f1613764b530d07a,
0x42d21670b06ad5b4abe46005c05d9b850800100024437ccd72c4480d9503b,
0x209a6d585e7dce73a11a6a802a16700020004284b7cc57a63a6c68a11b,
0x80a46998bc353534258c2cc42000010842a4f84d959a2a4c80c03b,
0x5135180ae3862a5358e6500021004015254776b94a5486878909c]

set_option maxRecDepth 4096 in
private def certRRLLRRL : BTree :=
  .shard [0x22f517aa5352996c8b6462431216b8b5cb64001800dafaeef777c3561ab17a8bd341e11508a83041823df1ef91a48d26d33698cbc65e4e32711fbcbe2f4a41993beb891025418c1080c707ec1210175,
0x1f4453cfb981a29ba2bec154543e35aaa6e26a041adc54b60226278658ab65866447af1727226,
0x11a73daa7ae5d84a87e2ae121b0f6f2db9a745da63c6e39f41cd722d8f1684274ea94746ce08883f50c308000485097198aa296,
0xd3d19338bddc252d67cc26058a0a8678b9211c4c40857a7f640a5a83c0b1260d2b813999df63b9e2114228757180401802038486cb8e157,
0x74ebd72873d08a9b26e53e95d62111164c33bfd748a3c6b1b9a3e5dbf0e1652e6ab2408a446000240c425bc5288e950f7,
0x66a10743e31c058e2a675f14b0a6086681c84aa71b2a987cc64283d76d170b087,
0x45c81f046e779071095250b8b983e48deef30e292a0a1442082411202cfad63ae60c6a60252855700c010102a274864b10177,
0x81812c0414d79750b9de426f9043229465ec6ba6dba71c68724642b816aa477cdd716087,
0x60015070341da4413105b12388fe480ea3263106c97eccb96672e06a4f94e94a51e7,
0x25ad0d099c8912f2cbbeab4945957464fe33372d5f0aa020cd4b0020204211a0bc6ea4f94118,
0x1fade84fdd2bcab8d3cf08f1f0c3b272b73597020a4475430421000012e0bc66a4b10058,
0x2d085c9fc66bcf4602d069cd6ccf5f1a211041d63800008401323b76478e0d138,
0x6c51292d44b1c4ccb4064735c13dc83142137648ce95288,
0x2ca655e57b8daa5fcd522850b5ad362074253b6ab9619268,
0x1ab9576fc6304b6f865845e97d2a553332b724092672e189abbf589a06224732b04000a40151db65278e090d8,
0x19809f6425c8b669326d83fab8d0ce677baa0de8289881973800100221523a73c34486078,
0x8c9beb179e8768cc0c68f3b26b7ab879dbb098a642104d53b5ef421cf502e240c645844000401525c27aa9407098,
0x1aca5c85e0463449826d3c9212ce3119308027aa2a77e187ce629df5a841884e8b04600a001527c674a090d098,
0x4fb42a624c7849420b25e3ab1d5b6074474683825cdeb3ea895022353d80500401088ad4232c4c689119,
0x656fe2588abd92647de094019cf443ca747738ead5028407e45c05000010910de273248487099,
0x21997b8ede901aa78bae80f21bc1bce163e9a56197b2a8d31403aa5c40004200990dbb25878a8e199,
0x1b6c33ebb64a7289ee9ddc8b36550098265a22820004200a0fda294e78486099,
0xcbe4151efcb1d0439ad0e81762ef2b94a8ca39843522400080200a11ddad4c5498c0d9,
0x23fc9cb01ec8058eada943d32fd79e235ecd358a9cc24582f1aa021082000a12df3b6cc5119079,
0xf843d7a201518e0928c20d9511eaf674280a84d42739c21000000a8fddb65a90a900d9,
0x117af585ab4ce51ec9e3a32b2790b480ec33511400080050a91deb76298f91119,
0x3a2a730d84afb4e5ac3067a52aa92e13b6499018129,
0x65028d9fa20e39c19bfdbaef7a6c683c8e790a0c94445c00080030a93df3a62ace16279,
0x2939828d3252f68a2ed735137741b3a0d51122505c00004010a93e535569080a0b9,
0xf52e75af41d8c6ba62a549906b1ce5010002008487ee17a9467888e09a,
0x756c0c5bbb51ce98366e952a4203e0cc008020084c86f9bac4c8ce8d15a,
0x60d383b7549c6437760e3b908622a91958c00802100508cf5bb15c98d9823a,
0x2ab80939d7bd0b4cdc40940d8842c10840000509705f38649918507a,
0x7534e55eccd672ddf175a0448884650c10040008548cfddb1406889017a,
0x1c14c7ae19dc0ec776bbbe5a10c0814322c10800008549705db652951100fa,
0x1b18000be18fcb17a30cf27ae85fd6440a20540d8c10800008549f05f3662ad11319a,
0x17c0b9cacc73afe6edde08544111540c10802000549f2a2b5548900807a,
0x46d59d980286e5b8aca8bf29108001000284a76e14a1344c50709b,
0x10d40b6432ab4b632cc6408e95000200042a4b8af9b333a70a0d15b,
0x196e980a332a3454acaef00421000012e4417cf1b25465050507c]

set_option maxRecDepth 4096 in
private def certRRLLRRR : BTree :=
  .shard [0x6f117aa556ca8d81d28e1c3781c5a2a48282ef4d28246ab871f37e5e2cd81639acfdc8cac77bf5f466d5f335c2ae6240339d1028104110a92d4a6155,
0x4d2db05268420f9cfa68d33085ffa7091b786a99cc5672ea962e5acfa36db4e757955a19635803433cb0a280420004c7cdd923136,
0xd3f6a111d97ecd3e6a191dd7eebb61ba0dd43bc64432289f04fb104882a067a169a9cd7b1b20a17270048001095496d9098036,
0x21425420d074d63a8d207062ab899b284ef2d3c14ac4763bc5ca4486087,
0x2c6066999c9f095516e9ff89f147da5d4bc0ee8940c9d48730bd34b016cfd7b8b51b352574a208f02600441090263f6ec0e16237,
0x52dae08a64ab82be1dd1b5688c62d106634ec6871eb854b8337685ba8a0a0d4170000101428475a9cb0d197,
0x12cd42daf0447c6fd0d983e235aeaa20052bc6aea4677380a850f306004200046a4276d92110f7,
0x73cad0e5fc345250b36a0c83443b503513b07628943cfafef07a3ba6958a884511116280001842a4f5664b13097,
0xd498ec7f57e047e0bce8581a6e6ae50c12dd9b2c2447a4404200002109eb866b5113098,
0x39b1d790b629328f22950195a18f281a253275e472abc9ac6eae0b9c0890a6223002008121219b05288e95258,
0x205e5ea5618f5c6f22bc2256b293a84663bbd1a68aa0ca2c558c040008409320b360a910d118,
0x41022d2f7a52dab81f96c98716addd3e8ec051056a8b04010800141eb34e78b10138,
0x4c4948206416bbab4afe3093e2a432ecb569c66cbf408144087b0420204014233f76b1097238,
0xfd438754e2414ce453a4e1b6ad3aea257a00e70afaaa4b717f78cf813da9090b0a8430c2000823425c266b1314078,
0x9619369066e6c709a4814f521484529b57ac51d788508447a430021000215213d7698c11078,
0xd5e55b9415a30c0d04d1cfa3ec2633233a74ba28e9af1403280f948400080015254576b498c058,
0x8393853a83928b4813d952fce34e3319daca997aa80111642b042000401527bd6eb9016238,
0x3fe0f2565bd89c3ef9864eb74243ae8f2888545a13527ca8ae95a52e8,
0x181297a74ea9a41a314c7733061aa16ba5863c5ba802be060010800108ef5c325e6ca8e119,
0x139e1c45dd44fdd985556f24e28bbc14aafd5ad2e40c859634650000042309721f3c568cf0d099,
0x4fc1ac936165a0e2ac45a8a368afaa3a1dba356668c2310a621820184000991df3c4e78888079,
0x149cffc9034c94a6ee57c8f666054143415821080000a115db63c4478b119,
0x177269b941a245c163240b119ec3649dd9dbabf3a30144443031c20081000a12a0bb70c550d099,
0x9ec4060189a79625f225d3494c26d9552befec9e96834230231621c20088000a12e33862b95a3359,
0x324290892ed0a8dd198c296e45f54ce0dea11a62829c1ca0000010a90deb74470c110f9,
0x4f803b4cd45191e126a3074b02728c1d1eb556a021633895821000201a92d5223a6c910199,
0x52c8b8cd8e1a400076d935e1ba19cecd33d6b08821446c41881080200a93d9a95074b0f199,
0x3691908bb598cb5425cf5b8b9ab90148841705800004210a93e3333a70a0e0b9,
0x18ce41f664497e4e0137ce573d5480aa203a52e100400004278dd9264674a8807a,
0x3cada78b3776a9e72c20c40154c0e000020084b8d01e2d548c90d19a,
0x5db0967ad420dbe8f4c5ca3bbf55114042a90c10042000507eedb2c4268c0d17a,
0x3b21bbc1e216b93cad4ec5b08cb80916108008401005094fddb1584c68c0da,
0x11606782841ce15f0c06909c3c566d5d59302130866f6800840300547cedb293c70b8c07a,
0x1dc44bc769536bfed7b4abd3e4ec19560c2c1b888a0080200054950debb64b50a005a,
0x59a25a69ca37accaa19025d8232750a10800000549eb95a83a68b0c0ba,
0x1606deb46227f414299cfdc8c991b006c1a358a00040100549f1a0ba6280b8d11a,
0x25b4906423175d87a642932a3b9910840000026416eb94a6426c58609b,
0x185af716a2d2ea3244382c2d914e5080000042a3f76d96a5404c80a0bb,
0xae2f1d5327a2f62b610192f0e1d4080010802a4f8cf5d375aa108e19b]

private def certRRLLR : BTree := .node (.node certRRLLRLL certRRLLRLR) (.node certRRLLRRL certRRLLRRR)

private def certRRLL : BTree := .node certRRLLL certRRLLR

set_option maxRecDepth 4096 in
private def certRRLRLLL : BTree :=
  .shard [0x18cac6524a461630a8370400200dfe0080042d21690c64632125630918441b02041026fe0048025692b491ef0f786cc36641431c18e06f067433a16a0b508d23ac824012022b1e70f3837e3321992a28363,
0x1d260e05b7a92598adf59af9cf8c4816143b91741a905768cb9d1cd0b89823d3a75e312ee755510d83c66a100068003d687098e156,
0x1286f6f7c594d9e341e23134dbde4c63c625bde9c783308e930b2596a564041a50c22b5572f507c9d119186,
0x24c4120cf23d1658b726cb73342f880851c7fe1a50e82fe42241a6404a30d2e18400b6af482d6549ef9d08066,
0xac6561a97518a94353da98119094653f1a40b70ac54801b3439e553d0d943011a1a80806000423c280f0686077,
0x7403446f336ee310bf7339a4b4d5cabe60d382df0b1be17f13ed8aa4d595e5634681c11d6170880104026467edce9a257,
0x3712678e461d039346f2b409aabe1729bdf6086fd55a055dd21e8cbba6b124011a1600021180284b5278d96217,
0x741b9d4cb056814c1ccd0b829714f1c950d42918f8d1b0b347672f748b050eca8080201802a437cb94a7117,
0x2bb91800391a52a615d88c201d8d215353269923e39f19faefd65dcaee3bbbbf2dc1f63448c409888602001084aa4f7484e0d197,
0x9ae448e42672a34b1cea1f27df5369ef66a70e0385ca53911c8,
0x6ba8078fb53857aeb335df2c0f3d59f49cb3b975fb371108805058b046000401220bc6ea919e2d8,
0x6a7a4e081235c9a5094e1a82763904b9d3e1dc74b2c6f04420519ab042000c01321b7549919d118,
0x1e8e37185c2135d4a9398c7b86c5a22ba470bb82a7a0ef752d3e2258681e8480001802141f3b7088c8b098,
0x4c483a22e93b108285a998242c9bb9cf93879af0944d1e353353447c14142000401423b85ca539d078,
0x36e65c06651ca19cc744afa5824a164f66281acc5757bca88731610a562c4802008001425c67aedc315d8,
0x10d48528dab7588543ee2a497bcb8b521bb6cc52a2308,
0x1e843a933f1ed61beea726427be96cc33959081455303800100021525bb4464a92098,
0x5f3b82e73268c891279c716b20874a9433ea96f2b7393088a205303800008821527c25aa0d16078,
0x361205ed5e7acb7e59087d83aecc81394a99c4358c8a0bcb03600108020080c12172434486079,
0x8dbc6d550b213541c85aadccc25b9ca834c82bb224000802008f11ebc2c44788059,
0x168e4226c8827d0b738b42de440a0a97731c0008020098f57a74474a8e119,
0x45091949406c7a8a614650e2520a840581c5dea8c1ae76145010eb1c30000200991e13d6ec969b1d9,
0x827562a244060ba633ca7c90be9df1e6b6815748350308d1c01000204a119ebb6c84f11199,
0x31a6b0798981017876ecd5eb1228085695821000200a12d92c3a6c90d179,
0x15f40fd1ed297248c7cf5bc07f0b425cf38bdca9214226a1c01000010a8dd7282c44585099,
0x99381dd0300292cb9a5822e9b7cd1e7aa64048425681c03004000a9197aa4e70c120b9,
0x5671552a30c2e6190d380ac6f68cea92deb65aace14049,
0x1a4f3021df37d127cca61dd447d94858f5e556ef0821881365c9c20004004a93dd354864809059,
0x669288b40477c6cb81e15b13345c1ee6a99a3d110282b455821000410a93e34166b940f199,
0x4b33934a46f2ad6529de904681b94c0810802000467ee17294e9070909a,
0x34c4535ed023bce884d682f345a1aa30100400084b9105f3c5e6cb0509a,
0x3bd054987856af2eb2d531a9a0430b821a8108000085084f5db65a8478b09a,
0x5802afdf5e8cd6a5774f111872039d0a0004000850951e0bb64c128805a,
0xd3118e8b281115399e6e9972044a8a1a10e000401005484fdbb25a68a8b11a,
0x1373040229237b05c3dd2ccca3590d219a301084000054951e0bb6aa108f15a,
0x7776ae1c1caaff4d554fd4f032170105d0a00002100549ef5bad5490f160fa,
0x403be0652fa8c641dfd1315154b1d17010002100549f2992b5074a9311a,
0x1d76a06a60369dae31a52061a193200021080264782d14a23e70a921fb,
0x124eb7e4c1e23166ca3b8ba91c6c0004010802a4686f5db14c6088705b,
0x2768155baab6ec886b660ccd5004200002a4f94dd8ae344480c0fb]

set_option maxRecDepth 4096 in
private def certRRLRLLR : BTree :=
  .shard [0x2f75e6412d94dc0962f6a8f5b31dac37043e109032071a8af4579d6a6a903f524829a4231025324eb80843c284014a1d10fd898c15971c5,
0x24af251065835571268d5c79a0ca0a4fb738abf1614789046321087408263d1111cf8e723a4c788a0d0d106,
0x23f0e791ab3a658e24e84a4b839da2829761b8edd3e8a60914ebe72406f1a6acc6acf9ac8cd418442de98e90040004546ea4e9a2d6,
0x319e3229f76b0a220524a90aa268d1ba9fd2412db1b36c6b185cbdcc5da8b7a5c8028423260043008021ae4874d0d0f7,
0x42061088a90889e95e9e23b1d43a0cc547a87a908f8754e8631634080bb133be544acdd3a4c838386841844008825c6785070b117,
0x1778d73ee912279123289f5a48af25bcabc43990e88aa212bb31ea66ae00d119781500c0100028425e5c88e117,
0x87a1b09d6a2a3203798cd264f6fa9709aaed6c515b61d438dd0907c95fce5d337d4c6b21dac65840adc880042000caa3b6ca4e0f197,
0x23c61234639186013d59b53395f43429340d669c23124854dd922f9f9e3a6ff5068aca9d6f1840216aa17104430002a4b54990100f7,
0x39326a9f828a950acc4d1a2c6c7848c93d65767599841081f63840100000f9e2d569d119298,
0x1065d585188072ed486104d3f0084a74026f8bac8c4d849dacaa9fc5706fe749b11021f430022104231de375498d94158,
0xce3c3db1e9106430fc5b5e77535a4add9a97939a828428640b0021000212e34078c559e038,
0xf443d6933721c75d05815744f31353e4d59cec440412d4b800000421323c27ad15273b8,
0x1b649683259b706275783409e6e7d13b103dc17d8f575eca208884c393046000021421b75cb1319318,
0x8ef85d44e06fe3712e51f82f4a9468d2e664dc3342a0cc35e6777b6379145030686b842000041425b35898686078,
0xbc47aa251133d20f2e403c099a01a3478d9119d0d1d9a2bb08e90112d6a5c80010082151fae3e64b900d8,
0x11100e12886014c1e105b24c01cef718e9d7e56abc296e6d2c452206a43000100c21523bd5ca098e198,
0x3ff3808580e7772288a0af8990336d626d15a750e06894c7474842000001525c682cd41e1b8,
0xc1130aa006d695c5f4680ff9034b234ecf527ca5478990028,
0x143411795e0d12140f967b8c8c94e81ab1676e32e04a01c6b18ec080802008ce18ae4e9088e099,
0x117441126ad24539390846df2b3556b9dcc112c0281ee0210000109705f3c66a5115119,
0x2595b38384456832d17706e6973489015874a18210800009919bb44c74d8d099,
0x77505f0a30d3365236054677e97ecaa473a2105b80bc1000084110a105fb764a5323059,
0x252cc0f4842349788d0e1489474a90f53aaf1bc9e860350050d1c00024200a11e0b26084d181b9,
0x976c990ef2725174ed819301303490bd7373635aa8842086889860004200a12e136688cc900d9,
0x5660ec9280a0c093bc6d5cf595e1a3a420a146721c00080010a909ba8325888c0f9,
0x6112228cd8c9746db0d4279a0f4784b54248a8cb9c00000210a91e13d5e88d95219,
0x1360b974d0a228872ece5cfa662720228eced6a356561082aee5c21000020a92e32f5078c87099,
0x1e60e949052e3f77cb8a6a90f21a3d2b308a52a3c59c00080010a93e13662bd4192f9,
0x226e34a1c33509c7a3f991d1b597bb53376739b5cc2148a03e11820000a10a93e53d6eb5015079,
0x111d8acc39c8c89dce5be6cd1080a542468e100000084b80f16a64664a9415a,
0x204c45c75a01b8fbeab2ee99faf09520611302e000401004c8ec9827424868807a,
0x1094a4042ecb1c84c55f6395d7b6412061027ce00000108508edd626426c68c05a,
0xbbd07e6320ebdebae5c959770df58d140a9283ba0e10040200509719b30528cd1007a,
0x3f4cf0cad260e5cc23ddcf55202a11822c00802008548ef9da6406488f11a,
0x5a831d4bc6e197680fca20690d5790b010040100549715db65a94f0609a,
0x40c267cdf938c26489bf425835d6b0d2e101cb998800840100549f15d356674e0f0da,
0xe4a6acc79c0e95a4236a8f8420800108023c47af16a2365498e11b,
0x1f9ae8a357d4d3b58a2703013784200021004284b6ccd8294a7cc0905b,
0x1ed6d96a897b147caa0ae07821a32004010042a4f82d97a94470a8f05b,
0x41b017df8588b51165a3e8002100401425c27ad99ac4a88d9413c]

set_option maxRecDepth 4096 in
private def certRRLRLRL : BTree :=
  .shard [0xa204f222b0368c710bc3224080d6104b21c0362c6f0bab21c07ad5f04c21c831418700000f01640af03c05d17c0bdd7e9026812e0900d8302980efea6a134fe185527be744,
0x1506dd840337ccc4218b4e433e85a8dec31f3b82444eca23434c4f302e813b9ddcf40b125c58e38217bb53046c7ac8f07e80523602e30040011c378dcd8a096,
0x1d46d25247ae34a0e91166932a97f4b720539bcd056c6d61b33956bcb5779e3f2e53efc681f5096ed519206,
0x710c258cbc04230f07506bf00d35cb94034d01d2cc9600b2e19a83dca9879559cb33a4880a18d7010200041fb83e48689097,
0x24606c03ee19f0eb4822314ad00eca8153e99a2cb60bb93684cc18b8be5629af686805393ac41a970753d8c419845d0b410c03080a44366c0e0f157,
0x1e7293b6f4a7b22e70023ac26161b40460fc98dcea20eb53746946f9f4f585bb3285002950d708000380283b6064b92077,
0x500061c654b59026432409221f18fb924832c594a39cde84b8c98607027,
0x3556213507bd40447e63c7205bac97a4af60654a10340ac45284e6ea477698c8f107,
0x3785f292de12715e84b0c284690b082d40e2674c778cec2c081f1372b8be73b8b532bc0a210c217006014002a4f94b911d1b7,
0xaca7924488839e5485b120a109391cd6e95ee9828840ea4380011800119ebc6e7c910198,
0x478a6d5951735631d05f7c0fa9558b1cb8c5b7ae220809b3948001000212debc3c38488078,
0x119f4ec11cd06f00c3b1a8e4b950293771912dcccc9c5aade860870f8420c2000021323af4e68909118,
0xd584349287d72dc6222e6915f0715a434767aded6029024632b040010421420be76b96262f8,
0xa618bf9d69ba8c7b0fe40a9758f5a27f322eb9e6adec6d6802818a608b04200a0014253b62c0f11218,
0x3416d1555f94a788e0ad9c372db2984369258450576291657e2cfd6839dc9ccea06428688304222040151dae526078b098,
0x8d916464080901452f6dcac3c646421bc14ecdf439bb2b290088fac2400084015234176b908e098,
0x99eca32733228696dd01b136e486e41e6a63624acf32ee8ae762101054b83002100c01525c264bd018038,
0x1ca005ea2172836f4c5ece576ec76bcf4b2899845108a383800108001527c662a0b92038,
0x922d4595ea5b198819a387829c5d9603e96f60b5612061b378982208400086f9e32569ce92199,
0xad017141d28a0008f69541c6b532d6b4675ce64211434a18000840109109e3764a4e8b099,
0x2f064230badcc78e8eb2dea6b88f79c55e9d8ab568c44084d8180108c0009909faa4e70b0c0b9,
0x4e30e844e67b5988a1b178a4b4ecdf5cdd0122a087581c0000c200a0f9c2e4674b0f119,
0x3038979be0cd471b604cccdb14566abd9ff6522185042615c00000250a11d8294e88a90079,
0x6c279d3f8897f0390c495ecbaeb77f5ccd79590240c04585800004310a12df3b5298a8a0f9,
0xf122d91fe88a56bccab2428bbc2b7b98b932c8d0c143e2e401000010a8fdbb1549920d099,
0x57210fbb0a46a49e42147ec92aa96c77723a666a10c42cc1820100210a91a1bb6c3c605059,
0x4079b8c29671321a19a39e9e635a3721bbd6570829111681820080600a92e1325e98e181b9,
0x41a1bcd4b56de3ece44415183721821000200a93df3656a0e95199,
0x3462882c7c55a5f2151bd2d4e4e6b66d2bb8a8420ca611a2401000204a93e5324878c91099,
0x9032128388e562dd9e75231410918a0c000021084788f5c325e9d08e11a,
0xe1965fb40dbf6fc41f5971d35ea266a0c16f232100000184c84fda2f548d0161ba,
0x1f2083f01a0aecd570ed32baf0ef356a90204e9560c10880100508cdda2e3e68a0703a,
0x39d852d64aab7ae13fb983115084740e100000085097058ae4c8cc8609a,
0x11d28fa41b21f841c7284e6476a46a93b207191e82810002028548cf5db13a6078b09a,
0xdfc0ef302214905b92bb38102cc318bbb2a0080200054970592f406480705a,
0x1bc0bc82512222f8486ae43dbc1eba8b2229108e0c10003008549f05d2f528470a0fa,
0x47fa0a493fa9763c33eb2061aa89e04e10800000549f2a2ab4a8858805a,
0x4c817dacd289d5b2574a1931b808d41500000084284784dd9304c74a8807b,
0xa49b805b0e3395c859a9131a0000210042a4b82d99a94a88f9005b,
0x1948773549fd78b681cb59203f844004200042a4f9515d3566a0c9309b]

set_option maxRecDepth 4096 in
private def certRRLRLRR : BTree :=
  .shard [0x1d1483a23592587ff200887824a3666e21f486650e02735b536f0c6b0f11121afc3dee4838a3b1dae04ea854bbba54ea6ca90d59c1c5,
0x32f8c430467ab12f669adc51ed410c9f23a38928a4cfb07121db8291170b6b00e93b111b48efb9cb9a3c028143cae100862004b90f191e0f6,
0x1270858202a71d7904697219fdd5e32ce77004a9898d61441b5723b13466ced5f4ca94f4b2bcd084807068000420a8548e74b130b6,
0x612de6d83658284fe04662afa1626f7093bd6847ed32734bfd11427cc70c87bcdb2d711aaf09ae6b023abf90688d4b80804510463447ef1ba3317,
0x79d19c1d7200e02d636b6122da8e62c5053cf76f2233932a263e66b8988027,
0x13a28cb29c805051903bde1a086eb461a6c8368ded6ef94a4f813d69cf2eec014409fa570092008028467add726097,
0x6ea83f670a4aa6bb2a612ee4e312e3e9a24271a4243a7c57520e89ebaf55c1ac06ba327e1d726601119c26088420842a425e70b8c0d7,
0x668af3e8a33a18d6e42dad704c5d4e018ad93714d61d2392a4b8cd94a5107,
0x5d8a58c3d7f6aab42ff19021c3b04af1533b32ac1286214000100421099a95038488078,
0x83e3a3657e7d381bb749a892762d198f58eb5a39a840a20dc838420000011e23c6484f921b8,
0x3484ec4c616983e66fb85ad2131c02cbcd4210f31f3c5c9cc91088,
0x9402e22559868f0e74e0e1cdf459a31dcafab09eb04d7372a089214d4b00410840141db25878b941b8,
0x20e4727c68935162a379b54c055141fc7731c119ba9d3161bf121153465038000004234233b5c84d14078,
0x1402f0997d0820dd614f93b89ce2f6f3888b4e1ea3276ae999d282886830b400000a421425c168b8b100b8,
0x7b7655451cfa44b33b306ba19e86073dc7eb2e7e16b55c67190143c1eb0401400215213b5a990100b8,
0x1dc6418ffa92c163c52e5852b9390e4a07ba51c0ed58f30bdad647a94c14463540021000615253f7688e0d058,
0x12e05bb0040258c2040e44f254f041426a7a0c0959b9d759186884cbc6c0c2000021527ba5038605078,
0x24629a950f22a938a9c41c1a2ac1123960a8019908b527ca8aa4e180e8,
0x1b747561bf28b8552654200aab54d08fb909657b424d0c34bbc20210082008ee192f527090f199,
0x3f4c39337b88d2558875e2f4d2d6820442b4a98200802009721e2f4664b11059,
0x2bacaaee45097138139733bf4c5c0c42c470a5c20080000991deb0549d115259,
0x2e40196527328be64d12a2584898e5618f7335ec56a3c502223ec41c20040010a10df334e88c92139,
0x22b20dc49d478c90426f4d0dcdcaa905042635c00080200a129ebb60a888b119,
0x2f8d7d4168806c0709007210ef10647268e7738d7d63a44081474a1c23000000a12e3344668a90079,
0xe4876a0a95fa804135b47f447619efe9ee332642950a6cc9820004220a90dbb24270c0e0f9,
0x26c19f325298a2c395da2d25c13b596810782e001080010a92a2bb6ac90191f9,
0xc7c0b7bf925f4d7316342ed6d129dac4ae734a4065163262021004001a93d7283458989119,
0x29e5c624a40e1c5c82d6d5e53c3f30385ebcd56159ae78c81120445803004010a93e3283c6470c0f9,
0x7ecd3736264f44ac2053160c00840100417cf1bb24678c0509a,
0x774c56c3d01a287d5dcf59102a0361cc100020084b8cf17a6426068709a,
0xce862cbccc88b19b33e19d615911605950c10002008507aedb31589511719a,
0xad56324700f4613d6375e971502408331ae000021005094edaac3a6898c0ba,
0x216066f470394a13b1dd5c9771310990d2281d000800108547aedb213c7088607a,
0x3e661fa455b321eba68938e96853811ea321000000854950ddad4480a8f05a,
0x243a7179698bc0b429dafc7447a90a2c41508cc1004200054971a0a8344860507a,
0x25e41407f5b84ccbae60b7aa80c2a21720e00040008549f1a0ae5664c1309a,
0x1f0221d567d0b572c458182ec39850802000025c87af1b213e6880a0fb,
0x9702e4d8d07329d01472ac15308000004284b8cf5a2d3e68a940fb,
0x2dc4e046f150e2cdc6dc839140c2d432000210042a4f8cf5b21404478805b,
0x9489b016599b29568e688040000421527ca7ae9bad508460705c]

private def certRRLRL : BTree := .node (.node certRRLRLLL certRRLRLLR) (.node certRRLRLRL certRRLRLRR)

set_option maxRecDepth 4096 in
private def certRRLRRLL : BTree :=
  .shard [0x10c81f0a9ecbbc7e3866a439f280b17b64ea9e427a64ec0a99074b1e1ec339df3f09b902c4a6532a709ba241d420d766199a960827144b528613b1321bc544,
0xd384dfb439be71ad12096094e84bb2ccb5547fae8c9c4b91dc2125547aaaac90b33449ac942a40b85fcf0bf4ae0212308ce9000402840708d00e0b6,
0x5a130f4971c7915d88dc3c9e16f0d0a287e819ae2a1090c6096ed816ff4f93d5a7665233710802a90e400020185086dda1a1b6,
0x3625c033296c43802650d866ff4c99b00df8990090048424300039c1ce4e7316841a20d506b1a4549f29d37506,
0xfbf8cd1f8a4c527b6641190dca5494409b34c8e37d0b39420736ae1975652081e35608400180243e6678890077,
0x7c32a6a1148f9206b590c583aa82f1b41992a1193f2698e00ae6951acee8274450689107,
0x20b84cb3fa1a781da8984e325412e2c122c3d31236669eb6641c041c194080a1000284b7ac9791217,
0xbcccfe672cd352e33c0536cc552933d851ad688b0432cbebd8b5a3a812021f26080208802a467acd6a7057,
0x155599ea9953947fc7d89788f9bb993087703af22f4cb386ab2e40b608d604080210102a4f8270b05077,
0xf060a50ceb351c3af336c7acce28ee0c31a0b6604fd7b79aa8e948184437320200802111f3c6ec9699118,
0x1a9ced8663a5097a0869027a39863627676321a82ed9d6e7ac81a811214d4b802200021221bc6eb8806038,
0x9a894703d443318241e1c4ca58b2c4282b1cbb18abd582110a11f3840100001323314e74d0c0f8,
0x2742ba6937388559cd7802886ae6ccea26ae25d4cff4be73f23b73d5108046298384000044541fbb6088a93118,
0x4db9984628915b3f52e803219d1a385527d534d085868d5f3ddcbed4392c448210993040008c81423be68bd399098,
0x77434d669520108945fd448bef22f1e782ce3b956317e988050c22b24200002151ba63854606038,
0x22e101d510e973a9c9e21665296651de4479d9f8af5dd2051845853002400421523334e74a90078,
0x6c1a435b0490c905c8283e0d796bc025372ec59d5f51a066260f8158c0000021525be6cad019318,
0xfe747bbc7087a74004084c0818cef241a625776942ce068940f3ac002000421527c27ae999d298,
0x4c6a72543aa47677b464e55e9c2ae661444837ca1c0100400084f5e2f5474d97099,
0x20423a30cf9b1437916f1bea8f690028aa3415c0000420090fdc2f3c64b8e139,
0x46e00c153872199446d199663a3166a19499432a200008401098fdba94c84e0c0d9,
0x127425125f58f50d06ce2de6c70dc96134acb0ab21622020004010a0edb344474585059,
0x74326fb8e2324ae58178b891ced9dac19b3144053ca1821000200a11a0bf6ea91981b9,
0x62c208e330ca85903f5c8f300774f94bab8d10d12352a020184000a12ddb45488809079,
0x1962b11eec4c8f7d8759b58cd36b2746e6bbd612221420c9860080200a8f9bb24c6c80c039,
0xa4a4b858e45a939431234e02c290fe0f28ed9488882bad1801080200a919fbb6cb529c0b9,
0xea8d80d9530c80b282ae330db598c7449aad3eaca09906a0e420000240a92e0af4c8cc90199,
0x7066fb3f696dd1a4d1f180a2089308d6b9d2b5a5ce80610c3d1021004400a93deba5670c0b059,
0x69c71f4cfa3f5352e475aa2ff52b29ffa93e4c674a508e0e9,
0x6623e33f685f5ec95e3bb1995428222720c00800108477ae17a7447088c05a,
0x84118241f6540ab99de5abb11508509888e000020084c82f15274464a8807a,
0xc6c065b500412b3d559f2d2b84b04062c28008420005086f9a2e569ce961ba,
0xe8039bbf792630d3eacc7bbacc9a822219019d4020421005096f5a2d5698a9417a,
0x1da9abbdd7ce9a88a10911cc0c00040108548af9dae4c80b8d07a,
0x60b8aaa1d083b0d775cd67622211103c2ce008001005496f5b2d508ca8a11a,
0x1b4cbf0e166bd5b8bda305313103a20e10000100549f0592b4c70a9319a,
0xaeaafa5d980841da1379ebf50e1560809561ce10000100549f29eaf506888709a,
0x2ed19da8a7aed6a44464090b13350040008028437cedb294474c0709b,
0x25292af816a05b84c5a89a661ce91004000042a4a86ed9294a90f141fb,
0x16c22f58ee551716c0bb05119f885004000042a4f950549a304c50709b]

set_option maxRecDepth 4096 in
private def certRRLRRLR : BTree :=
  .shard [0x1541eb9d62c38f644b3813a6560f69c4270c5ec71eacd8258631d8d2e708a09e64fe87444cafd122f2a4a10d5921a5,
0x5ece9f6ab28bc43ac8a3eab0214d07b8953a2bcfee518276bac19c487d9d7b5e635cb046b9c884cd828226,
0x36a3c09e662f2c872ed31bcb8465567127d645228366527764222bf31b4ab97798f6b03d284503bb1210880004547eed69a2d6,
0x12ab0b83b7159eb772a4af7080416594d81312d516a6e280c57a9bd0dfa3b2fc0808a98871a000080223c548c90d117,
0x450037675b2261c28de4d63901c2f85af089935275413a5b147e108ed3715bbceb9e2a22009f0270140010426345ea518f157,
0x33b951114b619966c54af482122244ea51200f49085bd40f4833c67b1f1056e8a2d5bccc240ce841002508028437cd0c97097,
0x1d4494d2a602c989006ec779ce4c089ecc551782850e2a68217466a1766a1e5a9612860b087080000822a3e76d94a1077,
0x933bf4cd68ae6555261561928d86728147d291066a1b416584c274dcab6a4b7ad96a8087,
0x912ce95a469291fe1ff9c9a3778139557a5e7647b004448fc23042000401016a84658985058,
0x359a1648876a4ba8853e64334e292ea427cd6ba9b2020b0d739c9000084011e0bc649c68c078,
0xd9726811f0ab9f8d28618fa2aa3c62a95b04a8f27bd4c3bb5661850884a4380010808131bad589909f198,
0x692184c1a64e5749b49268309b00299b50d52ded645012170ab80010002141bb23c6cc0d138,
0x23050232db1269bc252d0bbb73a433421be76d8e8d088,
0x1e2c4d27b02fc7980a14c721229f350539737aa844056e83040118001425bb647880c0b8,
0x9154570b1ee7f5cf0fa5ee4cb92a5856ce6a676bd588b206044d113840100101520bb62a9310158,
0x4815ab231b4b8b4f66bccb92d1b1795f4c5f45298e583ebba47b20e988044ad2b040100031523c17ced921258,
0x1dd139c6ba3029ba9480463ba66efba1481057d63800108001527b25e64a92098,
0x1b1d2123e736024387c06d74890facda09051ee01800e1aa0eb8859f6ad109c244655803100801527ca74dd28b0d8,
0xea26609a20640847390172c6e8b96e5d8ba1e844a902ae81c410000108d01c33549cf0d199,
0x2676ef14eeb590bb956fdda302454847409c010800009719e335298e90079,
0x206e9cc441485e3174785d2c2886434b546400084000991a1bd6eb0f1b139,
0x803193344a63a1cac7144285542495f9d3d44babc6085207141c01008010a109fb75ab0f8c0d9,
0x81a9646439a105aa21118bc7fdf26ae79da9b1b58448510b405c00080410a11e138569cb0d099,
0x4e22d40b9580210367dc7780f22c2f51bbb9985410a0a7c9801088010a12e13d76d9118099,
0x115739989b0ad41574d2a17188b0cb0be76420004000a909eb25e9d2111d9,
0x1c3d8b8e532bbc1f6979d7f4666a4409143281801000210a929fbb54a0c89099,
0xcdcbd616eabd98f8cba06c192dd5ac795743c11842861c1c20004000a92e33b5298e15299,
0x141cd737f1c462098ac414bc49c530ac8a93e13d6cb559a269,
0x8733d8adc062c706312c452859d0f6729a5408a827c5c01000010a93e5455a88c0b099,
0x8eef3a4efc13cc5cc7a9a0bde7c539a08886c5cd4e110400004b88f172b4c6068b0da,
0x1ec5fc9de1eeb0ad7c4cb1110a034100401004c8f09a294e8888e09a,
0x7af9d694dd122999ae4a035304bb067a50a00042000508f05bb2604880507a,
0xe7484e808ab75e20bcd57b99e9a8be322a0533b91210140000509719ebb70c488709a,
0x64727699cd93ac4d5efa95002a15442e100000085494ed5254470a0f13a,
0x19903b370702d5ac2543aa3776ea2d2c22b0591ee0800082108549719b33506888c07a,
0x14b1a6961b9b45074a1f05210000008549f19b334a7898803a,
0x1ad46a888a346de62c476049d17320042100025c27af1b2f4a6c48609b,
0x1c191436a6e88145d634e42d1e75000001084284b82f9b304278d981bb,
0x487d03a3a4469cced798227504c4c1c2004010042a4f84f5b31223c58609b,
0x4a01ac6b82d193156a6298840000021527b764a53243a54a0705c]

set_option maxRecDepth 4096 in
private def certRRLRRRL : BTree :=
  .shard [0xa4135a1aa90f0f0c7dbbc09f62c212c8bd260e055804d1e0db2230d236157814878d6cb8c0c8f45c10304efd3f3ac18a5996642210d188040461086f5728195,
0x31fb40d87d68adc00ab2294230e611ea84112cdadeb447a2464ce955e7a9237b6c85a678bdef466e71020a1f14c00046208c680f1b92076,
0x1126a8e69b2e0c9651c4414cd7a342892547b4dd7044b38e2a0a26bf1a03bc0a901e829e60219fa40c7c7b239cbac0eb8ba401302ac11142010d44e70b140f6,
0x6f9ba8a692b616be3b65ca12822501a911a23f564b5d10875b3379ca9028887860042002420bc4e78b05097,
0x84e56a6ae0c0897b2da88bc7d666302e80e2538ad33971a3b584caba728ae0082e3a6342802008025bd789919d097,
0xec13b41b9029f2941fdc97d17eec20829e213b86ca3439be4930384651a79283e76d98ac307,
0x3a45f1492986d001400077d8a1ba25260dcd17309e24d48e84aec28f766c353d63a1ec0a4218a87484000082a3352a0f06097,
0x4c5e02b31180582802d08b929c8d65846ba82083f1985abae20b3f02a4784f578c0c7,
0xc5874d9d5ca287024de4dda17848951b9a81c949a90ff87d5ceae15a43e5c70a088,
0x79d47d45d936066eac2828606f17c2b3e5618c4ce8ac228e21c0420004011dc223a6ca8c058,
0x10d77003e0a4fccb7614c0f06611ed9b1a2a6175e970a5f6a04519845830041084012e14078cd30d198,
0x25d66a30b1448db2123d90dc59dd95999ae0888445e0b040000421323be64b50a0378,
0x1522fc555c877a1d8ba02fa1b8c8e444840340543de2af5705ee624244050b0c01080014213b6cc4d180f8,
0x55f702a6991d0b32135b634ffb3547f72b201565d562259da65808fd5c8400004414254376a8a0d118,
0x3164999d9a2890d2497376d8f236e0f4318435deb28d7ccd210a20cc6b00210808151ebb5a992141f8,
0x195a12d4fcffd72e0dcc43888a85fac9ac0f35c675c3710a2844c53900108001523b256a0e85098,
0x4de5ba480381635ed04b24b8e540e5d774e3ba140028ea53040000421525c652a0e9a0f8,
0xc3acf626b8e19c613811133d99920a9482217e2ef268e95a8ba06894c22c4850000021527c67a98e88058,
0x14d4a900713b909e5274130fbdce5a2b53d798c90d01af6204100021088f9c2f4678e160b9,
0x8762fc1b7eb610129e3e942e85bd33aa528a0378180008420096f19ad5499090159,
0x128f41e274e9cf7e9b1e6a5080d53851c00004200990deb764b5321399,
0xdfe2f735ddec30a8736819b571d4f7770842a4428429801000210a0fddb65294c130d9,
0xbe8598459bd564daf531eec9b464a0fba11ddb864a530f109,
0xb283c7004ce9881aea725d10a9912eaf7e0d96b588888d82605c00000212a12e0b662c12a3219,
0xbd05c8b59a95e98f60a80aa34a1821000200a905bb24c8cc98079,
0x282dcf084010f925e5cf07acd538a504a20ae1821000200a91df3b5288e93119,
0x566d441f89910c040dc5f2ad71f1bd2ba2149023911820000210a92e13d6c90a90079,
0x19d8706628831a7a8b5bdd4a75cc8180c0a5c1800084200a93e0b76490d140b9,
0x9d3505b49cd8ce26f822fa93e53a6a70c0f0a9,
0x7f229922c978d63c5bb84cec4102ac2704e100001004884fd9b052a111d27a,
0xe2b07bafc42f05ad63abe7820212a53a50e008020004c8cf18ae4e7470b11a,
0x1665b4a7d05c363ca0364d9865d4550b11200040100508cfdda6324458805a,
0x10038caace9c7d4ecea8337740510a53e20e00802000509709eb8447ca8e0fa,
0x180924c3d1d04acd1e9673907514c11991010002008548d05fbb4c64b8805a,
0xe8c2b59a70a8283e143aeab384315c3ac28100401005497095223e706890fa,
0x53a70c06c109d6132cd73ba340a0194b31010800008549f09d2d56a0c8b0da,
0x10b090100f716ea1556a21ac81a318d400400084213c6ec949d3654a0e17b,
0x73090d86b3b53a992a4180e241e208400080284a8aed6a5444060705b,
0x191a4bc149d9d971f15680622cd43000200802a4b8cf58aa487888b09b,
0xd77a10bba8cd85a85ce50000108401420bb70a91192a4878b09c]

set_option maxRecDepth 4096 in
private def certRRLRRRR : BTree :=
  .shard [0x867c32004047c5fe433a19202123eaff5b2d1381583619ae6d72357080440097e718b8c12c069834c9a412d0969a93dd25025,
0x8ab32d8b590328ed14b9b78758103493d2c0b1843325047701b11db24f9e1f1d63efed3dae188656f7320582d112089001004c8cfd4a7236,
0xdd18bc7361b5b164e626c000e00ac0da5506a8a8723010216760188aaea136ab461d9c702665c27a18de1774d6e3034983111614c10848014549719db1076,
0x22022b312161d11f814e57613ea4b257ed4c29d027e20a826198bb78af7d73645d59ca10308f8470002209023c07090d8e037,
0x553393223b26d6059669e0b1c2325348c6289de60ec9b12e71f9252a53608a0fd1caf3caf32868808c162618c600002643549cf1c0f7,
0xa3e144451d1b42e614027c0f34a4877a97f695a9f1b5a8832081ea900001180284776c9310037,
0x5c8bfb8622f1556086f808c78a6cba838e9216e63b2d0477498a33e9ab5b2e6f0a9fd6a1f672d9f3460051ea0700c608006a43548cf161f7,
0x9710fc2ef862629820d13c9a9a5de4542cce4186cf33f08d5a1bf5ae9539a1640a8886a6080040852a4f6485011217,
0x6d038006197fa3185ac91c809e127450215d336a637a851008ef0b8400004010d5284664b11098,
0x5d6101cf66ab94818dee0186ee90ec7c016b4acbab3d2a0511068ab80010804121e334e78b0d078,
0x8628af0d75ca22709d1c821f5a145860cd20bd2bd20c6cce84884cac2c840400401321375a7cc8c0f8,
0xe04d820100e24a1a2935b03856b359560d02c98c6bc280200800141ebb7078b090f8,
0x3b84d0659b7d03c482391884a1c8beb43794af141180ea43880000421423436eb4d100f8,
0x44f70f8965c34d3819302e1b62ea91a90599f4aed198f5af950005094b840208001425c27aecb0b098,
0x1a3c1d806779895001887676e7a43c05f1d89b94a9cc420772f1db994022679ab002018401521aa466478a118,
0x53e30bca662ba3ddc0390d87741ca9869cb9fbb58856e180a445443042000c01525af4678c110d8,
0xb9b9456080444e1be3a251100963c77c240cde32400ece4e17ca705eb0f1b9ceac45010afa3042018043527be6cad41e2f8,
0x9d31f682222fd2d4280084bbb99d23a0585207eb1c000042007af1bb25a6ca92119,
0xc3d74ba1d6186e4200f34622a1e970d214aa2cd0f1620210040008f01c325e7490c0b9,
0xa4e2325708d1291a1c784f0ae3b6240cc7a15c0100400098cd4a23a5490f099,
0x71d64a8662386d5b392c4c14d4585ab958d1eaa044224695c20020010991e13260a4e9a2b9,
0x36ecd8035f9a714004baa905cb7642ad9211ce001004010a1199ad589c905079,
0x3771301231165a79d395317a12a2bb6ac8d181e9,
0x2304199954028056603e2ad3d750f9577f2ce62ed9540082b405820000230a12e33d60ad19e119,
0x22d61573d343c4c3af7f36385adac4632f5afeca8702409916a1841080200a90df374c6cc0d159,
0x3f16024ef004525b5d95e26bf33a2281223e21801004200a92d9a93e709090d9,
0x24a1e422a6d7c862b7d086e5d59ef4a80851422d5c00004010a93db2f486488a099,
0x465523c5af13f1840ce09a8a93e33a5aace0b0a9,
0x8ad4b6ca182c8b5e6dce32d02321933210800000437cf172b4e88c9529a,
0x10a478d69cb87543111d3dd44af329a04858570108001004b8d11e365aad29a0ba,
0x6b890b8aa30d8d60cdd9d04d4849d0cc008020085082f9bae5298d9017a,
0x273a5d429cb4ed58cb808bb88800840008509505fbb6864a9415a,
0xa335bcbe25ad03d1fa7545202c3858e00800100547eedb243c3448609a,
0x20fc8570d3aa14ef94379dd8d9e888a2204b18e008000085495161bb524460705a,
0xf804e7c6210a2e921df2e6f28292a21828c10000108549ed98af484450709a,
0x2572d09f071ebb2baa5242c3208647a800802100549f2613a5aa0b0507a,
0x23ccbd73409be144c6a71168b51e00042000426427edda2d5480b0b0bb,
0x1d9e5a466e30177e2aca106e2c843004010002a4376d96a54878b900db,
0x7843a8cf35ea5cc75f1a1424c4c143000200042a4f92f9d315690b1417b]

private def certRRLRR : BTree := .node (.node certRRLRRLL certRRLRRLR) (.node certRRLRRRL certRRLRRRR)

private def certRRLR : BTree := .node certRRLRL certRRLRR

private def certRRL : BTree := .node certRRLL certRRLR

set_option maxRecDepth 4096 in
private def certRRRLLLL : BTree :=
  .shard [0x6e4d961ba364cddc6eb0211f18f8617a7a33d0d6a43756c91bbcdd40433e39f082f6f477a12d4cdda6ec0231f14f8817e7a2bd116ad07a7410949560ab155a0001fb0fd97ee0b421610b185a0d226374c3,
0x1689d6809028b17d1d720b625d4089178d2607e8e046d26a072526a43fe3a71d2b9c83e5089845b85690f8e146,
0x1d6600a7561d6c2d64b72e600cc63e6a47e7c60d8507c76e01bbc2be29710507a01a4050347a09f7cf9c2f74b6ac5a18811150c0081a3005076b0d0d196,
0x4ad0cf3c7781f48cc4cd084d1b794b214ccd45fd3db140492c0de069249f11a097549ef5722126,
0xe84ecf2182611ad0ac676490c5fa8567048b8fa3332f874aab1dce4cd386ea40450c0c70040020423c2789c88c0b7,
0xf42019a54981884015c4c8c2cd0c7274956e0fb2809190665fabfaf43707a4a80451c6060806180026466ea931f037,
0x1fff22b9543a1e28619319328bdf0e5a87d649f5de49ca224aaf3d2d5b352b244011c21700420008284a76c109a2f7,
0x9b241f0185eee0a2276b8d84f27b32a63ffa594b584cac41aa436ea941e327,
0x256080d30f6de9ac4ada9998e3bf45522c873a3916d4febf37f19375de343cb799cd4d6a3a88088ea17180401042a4f746070a077,
0x1b3144070d45d30cc2708c70a4b7c009b31518da8c91eddd377ab56020a445c2380000c4010df3c6ea531d2b8,
0xac39d4480b222859fc98c228942e07c5eb3795d5074f1102a4846380000802521fb35ab1119278,
0x24c1b8924f5498d41344dcb54194a2718efe178c0d2c2be6c54a5d9a220267d038c00080013213f6e9918d198,
0xb11cea2fc83c1bf025011e62622f9f554b5362812841c4181b15e3b6e8f9caa33102363cc42880208c0141f3b5cb130c0f8,
0x13237020ca4e2cc3b3043fd00bcd330739c718721b95cb1bed3a8fc3ee10bdebd5230408ea83880000425423b76888d95298,
0x210c1865af1fcdee67da7ad2a56a7611a95172864419a002100021425c676d9a15038,
0x5aa1a1101cb32e9e28b46ade2b0799d0064f1944e5aaf5735508447193000300421521bb62b9320218,
0x1ee90f8f7c7d83128e80cab1e9a8055773a9d33e8f4081088d0b002200421525b652a0f0b0d8,
0x24011934b9226e4d48827e8416e1a47da3b190bbcd1762d2aa0c207d63000108401527c17ce98ab518,
0x1858c83042388d7da19d4cc37e220b0abc2d6b8acc4899b233e14001040107ee17aa4e8068a119,
0x3c1dc3009e75f4c0f35722dfbacc0c882045858200002108f09eb864b4f8e119,
0x10af2b22a3475400414ebe50b55ccbed0ba0a08586c19c2000020098f192f4e64a8e0f9,
0x3f032d16e69e345a1b0194add2991e13c64bd39d2a9,
0x1420785ff478c43d8ba2653579d8b585045902b22000080210a119db8525498e199,
0x40c52f0d90f3e426898bca93aedd5e99a91025004799801004010a12a3bd76c1525159,
0x12a4399baadd02b4d927aa46b3b970a95dd708802b089800084010a8b55274480a92079,
0xc203c085124ccd68c6f42edc9cc2a888230a9c00080010a9161bb6c788900d9,
0x1cf497239626ca64a7cd1944df85b4e95a2bab663c42102a44c9c01080002a92ddae4064c11079,
0x1f8d0543d842566691dd9a5a3a5226ef8e5c8bd74614a402b109801088200a93dd335084986099,
0x59b9ca446066f45133ac1b9a9ddddcd4280a23e89800084200a93e3415278990199,
0x18a3676173560e60cd95c08008401004586f9e374c6050703a,
0x10dd877b70672cccb8f7567ac0a02509854c008400084b90f9e365688f9913a,
0x42051e8f4d3dd162d4cfbd6d01191107d0c108001005084ed6a6425078b11a,
0x18818a92ba1131e18a935ab9b3f3d6210284a0342c0004200850951ddb24a68c130ba,
0xae2efe1daccab689694031d2197f50a108000005484f5dad5068b0709a,
0x1bdb22b8f5aafa1dae90dcd73d2d3110910868c0000210854951debb628898c05a,
0x1becdfc079490926e8bd3a47552b3286017858800842000549ee9bb14a7090c07a,
0x2120dd76b8cbe608f09995a5be4c23abb2904460dc810020108549f298ae566488b0da,
0xd87627b86cad0636a42d1c6a00000108426477adda2d4c8501b05b,
0x6ad35943dda62ec1130ead022084010002a4682edb2032549900fb,
0x32e57a0f6a96c14a63b01619e6c5080000042a4f94d592b4270c0b05b]

set_option maxRecDepth 4096 in
private def certRRRLLLR : BTree :=
  .shard [0x1ca8e4e5310048c915371d0331a721433114783211d53b1d2332a71942f11178421287e712215aa70c5170f51a2c30ae2a3e63d03aee3aa81220ac1c020106119709e0b095,
0x252129280e9fed778e452e73ec44a8c7f5dcb90cb96fb31293209ce0bb584de13f8994f5d03ab50419796a10048200477cf0c0d076,
0x31801a4c6c06f5feafcc4b13a0940ca1c42c2103541ab8fac2f27299f405f8e4537f9be5ec0d746225f566e226212acc12240100d466a0f11096,
0x81700109dc189014996c1285e19a88e85ac11d6379c66df92ef0a6680865a790918000080213f688d00e037,
0x664c8a0fa2e8c67702353e09618f68490b987d0d88ffd95540aad5d78dfa4444058ccc42800100425c478990910f7,
0x2c9632ee0812e01e987323f8df8469174c8b60d3be06c9011448813684176d1722327,
0xe3a24341f13c29205a8b0907c23726c30e314663962efa8f5730d5cc93a4220c18d708400000aa3b6474a8f097,
0x48a9d70d303209300e185512cc6502588ef90e847db87fd1eb9db096420901aa7084020002a4a86ed91c0b7,
0xd0b4f63491bc607e6038cba59c45c2e881ddf129537ce56f0315216a8b8c0000400f9728465878c038,
0x20499b24683866482a79a2e8ac6609af89535b3563a61207c228001000211de2e4464c0f138,
0xd5a69fca0582eae924abdd8fe6f5b3ef1e01a40cd666bfea347504888cc585c460000012e33c5ea8f1b2b8,
0x3d80f24ecf78b1f90a423b932fc9315c9323c27a74d0f188,
0xa84614a875496f9689bd8d3d2e8de369020488c8b800008401421b24e64888058,
0x21a202162b9ca4e2ec39030334e172b2b93260145f194042008001425b23244588058,
0x9cc4c9a59713d03289ac1321306b9b4150de879e562641f01aa4bcb84220000151fa74878b14138,
0x80c9dd534e4880db458dad890d00a02653a017717aba86c602c7aca3bab84421e7ca800120401523bb64a4a0f138,
0x3f28284f9278758a8ae0792aeb6fc80a59c87c406346bd8d1f8f8d16b58312241aa3000108031525c67aed89a078,
0x3e13d62844444a0340f4ba0eb811a33bb534ae1d7768eafa421044df33043000401527c97ce97920b8,
0xc2b307c5f91c6dd0473a0fea77319b374b14282230858010840008af9e375a9918a119,
0x84f13acefe6360108528cf4eb96620c15ddcbd32e79dc98a51014877818220840009701e2b4c8cc98059,
0x1e326317cab5d257c1aca3da3b8b14d042525c5c2008008099198ae589cd0c039,
0x7f9b852af05a44613b637a97ace118420b181820000210a105f3b62b930f119,
0x31d99dac90fd8a65690b069d57e61679ca5085030199c01000200a11df3b5c98e95299,
0x30789c882ee2e303381950e69ad63b21520a8bcc5820004010a12e1365e8cc91199,
0x33f019663682725587942c738ab57b38541490b189801088200a9099aa4874b141f9,
0x3be419a05a4503279d25ed644f562a44087089821080000a91e1376468a8c039,
0x38a09e847280407eeb2901149d1694c71e771d53a818210ae41841004010a92e32b344880c0b9,
0x63badfc084b661db2cb9d166784c5ba50a8151685c01080000a93e12f5464b11099,
0x10ca84a235c4e20fa28c3f0f84e8cee7e23110a9129d1c00004200a93e53d6aa90941f9,
0x21949fbdc5a55993749a0baa6d02832af10008420004b7cf192b4c64c0909a,
0xfe47c621c348005c0c6ce18b7cad09eca08e122977b08008420104c8d0dbb04678a8e11a,
0x68fa018f3d743dd7b38a89542085c84c00802008508d0ddb8324460705a,
0x48cdbf8a204edbd24434e9b30f0e99941b4454be1200802000509719826424480b05a,
0x12d25828e4c9c25efaeaa26ab0602217788810802000548ef97294e8080907a,
0x89e85a9a1499af4af47f1810442a358c10840000549709ebb4c74a8b11a,
0x8d94df10769e5be6a43ed645204708a800802008549f157a64064c1105a,
0x1e7654329bd59984521b23e40800008423c27ad17aa5088e9b2bb,
0x2a64bad097a623522a9434d441d308400000284a8f05db260a529e21b,
0x259ae6b859d4fb8e91a152818d502004010042a4f7ae9ab3505898911b,
0x6163dc71aaa6951b88c4580400004214254776d571d346078509c]

set_option maxRecDepth 4096 in
private def certRRRLLRL : BTree :=
  .shard [0xa1506937b816ecfe0093006c2bcd38f772e21fdc1390983523d80b987e0052427cd36f672e19f9c1362409900940000e706fc3a005a10686c041e0691525bb4c4,
0x33ca4b51164192580bbe19155a2b341489018f0ba20d4ae277b08a1245a0011d11f67735594acdce02110b07300848000435c90e9b1b6,
0xddf478206428cf9f4343a66466ef4846bfbd6688f933e19845f502d2cdfb37f9d3abab40c84a10b82c000c21015096c9498176,
0x1969e0c1f14870fc14441d627db0895e494c7ad20ac28ab62856a7950f9e15372bc758488905616020211041f3c649cf0d097,
0x232e0de1e51079f4219601f03da08027d23b350cc004083b7ac1e44352488090c7,
0x1a9d57049a5af357c2e827866340c02ff24e80aaeb189ec1799986e4ae6a16b67287f4b66650281ba0610821088283768a9112177,
0xf6f71d380505f28a64e1b417a4c4567410359310eb78c4e6bd7cb888e3c81091f90718020000284b84c9595217,
0x3e79ac1a5efaf78417fc1be76970e22be6f479e4219d123acb93ca56e0041c2b4080080842a475490f110b7,
0xd6361b2e885a24289c5256d1505fc26a9f6caa660f02cc8d6afe75e125411441a706180210002a4f8cd9497297,
0x1dca09a46e0d3d4e01c6373ab70f6e33a066439cf4e3cad5b28e82c424694288010800119e2f4e74907098,
0x17c5d0ae417a40c35d9bb70c14df866696a4afa2e6eaeb7300a121782b0401100212de333c6cb05098,
0x5a5982e662f551cca3d149c4887c20a19f5b592b59bd2940220886b80100042132343629ce8e0f8,
0xd4d44e44464e29916ef45ad3a6ff94a410ee97c39ae99a869498a465c4840000029420b8649ca8e118,
0x10ce7ed320119cb890a7a68eaa6c65a282317037761ac3a9fd9dd24448446a83040100061423c27698c88078,
0x114466561b95c84d83af4e7021c72c82a06c80856944fad72b0d1c94246e0b80001840151da95068907098,
0x1392a7f32b977c7681e412a21056ecd744fc2910453f30001084015233d76b5528278,
0x106022295e19c0a888f12ed078455434a9cbb542cd0d4f09a845a0ceecc004108021525c24668b11118,
0x69492f5e747426a936f8830c99142fc4191aac9e3f4aec39c4f2042a4052b840100101527c654990192b8,
0x6e64ce28dd3646b24cb9ad5993d0b1726a5078a0ee0a40008001086f982b3c70c0d139,
0xac487182dc320293560d936a8b49902e664000002109109c294e74e16079,
0x5aa1846a1324d82af942e82e0a04f2972f65c402990f1760010040109909baa4c8ce9c1b9,
0x7d08c046440d877d45e973616679a271436d2bc3cc9eb11ed1c450f206021004001a0f98274474908079,
0x6928b2e31641c61a4a3ca935c25fab8132d045e16401004000a11a1bb6cb4a90199,
0x6f93c18eae14839a0a2c6e4b5cb774d5dc8410a22615820004200a12df2c4664b14139,
0x11c458901e0364c4b3930b5ba4238447ea1800084200a8fdba33a58805059,
0x3d85c1a5464944d94fa03d79c1a3eceb4a85201199c00044010a91a1a73a68a920f9,
0xad076193c9a86a07469a09cdc23b956bb8ae308222e1800084010a92e0be6cc55a0319,
0x5c31149fd07cf4ce40d8e3f1d3bde66a3cc810da45e42461000000a93df325698e97199,
0x3f0945cd6e601c06cdc0e072844e8d5190677982ba77ac990a534c12c4b8bc1420188400a93e52f3460507099,
0x1f45eae7a3796b7ea6585dbb87bbb3050ca910a60e000021004784f5a28446ca9309a,
0x2552aca321ca1ca9a54b917d5d7382170114668108020004c84f1ba63e6488c0da,
0x3d995f88581aea5b9699324110366e8a10800000508cb55a7426090d17a,
0x3a059325c795d350d9b028891560c108020005096f9db85a8868b09a,
0xc411b25d508df1bddd021518328c10040100548cedb313a6898d11a,
0x6fbb261e0ae67afd557d980109422a2c108000085497055264664c0a07a,
0x2f278f177670c54c85ca656b84171835e0810042000549f05ba8444868c0fa,
0x9090a492445379e066762b05212305ce00002100549f2a0b56490c9309a,
0x24dc8dbc61986a71a8589b0e20ea20040108028477aed930427870807b,
0x739869bae075f0349c7105832000200842a4b7cb531f326050709b,
0x49e95a0654869d9137dd5a8185030b32004010802a4f9515ab23c6498709b]

set_option maxRecDepth 4096 in
private def certRRRLLRR : BTree :=
  .shard [0x26005e326ac628fba2c975d44a1a521e7746bb54bce8e181bc27c06d03e79e3b319e088e73e813de84cae646931d2bbbf60c87bb46d58c907d0600018c640a8cd0131d5,
0x60a94fe73738d030b8cdf970b85f039bc40d20851f38bc446126477613d55cba4cd3d490405f22c400422084b88f14a2076,
0x3f6a16ce62ce38761fd0d405ce978b098c9cc6c8b19a44b7122e6dab4a655d3915cd5486dd323126,
0x13aa2e4e285092aa9f0a4638d32f50c2f27f70231be567b34c93a4324333d500021001233d70b53a43d7,
0x12104022507143574bee4c7323116b00e47e7524f4a4217ceafb35c301cc91d6a6cf78ed011051b82708002480263c64b5392097,
0xf20e79653a11994b15056b198dcda6251f89b4175ea5f8b135043dfe2e5725c9e0a8441a54700428010284676a5091097,
0xfaa39ca46585cf5a008054cda8f418fd1178e4a6d3032cf48b8ad5d93350b088c98a000011842a417ecd016057,
0xfc85e00f9a1ace3e04c9901fc0e28ae997c174d2ad2278781b4134b19650949a6a4b84ed920307,
0x6203252c0959e27473800e1c400021c256facacd0d57368dcc28211a8d99380600800105c334e8890c078,
0x36bd03b1cc2d59554cd6bb9714c56e71ad46b1a20150ee0b8001000211e13d709cd09118,
0x154630d3a586543605091033606accadcdadce201220c08b84200000131ebc5a8cd16278,
0x112135c7d0ab6dcbaa3600fb6d52841530439d6b7a9531f735770222054e438c010000141dae4464b90198,
0x1235ce878d0018b9985d0dd7acbea6176fcb16ecb30312044c13082000421423376878a90078,
0x4c26971443208000d7cee4809e8a8ce5cdeb04290257a43040100401425be76d961d2b8,
0x2710d08bd3239c744ba8f3918a0c12cd10ec7b2e3518d3c434458100004215212d548cc05098,
0x2474ba676849aa8e50b120f2661b442cdeb2c7a1b9941101694b8403000015253b485c68a078,
0x12427bd8671db271f46a2c7cc202fc889b6669799cb575e1608a0254a830c0000421527b76478e11198,
0x1c35450f66806cd0537912f8dd3688604a809b0827362ab4fd2efda4214087943800400421527ca8295217078,
0x5dbc5c0e2b2cf683c2cf209e14bceef489022a7358200802008d11c2a4e84e0d179,
0x612c6e6f592de4da6837e2a10e043c1b72325d63cc168223e6a041080010971a23c6cb4f9a219,
0x8800d665d0e2c85f4e78e6d4df5af4029501462a1c01080000991de2d446ca88059,
0x26e42244be95e8bb09b92492999695728d6d58b1dd012a220ee1c0000c200a10deb360a8d92219,
0x437e3b224703dad54549eb9d19d864210461f9c20000010a129db55884b94059,
0xd506ce8df3f0610c7638861c5c74247b2eb9a5546c11013a7cd020004410a12e32c4c74d94179,
0x42ca9f8420b46040caa107746e60ea84205637435c00080200a90d9aa4e78c89119,
0x9a47273e198cf1273955823699bffbb737ce7c290154888851c00800210a92a2bb6478c97239,
0xcd2642b5fccc076963ab984a55d9cf59856ae64231405581803004200a93d526425ca0a079,
0x3ee58924187e20f68d38836170b49045cc4f7665dcea11020a915c5c01006000a93e2be6ccd69e1b9,
0x135f5862828a169c318ad6b9ad01aa0231ac000401083e70bd4a74474a9209a,
0x6a40b80660de05ac1f72ac7294a8291a50e000020084b8b11e324c6068705a,
0xb6d1d1a711e86f4dca5665ad91804862f2a00002100507adda2d4c7c80705a,
0xfd67bf15b846a0a65c59dd6f8f400c2910b50e000401005094ed9293a6899019a,
0x291e11257f6ad91881b684473dba07abd591122508322c108800085476d94a83c3c58609a,
0x49bdc99095760044c31ad4cde56e9dc2115003a82c00842000549505fbb4278e1719a,
0x1294b345a138e0ec55a5ae6b45440c82e1a21ca00040100549719eb1506c70b11a,
0x10c99cf3ed1506e5d6e7abea28440511c8ce00002008549f19eb666b529c29a,
0xeaa198df4546ae1a9971146c00000108425c67af19ae4c84f9119b,
0x58f992f7649d82b20c8c8629500000084284b8b09b336094d1003b,
0x95b11657eaacc630d8260f715080200002a4f8cd95a83a6898d11b,
0x970820b752e239a689790000100421527ca7ae9aaf385048705c]

private def certRRRLL : BTree := .node (.node certRRRLLLL certRRRLLLR) (.node certRRRLLRL certRRRLLRR)

set_option maxRecDepth 4096 in
private def certRRRLRLL : BTree :=
  .shard [0x1613049cd227c72a89c2ac170e023890ae0405b127494afe4bc21b86c43ea132124119904247f0abc5d247e867810f1ff2ac97651ec55826202631e028144,
0x20d10c8020251641d17e775b575f6e8312091524a390225443b359e03fd275289d234a587c3bf5ea0d12086,
0x3670005e78f9674e1ea1dd47d260b0ba83f62d20f189e0f81161014bb4a31605374b2e757e5c621f38990853c42c1100a0085084f5617076,
0xc3f8aa3e20716ba75f18714708c9a10a3bf96c20853fac3e974603b4bbe767ad50f4c8e72c04a18a0c2084000a549f296980d6,
0x28339a010e68633240d993e570e5b4ddbc4516c64b2334289da541ab58e8ef6890a0970700880084243d70cd396097,
0x1505ec4fc13cf0a2df8b2143d011e1944711971cab695d18a8fd650284e70608422000264784c96a7097,
0x1df5c2c53551c23c7c24212388e5780729b0d3aeea00399958f665aa758144405c5700401008284b70a8b0d177,
0x9a621205f01d901f45e41dda5c200195a83c98e96275916a0751d8f87e3cadc890883357000040c42a467684b91077,
0x1b41f3ec7917ebb01aac3ca39f0f345d500b76e4a7fd350d545cc438880f2a004218002a4f7cd959d2b7,
0x4e620f8f8c55828c04c91962be3396255174294c760d696e2ba179220621400010042111f2f5878c8f138,
0x11a897340d1ea4323262a3d10e450824b41821bcbeb257853368e829948660c888008021221b36088e111f8,
0x103603f71506f21d0ee707ccc493a820605d84ad41f2b46e6736a5d61422046843102100403322bf78dd31f198,
0x98e4e544222650a7818ad1cb8c1b39502ab21564480000802141fbb2434486098,
0x68eb535ff925783f29c1dec02f2a723356e548deb4043226a1a840000401423be5a589900b8,
0x17e44412119187155732167d1c851c953677c0b937084455cf7eba16984454c4808000421517a9505c909098,
0x6a4b211a3c6a98fc277b1a667456540225ee440421000015232a4e74e15078,
0x21e87410371e7af18ff67d257139cdfc7cd666c176a20a0a5113806008001525be5c98a87098,
0x3cc65531893766359832d551af2865bb0d23546b7a6a1c5705094459c3804108001527c27abd5282f8,
0x3153bed6243131a999ce0b71120bacc932c84f22e00108020084f192b4e74d15099,
0x7802143d0279eee4ba54247c19da0aa5b8e88961b0b8aa40100020090f99ad3c70b05079,
0x23db0c3026a7c866c4dabaf294c09120ab180008401098f9bae5298f95119,
0xae12fc5cd0ecb5f1675e83b9afa5081144585c00080200a0e17294e68b09079,
0x42c44f1142b04469c574135ddba88282870a5c01000010a11a0bb5c68a93099,
0x20c40c92641689b60730380a7cc594693bda2aca2184562e020080200a12dd9d3458a0d119,
0x656b915de093a183920656efd5ef88aa108447045821000010a8f5db63a70c0f0d9,
0x31e85caa2c2a8406465ad440d02581d262ab5ecf9135662094234e5c04084000a919fb75a90a0b0b9,
0x60e6168e1a394c0a332045e2b52b9bbb8b5fea0a80a83221c01088000a92df3b4c84c0a079,
0xafac3251b0cf6953a592a1976f58f3b7484208a06c21801080810a93deb66695008079,
0x20bc95822e3f347d71949a99ea583ed1a6a736428a10b2b1801080010a93e4be74cce85099,
0x7d78fc97d6a3d02b725732e101998d08100001084688f1bb15c6c88e11a,
0x4e22c591601dd1dac69994884458b42e008400004c7cdd9263a6c58509a,
0x4d037213023c656b9bc0dc9c2909611e0ac108001005086f5bb054588900fa,
0x862bad91860ae848d096edb315888c980ea,
0x8939c09802233aa9602ffd2e79a801411bd62c000423005486f9dae446088709a,
0xf7f18ccdd185113b91ab29ab3200d834628008400085496f57aa508c90909a,
0x8fe0603ee5cb2a89a56a766752e46828851630401840008549ef9d334a80c0a07a,
0x13e90d0978a3d750aa5f3301701670aa10000100549f29eaa4a809890fa,
0x20f272c5759b20b54436442ec11950040008028437aed7223a5ca0e11b,
0x10542a630eb8d15a8130a36352004200802a4a82edab24278e1807b,
0x12b634f2532a628dc6bc1c4e4a807852000210042a4f94f5aaf4878a0f13b]

set_option maxRecDepth 4096 in
private def certRRRLRLR : BTree :=
  .shard [0x1f17583409cd126a568a7193f2a1b48511ae220cc67d04ce611470e16192c9f7c0c772ca310e98777a0f561f145,
0xe0e2e192448e654642b957b59e08a3086c596b4eca4ec264b164f781ab6bb8edd8becad8435a52183ce8a00282100487acd81a2d6,
0x2624b789b12d280134f43acd310f58ec01021b138985c4301af0f8352d4319afcf8d532547ebc505086,
0x3607323ff454a09a2d03358e88d4b0e618642266cd5ffb049a46b8a1c011671f9cab90ee7bd8110629506280220802234503c586037,
0xe0480c18b16f5c1c3a94d9b1ea0a649652f2d29164f130fd3bae070e3b31c96f356628c53a3b9dc42111b90611021004262c485c90d077,
0x12be7d013ac329ddc6a23cbccbdac2bb189529a7ced8c7c5ca42282e4572000108028436eb5105097,
0x17b06149bf50480e9d9b3315609e74f64c1314b0b1caf64d9a2e854011c627080001802a3e6ec8f98237,
0xa1080409c20c86bc5047921d183d026e06fb84d6252b10cf43faa4b7ab95910c7,
0x43483785712249b6bf40e8d3921760530a9ba739ac88a047d4b040100400fde29467888e118,
0xcf12840eb0fc494c428ff88ee2881c3b13628bb1f4397d4f5ce162988181688b8441000011e03c6ea8f19078,
0x1e6154c9283d835e14f0408529b38ee2d72e631fda8a202944339000004213192b4e74e0d198,
0xd8136896c96688442f9187556677b3caac6949b41ba64674a94148,
0x355d438d1683422d9df016027b26ec70d1bb950ac24a7bba720b73d0c6b168842a344826008001421be5cad3a2038,
0x953a3c80684466863581e322cc5691485c3eb3b4af3b14042446543040100029425b864b5321098,
0x92ab69f2d10a77584ac93e0e0658106d4e63995d488fd66f5f277773953ba405005283304220040551fbb6cc5018178,
0x2f807991dc68922287ac6408b797a512d8cfdda5ae4442286943040208401523be768098d158,
0x12cb3572fc0bcac093d4b44e0f58ebd62842215c23040008021527b25298e98078,
0xe1522904392daed027a91962d18b4f0d527ca74a529c268,
0x7b72cb034010844f489b47c6a26262bcf64fda64280872a18010882008cfde375c7c709099,
0x6c324f956930e6224bcd9b7ccddd6660a10a41419c000800109711f3c5cad1910b9,
0x3853041c800275f20cdd6ae5a3bd33a702a207c05c20080000991a1b35ab1385059,
0x1a646555ee154a0a88a34368d34f64546effabb3321420c0a0b9c28080000a109eb4549d115219,
0x113a73387b0861a6cd094be8d69662d699752d1ab4cc0e120ea1000084110a11e1325e84d111f9,
0x3b316d863d95ae9c696343c1ac707357f0535898a4267eaa402080200a12e13d6cd17a2099,
0x6ab1461dec0a935225aa87a3645d5e48150d12629c01000010a909ea74480a90079,
0x63d0d6bff015eed6891c2fdc25c299575d836708052879d5900004210a929ebb5aa929e119,
0xcfe50bc21169ab7acaf4511081239a1801004010a92e336627cc94119,
0xec74d8a15c451828fdba304821579d7766448222aa07585801080410a93e13a66a0c86079,
0x154c2890bfa69156281063b8d89d589cb72d4cb9be214042a605800084810a93e545325c888079,
0x61ab92d86d9305c92a039afccaab315a87210d903e28100411004b84f5e325aad09f35a,
0x24c720f3ce2e7d75d4bced8965a420b1591b888000021084c8f05e2f4e78b0d11a,
0xc139a903e2eb9e68d7ac0a10a03d18c10040100508ef99293a5499019a,
0x116e5d6aa01354d4f83b9d7928095602750e00042000509719eb66274d1417a,
0x74a3dfd450f5655903d9e0a834a8a02c10800100548f09ead5488f9509a,
0x2d601f869081d62ae685163066a1af72008400005497199a94874d1529a,
0x60e2de9b9637c16af5c5bc2a84280a9cd8e00040100549f1989d304c68705a,
0x92d2f6f4d83729a623b10b1020800108025c078d99a23e64a0905b,
0x1872f1e2ee60293608dae98d1de2008400004284b82cd726426068609b,
0x9d8ac9d8737e70269c5605303084000002a4f84f55a63a5498609b,
0xb0e02ea32b2171b48e5c8000008421525c56ccd69f346068a09c]

set_option maxRecDepth 4096 in
private def certRRRLRRL : BTree :=
  .shard [0x1621f4a7c676cf64d1c7c086012894f0ce99ee9a28f890c42531ad8d60e0470082e5482b15588f3479ab345fd9814d66b9b480254c582410420484b5423095,
0x166ef491b7807a63f1087288234c5c0734a2297d8784ca8af2130d88f6d74d970dda90b037ac599222d522ca74683fa1d5a101454ce000c0312447cf19ae2d6,
0xe70a805e08123420f3a6601cf1508bc50266851e7ccc58c019809352a7e635a54ebda80503e8cc30800120543e68b8d196,
0x715c4946468a051a2b6055699c20fc1de436c554b982cd5a4b9e14a33f165518fa5f0b09e555e0e0ccaf9400441188203c6678c130d7,
0xffa2cf69dce1a0e86c91e2b9bcc0049a0201178a4071e4fc8d3706694d5356da210a8b8080a100025bc6c94c05077,
0x9292e8480655d6b20279a851e839a8af5b5f1019a2870a1ea31b7d043a433e2a9fccafc62af40c90c2099818823000283e70c97a7257,
0x1032fb003925e25628c0d52c049f2f671e3c9b0b9ea313a159db0a6d5dcd5254808c117000011042a2f549d21e037,
0x8c414aa6143af4f02e8d28cdf999d891d08665694247e216f32634509b5ddc0ba1d42cddea12228a96081230002a478490a0e137,
0x922b196128b2579514a0ca271b35827017ac268503a40dc185865ea26c29bfe79c5e1a3561188199070a0200082a4f94f4c0a097,
0x34c2b24d2c17625b82b09f25cf4c9b31185c6963b1e1b95512119ab0021088011a1c078dce9b1d8,
0x10fd610c3841de9b2476c75c1023405599e2c4ed2e0c078d979b1a8,
0xf192ca3435075bc7f10c3349387c2d18c1323bd6ed1696088,
0x43603b33130ad10c190c00d0533a36b2376a895e3a828c4243938402004014213b5898a0d0f8,
0x3fbc7440eb37f0b847ee1d51d71b6130cdd75ac023285fbd4ba3495846208f3a38000004294254176c14a1358,
0x1562b68da204510419dcd800140462fc6e6047ae71d5aa22224421380210004151eb3549d212218,
0xe19571ab5c4e4ec348bb106566e2c9932ff402717b0dbb95c5c017d19fabd0e55a908157d4b042030021523ae567098c038,
0x9843389b813502c900923ca94ceee343042b96cce5ea1d58458216284002108001525c58498a0b038,
0x24499996409e8f633819f0c5f13a17234080727940101f8c51d527c674dce0e0e8,
0x43164dd29686f8ad5888d1e5cf4cc145aa354602008020088f19a72434486079,
0x6213bfe6b81199799de506c4d6677348d0a106e8582000401096f16aa3c64b14079,
0x76a4d425a92566bf64147574753872b42d846c1879a1001004200990deac4e90d12139,
0xb40131516955c770a9a5df3cb9d625ccf4b82759e8192943215c00080240a0fdbac4c8ce95299,
0xf06b82287c7fc988e8020487c5aa3a8e6cd7b4ab0823421801004200a11ddb662c1119079,
0x263a127630a0106e6e040e981c9531a675d66668422220f9801004010a12e0b24c54a0b119,
0x5bd909aac81c60ad87209e40da5c5aa97e51101905bd26a1425000000a905ba2406cc0d179,
0x40565f86ea90dbb48f6a693488971131c9f2492e44d63da32ca8f1a65c87ab0402180410a91df2e56a0f96199,
0x1cf45d646eb3a260299647c4d55578ef475cebd1a10240ca7421c2000c000a92e13b64b4d0c0f9,
0x46d87f0b41088933f56f5766b13c2244822205820004200a93e0b25690c92179,
0x1a5627504488456966accd60c1940a4e866421000000a93e53a4270a07039,
0xfdc5264550420e5b947a3af024214c5884e100001004884e16aa4e88c9517a,
0x2e81b28344d420d662b0e783b9851054997e0c100400084c8ccd82a4e78e1503a,
0xc126832929cdae9cd55855f11202e173e0810042000508cf5db85a8490f09a,
0x6196fab579444eb23381ad5d13b7ac44a4043ac2e10000008509709db23a68a8b11a,
0x9f60a117e3775028e0d6a7a3d782a1214072ae10040000548d05fa94e84e1805a,
0xf7c527456354cfb4caafeb13bf22202509708c10000108549705f335288f9c19a,
0xa28517aa71556e2d5adf5b1c288110268cc10000108549f09b2f4a88b8803a,
0x230994726b8f2c30e6460b2a0a6bdcade263032233e66a00801100549f2a2ba6abcc8705a,
0x25fc22c29ea5bd6d0f3c8c222888990600001084284a82edc32523c58805b,
0x17d84f05497d69a9d2a62811ace02000210802a4b8cd99a9345048807b,
0x383e170fad70b511459fa8002100401323c164c15a43c64a931dc]

set_option maxRecDepth 4096 in
private def certRRRLRRR : BTree :=
  .shard [0x28806c09e41a4430a63a29399a89ecc72df788cb83e20236b14bc4840063a571a434e74220672f425e6ca230a93d51e025,
0x147a4d82d0661751cd35f2e1ad5ef054e08110b50c1ee809a7df5c3aff194cc8e9b74c84dd49c066,
0x315064abd60c6a7c11341fc00199a0f9644f91741cc1a218977615f9dbee0171554970998e0a6,
0x3b4a4161fd8c5cc31fa4e5d33a3c4495f15539c09dc670d65ae6483288d5180002008c23bd64bd41a197,
0xb4c0a941118e246e3812c03f094bf199256a88d96cc1420ba49a6427acd6aa2c7,
0x8c69cd67799de17b2974ed8d498ed0838becea525c5ed4f62f2bb1696a6fe2410141ce60940008028476eb5315217,
0x54230b3fd665b152454b09d08f18c65aa5e9614800938c4fea427ea939d287,
0x2a1c140bb611321066f2c7f71112f418cf0e51daf2eb1a1ac7aa843250cc19184000002a4f5c68b8c037,
0x1c4c97a959457c6610e32f07d3c9c016b475d166d1a28844612b40010802109fb35aa94222b8,
0x1402c8212f3670e086739c628312344f81a99d513d687a1d2e35a11a40cc4504201002121c2f5278786098,
0x1fe65ee85192714f52ae8bd97386fdcca3baecac0da20a221c2b042028001320bc64ad385098,
0x172ea232cf084189eeef208cc9e1728ed73220c281bc380000042141eb75c99191098,
0xad676d6931ba822a9b230ea9776cc832b99885446e43040000421423416ed0d85058,
0x56e592524328b76245cd3858b40dcd717a58aa0502c654c042000401425c26cb558d118,
0x11b88b50e19dc0ec819f0c52660c8b983328e22faba92ded2c0508809ab0000284215213f5ea4e9c2f8,
0x4561df4e2e946126e6ec5dc49a35e9bbcc981b33d0ef0f28d5cc3b3106214cc8b882100001525a62a40606078,
0x13c1c4314260e162e376f8d368845723aa78b767c44068517b03842000041527be62b9313098,
0xd9a6d0681b41949ca4b78dd926465480c029,
0x253760af112e049f7de0ab0bfd9e4e1e6ea9bcaa800861158030042008ef9c325680a93119,
0x1789d782f507e4b0b38f436a19bca811185521821000200972213c6cb52a3099,
0xbb697f9ce1ec0e9671bdba26c247b213a2400004010991e0b764c109f1d9,
0x64740113c33042d2336a86f49bd7ab00a2a044e89c20000010a1161bb4c74688059,
0x5570b8dad73c8a75453efd67f728b39754ead1824423321402004010a12a1bd76e0b8c0d9,
0x6f033d8cc4c55e7b8af4a8488a23d19800080210a12e33b62b090b039,
0x246622541fa4a55935b3633ba500da043c6021000010a90debb5aa0d161f9,
0x4ad97ea7248e05c744c699e5d669aa6d020a63342000004210a92d7aa4c8cc95119,
0x4744de484d0283f921d7d3b5cd463a28832cd4311e009000210a93db1e3260486099,
0x1ff80a758e1aeb2753796ae1c44154221a1c00080200a93e3366690c89099,
0xd527b6c15e0a313af2ce0af0308a545852e10000100427ecd8295088f911da,
0x22c467c024a81df14ff066f635df56e44513021908c008422004b8d11e2a4678c1107a,
0x7fecadd3e631d28b1d5a168b18857b50100021005082ed92c4c6478c05a,
0x11240a20a7518aa377681c7ac42905234e0c100001085094fddb56078c8b11a,
0xf8e10f1d20193822a5576b9304382175c2a00800008547edd7263e5480603a,
0x1351dac99d65850dab20231a7e0d600042000549515dae529511807a,
0xd98619ac88bcc60d0e485ed7f7a8b1220a1714c00840018549ec97a6405478805a,
0x5818e42224a835ad3dd9d2182943285818e10002000549f25d37529090909a,
0x2266f08795c916aee218c0363e0d50800000426417ef19a9445498e09b,
0x51268fd16b5684460325dc2c5080000802a426ec94a43a68a900fb,
0x1e5a91fa885f254cc657290d8cc44004010802a4f8d05b294280d180fb]

private def certRRRLR : BTree := .node (.node certRRRLRLL certRRRLRLR) (.node certRRRLRRL certRRRLRRR)

private def certRRRL : BTree := .node certRRRLL certRRRLR

set_option maxRecDepth 4096 in
private def certRRRRLLL : BTree :=
  .shard [0x431a22028851b430e22428a5198d76496acb1ad489228084c15c430a22628b5190d72494aca1adc89628284d15c8d6a490ac81af48a228885015e2aa9fa46098e024,
0x2f3dbbe5a289fc67208cf87087943804100381c17616c45e73b54d64356a1b81e9efc46671e55dd103403aa0c000464083e68a5017076,
0x5ac2841d9889be897e7e61d89f40b6937e40303f0bc80db1a4c76a54d5ca507eedb1e226,
0xc18070e301f7a2958b71ef668ce1a0769150ff048d0347366b6a7fe1704ef764a8607ccce5486549f09e941e6,
0x23f9c6ac357be8105ba873c39fc73df790df1e7be065aa378839116c27a9b1e8f6a838852118a9701420008243056a1199157,
0x21b32ac1ec3bae12396a80d618988232c7ac2b6341055bc049ef4eeea9caf88802b18a8628c000042647609cc8a117,
0xd166fc9aa82305f41b515041ec88964644bc69c50115d1935f8708988343872ec295b1adcf18098909a9620001184284b6098e90177,
0x121927887be6222d76f24d1d320b70074a8bd184f7813624346ad7b35338533a88650e539000210602a46529ce95257,
0x3ffa33ed292b40009f3449f2ae29f583119b1d6429a6e268b9bb4286a4f7ad96a0207,
0x14c2138942b5d0f64a463b59081c5af607cfb1098bb3365d5e81a04250a8730421000050e03c6ea531d0f8,
0x4b74ae00746c0c5e0fc811b02708181595ce3b3d61423140f52b8400100212213c5e9d10e0b8,
0x2adb2a4fa99c2c924189860398684dab3b2eea16f2841407c23002508001321bd6ec96a1098,
0x60b0aae434406115862c8ee60d6412b18d629c3c533be26c028b5f404220800141fb2589cd15178,
0x33ad33ced705e97b86aa3de0b698afcded7c0ea04288ebc3840000401423bb60a9115038,
0x5a038433e181e6366bbb500d80bd8670b1b98af425c682edb31608,
0x518b0c59c67eb4594548fc6099415153a17d1966593309d52e98c8c35aa203548c8c840010021521be6ea4d96218,
0x54b2575024cb85212bb9c68e9a137a1a5fd9525bb5298e14048,
0x3ba8cbd8c637f11186d9414b29287b149ccb392e35e7020422ae343040100821527c26c88c11078,
0x42f7d6b3eca5874a5df047083ac4551d16cd4a0b828665c542010001080f1bb2467888c079,
0x71c0acc47da823ce3444df83b746660fba8aa0a12645c2008000090c14a33c58990139,
0x145643d5accbd0c722819998846472ec174733e5fa42012321c980108c00098f59b04e70906079,
0x4afbd482c0962473171d56ec5a7af6a0829113085821004000a0cd51e3258809079,
0x11ad7c69b259e419a08cbdd9452f721ebf3963a6229006c09821100010a119fb76899190139,
0xed64efa1f979d00b5b686f8b1067afc5cb51401514d5c20000200a12da2e5698f99239,
0xab11462f339f13fca2ccba55fe961c13613238ca001004200a8ed5243c5888b0b9,
0xf0b5051205a8645553cbeed4be6434fad64345321e22020004200a919d9e326088b099,
0x12bd0da18ec6888c80c0ba118d9522ced65ddba842042a7c1c01008200a92debb5480b10179,
0x18c89196c498417a259cd563d9e748a142a2227c1c20000200a93dd37624480c059,
0xec801f3c6881e7b34830cc53ba4af5c5f411a4443405821000010a93e3416e84c12079,
0xb4281530255a8f5938cf06b36b2b40b48875070008403004682f15a7346090b09a,
0x155d33b66cbad10ce62faa8ad5b02c305c2f50a008000084c78cd71d364c70c0ba,
0xe211163565a5113776b0d6f051100c5702c100401005084fddb0524c70911a,
0x1b12cbb5baad45e6193f1eadad62a0a8091e0ac100020085096cd82a4c74d9521a,
0xf7e046215ce1e6269f333dd5ab8479c2884459c64c008441005486dd926404048705a,
0xf30c39058d1fa2b3676901a2d103eb2100400005496c97a13c70a0703a,
0x2fc04390935f9a0729082ccbd794cd9141a843ba2c10002110549ef97222e5068807a,
0x6aca0e3d95acd57b572981408918c0e00042000549f29d2d404c68a0fa,
0x72c2ed5992363030a5ae2ca0300001004283f76e19293c5470b09b,
0x107baf2cfcf2d5446710c19c14004000842a4782f9bb23c64a9411b,
0x10435199f60c77328e1620a52157084000002a4f94e9ba8324458609b]

set_option maxRecDepth 4096 in
private def certRRRRLLR : BTree :=
  .shard [0x132c4070f06d1880c97a3d8858174c56e7ec278add8f32004971aedd08c88e99fa12996283f646b0a479cfef98f949f085,
0x1b6d2d8834c740ffc68b5db076075ade098701a25323210d42c7d70c05769abfec0511812abc8508cc96226,
0x8bb91ecc607d92529860f8227931bb9354ff38655dcd700061682b4977c9d8c0071d23d1788e764985476b949a086,
0x241b1e08bf85ca454480882915475ef251cfb744e8c29010a154541882380435c18161b3e72f7464322994f182804008421bc6e8cf11097,
0x942169045a68c67b952815aa9b5452e890d02b918e3956ae4ba3756282208c2160800300425c678d96a3217,
0x6783391968cfc726abe559e99f2c13724caad9f336ab8e715717c8ea09103c1c408403000284276b5616077,
0xa0825f31f8496d4f55b0211da658b500238e5069a50df9c32a3d76a9115107,
0x2980ce1c18d944349fc5f08e4c035898d720d2823b8ffe8f1cb968195ab8c234858b8084410102a4b64b4d90197,
0x17cd94a2945fc1e1811b05e91c8e9114ce3f291aacdab73583676bb1517b5f7c091302c430c2300002f9e37447c80c0f8,
0x1e785f239f93c9b2244a3bd6154e85ca4c7c31206081b1ee143e3cf5229417d130021000291df32508490d118,
0x85f8f8cb62248754acd5cf51e07b92a7deb05c9dcc477232140e08b8041004012e43e78d8e94078,
0x76d38907fc7af366bc9c0389291b328c0d7b5119ede8aa0ac20c5838400004034182a465888f118,
0x100917aa6c532a9052e921a9d9a77e584b88058df9b52f276230200cc8b800120401421bb64b4c94118,
0xb4075253033904c1468dc2207a9543d286c514adc04fc2c9ef6b88f17a9855086e8b800009403425b36098f95118,
0x13a88eaab4a73e0484fca4ccfd313d4a5c373054d526a3313308d2d760c80600002151faf5478b91218,
0x21685cf8afc4e8574c086c926f04ccf212cdb86ca01523bd76c96a1048,
0x1ff92a71a5a5e55b47ef1f99aea9a27b515064c0cef02840000401527aa505c90d138,
0x32c200872295c256a5367cb04abade2a5dcc6bac4e2308214e33006100021527ca6474a08078,
0x9ee8dca325b729e31f13a5027d9d659b5803293237a60000802108cf1bae5298488079,
0x628bc15d5117d9c2b5149b8f4a6bd5673d710851011818200062009709e29446c88e179,
0xb3861504203807ff861acd683998ee59f11008997ad1c010800009919eb75ab1087059,
0x2050b54372c620f2644690696441af0b61da78886506be6a001080200a109527325888c079,
0x7f1a17557826d8d3c96f38ec94ed44c884c14e846400084000a11e0b74460705099,
0x664507c8841410d656a8d2871cb57737939758600882a1c1c00180200a12e13b64b4c0e099,
0x3788420e68e5281b1149ae7359fb43735c5280c22c21820004010a909bad508cb0d079,
0xd646cb05b4a4c64213909ac16e2a3345dc7542422655c00000210a929da83a6898d119,
0x52f0e7a03339c316c171d3985f575ac5410913441820004200a92e333506ca92039,
0x244b2f2916cbe939eb00a93e13764a0e95169,
0x4bd0e145cca2427cb0ea93e53d74dd6a8069,
0x708b6a8de33254f2f3ae402c450dc1ac100400084b82f19a23e64a8e19a,
0xfb13c335e1e28d515ecde3644a980a1842c000021084c8ef1bb24278d8d11a,
0x46dc2cd5d2d5574d304d02e1a6b1310a00800100508eedb30529511005a,
0x11ba62f85b594e2de2add114d0df316c31919c0a00000118509719da93c6070709a,
0x22b046888970336d1e94634ecccbde094a0153854c10800100548f05f323c5499019a,
0x988cdc83a80d99dca30f8a8a30d1d68c00840008549715f365aad21e1ba,
0xad58026c521a5cbb8acbc105985000042008549f15f365a9510709a,
0xe2e134b09d31b462e80a34e2c1a20840000424417cf1bae5288f8709b,
0x84e8aef1a271d53a200e2dd8208400080284b7ad97a5444060705b,
0x17ed25e73da8303ed06aa985a71185e0000010842a4f82f9b334464a8f11b,
0x50c7b90a0989b88e72a988840100001523437acd6aa4e84f1c19c]

set_option maxRecDepth 4096 in
private def certRRRRLRL : BTree :=
  .shard [0x3102d050454ba0c65f6e2b8f698c0a0aa964184be9c551ec3188d14688fbe09f84f94f4a7b0a424452211767ca541f085,
0xb400cf8481edb09a2338de11feccc22b8e21edb09a4402fad6a01af09823bd9968705fe65e60ec50e7bd7294811e82c4004410844687cb86036,
0x3c9555647a27735d2568f8277cb7984f66de76d1361c2869f37e21503c11b92af3ddc58658676a35c9bed01bd67ad5368c332a0485e04c218445005096f998c076,
0xe4a1c88edbb02082ce072706290ecf699b12d25c510687b095272b55631b54c4609c2b408001080a029508cb0f137,
0x10833e59f45daaa4c6944261eac4be9131de1a402b70b312af7ac872ab1ef2bc890428b06114200042443788cb10037,
0x3b445ca0c45544a9caece6d3a74216326ca916d24fd8cf2160668488f4258ca4e2b67e963c82250c6561042000c683b6c8880b057,
0x1bc87dc9161b506de1c4b8f12d0d847a48fa352955a30d1f856b20824ace9d10719bd69dd26a8808a8600460088684b8cedc26097,
0x12310e034e81f22bc1a17d920a621d2322399895f7040a7dd3b510aeff10910b0aa477cad399207,
0x108e99033e24c6e230d7a81650138094024990c49ad53d89deaf3959174460481b916080012802a4f94d52090f7,
0x1b9c63cd310dc87fd8b71559d01fde274c5421139ac1aec471e1ab4a2b4f397228c2071730043080611a0385cad3a41d8,
0x7bc92db878d78d062841738b96e8261530f46eb356b14bd3c310445f0b802000c012df3c6c88d98238,
0x2ed1404bca630b2c23e9ab492a1424a11ea33295cdc3757a181028612b010108021323b24280d121b8,
0x6fab9d123315520b1fae384a63335bafa6073b60754ef141110f8ab102000421420bf76d9a21178,
0x6d82ff424c8b23863e1568cfb78acba3e1739778d2244089ca30021000214253b68b9293038,
0x13945c82892e07ac2e73a250822ca3d5c80c352e11bbe3d71112244c6b00010042351db23c60887098,
0x1a291c712da425012adb4210db15e72ed236c59965d5234376b921a128,
0xb5a6411461bdaa4126b14a5ad281879e048313be5dea703ccfd1f969e17676408c08a94b082008c41525c27699207098,
0x34d3151c0674050586bbb48e145cf4d616d152808cdd3002000c21527c66ccce14038,
0x316efcd263371350d09c4684f2fe5ce3a21c0144cf980008420087019ae52a0e9b1d9,
0xe6b81db99cd2d2150be043a57abac1cf4a54881096218000842009109fbc4e888900b9,
0x9364dd8230d1f35cc7f5d1e9cab7a5ca020447429c000840009909fb7609909f039,
0x12eb2af2589be1a1deb888ed61284153195820084000a0f9db44448689079,
0x1535718b07238abe034fdd7321a88a82037435c00000210a11dbb15498f91119,
0xc702a20eedccfe8b316570aa0942a21800080210a12df3b6cb0e95179,
0x23324db4c1156d0d718c22e6719ebbd6cd97a68884442205803004010a8fdda2406098e039,
0x1437b5468d1307af893bed98aab91a56e7c6d00a41e47eae460080000a91dba03660906039,
0x208360d1112e84a6c4513389f38dfac51bc223480a615820000230a92e13b445068b119,
0x39e4ddd60445e208b6f884ebd5a93df375298e90069,
0x8028d28229a5dc1a59afd542112d80b546400080010a93e53352a1113139,
0xb8253659abce5b166cb135d1faedd1a2810843f14e100820004866b9628446c98e03a,
0x7ca4c7c599cf962f42b96d297206590ce08000421004c84fde37466868909a,
0x2bb89880cba2ad40e5d991d150d1c52e10000008508ceda2e4c4478509a,
0x35b5664a5f842f379552a2043f10c00840100509705b2c4a8ca0607a,
0xfe9276b534cf60d5ad3365108590eb1a76800040108548cfdba84668a8c03a,
0x3893a81c865dbdb9b39718024484168c00802008549705db14c3458609a,
0x1bce9c22c705389f74b74e71dbf085242033e0c10040008549f05f2f5088a8f11a,
0x6aee49515833df3563cddd287a98124603822e00002100549f2a2af507888c0fa,
0x21cc1287f454f3b1c47ae011c55a1a3308000080284784edc323a68a9319b,
0x22689c128f85f44cd7622c55c01ab822000210802a4b84d96a8363458609b,
0x510e100dad8eb4998562980020004211e14070bd4a74474a8e19c]

set_option maxRecDepth 4096 in
private def certRRRRLRR : BTree :=
  .shard [0x616bc4a0ee8336729539828f6185920699f85790903d041eef5890841b1b500f02df2865a580722ac1bed460d6902d94bcd7d76b4c711ce7bc2ce541923d61083144201a91db9a075,
0xb03ac0f695053a921e5854be0b64e1c8b81c1508e08b945b74402c83f3b94859936a4858eca723fbb23e4a5da5aa304b18d0a100841104c6e98607056,
0x5ea8535add3285e5a2690781be0dd4348cc0c6b13e4dbc946a0566eb33cc2a03097935020c91cc8ddd48edd711066,
0x6473f305611145de2c09ae4a622efa07caeebff980836de2b1c89b621ce3cbb3e5e2ed4c693401bc8800420080e3b84474e13197,
0x9857888bc1ae4e0d783a0c03e02d73843e5d2ce0bd6f23fae95f03a2b9e963ad1081f83900020088a63f6664b13097,
0x11853921efa640ecd1c9b97976ae2d229166a3608360668cf6eebcc6bc86b1cad02881d9900001888284686cd39e1b7,
0x89bc1b931626570f3af62390b27768921f5536a90a9ac02f29cb77a8ee01995ce635c546688811f667004100242a426eb4d161b7,
0xd94314b128d0a3446733c71e6b38d101ad7dfd5044465105a87a50fb1bad2bb0a448b0a600c01004aa4f3c5ca05077,
0x4331c070901f2921662a6ca550bb11d64b3377005a08e08c80200040109e325a9c68c078,
0x12f172539185ba14d3c6f9c993445e354d515a005d8c3d428400080012172c4664b111f8,
0x1f19783212c103b8c135c8820a2e99ac10cf7a6ade86d730411444a1380001840131fb35cb1216038,
0x32a02999849473721a1e2faa130b7beb99bf1b1795fd9828408e81380000042341db65a6078b0d8,
0x8268e5570ad62651876837b0d45133e96b067c5582d5a143360f59ca400000214233d76d0d14138,
0x3f000f117b77297f14023ac1b0c7ace9a8aa49cbb31c5453ebba706ad4d67b918c864510a006010423425c25498c0b098,
0x22aac77287bc45042aa5757bdac6664e6730065f7454bb2b9a1296c420b12a0001884015213b6cb51191f8,
0x10dc23f159137c4981391df82a89a27bacbb29a186dcd561844308c0001080215254176c9297218,
0x76d8df846527479e06726459a3b615f14c3217c2c040100401527bd5678b09118,
0x945d02d7d79f1ef8d36be7233d874eb6ab9b010d065e41c802000021527ca8ad59a2098,
0x9994cd05642b4106883eb817aca95ed3584044e418000802108ef192d427880c079,
0x11e38d02905dc70f26b5a450d79d8e0c73a1729180299c010000109721e325298d95059,
0xd9a59ade0565c98a13f1e57378cb8c70244054d81802084200991df3764c1324039,
0x13b607c02e8d140d02fc2fa82d4652e3b8974a8b60a61de6400080200a10df376460689099,
0x384811c68e0971640e583af56ae8a188902715800080210a129fbb62c111d219,
0x8013cb33b0a75f7ae2f0b015088b581800084010a12e33666a4d11099,
0x5fa5daf643891059a08a7bf574f75ac0a86040e1dc000c0200a90ddaa4c8488a0f9,
0x1e3c7d65849d5486eace919e82152a074a9820004010a92a3bb5a84c0f059,
0x2316d4662a44ee33f252466bc6920683fbab519ac4c085b231b1001080220a93d92b4868b8d099,
0x3938b08f00a5867043f9e574afe82e68805428ca1c20000200a93e32f5484c111f9,
0xb4279e28043e6e0574774c6005a458b9530108400004278c939a2a4060703a,
0x86272c2324bdb1ed4f7878d448d044a550c108001004b8cf1b31568cf1921a,
0xcf2259dced0d2a5f2ba100cac33ac2a00002100507ced9305298c0907a,
0x172702e211c6cc83d637bfb857594142445884e008400005094f5dad545498709a,
0x1604fdcbc80645acd557142c00b9317ac0a10000008547ced722324c48709a,
0x9a2f8339a6242b7767a462c20d4815942c1080200054950ddb55ca110c0ba,
0x547388b9254f9622ee59b1a85642a118f0c0004210054971a0b66290d9417a,
0x30b8e4c6e3894cb20164e8bb531f7a846230048ccc10800100549f1a0b64a90d170ba,
0x9ad82d025385c547938993ba00002100425c882f9e366688d940bb,
0x13a8a3b549d05bf1ad68146c2ce03000010042a375ca54223e3848709b,
0x2358573706b8d26fca30e0093eb52004210002a4f8cf5bb15ca0d1109b,
0x1746fa8833a8c2d388f530040000421527ca8ad54223a3c58805c]

private def certRRRRL : BTree := .node (.node certRRRRLLL certRRRRLLR) (.node certRRRRLRL certRRRRLRR)

set_option maxRecDepth 4096 in
private def certRRRRRLL : BTree :=
  .shard [0x10214a9f164bb6a4edf2d185e27618b4de43994c31456a0016a21d00080f40318050d281293121d9d152354647998422077e1c8a24194c04d00842a0d214233b6c4,
0x263caee05c07853ece1e5cf8fc664c53558b3140196e927dc99e92bc9b13d787678bd75e7b0a5140880acc2000210a4268a9423136,
0xa3655e25ec0f0fbb2dc9a48abb1627eca9884831f1418388a69f0cc692388ece2565c9cd4900862b2808840808508cedb0d136,
0x36a9df8d9ed14611250888a7770f005ecdc894b19252a1b334e59b5680288de06000210821eb35074b0f057,
0xae480c1add948207541b85ccdaec48c84af899209f47f9fccf4f676475617468121113d710401000a43f5a8cb13217,
0x9981b0926180f20686e2cc02912138e4937c0d695925b4026428e2735d3c9e832589cc0e0e7,
0x90010400a04680564d519293ac67556e6c65582d0087000018001e284b7cedb2c4a7,
0x15e17b90a534d1fbc90c0499150df4f90494432a6623065fb6e68a66a46829d012167,
0x8b04f30d89d11bf51cc8179383471434bfc6dc95927200e982cc497731bd1d8a5c33a420515606088208802a4f84c8d17137,
0x17e5d0a631e3278437b4b79ba106f9b62aa9fd85a598bf52ecf994a180584300001942111fb85c8cc93118,
0x41b96e8a68227ca08b0889b44fb0499302d10b6394da31f916b73d5044901ea84002300401221be6680d92038,
0x1085530940e4fd13f0dda60482a9c052fa5f195f57ec3a7ce9880284c2b0020084813233c629ce87098,
0x23c4b7e82e18adb44e572da354c25d41fbb6ca52a2308,
0x6f589b14c1210184c2f257a89c1ada849929423c1325880c068,
0x29f355970ca1b125b99868601b3528290b731e82bac5ac0c170ebc204200006151baa4064c12178,
0x1193967199a74ed8f030be317dc70726419ba3cf55f5e8baa030460f3428800084015233b345078b038,
0xf7c42a1064ade5a10c57503a30429525be76a531d088,
0x3870000d7ae6645233e98528347a8e0f31cbcd9aa5ebacaf268230180cf83042101001527c56cb55a4218,
0x103473300920e8b7a906b7d1752e7b5a1a57b56614222314182008820084fdc335489019279,
0x90847582ca0c27b4122835a5619d53c52a4482635c010000109105e2e4e8868b099,
0x2ce58bbcd636656d98cb8fd399d92dc34640453475064200800009905bb45c7cb0d0f9,
0x993c10459c45c18e9d1a97a26efb366098880a0c9c01080000a0f572b4e60709099,
0x3da9b2f03f84a01fcddae3486704df22e99af8f3481815207b1c00084000a11a0bf76c561a1b9,
0x39d16a212c9f92707c01b1cc7ab05d794d0288d232a1c00004010a12deaf3c6ca090d9,
0x1d091aad21d3e2f286699e151d9aa3dad6212028a1f9c20000200a8fd4a0345c909119,
0x8c435b030889a76983bcbbc7de342e505afddd91a8c03ab1c00000250a91a0b752a1195079,
0x108f431c07131738eec9d20c442834a5c01004000a92e0b3447cc981d9,
0x1ef22e89f96da2da68e9191821ed758e8911283297d2821000200a93deba6aace17059,
0x4e320d94dd27a2053b1ab1f3ee5d64a0a40a05631c01080000a93e5293a54586099,
0x1613c3a8a58d6c1d1d973399081aa05ac4c10840000477cf1bae525888c07a,
0x35a4c3c43d8978d3854dbd7cab80a12a70c108400004c82fd9ae4e88c8e19a,
0xe3a2e22422cd1c665ad86def3174cd284d8111c2cc00042100d086f9db66894b9415a,
0x18aad5e30cbe1a549a089ba777ad05080a9d52c100420005096f972c4474a0d07a,
0x3e69349544605024dec2dc9d3014243b9ac10040100548b09fbb6cb4c9729a,
0x68276641a24f6e599d996360a5a20358230008021005496f99294878a9017a,
0x187ce59290016a1fb1a7acf5e51844aa043c6ae10002000549f05b295068a8f11a,
0xda0c4f925abb16b06b759b739f40520a0214cc00802008549f29eba5a6058609a,
0x7c227852af315b555881b3080f140002108028457edd9304c7cc9823b,
0x1bb8d388ae1fe5722e520385cc0b4084200002a4a8eed5284464a9319b,
0xc12427badc2608b90b6913ab0004200042a4f9505d35569098505b]

set_option maxRecDepth 4096 in
private def certRRRRRLR : BTree :=
  .shard [0xd406608bd1ab604e4ecc04cb92ba106585eda82cc017ab56809e9d880917217400ca0bd066168c5d604b41b01ecf5e4501fda18c8773aef8972ae598bc410a6a5868088811a87cd10195,
0x3865f805f43c13f2640072332ac385d506e86bec664f8ccfb93bb71a654c289d64886f1ba6126,
0x489929893079989b812f0d83af956945eff90622aca15320f574b0c58a71c46357a78a66999c9bb6048033e4c30c020005484dce8e176,
0xb9b020071b4a05b0030863817e68888f20e93e12bee9685904a93ac6eb5196e2455e0ac37ec43642a99910400004223f587c70a037,
0x4920831b082c9c71380d6831719c173850f0f9c481caa4e5474837472a6a9c726ce9e51010fa57104000a026375ca501a2d7,
0x2217282774a0fd9e80eb7e421d51fc3be1fdc0d17651b4197ca0bd5bdce0cb56cd91028136070001008468457ced313157,
0x7c624c3700f38a7041303541ecd7d6e2c9e2256b225a73e6c7d15cf88f78e82624459e97000032802a3f66a090c037,
0x18d77012e0dacc327013c6d756ba04b6ab190f2d0075dcf5fd27a56b334c1408c508000011842a4b82bd216057,
0x981b449f1f36f86aaa59a8437a5d437955e7bc2995ad19a8050c1f3800148001019b052a111d258,
0x342c28c0ca2544668996ae502909af8dad84ae940911746b8401000011e1325aa078c0b8,
0x51c8275396dcb9cb9128fee56824a8f4ec74c79694f9a868260e21408000842131bb25a7ce07058,
0x35d0c151022184a5176ad3e3c4a848af6b5a7a48812871ab80000802141bb45c7cb110b8,
0xea203c1f60d5e2bb0db6cb9b701e322f6f8a10825eeddde5a9f1dc59820094283002200425422c36eb1323298,
0xf2d44699f06ad1fa7b1b655a7b2a0219c991fb7425bb70c909a0e8,
0x2b9523b832028b3a03db261e4cff75c08f48f7a7d5438bb106e9405e84801008021520bb6ca529a2f8,
0x7be1689df677a4c0c274c5a1be4314219710ae12680d9875d37ba74f9606f932753303a0f81a800108843523c25e88d98098,
0x48fc0c821871a3c24e34d9a9177e52e78feef10798b20d978d6df586c7ddcd0441885843846020001527b34480c981f8,
0xbf0cf75cf9c08a56a165270c217170a41da287cdc334c1dab92d808297d13002100061527ca7a80c0f158,
0xc900c60b24362f4034e810532fd875d984a115112e818210800008d0603c529cf0e0f9,
0x253aea37e5c68151cf6b4023b86b4f51e27b5888b1104e118000840109719ebc6cc5598239,
0xb4507241362a0daf8510578d74e7936aeb1402107441821080000991d6aa4e88a8c079,
0x60332a90cb1035c583614c1311a10d9a94474d8c049,
0x4cd4d8ce7169493b54174835d152132ca0f3a6020084000a11e13b705888f0b9,
0x42b94ec0907650842a5615abb265352880530c3d6401000010a12e2b668bd29b159,
0x4020e7eecc794af7c66f4af64ed80a2a100d89801000210a909fb764a0c8e139,
0x45ab9284f400936e12db10c35f5933b2940a23c55821080000a92a0bf76a9297099,
0x6b2a71729083cd0ae9b771ad200ab607dacde3740252604a629801284000a92e33d76b509c179,
0x1de1ab2a7f80f451a3599775c23a1488846e05801084000a93e2af5498b91199,
0x5e87455cd3515b82ef94bfa7b887cd69ab5b4b63702209081d5c01001010a93e5456ab8e06039,
0x5daac06220d50d4e7dcf53152045310c100401004b88f9e325278c0907a,
0x23ea21339a069096e9dba3c9dfa23002685302c100420004c8f09eb7589888c07a,
0x8aaca3651b543768ddcea8103015c1cc10040100508f0992c4e68a8c03a,
0x1069ed27c0f6425e5c77514b7f4c50891182ac1000200850971a0b15cacc0d09a,
0x96142b6152a3e3675e3618a0a903702c100001085494f5dad4a9099005a,
0x10ac8cb4381b82e87add3e7618022903942c10800100549719daa4c84a0d07a,
0xbb95e52171838e2ae47967af08a8090352c00042100549f19d283a5498805a,
0x1158761d2e061684ada1561d630040000425c578cd4a63a6ca0805b,
0x2e8e236fc4ba3454daab2e058843639408001004284b84d99a23a54a0807b,
0x1f9ce95a56297ab5c236608c88c64084200002a4f8ae9bad4a58a0807b,
0x5706c86a1b8aca51661eb0002108001527c584d99a95088e9309c]

set_option maxRecDepth 4096 in
private def certRRRRRRL : BTree :=
  .shard [0x22066375ed1b704026a010c880cad04ff26698c89aa4b530d3ce5ad2b7a790b4b56c48715a2251856b30085c4e1611d34988f979c025,
0x90c1fd8c540d4485b2d4522126306c4d856d08d417b7140a08917a618f6cfd95cca03584484a8ce00802024475ea541d2d6,
0xcec04435701707803d93d09a64d006720201aa80b03c41ee9e94d3a68666506c99241e8f53d99574b9b1b104c1185723000240254507c90c0b6,
0x8d345f0ff6583842c1b46ee3b3719a60133099c1691ab406a59d9a5ec3281ee8808041080212a508c98c037,
0x91bb0388c4ecd5b7bcea1f335089cb101056f0367ca14a5be78c95a1107,
0x5b02712e4882ad355a83fd1cd649d2c12d0bc0cd43b5aca1054fa8608060004283f70a9192137,
0x924093163a81a24d3e753e01793798f01dad064668ac4bfabca33d7bace8a1050c606100010852a37549908a097,
0x5f80f12e8f86e2691fa050df05cd8ec1b915973981b11f98a92f7659b569e48100983e7004480042a4a76c4e18057,
0x122d92a843e6122a9239aab018cdb56b29c8f2b0d9c461fcf2a8230f80b040100030f5c2e568c9890d8,
0x18209615812fb22f908de3a1c3976c7a4167bc2d737b1a50a00e8ab0421040011dc2e5274d96278,
0x1aa48e5689ce824f86081458644588b8b01cc838dcdeba911ba3409428cf83802000c012e23e78c968b118,
0x105e7df10fa490dbe65141a6388c4f193cd96c2ebd1e1954e9508306813002004421323c1569d10e0b8,
0x97819d7d6a8ca43e79746e9f415c515c7b1addb17b86ead667644484458130201004214213f64bd39d0b8,
0x17e0bc0e6071b29b97b725494865519a76ae130acb44760c8000004214254576b0686078,
0x1cf2f1d7a33538b002f167d3ebc6a675152b0efd0d9e7b3386bdd3f7200885628380220002951f374480910038,
0x3df440909ed1d3208e663349b494daef477ee7c06622891765ef3b194302ac054c43804000421523b74454910198,
0xc6c913b4b4882a879c46a3c7220627b12139cad5371d1d1d9ab2802d6644806008001525c66699215078,
0x18a90227830d32917d42b63a15b4cdf50e7527c682cd49a088,
0x4f6d2914f4335e8c9bd523174556b4bbb9728c9601401fa00100021088f9e37629888a079,
0x235a9d4c64c36632bfe5e562dd8dac60941586981c2000001096f5e2d5498f94159,
0x330495ebd47f282502977b2c533679ca6242a23089822004010990df37609920a0b9,
0x552ba45fc4df1eb2885889449de0e2bb5689a4088ee9c21000100a105ba9447ca8e0f9,
0x1c126ee01d03a03e90e632f8765cd2b62ec854602bd85c20014000a11deb24e84a08079,
0x7ccbc17549144cf219d07eea9b972c5080427435801084000a12e0be646ca0d179,
0x101acdb47b1c047a64322d31ac1b69477af6f394eaa181047445821044000a905db6626478b059,
0x120a2412dc2150a5ad663d9d70e16b88188e0aa21c00000210a91e0a43c6cb141b9,
0x15fc52102f0e4dd6c1f89a54d08cd35ca973401aa112ea0e420004000a92e2a64680c98159,
0x89f969a5da2753a8998aff9a32ece9cdd8508810b511c00080200a93e0ba62a0687059,
0x9c9581888ce946d40a74a914582f554077d546ce94322665400000230a93e53a6ea0688079,
0xc0414099c96185622c58a1b93f91d53201ae099d0a118000004884fde334e74d1629a,
0xdcc965929d7f883dd30f1ba09623485a98c000421004c8cf5bb1609919d39a,
0x4321351ef5930fe29d9ad8542b00688e00042000508d05fac4e84f0d19a,
0x7490f00220304f5af1d3372c082a890a02c10000108509715a2a4c7ca0703a,
0x7884b9136a637f3d6e4e88a20099854c00840100548d0ddb63c54a0703a,
0xd8435e81e4c2e0d55499632cd40ada68838870100420005497099ad5088c9519a,
0x668a818fe0f7752b549f09eb65aad41a26a,
0x162d06e0c9975d7729889a0e0ba2308400000223d78dd926365458805b,
0x16b8c5a52f780d7e1518636913f3008400080284a8afddb55888c8c05b,
0x7f2926216bbc749d1841a560d1d3000210002a4b8cf5db15ca0d1109b,
0x31756073818d2b0c4f2870002108001423375a8cf192a5070807c]

set_option maxRecDepth 4096 in
private def certRRRRRRR : BTree :=
  .shard [0x1560818523fa832afd20e88ff24d49d84383fb032efd40e98ffa4ce9da43900340200ed7b7bdc4f5a0490260355e8af473f4c3fe2045fda93df3a2c5,
0x21d92ff3d0085c422a04349b9c9b28d316c4ab558c6a1d2b8134cd206040ff99a1f61098332819534008a5ccd0687c507086,
0x8afb3d9888d523a503323483a9143278412504637435813d03ce24fc00647c9a99233fb51eec9ab9d8d5a531081350cc208c4100549eb8a0e176,
0x12ba2c58dfc03a6d03efc584b50f312cb33111f23243c741f63c180a11121e7,
0x103b3fa3e8d006b877f52dc659ca4332988552720b71fc9dc21be5357ae30c03467d566764637b9948220cd38718440008264366b96272d7,
0x83425748382f74fa014195a6948341a6cf14f354ca42f3d75a322e4650811a2261840000428477cedc2e037,
0x94e09f5368f761304839de6eb0667b79e6b270911d9ff4580bee8af8986a435ca501b127,
0x26844cc1b1ad5149aada9b1cd5962a56e90f4ad07d047163704b2be93fa4d4e7632421508467080c00802a4f66a4b10197,
0x126e6b34cb260c679037b8e464c193483bd51aad31f86a012778e871672bde921284540b8820000210de373c6088e098,
0x7e7270096d0a8a9270ecd24f56b2f8a88c4ccf6b5a0766cc94601565c300211002121e375c7c8090d8,
0x25c6d282960595c34dfd5379a18ca26898023590a7233abd15cea05080e9430001084053213c529c888078,
0x1fecf1100fc1455a05fc146a71178e7030af85faaf18c56beb99c460447c4300000846141f37648cc05098,
0x2e46e48ca22fcad25ce0739e1c16f658b7301eb423437aed8210e8,
0x8a0987caa561689f889326a73a6e34919776b58e6357ac74281150e303802008009425c6549888c0b8,
0x601070a3c0d39904f181820e6c56e62ceaddc2573284240e42b040508001521ab4664b10138,
0x22001c22d52c66c21e3363c9f08272eb070ac65fb3e72c789011486423050008401525b15498e98098,
0x11654df1a5a60c0dc69316725e62da84f4700b5726f4ba50d5811048b33802100801527be74ad2a4258,
0xad436bcd1cc6017d8e5381f34d0d6fd6371106044ca18210002007ce192f4e84e07039,
0x198cc7c36002f30925364991da4000ad233590964b76259698405e60050002108f01e375a88f980b9,
0x69d30847c4c6838840893ec2281888d7b7adeb0891108dc9c2000060098cd829447c90f119,
0x11690f21ef902014f34d89fd3bee69f56858fd6113023a845c40080010991e1345e74e0f0d9,
0x21ccfa709710f4a35d57e9bba5cc8046143085c00004200a119c31569cf0e039,
0xce26938858082f6836b82598daf8afd444620c12e23ec01004000a12a2c376d1497159,
0x21ae746606caa16ca66935c32eda273fbd8d5e5ddd10288851c180008c200a12e3415498a0b119,
0x7558da20a6d3c7014434365630257f3735e890888a629822080200a915baa4c80c0a079,
0xc9e30ab4c008f1d7651a1ad8c34b9bb7268c20a12529c00004200a92db2d5690d140b9,
0x100f228441490111354eb7a88f338d7e7ecce966208447aa5800088210a93db334040505079,
0x4b6cc8d37c2c391342f098950c438eb95a8f6f59a60410850c5820080010a93e33d5a4880c079,
0xb2d52d8721bead6c1db1ff8a88c0685602c108020004380e192d569c90c0ba,
0x42b99ee3fc900b2ad07b09e3e539895e4f5502b013b84c009020084b8d11ebc62ad19111a,
0x12c8cfe05c90e43671daf43b389a042360b902e108000005082fddb6445499005a,
0x5a0108118c26776b9775c4414441d1ae0004010050950ddb8528488a11a,
0x402bdb251f10d624d617034c60c78d68008021005482ed9294c84e140fa,
0x37dc0a237d448f0d2dcda20ab0a1d62e0080200054951dda5264060603a,
0x126b5062e482225df5637a5eebd891024428262e00060008549ee96ab4a5c70a0ba,
0x4a4ca9e727427b30f5b22841a815ce8e00840000549f2633a5e84a0805a,
0x248096306db8d47038fb1c6ec402423200021004264666b139e325470c07b,
0xfd03f032e8703a53530e0a9a1933004200002a4584fddaa4c74e1827b,
0x124737a60cc0d35a8b961691f9a1000200802a4f9319d37629070b09b]

private def certRRRRR : BTree := .node (.node certRRRRRLL certRRRRRLR) (.node certRRRRRRL certRRRRRRR)

private def certRRRR : BTree := .node certRRRRL certRRRRR

private def certRRR : BTree := .node certRRRL certRRRR

private def certRR : BTree := .node certRRL certRRR

private def certR : BTree := .node certRL certRR

private def cert : BTree := .node certL certR

private def rootRow : Row := decodeRow 0x2001000800400c006003001804802401200901e00f007803c0e107083841c20003001800c00600d006803401a04902481240921e10f087843c2e11708b845c22010008004002004c02601300981e40f207903c8e1470a3851c2805a02d01680b41f20f907c83e4e227113889c442401200900480e7073839c1ce106883441a20d00

private theorem root_get : cert.row? 0 = some rootRow := by rfl

private theorem solve_of_ranges
    (h1 : checkRange cert 0 768 = true)
    (h2 : checkRange cert 768 960 = true)
    (h3 : checkRange cert 1728 1344 = true)
    (h4 : checkRange cert 3072 2034 = true) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  have h12 : checkRange cert 0 1728 = true := checkRange_add rfl rfl h1 h2
  have h34 : checkRange cert 1728 3378 = true := checkRange_add rfl rfl h3 h4
  have hall : checkRange cert 0 5106 = true := checkRange_add rfl rfl h12 h34
  have hchecks : ∀ i < rowsCount, checkIdx cert i = true :=
    fun i hi => checkRange_mem hall (Nat.zero_le i) (by simpa [rowsCount] using hi)
  exact solve root_get rfl hchecks

end E19FramePairs

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-- Certificate rows 0 through 767 pass checkRange. -/
def H1 : Prop := E19FramePairs.checkRange E19FramePairs.cert 0 768 = true

/-- Certificate rows 768 through 1727 pass checkRange. -/
def H2 : Prop := E19FramePairs.checkRange E19FramePairs.cert 768 960 = true

/-- Certificate rows 1728 through 3071 pass checkRange. -/
def H3 : Prop := E19FramePairs.checkRange E19FramePairs.cert 1728 1344 = true

/-- Certificate rows 3072 through 5105 pass checkRange. -/
def H4 : Prop := E19FramePairs.checkRange E19FramePairs.cert 3072 2034 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 :=
  E19FramePairs.solve_of_ranges

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
