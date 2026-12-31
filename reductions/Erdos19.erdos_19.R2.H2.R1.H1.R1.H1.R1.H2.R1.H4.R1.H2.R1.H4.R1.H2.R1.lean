import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1

open Finset
open scoped Classical

open private Triples Colorable Setup
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1

namespace E19Fano7Cert

open Finset
open scoped Classical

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

private theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 11) :
    encode12 A < 2048 := by
  change encode12 A < 2 ^ 11
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

private theorem decode12_dom {mask : Nat} (hlt : mask < 2048) :
    ∀ x ∈ decode12 mask, x.val < 11 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ x.val)))
  rw [this] at ht; contradiction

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

private def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

private def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

private def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]

private theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

private def candList : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896,1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,1312,1344,1408,1537,1538,1540,1544,1552,1568,1600,1664,1792]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem mem_candList (x : Nat) (hlt : x < 2048) (h3 : 3 ≤ count12 x) (hmax : count12 x ≤ 3) :
    x ∈ candList := by
  have hall : (List.range 2048).all (fun y => !(3 ≤ count12 y && count12 y ≤ 3) || candList.contains y) = true := by
    decide +kernel
  have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem] at hmem
  rcases hmem with (h | h) | h
  · exact (h h3).elim
  · exact (h hmax).elim
  · exact h

private theorem card_prefix_eq (k : Nat) (hk : k ≤ 12) :
    (Finset.univ.filter (fun i : Fin 12 => i.val < k)).card = k := by
  have heq : Finset.univ.filter (fun i : Fin 12 => i.val < k) =
      (Finset.range k).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin 12)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private theorem relabel_support_lt (W : Finset (Fin 12)) (hW : W.card ≤ 11) :
    ∃ e : Fin 12 ≃ Fin 12, ∀ x ∈ W, (e x).val < 11 := by
  let P1 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => i.val < W.card)
  let P2 : Finset (Fin 12) := Finset.univ \ P1
  have hP1 : P1.card = W.card := card_prefix_eq W.card (by omega)
  have hP2 : P2.card = (Finset.univ \ W).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _), hP1]
  have e1 : ↥W ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(Finset.univ \ W) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  let f : Fin 12 → Fin 12 := fun x =>
    if h : x ∈ W then (e1 ⟨x, h⟩).val
    else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · simp only [f, dif_pos hx, dif_neg hy] at hxy
      have h1 := (e1 ⟨x, hx⟩).2
      have h2 := (Finset.mem_sdiff.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
      exact (h2 (hxy ▸ h1)).elim
    · simp only [f, dif_neg hx, dif_pos hy] at hxy
      have h1 := (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
      have h2 := (e1 ⟨y, hy⟩).2
      exact (h1 (hxy.symm ▸ h2)).elim
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩, fun x hx => ?_⟩
  change (f x).val < 11
  simp only [f, dif_pos hx]
  have := (Finset.mem_filter.mp (e1 ⟨x, hx⟩).2).2; omega

private inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : Nat → BTree α → BTree α → BTree α

private def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node k l r, idx => if idx < k then l.get? idx else r.get? (idx - k)
private def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

private def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

private def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0) |||
  (if (x &&& 1024) != 0 then b10 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 2048) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 11, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 12)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 12 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 11 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

private theorem permuteMBits_eq (w x : Nat) (hx : x < 2048) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl,
    ite_mask_testBit x 10 1024 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

private theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) = 2047) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 11 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 11 → (e i).val < 11) := by
  have hlt_m : ∀ k < 11, posM w k < 11 := by
    intro k hk; by_contra hge
    have hbit : (2047 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 11 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 11 → Fin 11 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (2047 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨10, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 11 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 11 <;> by_cases hb : b.val < 11
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 11)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 11; simp [g, hi, f]; exact hlt_m i.val hi

private theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 11) (he : ∀ x : Fin 12, x.val < 11 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha9 : a.val < 11 := hdom a (mem_insert_self _ _)
    have hA9 : ∀ x ∈ A, x.val < 11 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha9, ih hA9]

private def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo12 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 1  => (c1  &&& x) == 0 && checkColorGo12 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 2  => (c2  &&& x) == 0 && checkColorGo12 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 3  => (c3  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11
      | 4  => (c4  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11
      | 5  => (c5  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11
      | 6  => (c6  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11
      | 7  => (c7  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11
      | 8  => (c8  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11
      | 9  => (c9  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11
      | 10 => (c10 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11
      | _  => (c11 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x)

private def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0

private def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11

private theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

private def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩

private theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

private theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
    {d : Fin 12}
    (hhead : (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf12 next i = d then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d ||| x
        else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 next i = colorOf12 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
        (if i = 0 then d else colorOf12 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf12 next (i - 1)) = (if j = 0 then d else colorOf12 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

private theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
    (h : checkColorGo12 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 code i = colorOf12 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf12 code i =
        if i = 0 then ⟨min 11 (code &&& 15), by omega⟩ else colorOf12 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf12]
      | succ k => simp [colorOf12_succ]
    simp only [hcol_eq]
    simp only [checkColorGo12] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd11 : 11 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → 11 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          by_contra hlt; have : n < 11 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd11
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd11]; exact h1 i hi

private theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hchk : checkColor12 blocks col = true) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 blocks) A → eligible12 (stateOf12 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs12.filter (quickFits blocks)
  have hspec := (checkColorGo12_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible12 (stateOf12 blocks) A → encode12 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf12, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode12_decode12 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair12_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs12 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode12_decode12 (hlt u hu), ← encode12_inter, count12_encode12]
      rw [Finset.inter_comm]
      exact hfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 12) → Fin 12 := fun A => colorOf12 col (ms.idxOf (encode12 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode12 A ∈ ms := hmem A hA
  have hmB : encode12 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode12 A)
  let j := ms.idxOf (encode12 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode12 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode12 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h; apply hne; apply encode12_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode12 A &&& encode12 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter12_nonzero_iff A B).mpr hmeet hdisj

private structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

private def rowCands (blocks : List Nat) : List Nat :=
  if blocks.toFinset.card < 11 then candList.filter (quickFits blocks) else []

private def rowsCount : Nat := 28

private def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 44
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) == 2047 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

private def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false

private theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

private def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 2048) &&
  checkColor12 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

private def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r

private def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

private theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor12 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 2048 < 4096)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 3)
    (hBdom : ∀ x ∈ B, x.val < 11)
    (hCard : (stateOf12 row.blocks).card < 11)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 11 → (e x).val < 11) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 2048 := hrow.1.1
  have hbm_lt : encode12 B < 2048 := encode12_lt_of_dom hBdom
  have hb_in_cand : encode12 B ∈ candList :=
    mem_candList (encode12 B) hbm_lt (by rw [count12_encode12]; exact hB3) (by rw [count12_encode12]; exact hBmax)
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 2048 < 4096)
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12]
    rw [Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hcard_eq : (stateOf12 row.blocks).card = row.blocks.toFinset.card := by
    unfold stateOf12
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := hblks_lt a (List.mem_toFinset.mp ha)
    have hb' := hblks_lt b (List.mem_toFinset.mp hb)
    have heq := congrArg encode12 hab
    rwa [encode12_decode12 (by omega : a < 4096),
      encode12_decode12 (by omega : b < 4096)] at heq
  have hb_rc : encode12 B ∈ rowCands row.blocks := by
    rw [rowCands, if_pos (hcard_eq ▸ hCard)]
    exact List.mem_filter.mpr ⟨hb_in_cand, hb_qfits⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 44) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 44) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 2048 := hdst_row.1.1
        refine ⟨code >>> 44, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode12 B) hbm_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 2048 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 2048 < 4096))]
      · contradiction
  · contradiction

private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hcard : J.card ≤ 11)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 3)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 11)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 11 → (g x).val < 11) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      J.card ≤ 11 →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 3) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 11) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 11 → (g x).val < 11) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hcard hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]; ext X; simp
  | succ k ih =>
    intro J hk hsub hcard hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    have hcard' : J'.card < 11 := by
      have h := Finset.card_erase_add_one hBJ
      change J'.card + 1 = J.card at h
      omega
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub' (by omega)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 3 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBgdom : ∀ x ∈ Bg, x.val < 11 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hrow_card : (stateOf12 row.blocks).card < 11 := by
      rw [hstate, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]
      exact hcard'
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgdom hrow_card hBgfit
    refine ⟨dest, hdest, dst, hdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdst_state, hstate]
    ext X
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨Y, rfl | ⟨A, hAJ', rfl⟩, rfl⟩
      · refine ⟨B, hBJ, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
      · refine ⟨A, hJ'_sub hAJ', ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
    · rintro ⟨A, hAJ, rfl⟩
      by_cases hAB : A = B
      · subst hAB; refine ⟨Bg, Or.inl rfl, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩
      · refine ⟨A.map g.toEmbedding, Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAB, hAJ⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩

private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩


private def row0 : Row := ⟨[7,25,97,42,82,76,52], 0x36aa89910589b671480a0523b407282731452176765436543210, [29242122580496,29242121597441,29242090139681,29242121389361,29242089809201,29242050364721,29242018784561,29177698071056,29177697088001,29177665630241,29177696879921,29177665299761,29177625855281,29177594275121,29169645007376,29169644024321,29169612566561,29169643816241,29169612236081,29169572791601,29169541211441,46834308624912,27116113768976,27116112785921,27116081328161,27116112577841,27116080997681,27116041553201,27116009973041,27108060705296,27108059722241,27108028264481,27108059514161,27108027934001,27107988489521,27107956909361,45803516473872,26914787176976,26914786193921,26914754736161,26914785985841,26914754405681,26914714961201,26914683381041,45674667454992,45662587859472]⟩
private def row1 : Row := ⟨[7,25,97,42,82,76,52,385], 0x3a85091960a3b79401a8752076284421782176565436543210, [64426494669328,64426478940448,64426494530608,64426478740528,64426423505968,64426407715888,64422468137488,64422452408608,64422467998768,64422452208688,64422396974128,64422381184048,63395702518288,63395686789408,63395702379568,63395686589488,63395631354928,63395615564848,63391675986448,63391660257568,63391675847728,63391660057648,63391604823088,63391589033008,82018680713744,99610866758160,99610851029280,99610866619440,99610850829360,99610795594800,99610779804720,117203052802576,117199026270736]⟩
private def row2 : Row := ⟨[7,25,97,42,82,76,52,896], 0x36b98a58a36114958097324082727a14521767654306543210, [115077043991056,115077043008001,115077011550241,115077042799921,115077011219761,115076971775281,115076940195121,115068990927376,115068989944321,115068958486561,115068989736241,115068958156081,115068918711601,115068887131441,114875717399056,114875716416001,114875684958241,114875716207921,114875684627761,114875645183281,114875613603121]⟩
private def row3 : Row := ⟨[7,25,97,42,82,76,52,385,642], 0x37914a8aa689050187980520762442371216654536543210, [134795238846992,152387424891408,152387409101328,152387389379088,152387373589008,169979610935824,187571796980240,187571781190160,187571761467920,187571745677840,205163983024656,222756169069072,240348355113488,240348339323408,240348319601168,240348303811088,205099557532161,222691743576577,240283929620993,240283898040833,240283911864833,240283880284673,257940541157904]⟩
private def row4 : Row := ⟨[7,25,97,42,82,76,52,385,1537], 0x87a589606391a095412a3084026732174176255436543210, [205099557532161,205099526074401,205099557324081,205099525743921,205099486299441,205099454719281,205091504468481,205091473010721,205091504260401,205091472680241,205091433235761,205091401655601,203037973230081,203037941772321,203037973022001,203037941441841,203037901997361,203037870417201,203029920166401,203029888708641,203029919958321,203029888378161,203029848933681,203029817353521]⟩
private def row5 : Row := ⟨[7,25,97,42,82,76,52,385,1538], 0x8a9054a81637959710370820462773241265654136543210, [222691712118817,240283929412913,240283897832753,240283858388273,240283826808113,222683659055137,240275876349233,240275844769073,240275805324593,240275773744433,220630127816737,238222345110833,238222313530673,238222274086193,238222242506033,220622074753057,238214292047153,238214260466993,238214221022513,238214189442353]⟩
private def row6 : Row := ⟨[7,25,97,42,82,76,52,385,1664], 0x79548a136978951b02378462093812421765654036543210, [257936514626064,257936498897184,257936514487344,257936498697264,257936443462704,257936427672624,256905722475024,256905706746144,256905722336304,256905706546224,256905651311664,256905635521584]⟩
private def row7 : Row := ⟨[7,25,97,42,82,76,52,385,642,772], 0xa380974916785704182750209864321626541536543210, [275532727202320,293124913246736,293124897456656,293124877734416,293124861944336,275528684941600,293120870986016,293120886653216,293120851140896,293120835473696,275399833956610,292992020001026,292992004088066,292992035668226,292991988420866]⟩
private def row8 : Row := ⟨[7,25,97,42,82,76,52,385,642,776], 0x97854a0836190718b3a278264413271266540536543210, [310717099291152,328309285335568,345901471379984,345837045887489,363493657424400,328305258665008,345897444709424,310713072620592,345828992615729,363489630753840,328176406696963,345768592741379,345764566140179,310584220652547,363360778785795]⟩
private def row9 : Row := ⟨[7,25,97,42,82,76,52,385,642,1156], 0xb108599a371609847372a0746024326275641536543210, [275532727202320,310717099291152,310717083501072,310717063778832,310717047988752,274501919322400,309686291411232,309686307078432,309686271566112,309686255898912,274373068337410,309557440426242,309557424513282,309557456093442,309557408846082,381085843468816]⟩
private def row10 : Row := ⟨[7,25,97,42,82,76,52,385,642,1160], 0x3899711a60894075a58207062723482166544536543210, [293124913246736,328309285335568,345901455589904,345837028131329,363493606122000,327278493045808,344870663361344,292094120956976,343775443551809,362462813754720,327149641077763,344741810410244,343711018059284,291965268988931,362333962769670,398678029513232]⟩
private def row11 : Row := ⟨[7,25,97,42,82,76,52,385,642,1282], 0x8a25649931701704830897067827432126541536543210, [275528684941600,328305258665008,328305242874928,328305187640368,328305171850288,274501919322400,327278493045808,327278477255728,327278422021168,327278406231088,416270215557648,433862401602064,451454587646480,451454571856400,451454552134160,451454536344080]⟩
private def row12 : Row := ⟨[7,25,97,42,82,76,52,385,642,1284], 0x9807908a3706145a73528a276494326255641136543210, [345897444709424,345897428919344,345897373684784,345897357894704,344870663361344,344870679028544,344870608003904,344870592336704,433797976109569,469046773690896,469046757900816,469046738178576,469046722388496]⟩
private def row13 : Row := ⟨[7,25,97,42,82,76,52,385,642,1288], 0xa799a18378064015753270064843122166542536543210, [293120870986016,310713056830512,345828921591089,363489543939120,309686291411232,292094105166896,343775390283329,362462778242400,451390162153985,468982348198401,466912710624561,466719399617811,486638959735312]⟩
private def row14 : Row := ⟨[7,25,97,42,82,76,52,385,642,1792], 0xa948938617541707385202786173242166540536543210, [381085843468816,398678029513232,398678013723152,398677994000912,398677978210832]⟩
private def row15 : Row := ⟨[7,25,97,42,82,76,52,385,642,772,1156], 0xa8790708361410585327024689316265421536543210, []⟩
private def row16 : Row := ⟨[7,25,97,42,82,76,52,385,642,772,1160], 0x8a092719386057413725026043261756441536543210, []⟩
private def row17 : Row := ⟨[7,25,97,42,82,76,52,385,642,776,1156], 0xa9584630618081757325027443212656410736543210, []⟩
private def row18 : Row := ⟨[7,25,97,42,82,76,52,385,642,776,1160], 0x8a691709386571403075224327112665440536543210, []⟩
private def row19 : Row := ⟨[7,25,97,42,82,76,52,385,642,776,1168], 0x1ab9a789376078455726243841226545600136543210, []⟩
private def row20 : Row := ⟨[7,25,97,42,82,76,52,385,642,776,1216], 0x8a1957681197a40a3824263427127656400536543210, []⟩
private def row21 : Row := ⟨[7,25,97,42,82,76,52,385,642,1156,1792], 0x98a23817614987732500764843262156401536543210, []⟩
private def row22 : Row := ⟨[7,25,97,42,82,76,52,385,642,1160,1792], 0x78a93961754180037524271832421665406536543210, []⟩
private def row23 : Row := ⟨[7,25,97,42,82,76,52,385,642,1282,1537], 0x87a69069318015472307542806371241545236543210, []⟩
private def row24 : Row := ⟨[7,25,97,42,82,76,52,385,642,1282,1540], 0xa7869417306081575382046072341265421536543210, []⟩
private def row25 : Row := ⟨[7,25,97,42,82,76,52,385,642,1282,1544], 0x8a564993107107483708207674321265421536543210, []⟩
private def row26 : Row := ⟨[7,25,97,42,82,76,52,385,642,1284,1544], 0x26a57803876147053728096443285256401136543210, []⟩
private def row27 : Row := ⟨[7,25,97,42,82,76,52,385,642,1288,1600], 0x98a71838654107732500644731221665402536543210, []⟩


private def rowsTree : BTree Row :=
  (.node 14 (.node 7 (.node 3 (.node 1 (.leaf row0) (.node 1 (.leaf row1) (.leaf row2))) (.node 2 (.node 1 (.leaf row3) (.leaf row4)) (.node 1 (.leaf row5) (.leaf row6)))) (.node 3 (.node 1 (.leaf row7) (.node 1 (.leaf row8) (.leaf row9))) (.node 2 (.node 1 (.leaf row10) (.leaf row11)) (.node 1 (.leaf row12) (.leaf row13))))) (.node 7 (.node 3 (.node 1 (.leaf row14) (.node 1 (.leaf row15) (.leaf row16))) (.node 2 (.node 1 (.leaf row17) (.leaf row18)) (.node 1 (.leaf row19) (.leaf row20)))) (.node 3 (.node 1 (.leaf row21) (.node 1 (.leaf row22) (.leaf row23))) (.node 2 (.node 1 (.leaf row24) (.leaf row25)) (.node 1 (.leaf row26) (.leaf row27))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked0len28 : checkRange rowsTree 0 28 = true := by decide +kernel

private theorem all_rows_checked (idx : Nat) (hidx : idx < rowsCount) :
    checkIdx rowsTree idx = true :=
  checkRange_mem checked0len28 (Nat.zero_le _) hidx

private def fano7Masks : List Nat := [7, 25, 97, 42, 82, 76, 52]

private theorem init_row_fano7 : (rowsTree.get? 0).map Row.blocks = some fano7Masks := by decide

private theorem color_of_canonical_fano7 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hdom : ∀ b ∈ L, 3 ≤ b.card → ∀ x ∈ b, x.val < 11)
    (hsub : stateOf12 fano7Masks ⊆ L.filter (fun b => 3 ≤ b.card))
    (hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let J := L.filter (fun b => 3 ≤ b.card)
  let J0 := stateOf12 fano7Masks
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 11 :=
    fun b hb => hdom b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have hJ_max : ∀ b ∈ J \ J0, b.card ≤ 3 :=
    fun b hb => hle3 b (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_fano7 all_rows_checked
      J J0 hsub rfl hm11 hJ_large hJ_max hJ_dom hJ_lin
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hsize A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL : V ∈ L := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin A.val A.property V hVL hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hsize B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL : V ∈ L := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B.val B.property V hVL hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map

end E19Fano7Cert


namespace E19H2H4H2Part2

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1
private abbrev ProperCol {k : ℕ} (T : Space) (c : ↑T → Fin k) : Prop :=
  ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
private abbrev IsClique (K : Space) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty
private abbrev deg (K : Space) (v : Point) : ℕ := (K.filter fun t => v ∈ t).card

private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    calc 2 = ({u, v} : Block).card := (card_pair huv).symm
      _ ≤ (a ∩ b).card := card_le_card hsub
  have := hlin a ha b hb hne
  omega

private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j

set_option maxHeartbeats 1200000 in
private lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
    (hntv : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 2 * k) :
    ∃ c3 : ↑K → Fin k,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin k, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 2 * k - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨k, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · exact hle1.trans (Nat.pos_of_ne_zero hU0)
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩; rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntvH := hntv H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'; exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq2k : W ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq2k v < eq2k (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq2k (partner v) < eq2k v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps_k : reps.card = k := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin k := Finset.equivFinOfCardEq hreps_k
  let rep (v : W) : W := if eq2k v < eq2k (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin k := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two


private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega


private lemma star_card_le_three_of_avoid {K : Space} (hlin : Linear K)
    (h3 : ∀ t ∈ K, t.card = 3) (hcl : IsClique K) {x : Point} {t₀ : Block}
    (ht₀ : t₀ ∈ K) (hx : x ∉ t₀) :
    deg K x ≤ 3 := by
  let S := K.filter fun t => x ∈ t
  have hinj : ∀ t ∈ S, ∃ y ∈ t₀, y ∈ t := fun t ht => by
    obtain ⟨y, hy⟩ := hcl t₀ ht₀ t (mem_filter.mp ht).1
    exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
  choose f hf1 hf2 using hinj
  have hfinj : Function.Injective (fun t : ↑S => f t.1 t.2) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have hxa : x ∈ a.1 := (mem_filter.mp a.2).2
    have hxb : x ∈ b.1 := (mem_filter.mp b.2).2
    have hfa : f a.1 a.2 ∈ a.1 := hf2 a.1 a.2
    have hfb : f a.1 a.2 ∈ b.1 := hab ▸ hf2 b.1 b.2
    have hne : x ≠ f a.1 a.2 := fun h => hx (h ▸ hf1 a.1 a.2)
    exact pair_eq_block hlin hne (mem_filter.mp a.2).1 (mem_filter.mp b.2).1 hxa hfa hxb hfb
  have hle : S.attach.card ≤ t₀.card := by
    calc S.attach.card = (S.attach.image fun t => f t.1 t.2).card :=
          (card_image_of_injective _ hfinj).symm
      _ ≤ t₀.card := card_le_card (fun y hy => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hy; exact hf1 t.1 t.2)
  rw [card_attach, h3 t₀ ht₀] at hle
  exact hle

private lemma star_supp_card {K : Space} (hlin : Linear K) (h3 : ∀ t ∈ K, t.card = 3)
    {x : Point} (hall : ∀ t ∈ K, x ∈ t) :
    (K.biUnion id).card = if K = ∅ then 0 else 1 + 2 * K.card := by
  split_ifs with hE
  · subst hE; simp
  · have hne : K.Nonempty := nonempty_iff_ne_empty.mpr hE
    have hx_in : x ∈ K.biUnion id := by
      obtain ⟨t, ht⟩ := hne
      exact mem_biUnion.mpr ⟨t, ht, hall t ht⟩
    have herase : (K.biUnion id).erase x = K.biUnion fun t => t.erase x := by
      ext y; simp only [mem_erase, mem_biUnion, id_eq]
      exact ⟨fun ⟨hne, t, ht, hy⟩ => ⟨t, ht, hne, hy⟩, fun ⟨t, ht, hne, hy⟩ => ⟨hne, t, ht, hy⟩⟩
    have hdisj : (K : Set Block).PairwiseDisjoint fun t => t.erase x := by
      intro a ha b hb hab
      change Disjoint (a.erase x) (b.erase x)
      rw [Finset.disjoint_left]
      intro y hya hyb
      have hne : x ≠ y := (mem_erase.mp hya).1.symm
      exact hab (pair_eq_block hlin hne ha hb (hall a ha) (mem_erase.mp hya).2
        (hall b hb) (mem_erase.mp hyb).2)
    have hcard_er : ((K.biUnion id).erase x).card = 2 * K.card := by
      rw [herase, card_biUnion hdisj]
      have hsum : ∑ t ∈ K, (t.erase x).card = ∑ _t ∈ K, 2 :=
        sum_congr rfl fun t ht => by rw [card_erase_of_mem (hall t ht), h3 t ht]
      rw [hsum, sum_const, smul_eq_mul]; omega
    have := card_erase_add_one hx_in
    omega

private lemma deg_le_five_of_linear {K : Space} (hlin : Linear K) (h3 : ∀ t ∈ K, t.card = 3)
    (x : Point) : deg K x ≤ 5 := by
  let S := K.filter fun t => x ∈ t
  have hsub : S ⊆ K := filter_subset _ _
  have hS := star_supp_card (fun a ha b hb => hlin a (hsub ha) b (hsub hb))
    (fun t ht => h3 t (hsub ht)) (fun t ht => (mem_filter.mp ht).2)
  have hle12 : (S.biUnion id).card ≤ 12 := by
    calc (S.biUnion id).card ≤ (univ : Block).card := card_le_card (subset_univ _)
      _ = 12 := by simp
  by_cases hE : S = ∅
  · change S.card ≤ 5; simp [hE]
  · rw [if_neg hE] at hS; change S.card ≤ 5; omega

private lemma clique_deg_le_three_of_six {F : Space} (hlin : Linear F)
    (h3 : ∀ t ∈ F, t.card = 3) (hcl : IsClique F) (hcard : F.card = 6) (x : Point) :
    deg F x ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hall : ∀ t ∈ F, x ∈ t := by
    intro t ht
    by_contra hx
    have := star_card_le_three_of_avoid hlin h3 hcl ht hx
    omega
  have hdeg6 : deg F x = 6 := by
    change (F.filter fun t => x ∈ t).card = 6
    rw [filter_true_of_mem hall, hcard]
  have := deg_le_five_of_linear hlin h3 x
  omega

private lemma sum_deg_sub_one_of_clique {K : Space} (hcl : IsClique K) {t₀ : Block} (ht₀ : t₀ ∈ K) :
    K.card - 1 ≤ ∑ u ∈ t₀, (deg K u - 1) := by
  have hsub : K.erase t₀ ⊆ t₀.biUnion fun u => (K.filter fun t => u ∈ t).erase t₀ := by
    intro t ht
    obtain ⟨hne, htK⟩ := mem_erase.mp ht
    obtain ⟨u, hu⟩ := hcl t₀ ht₀ t htK
    exact mem_biUnion.mpr ⟨u, (mem_inter.mp hu).1, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨htK, (mem_inter.mp hu).2⟩⟩⟩
  calc K.card - 1 = (K.erase t₀).card := (card_erase_of_mem ht₀).symm
    _ ≤ (t₀.biUnion fun u => (K.filter fun t => u ∈ t).erase t₀).card := card_le_card hsub
    _ ≤ ∑ u ∈ t₀, ((K.filter fun t => u ∈ t).erase t₀).card := card_biUnion_le
    _ = ∑ u ∈ t₀, (deg K u - 1) := sum_congr rfl fun u hu =>
        card_erase_of_mem (mem_filter.mpr ⟨ht₀, hu⟩)

private lemma mem_triple_eq {t : Block} {a b c : Point} (ht : t.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) :
    t = {a, b, c} := by
  symm; apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [ht, card_insert_of_notMem (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact hab h; exact hac h),
        card_pair hbc]

private lemma five_clique_structure {K : Space} (hlin : Linear K)
    (h3 : ∀ t ∈ K, t.card = 3) (hcl : IsClique K) (hcard : K.card = 5) :
    (∃ x : Point, ∀ t ∈ K, x ∈ t) ∨
    (∃ a b c d e f g : Point,
      ([a, b, c, d, e, f, g] : List Point).Nodup ∧
      K = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}}) := by
  by_cases hstar : ∃ x : Point, 4 ≤ deg K x
  · left
    obtain ⟨x, hx⟩ := hstar
    refine ⟨x, fun t ht => ?_⟩
    by_contra hxt
    have := star_card_le_three_of_avoid hlin h3 hcl ht hxt
    omega
  · right
    push Not at hstar
    have hdeg_le3 : ∀ x : Point, deg K x ≤ 3 := fun x => Nat.lt_succ_iff.mp (hstar x)
    obtain ⟨t₀, ht₀⟩ := card_pos.mp (by omega : 0 < K.card)
    have hsum := sum_deg_sub_one_of_clique hcl ht₀
    rw [hcard] at hsum
    obtain ⟨x, hxt₀, hx3⟩ : ∃ x ∈ t₀, deg K x = 3 := by
      by_contra hall; push Not at hall
      have hle : ∑ u ∈ t₀, (deg K u - 1) ≤ ∑ _u ∈ t₀, 1 := sum_le_sum fun u hu => by
        have := hdeg_le3 u; have := hall u hu; omega
      rw [sum_const, smul_eq_mul, h3 t₀ ht₀] at hle; omega
    let Sx := K.filter fun t => x ∈ t
    have hSx_card : Sx.card = 3 := hx3
    have ht₀Sx : t₀ ∈ Sx := mem_filter.mpr ⟨ht₀, hxt₀⟩
    have hSx_er : (Sx.erase t₀).card = 2 := by rw [card_erase_of_mem ht₀Sx, hSx_card]
    obtain ⟨t₁, t₂, ht12, hSx_eq⟩ := card_eq_two.mp hSx_er
    have ht₁Sx : t₁ ∈ Sx := mem_of_mem_erase (hSx_eq ▸ mem_insert_self t₁ {t₂})
    have ht₂Sx : t₂ ∈ Sx := mem_of_mem_erase (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t₂))
    have ht01 : t₀ ≠ t₁ := (mem_erase.mp (hSx_eq ▸ mem_insert_self t₁ {t₂})).1.symm
    have ht02 : t₀ ≠ t₂ := (mem_erase.mp (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t₂))).1.symm
    have ht₁K : t₁ ∈ K := (mem_filter.mp ht₁Sx).1
    have ht₂K : t₂ ∈ K := (mem_filter.mp ht₂Sx).1
    have hx₁ : x ∈ t₁ := (mem_filter.mp ht₁Sx).2
    have hx₂ : x ∈ t₂ := (mem_filter.mp ht₂Sx).2
    have hRem_card : (K \ Sx).card = 2 := by
      rw [card_sdiff_of_subset (filter_subset _ _), hcard, hSx_card]
    obtain ⟨t₃, t₄, ht34, hRem_eq⟩ := card_eq_two.mp hRem_card
    have ht₃R : t₃ ∈ K \ Sx := hRem_eq ▸ mem_insert_self t₃ {t₄}
    have ht₄R : t₄ ∈ K \ Sx := hRem_eq ▸ mem_insert_of_mem (mem_singleton_self t₄)
    have ht₃K : t₃ ∈ K := (mem_sdiff.mp ht₃R).1
    have ht₄K : t₄ ∈ K := (mem_sdiff.mp ht₄R).1
    have hx₃ : x ∉ t₃ := fun h => (mem_sdiff.mp ht₃R).2 (mem_filter.mpr ⟨ht₃K, h⟩)
    have hx₄ : x ∉ t₄ := fun h => (mem_sdiff.mp ht₄R).2 (mem_filter.mpr ⟨ht₄K, h⟩)
    obtain ⟨b0, hb0_0, hb0_3⟩ : ∃ u, u ∈ t₀ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₀ ht₀ t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨d0, hd0_1, hd0_3⟩ : ∃ u, u ∈ t₁ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₁ ht₁K t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨f0, hf0_2, hf0_3⟩ : ∃ u, u ∈ t₂ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₂ ht₂K t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    have hxb0 : x ≠ b0 := fun h => hx₃ (h ▸ hb0_3)
    have hxd0 : x ≠ d0 := fun h => hx₃ (h ▸ hd0_3)
    have hxf0 : x ≠ f0 := fun h => hx₃ (h ▸ hf0_3)
    have hbd0 : b0 ≠ d0 := fun h => ht01 (pair_eq_block hlin hxb0 ht₀ ht₁K hxt₀ hb0_0 hx₁ (h ▸ hd0_1))
    have hbf0 : b0 ≠ f0 := fun h => ht02 (pair_eq_block hlin hxb0 ht₀ ht₂K hxt₀ hb0_0 hx₂ (h ▸ hf0_2))
    have hdf0 : d0 ≠ f0 := fun h => ht12 (pair_eq_block hlin hxd0 ht₁K ht₂K hx₁ hd0_1 hx₂ (h ▸ hf0_2))
    have ht₃_eq : t₃ = {b0, d0, f0} := mem_triple_eq (h3 t₃ ht₃K) hbd0 hbf0 hdf0 hb0_3 hd0_3 hf0_3
    obtain ⟨b1, hb1_0, hb1_4⟩ : ∃ u, u ∈ t₀ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₀ ht₀ t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨d1, hd1_1, hd1_4⟩ : ∃ u, u ∈ t₁ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₁ ht₁K t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨f1, hf1_2, hf1_4⟩ : ∃ u, u ∈ t₂ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₂ ht₂K t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    have hxb1 : x ≠ b1 := fun h => hx₄ (h ▸ hb1_4)
    have hxd1 : x ≠ d1 := fun h => hx₄ (h ▸ hd1_4)
    have hxf1 : x ≠ f1 := fun h => hx₄ (h ▸ hf1_4)
    have hbd1 : b1 ≠ d1 := fun h => ht01 (pair_eq_block hlin hxb1 ht₀ ht₁K hxt₀ hb1_0 hx₁ (h ▸ hd1_1))
    have hbf1 : b1 ≠ f1 := fun h => ht02 (pair_eq_block hlin hxb1 ht₀ ht₂K hxt₀ hb1_0 hx₂ (h ▸ hf1_2))
    have hdf1 : d1 ≠ f1 := fun h => ht12 (pair_eq_block hlin hxd1 ht₁K ht₂K hx₁ hd1_1 hx₂ (h ▸ hf1_2))
    have ht₄_eq : t₄ = {b1, d1, f1} := mem_triple_eq (h3 t₄ ht₄K) hbd1 hbf1 hdf1 hb1_4 hd1_4 hf1_4
    have hne_petal : ∀ {u v : Point} {A B : Block}, A ∈ Sx → B ∈ Sx → A ≠ B →
        u ∈ A → v ∈ B → x ≠ u → u ≠ v := by
      intro u v A B hA hB hAB hu hv hxu huv
      exact hAB (pair_eq_block hlin hxu (mem_filter.mp hA).1 (mem_filter.mp hB).1
        (mem_filter.mp hA).2 hu (mem_filter.mp hB).2 (huv ▸ hv))
    obtain ⟨w, hw⟩ := hcl t₃ ht₃K t₄ ht₄K
    have hw3 : w ∈ ({b0, d0, f0} : Block) := ht₃_eq ▸ (mem_inter.mp hw).1
    have hw4 : w ∈ ({b1, d1, f1} : Block) := ht₄_eq ▸ (mem_inter.mp hw).2
    have finish : ∀ (A B C : Block) (pb pd1 pd2 pf1 pf2 : Point),
        A ∈ Sx → B ∈ Sx → C ∈ Sx → A ≠ B → A ≠ C → B ≠ C →
        K = {A, B, C, t₃, t₄} →
        pb ∈ A → pd1 ∈ B → pd2 ∈ B → pf1 ∈ C → pf2 ∈ C →
        x ≠ pb → x ≠ pd1 → x ≠ pd2 → x ≠ pf1 → x ≠ pf2 →
        t₃ = {pb, pd1, pf1} → t₄ = {pb, pd2, pf2} →
        ∃ a b c d e f g : Point,
          ([a, b, c, d, e, f, g] : List Point).Nodup ∧
          K = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}} := by
      intro A B C pb pd1 pd2 pf1 pf2 hA hB hC hAB hAC hBC hKeq hpb hpd1 hpd2 hpf1 hpf2
        hxpb hxpd1 hxpd2 hxpf1 hxpf2 ht3e ht4e
      have hAK : A ∈ K := (mem_filter.mp hA).1
      have hBK : B ∈ K := (mem_filter.mp hB).1
      have hCK : C ∈ K := (mem_filter.mp hC).1
      have hxA : x ∈ A := (mem_filter.mp hA).2
      have hxB : x ∈ B := (mem_filter.mp hB).2
      have hxC : x ∈ C := (mem_filter.mp hC).2
      have hd12 : pd1 ≠ pd2 := fun h => ht34 (pair_eq_block hlin
        (hne_petal hA hB hAB hpb hpd1 hxpb) ht₃K ht₄K
        (ht3e ▸ by simp) (ht3e ▸ by simp) (ht4e ▸ by simp) (ht4e ▸ by simp [h]))
      have hf12 : pf1 ≠ pf2 := fun h => ht34 (pair_eq_block hlin
        (hne_petal hA hC hAC hpb hpf1 hxpb) ht₃K ht₄K
        (ht3e ▸ by simp) (ht3e ▸ by simp) (ht4e ▸ by simp) (ht4e ▸ by simp [h]))
      have hAer : ((A.erase x).erase pb).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxpb.symm, hpb⟩), card_erase_of_mem hxA, h3 A hAK]
      obtain ⟨pc, hpc_eq⟩ := card_eq_one.mp hAer
      have hpc_mem : pc ∈ (A.erase x).erase pb := hpc_eq ▸ mem_singleton_self pc
      have hpcA : pc ∈ A := (mem_erase.mp (mem_erase.mp hpc_mem).2).2
      have hxpc : x ≠ pc := (mem_erase.mp (mem_erase.mp hpc_mem).2).1.symm
      have hpbpc : pb ≠ pc := (mem_erase.mp hpc_mem).1.symm
      have hA_eq : A = {x, pb, pc} := mem_triple_eq (h3 A hAK) hxpb hxpc hpbpc hxA hpb hpcA
      have hB_eq : B = {x, pd1, pd2} := mem_triple_eq (h3 B hBK) hxpd1 hxpd2 hd12 hxB hpd1 hpd2
      have hC_eq : C = {x, pf1, pf2} := mem_triple_eq (h3 C hCK) hxpf1 hxpf2 hf12 hxC hpf1 hpf2
      refine ⟨x, pb, pc, pd1, pd2, pf1, pf2, ?_, ?_⟩
      · have h1 := hne_petal hA hB hAB hpb hpd1 hxpb
        have h2 := hne_petal hA hB hAB hpb hpd2 hxpb
        have h3' := hne_petal hA hC hAC hpb hpf1 hxpb
        have h4 := hne_petal hA hC hAC hpb hpf2 hxpb
        have h5 := hne_petal hA hB hAB hpcA hpd1 hxpc
        have h6 := hne_petal hA hB hAB hpcA hpd2 hxpc
        have h7 := hne_petal hA hC hAC hpcA hpf1 hxpc
        have h8 := hne_petal hA hC hAC hpcA hpf2 hxpc
        have h9 := hne_petal hB hC hBC hpd1 hpf1 hxpd1
        have h10 := hne_petal hB hC hBC hpd1 hpf2 hxpd1
        have h11 := hne_petal hB hC hBC hpd2 hpf1 hxpd2
        have h12 := hne_petal hB hC hBC hpd2 hpf2 hxpd2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hxpb, hxpc, hxpd1, hxpd2, hxpf1, hxpf2⟩,
               ⟨hpbpc, h1, h2, h3', h4⟩,
               ⟨h5, h6, h7, h8⟩,
               ⟨hd12, h9, h10⟩,
               ⟨h11, h12⟩,
               hf12⟩
      · rw [hKeq, hA_eq, hB_eq, hC_eq, ht3e, ht4e]
    have hK_all : K = {t₀, t₁, t₂, t₃, t₄} := by
      have hSx_all : Sx = {t₀, t₁, t₂} := by rw [← insert_erase ht₀Sx, hSx_eq]
      have hu : Sx ∪ K \ Sx = K := union_sdiff_of_subset (filter_subset _ _)
      rw [hRem_eq, hSx_all] at hu
      rw [← hu]; ext t; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
    simp only [mem_insert, mem_singleton] at hw3 hw4
    rcases hw3 with h3w | h3w | h3w <;> rcases hw4 with h4w | h4w | h4w
    · have hbb : b0 = b1 := h3w.symm.trans h4w
      exact finish t₀ t₁ t₂ b0 d0 d1 f0 f1 ht₀Sx ht₁Sx ht₂Sx ht01 ht02 ht12 hK_all
        hb0_0 hd0_1 hd1_1 hf0_2 hf1_2 hxb0 hxd0 hxd1 hxf0 hxf1 ht₃_eq (hbb ▸ ht₄_eq)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₀Sx ht₁Sx ht01 hb0_0 hd1_1 hxb0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₀Sx ht₂Sx ht02 hb0_0 hf1_2 hxb0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₁Sx ht₀Sx ht01.symm hd0_1 hb1_0 hxd0)
    · have hdd : d0 = d1 := h3w.symm.trans h4w
      have hK2 : K = {t₁, t₀, t₂, t₃, t₄} := by
        rw [hK_all]; ext t; simp only [mem_insert, mem_singleton, or_left_comm]
      have ht3' : t₃ = {d0, b0, f0} := by
        rw [ht₃_eq]; ext u; simp only [mem_insert, mem_singleton, or_left_comm]
      have ht4' : t₄ = {d0, b1, f1} := by
        rw [ht₄_eq, ← hdd]; ext u; simp only [mem_insert, mem_singleton, or_left_comm]
      exact finish t₁ t₀ t₂ d0 b0 b1 f0 f1 ht₁Sx ht₀Sx ht₂Sx ht01.symm ht12 ht02 hK2
        hd0_1 hb0_0 hb1_0 hf0_2 hf1_2 hxd0 hxb0 hxb1 hxf0 hxf1 ht3' ht4'
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₁Sx ht₂Sx ht12 hd0_1 hf1_2 hxd0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₂Sx ht₀Sx ht02.symm hf0_2 hb1_0 hxf0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₂Sx ht₁Sx ht12.symm hf0_2 hd1_1 hxf0)
    · have hff : f0 = f1 := h3w.symm.trans h4w
      have hK2 : K = {t₂, t₀, t₁, t₃, t₄} := by
        rw [hK_all]; ext t; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h) <;> simp [h]⟩
      have ht3' : t₃ = {f0, b0, d0} := by
        rw [ht₃_eq]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
      have ht4' : t₄ = {f0, b1, d1} := by
        rw [ht₄_eq, ← hff]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
      exact finish t₂ t₀ t₁ f0 b0 b1 d0 d1 ht₂Sx ht₀Sx ht₁Sx ht02.symm ht12.symm ht01 hK2
        hf0_2 hb0_0 hb1_0 hd0_1 hd1_1 hxf0 hxb0 hxb1 hxd0 hxd1 ht3' ht4'

private lemma six_clique_is_fano1 {F : Space} (hlin : Linear F)
    (h3 : ∀ t ∈ F, t.card = 3) (hcl : IsClique F) (hcard : F.card = 6) :
    ∃ a b c d e f g : Point,
      ([a, b, c, d, e, f, g] : List Point).Nodup ∧
      F = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}, {c, d, g}} := by
  obtain ⟨t₅, ht₅⟩ := card_pos.mp (by omega : 0 < F.card)
  let K := F.erase t₅
  have hKcard : K.card = 5 := by rw [card_erase_of_mem ht₅, hcard]
  have hKsub : K ⊆ F := erase_subset t₅ F
  have hKlin : Linear K := fun a ha b hb => hlin a (hKsub ha) b (hKsub hb)
  have hK3 : ∀ t ∈ K, t.card = 3 := fun t ht => h3 t (hKsub ht)
  have hKcl : IsClique K := fun a ha b hb => hcl a (hKsub ha) b (hKsub hb)
  rcases five_clique_structure hKlin hK3 hKcl hKcard with ⟨x, hx⟩ | ⟨a, b, c, d, e, f, g, hnd, hKeq⟩
  · have hdeg5 : 5 ≤ deg F x := by
      calc 5 = K.card := hKcard.symm
        _ ≤ (F.filter fun t => x ∈ t).card := card_le_card fun t ht => mem_filter.mpr ⟨hKsub ht, hx t ht⟩
    have := clique_deg_le_three_of_six hlin h3 hcl hcard x
    omega
  · have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd'
    rcases hnd' with ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
      ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩
    have ht0 : ({a, b, c} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht1 : ({a, d, e} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht2 : ({a, f, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht3 : ({b, d, f} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht4 : ({b, e, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht₅_notK : t₅ ∉ K := notMem_erase t₅ F
    have hne50 : t₅ ≠ {a, b, c} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne51 : t₅ ≠ {a, d, e} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne52 : t₅ ≠ {a, f, g} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne53 : t₅ ≠ {b, d, f} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne54 : t₅ ≠ {b, e, g} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have ha_not5 : a ∉ t₅ := by
      intro ha5
      have h4 : 4 ≤ deg F a := by
        have hsub : ({t₅, {a, b, c}, {a, d, e}, {a, f, g}} : Space) ⊆ F.filter fun t => a ∈ t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ht₅, ha5⟩
          · exact mem_filter.mpr ⟨ht0, by simp⟩
          · exact mem_filter.mpr ⟨ht1, by simp⟩
          · exact mem_filter.mpr ⟨ht2, by simp⟩
        have h01 : ({a, b, c} : Block) ≠ {a, d, e} := fun h => by
          have : b ∈ ({a, d, e} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'.symm
          · exact hbd h'
          · exact hbe h'
        have h02 : ({a, b, c} : Block) ≠ {a, f, g} := fun h => by
          have : b ∈ ({a, f, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'.symm
          · exact hbf h'
          · exact hbg h'
        have h12 : ({a, d, e} : Block) ≠ {a, f, g} := fun h => by
          have : d ∈ ({a, f, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact had h'.symm
          · exact hdf h'
          · exact hdg h'
        have hc4 : ({t₅, {a, b, c}, {a, d, e}, {a, f, g}} : Space).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne50, hne51, hne52]),
              card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        exact hc4 ▸ card_le_card hsub
      have := clique_deg_le_three_of_six hlin h3 hcl hcard a; omega
    have hb_not5 : b ∉ t₅ := by
      intro hb5
      have h4 : 4 ≤ deg F b := by
        have hsub : ({t₅, {a, b, c}, {b, d, f}, {b, e, g}} : Space) ⊆ F.filter fun t => b ∈ t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ht₅, hb5⟩
          · exact mem_filter.mpr ⟨ht0, by simp⟩
          · exact mem_filter.mpr ⟨ht3, by simp⟩
          · exact mem_filter.mpr ⟨ht4, by simp⟩
        have h03 : ({a, b, c} : Block) ≠ {b, d, f} := fun h => by
          have : a ∈ ({b, d, f} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'
          · exact had h'
          · exact haf h'
        have h04 : ({a, b, c} : Block) ≠ {b, e, g} := fun h => by
          have : a ∈ ({b, e, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'
          · exact hae h'
          · exact hag h'
        have h34 : ({b, d, f} : Block) ≠ {b, e, g} := fun h => by
          have : d ∈ ({b, e, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hbd h'.symm
          · exact hde h'
          · exact hdg h'
        have hc4 : ({t₅, {a, b, c}, {b, d, f}, {b, e, g}} : Space).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne50, hne53, hne54]),
              card_insert_of_notMem (by simp [h03, h04]), card_pair h34]
        exact hc4 ▸ card_le_card hsub
      have := clique_deg_le_three_of_six hlin h3 hcl hcard b; omega
    have hc5 : c ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, b, c} ht0
      have hu5 := (mem_inter.mp hu).1
      have hu0 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu0
      rcases hu0 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact absurd hu5 hb_not5
      · exact hu5
    have hde5 : d ∈ t₅ ∨ e ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, d, e} ht1
      have hu5 := (mem_inter.mp hu).1
      have hu1 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact Or.inl hu5
      · exact Or.inr hu5
    have hfg5 : f ∈ t₅ ∨ g ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, f, g} ht2
      have hu5 := (mem_inter.mp hu).1
      have hu2 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu2
      rcases hu2 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact Or.inl hu5
      · exact Or.inr hu5
    have hF_ins : F = insert t₅ K := (insert_erase ht₅).symm
    rcases hde5 with hd5 | he5 <;> rcases hfg5 with hf5 | hg5
    · exact absurd (pair_eq_block hlin hdf ht₅ ht3 hd5 hf5 (by simp) (by simp)) hne53
    · have ht5_eq : t₅ = {c, d, g} := mem_triple_eq (h3 t₅ ht₅) hcd hcg hdg hc5 hd5 hg5
      refine ⟨a, b, c, d, e, f, g, hnd, ?_⟩
      rw [hF_ins, ht5_eq, hKeq]; ext t; simp only [mem_insert, mem_singleton]
      exact ⟨by rintro (h|h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h|h) <;> simp [h]⟩
    · have ht5_eq : t₅ = {c, e, f} := mem_triple_eq (h3 t₅ ht₅) hce hcf hef hc5 he5 hf5
      refine ⟨a, b, c, e, d, g, f, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hab, hac, hae, had, hag, haf⟩,
               ⟨hbc, hbe, hbd, hbg, hbf⟩,
               ⟨hce, hcd, hcg, hcf⟩,
               ⟨Ne.symm hde, heg, hef⟩,
               ⟨hdg, hdf⟩,
               Ne.symm hfg⟩
      · rw [hF_ins, ht5_eq, hKeq]
        have he1 : ({a, d, e} : Block) = {a, e, d} := by
          ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
        have he2 : ({a, f, g} : Block) = {a, g, f} := by
          ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
        rw [he1, he2]; ext t; simp only [mem_insert, mem_singleton]
        exact ⟨by rintro (h|h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h|h) <;> simp [h]⟩
    · exact absurd (pair_eq_block hlin heg ht₅ ht4 he5 hg5 (by simp) (by simp)) hne54


/- Append to lines 1..794 of test_part2.lean for h2_part2.lean -/

set_option maxHeartbeats 800000 in
private lemma seven_clique_is_fano7 {F : Space} (hlin : Linear F)
    (h3 : ∀ t ∈ F, t.card = 3) (hcl : IsClique F) (hF7 : F.card = 7) :
    ∃ a b c d e f g : Point, [a, b, c, d, e, f, g].Nodup ∧
      F = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}, {c, d, g}, {c, e, f}} := by
  obtain ⟨t₆, ht₆⟩ := card_pos.mp (by omega : 0 < F.card)
  let K := F.erase t₆
  have hKsub : K ⊆ F := erase_subset _ _
  have hK6 : K.card = 6 := by rw [card_erase_of_mem ht₆, hF7]
  obtain ⟨a, b, c, d, e, f, g, hnd, hKeq⟩ :=
    six_clique_is_fano1 (fun u hu v hv => hlin u (hKsub hu) v (hKsub hv))
      (fun u hu => h3 u (hKsub hu)) (fun u hu v hv => hcl u (hKsub hu) v (hKsub hv)) hK6
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
          ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩ := hnd'
  have ht0 : ({a, b, c} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht1 : ({a, d, e} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht2 : ({a, f, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht3 : ({b, d, f} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht4 : ({b, e, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht5 : ({c, d, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
  have ht6nK : t₆ ∉ K := notMem_erase t₆ F
  have hne0 : t₆ ≠ {a, b, c} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have hne1 : t₆ ≠ {a, d, e} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have hne2 : t₆ ≠ {a, f, g} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have hne3 : t₆ ≠ {b, d, f} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have hne4 : t₆ ≠ {b, e, g} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have hne5 : t₆ ≠ {c, d, g} := fun h => ht6nK (by rw [h, hKeq]; simp)
  have ha_not : a ∉ t₆ := by
    intro ha6
    obtain ⟨u, hu⟩ := hcl t₆ ht₆ {b, d, f} ht3
    have hu6 := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2
    simp only [mem_insert, mem_singleton] at hu3
    rcases hu3 with rfl | rfl | rfl
    · exact hne0 (pair_eq_block hlin hab ht₆ ht0 ha6 hu6 (by simp) (by simp))
    · exact hne1 (pair_eq_block hlin had ht₆ ht1 ha6 hu6 (by simp) (by simp))
    · exact hne2 (pair_eq_block hlin haf ht₆ ht2 ha6 hu6 (by simp) (by simp))
  have hb_not : b ∉ t₆ := by
    intro hb6
    obtain ⟨u, hu⟩ := hcl t₆ ht₆ {a, d, e} ht1
    have hu6 := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
    simp only [mem_insert, mem_singleton] at hu1
    rcases hu1 with rfl | rfl | rfl
    · exact ha_not hu6
    · exact hne3 (pair_eq_block hlin hbd ht₆ ht3 hb6 hu6 (by simp) (by simp))
    · exact hne4 (pair_eq_block hlin hbe ht₆ ht4 hb6 hu6 (by simp) (by simp))
  have hc6 : c ∈ t₆ := by
    obtain ⟨u, hu⟩ := hcl t₆ ht₆ {a, b, c} ht0
    have hu6 := (mem_inter.mp hu).1; have hu0 := (mem_inter.mp hu).2
    simp only [mem_insert, mem_singleton] at hu0
    rcases hu0 with rfl | rfl | rfl
    · exact absurd hu6 ha_not
    · exact absurd hu6 hb_not
    · exact hu6
  have he6 : e ∈ t₆ := by
    obtain ⟨u, hu⟩ := hcl t₆ ht₆ {a, d, e} ht1
    have hu6 := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
    simp only [mem_insert, mem_singleton] at hu1
    rcases hu1 with rfl | rfl | rfl
    · exact absurd hu6 ha_not
    · exact absurd (pair_eq_block hlin hcd ht₆ ht5 hc6 hu6 (by simp) (by simp)) hne5
    · exact hu6
  have hf6 : f ∈ t₆ := by
    obtain ⟨u, hu⟩ := hcl t₆ ht₆ {a, f, g} ht2
    have hu6 := (mem_inter.mp hu).1; have hu2 := (mem_inter.mp hu).2
    simp only [mem_insert, mem_singleton] at hu2
    rcases hu2 with rfl | rfl | rfl
    · exact absurd hu6 ha_not
    · exact hu6
    · exact absurd (pair_eq_block hlin hcg ht₆ ht5 hc6 hu6 (by simp) (by simp)) hne5
  have ht6_eq : t₆ = {c, e, f} := mem_triple_eq (h3 t₆ ht₆) hce hcf hef hc6 he6 hf6
  refine ⟨a, b, c, d, e, f, g, hnd, ?_⟩
  have hFins : F = insert t₆ K := (insert_erase ht₆).symm
  rw [hFins, ht6_eq, hKeq]
  ext t; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (h|h|h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h|h|h) <;> simp [h]⟩

private lemma two_singletons_card_le_nine {H : Space} {W : Block} (hlin : Linear H)
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W) (hW : W.card = 11)
    {t₁ t₂ : Block} (ht₁ : t₁ ∈ H) (ht₂ : t₂ ∈ H) (hne : t₁ ≠ t₂)
    (hhit : ∀ t ∈ H, (t ∩ t₁).Nonempty ∧ (t ∩ t₂).Nonempty) : H.card ≤ 9 := by
  obtain ⟨a, ha⟩ := (hhit t₁ ht₁).2
  have ha1 : a ∈ t₁ := (mem_inter.mp ha).1
  have ha2 : a ∈ t₂ := (mem_inter.mp ha).2
  have hdisj12 : Disjoint (t₁.erase a) (t₂.erase a) := by
    rw [disjoint_left]; intro x hx1 hx2
    have hxa : x ≠ a := (mem_erase.mp hx1).1
    exact hne (pair_eq_block hlin hxa ht₁ ht₂ (mem_erase.mp hx1).2 ha1 (mem_erase.mp hx2).2 ha2)
  have he1 : (t₁.erase a).card = 2 := by rw [card_erase_of_mem ha1, h3 t₁ ht₁]
  have he2 : (t₂.erase a).card = 2 := by rw [card_erase_of_mem ha2, h3 t₂ ht₂]
  have h5_sub : t₁ ∪ t₂ ⊆ W := union_subset (hsupp t₁ ht₁) (hsupp t₂ ht₂)
  have h12_inter : (t₁ ∩ t₂).card = 1 := by
    have hge : 1 ≤ (t₁ ∩ t₂).card := card_pos.mpr ⟨a, ha⟩
    have hle := hlin t₁ ht₁ t₂ ht₂ hne; omega
  have h5_card : (t₁ ∪ t₂).card = 5 := by
    have := card_union_add_card_inter t₁ t₂
    rw [h3 t₁ ht₁, h3 t₂ ht₂, h12_inter] at this; omega
  let H_in := H.filter fun t => a ∈ t
  let H_out := H.filter fun t => a ∉ t
  have hpart : H.card = H_in.card + H_out.card := by
    rw [← card_filter_add_card_filter_not (s := H) (p := fun t => a ∈ t)]
  have hin_le5 : H_in.card ≤ 5 := by
    have hle := deg_le_five_of_linear hlin h3 a; exact hle
  have hout_le4 : H_out.card ≤ 4 := by
    let P := (t₁.erase a) ×ˢ (t₂.erase a)
    have hP4 : P.card = 4 := by rw [card_product, he1, he2]
    have hmap : ∀ t ∈ H_out, ∃ p ∈ P, p.1 ∈ t ∧ p.2 ∈ t := by
      intro t ht
      have htH : t ∈ H := (mem_filter.mp ht).1
      have ha_not : a ∉ t := (mem_filter.mp ht).2
      obtain ⟨x, hx⟩ := (hhit t htH).1
      obtain ⟨y, hy⟩ := (hhit t htH).2
      have hxt : x ∈ t := (mem_inter.mp hx).1
      have hyt : y ∈ t := (mem_inter.mp hy).1
      have hxa : x ≠ a := fun h => ha_not (h ▸ hxt)
      have hya : y ≠ a := fun h => ha_not (h ▸ hyt)
      exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨hxa, (mem_inter.mp hx).2⟩,
        mem_erase.mpr ⟨hya, (mem_inter.mp hy).2⟩⟩, hxt, hyt⟩
    have hcard := card_le_card_of_injOn
      (f := fun t => if h : t ∈ H_out then (hmap t h).choose else (a, a))
      (s := H_out) (t := P)
      (fun t ht => by have ht : t ∈ H_out := Finset.mem_coe.mp ht; simp only [dif_pos ht]; exact Finset.mem_coe.mpr (hmap t ht).choose_spec.1)
      (fun t ht t' ht' heq => by
        have ht : t ∈ H_out := Finset.mem_coe.mp ht; have ht' : t' ∈ H_out := Finset.mem_coe.mp ht'
        simp only [dif_pos ht, dif_pos ht'] at heq
        set p := (hmap t ht).choose
        have hp := (hmap t ht).choose_spec
        have hp' := (hmap t' ht').choose_spec
        rw [← heq] at hp'
        have hp12 : p.1 ≠ p.2 := fun h =>
          disjoint_left.mp hdisj12 (mem_product.mp hp.1).1 (h ▸ (mem_product.mp hp.1).2)
        exact pair_eq_block hlin hp12 (mem_filter.mp ht).1 (mem_filter.mp ht').1
          hp.2.1 hp.2.2 hp'.2.1 hp'.2.2)
    omega
  omega

private lemma five_clique_transversals_le_two {H : Space} {W : Block} (hlin : Linear H)
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W) (hW : W.card = 11)
    {K : Space} (hKH : K ⊆ H) (hK5 : K.card = 5) (hKcl : IsClique K) :
    (H.filter fun t => t ∉ K ∧ ∀ k ∈ K, (t ∩ k).Nonempty).card ≤ 2 := by
  let R := H.filter fun t => t ∉ K ∧ ∀ k ∈ K, (t ∩ k).Nonempty
  rcases five_clique_structure (fun u hu v hv => hlin u (hKH hu) v (hKH hv))
      (fun u hu => h3 u (hKH hu)) hKcl hK5 with ⟨a, hstar⟩ | ⟨a, b, c, d, e, f, g, hnd, hKeq⟩
  · -- 5-star centered at a: zero transversals outside K!
    have hR0 : R = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro t ht
      have htH := (mem_filter.mp ht).1
      have ⟨htK, hhit⟩ := (mem_filter.mp ht).2
      by_cases hat : a ∈ t
      · -- a ∈ t means deg H a ≥ 6, impossible since W has 11 points!
        have hsub : insert t K ⊆ H.filter (fun u => a ∈ u) := by
          intro u hu; simp only [mem_insert] at hu
          rcases hu with rfl | huK
          · exact mem_filter.mpr ⟨htH, hat⟩
          · exact mem_filter.mpr ⟨hKH huK, hstar u huK⟩
        have h6 : 6 ≤ deg H a := by
          calc 6 = (insert t K).card := by rw [card_insert_of_notMem htK, hK5]
            _ ≤ deg H a := card_le_card hsub
        have := deg_le_five_of_linear hlin h3 a; omega
      · -- a ∉ t means t picks 1 point from each of 5 disjoint pairs (k \ {a}), needs ≥ 5 points!
        have h5 : 5 ≤ t.card := by
          have hinj : ∀ k ∈ K, ∃ x ∈ t, x ∈ k ∧ x ≠ a := by
            intro k hk; obtain ⟨x, hx⟩ := hhit k hk
            exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2, fun h => hat (h ▸ (mem_inter.mp hx).1)⟩
          have hle := card_le_card_of_injOn
            (f := fun k => if h : k ∈ K then (hinj k h).choose else a)
            (s := K) (t := t)
            (fun k hk => by have hk : k ∈ K := Finset.mem_coe.mp hk; simp only [dif_pos hk]; exact Finset.mem_coe.mpr (hinj k hk).choose_spec.1)
            (fun k₁ hk₁ k₂ hk₂ heq => by
              have hk₁ : k₁ ∈ K := Finset.mem_coe.mp hk₁; have hk₂ : k₂ ∈ K := Finset.mem_coe.mp hk₂
              simp only [dif_pos hk₁, dif_pos hk₂] at heq
              set x := (hinj k₁ hk₁).choose
              have hx1 := (hinj k₁ hk₁).choose_spec
              have hx2 := (hinj k₂ hk₂).choose_spec
              rw [← heq] at hx2
              exact pair_eq_block hlin hx1.2.2 (hKH hk₁) (hKH hk₂) hx1.2.1 (hstar k₁ hk₁) hx2.2.1 (hstar k₂ hk₂))
          omega
        have := h3 t htH; omega
    change R.card ≤ 2; rw [hR0, card_empty]; omega
  · -- Fano-2: every transversal outside K is {c, d, g} or {c, e, f}!
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd'
    obtain ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
            ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩ := hnd'
    have ht0 : ({a, b, c} : Block) ∈ K := hKeq ▸ by simp
    have ht1 : ({a, d, e} : Block) ∈ K := hKeq ▸ by simp
    have ht2 : ({a, f, g} : Block) ∈ K := hKeq ▸ by simp
    have ht3 : ({b, d, f} : Block) ∈ K := hKeq ▸ by simp
    have ht4 : ({b, e, g} : Block) ∈ K := hKeq ▸ by simp
    have hRsub : R ⊆ {{c, d, g}, {c, e, f}} := by
      intro t ht
      have htH := (mem_filter.mp ht).1
      have ⟨htK, hhit⟩ := (mem_filter.mp ht).2
      have hne0 : t ≠ {a, b, c} := fun h => htK (h ▸ ht0)
      have hne1 : t ≠ {a, d, e} := fun h => htK (h ▸ ht1)
      have hne2 : t ≠ {a, f, g} := fun h => htK (h ▸ ht2)
      have hne3 : t ≠ {b, d, f} := fun h => htK (h ▸ ht3)
      have hne4 : t ≠ {b, e, g} := fun h => htK (h ▸ ht4)
      have ha_not : a ∉ t := by
        intro hat; obtain ⟨u, hu⟩ := hhit {b, d, f} ht3
        have hut := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2
        simp only [mem_insert, mem_singleton] at hu3
        rcases hu3 with rfl | rfl | rfl
        · exact hne0 (pair_eq_block hlin hab htH (hKH ht0) hat hut (by simp) (by simp))
        · exact hne1 (pair_eq_block hlin had htH (hKH ht1) hat hut (by simp) (by simp))
        · exact hne2 (pair_eq_block hlin haf htH (hKH ht2) hat hut (by simp) (by simp))
      have hb_not : b ∉ t := by
        intro hbt; obtain ⟨u, hu⟩ := hhit {a, d, e} ht1
        have hut := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
        simp only [mem_insert, mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact ha_not hut
        · exact hne3 (pair_eq_block hlin hbd htH (hKH ht3) hbt hut (by simp) (by simp))
        · exact hne4 (pair_eq_block hlin hbe htH (hKH ht4) hbt hut (by simp) (by simp))
      have hct : c ∈ t := by
        obtain ⟨u, hu⟩ := hhit {a, b, c} ht0
        have hut := (mem_inter.mp hu).1; have hu0 := (mem_inter.mp hu).2
        simp only [mem_insert, mem_singleton] at hu0
        rcases hu0 with rfl | rfl | rfl
        · exact absurd hut ha_not
        · exact absurd hut hb_not
        · exact hut
      have hde_t : d ∈ t ∨ e ∈ t := by
        obtain ⟨u, hu⟩ := hhit {a, d, e} ht1
        have hut := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
        simp only [mem_insert, mem_singleton] at hu1
        rcases hu1 with rfl | rfl | rfl
        · exact absurd hut ha_not
        · exact Or.inl hut
        · exact Or.inr hut
      have hfg_t : f ∈ t ∨ g ∈ t := by
        obtain ⟨u, hu⟩ := hhit {a, f, g} ht2
        have hut := (mem_inter.mp hu).1; have hu2 := (mem_inter.mp hu).2
        simp only [mem_insert, mem_singleton] at hu2
        rcases hu2 with rfl | rfl | rfl
        · exact absurd hut ha_not
        · exact Or.inl hut
        · exact Or.inr hut
      simp only [mem_insert, mem_singleton]
      rcases hde_t with hdt | het <;> rcases hfg_t with hft | hgt
      · exact absurd (pair_eq_block hlin hdf htH (hKH ht3) hdt hft (by simp) (by simp)) hne3
      · exact Or.inl (mem_triple_eq (h3 t htH) hcd hcg hdg hct hdt hgt)
      · exact Or.inr (mem_triple_eq (h3 t htH) hce hcf hef hct het hft)
      · exact absurd (pair_eq_block hlin heg htH (hKH ht4) het hgt (by simp) (by simp)) hne4
    change R.card ≤ 2; calc R.card ≤ ({({c, d, g} : Block), {c, e, f}} : Space).card := card_le_card hRsub
      _ ≤ 2 := card_le_two

private lemma three_clique_six_transversals_conn {H : Space} {W : Block} (hlin : Linear H)
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W) (hW : W.card = 11)
    {K : Space} (hKH : K ⊆ H) (hK3 : K.card = 3) (hKcl : IsClique K)
    (hH9 : H.card = 9)
    (hhit : ∀ t ∈ H \ K, ∀ k ∈ K, (t ∩ k).Nonempty) :
    ∀ u v : ↑H, u.1 ∈ H \ K → v.1 ∈ H \ K → (disjGraph H).Reachable u v := by
  let H' := H \ K
  have hH'6 : H'.card = 6 := by rw [card_sdiff_of_subset hKH, hH9, hK3]
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, hKeq⟩ := card_eq_three.mp hK3
  have ht₁K : t₁ ∈ K := hKeq ▸ by simp
  have ht₂K : t₂ ∈ K := hKeq ▸ by simp
  have ht₃K : t₃ ∈ K := hKeq ▸ by simp
  have ht₁H : t₁ ∈ H := hKH ht₁K
  have ht₂H : t₂ ∈ H := hKH ht₂K
  have ht₃H : t₃ ∈ H := hKH ht₃K
  obtain ⟨a, ha12⟩ := hKcl t₁ ht₁K t₂ ht₂K
  have ha1 : a ∈ t₁ := (mem_inter.mp ha12).1
  have ha2 : a ∈ t₂ := (mem_inter.mp ha12).2
  by_cases ha3 : a ∈ t₃
  · -- 3-star centered at a!
    let X := H'.filter fun t => a ∈ t
    let Y := H'.filter fun t => a ∉ t
    have hXY : H'.card = X.card + Y.card :=
      (card_filter_add_card_filter_not (s := H') (p := fun t => a ∈ t)).symm
    have hX2 : X.card ≤ 2 := by
      have hdisjKX : Disjoint K X := disjoint_left.mpr fun t htK htX =>
        (mem_sdiff.mp (mem_filter.mp htX).1).2 htK
      have hsub : K ∪ X ⊆ H.filter fun t => a ∈ t := by
        intro t ht; rcases mem_union.mp ht with htK | htX
        · rw [hKeq] at htK; simp only [mem_insert, mem_singleton] at htK
          rcases htK with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ht₁H, ha1⟩
          · exact mem_filter.mpr ⟨ht₂H, ha2⟩
          · exact mem_filter.mpr ⟨ht₃H, ha3⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp htX).1).1, (mem_filter.mp htX).2⟩
      have hle : K.card + X.card ≤ deg H a := by
        rw [← card_union_of_disjoint hdisjKX]; exact card_le_card hsub
      have h5 := deg_le_five_of_linear hlin h3 a
      omega
    -- Every y ∈ Y lives inside Q = (t₁ ∪ t₂ ∪ t₃).erase a (card 6), so Y.card ≤ 4!
    let Q : Block := (t₁.erase a) ∪ (t₂.erase a) ∪ (t₃.erase a)
    have hd12 : Disjoint (t₁.erase a) (t₂.erase a) := by
      rw [disjoint_left]; intro x hx1 hx2
      exact h12 (pair_eq_block hlin (mem_erase.mp hx1).1 ht₁H ht₂H (mem_erase.mp hx1).2 ha1 (mem_erase.mp hx2).2 ha2)
    have hd13 : Disjoint (t₁.erase a) (t₃.erase a) := by
      rw [disjoint_left]; intro x hx1 hx3
      exact h13 (pair_eq_block hlin (mem_erase.mp hx1).1 ht₁H ht₃H (mem_erase.mp hx1).2 ha1 (mem_erase.mp hx3).2 ha3)
    have hd23 : Disjoint (t₂.erase a) (t₃.erase a) := by
      rw [disjoint_left]; intro x hx2 hx3
      exact h23 (pair_eq_block hlin (mem_erase.mp hx2).1 ht₂H ht₃H (mem_erase.mp hx2).2 ha2 (mem_erase.mp hx3).2 ha3)
    have hQ6 : Q.card = 6 := by
      have hd12_3 : Disjoint (t₁.erase a ∪ t₂.erase a) (t₃.erase a) := disjoint_union_left.mpr ⟨hd13, hd23⟩
      rw [card_union_of_disjoint hd12_3, card_union_of_disjoint hd12,
        card_erase_of_mem ha1, card_erase_of_mem ha2, card_erase_of_mem ha3,
        h3 t₁ ht₁H, h3 t₂ ht₂H, h3 t₃ ht₃H]
    have hYsubQ : ∀ y ∈ Y, y ⊆ Q := by
      intro y hy
      have hyH' := (mem_filter.mp hy).1
      have ha_not : a ∉ y := (mem_filter.mp hy).2
      have hyH := (mem_sdiff.mp hyH').1
      obtain ⟨x₁, hx₁⟩ := hhit y hyH' t₁ ht₁K
      obtain ⟨x₂, hx₂⟩ := hhit y hyH' t₂ ht₂K
      obtain ⟨x₃, hx₃⟩ := hhit y hyH' t₃ ht₃K
      have hx₁e : x₁ ∈ t₁.erase a := mem_erase.mpr ⟨fun h => ha_not (h ▸ (mem_inter.mp hx₁).1), (mem_inter.mp hx₁).2⟩
      have hx₂e : x₂ ∈ t₂.erase a := mem_erase.mpr ⟨fun h => ha_not (h ▸ (mem_inter.mp hx₂).1), (mem_inter.mp hx₂).2⟩
      have hx₃e : x₃ ∈ t₃.erase a := mem_erase.mpr ⟨fun h => ha_not (h ▸ (mem_inter.mp hx₃).1), (mem_inter.mp hx₃).2⟩
      have h12ne : x₁ ≠ x₂ := fun h => disjoint_left.mp hd12 hx₁e (h ▸ hx₂e)
      have h13ne : x₁ ≠ x₃ := fun h => disjoint_left.mp hd13 hx₁e (h ▸ hx₃e)
      have h23ne : x₂ ≠ x₃ := fun h => disjoint_left.mp hd23 hx₂e (h ▸ hx₃e)
      have hyeq := mem_triple_eq (h3 y hyH) h12ne h13ne h23ne
        (mem_inter.mp hx₁).1 (mem_inter.mp hx₂).1 (mem_inter.mp hx₃).1
      rw [hyeq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hx₁e)
      · exact mem_union_left _ (mem_union_right _ hx₂e)
      · exact mem_union_right _ hx₃e
    have hY4 : Y.card ≤ 4 :=
      six_pts_le_four_triples (fun y hy => h3 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
        (fun y₁ hy₁ y₂ hy₂ => hlin y₁ (mem_sdiff.mp (mem_filter.mp hy₁).1).1 y₂ (mem_sdiff.mp (mem_filter.mp hy₂).1).1)
        (by omega : Q.card ≤ 6) (biUnion_subset.mpr hYsubQ)
    have hX_pos : 0 < X.card := by omega
    have hY_pos : 0 < Y.card := by omega
    -- Every x ∈ X is disjoint from every y ∈ Y!
    have hdisj_XY : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y := by
      intro x hx y hy
      have hxH := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hax : a ∈ x := (mem_filter.mp hx).2
      have hxK : x ∉ K := (mem_sdiff.mp (mem_filter.mp hx).1).2
      rw [disjoint_left]; intro z hzx hzy
      have hzQ : z ∈ Q := hYsubQ y hy hzy
      have hza : z ≠ a := fun h => (mem_filter.mp hy).2 (h ▸ hzy)
      simp only [Q, mem_union] at hzQ
      rcases hzQ with (hz1 | hz2) | hz3
      · exact hxK (pair_eq_block hlin hza hxH ht₁H hzx hax (mem_erase.mp hz1).2 ha1 ▸ ht₁K)
      · exact hxK (pair_eq_block hlin hza hxH ht₂H hzx hax (mem_erase.mp hz2).2 ha2 ▸ ht₂K)
      · exact hxK (pair_eq_block hlin hza hxH ht₃H hzx hax (mem_erase.mp hz3).2 ha3 ▸ ht₃K)
    obtain ⟨x₀, hx₀⟩ := card_pos.mp hX_pos
    obtain ⟨y₀, hy₀⟩ := card_pos.mp hY_pos
    have hx₀H : x₀ ∈ H := (mem_sdiff.mp (mem_filter.mp hx₀).1).1
    have hy₀H : y₀ ∈ H := (mem_sdiff.mp (mem_filter.mp hy₀).1).1
    have hadj_xy : ∀ x (hx : x ∈ X) y (hy : y ∈ Y),
        (disjGraph H).Adj ⟨x, (mem_sdiff.mp (mem_filter.mp hx).1).1⟩
          ⟨y, (mem_sdiff.mp (mem_filter.mp hy).1).1⟩ := by
      intro x hx y hy
      refine ⟨fun heq => ?_, hdisj_XY x hx y hy⟩
      have hxy : x = y := congrArg Subtype.val heq
      exact (mem_filter.mp hy).2 (hxy ▸ (mem_filter.mp hx).2)
    have hreach_x0 : ∀ u : ↑H, u.1 ∈ H' → (disjGraph H).Reachable u ⟨x₀, hx₀H⟩ := by
      intro u hu
      by_cases hau : a ∈ u.1
      · have huX : u.1 ∈ X := mem_filter.mpr ⟨hu, hau⟩
        exact SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (hadj_xy u.1 huX y₀ hy₀))
          (SimpleGraph.Adj.reachable (hadj_xy x₀ hx₀ y₀ hy₀).symm)
      · have huY : u.1 ∈ Y := mem_filter.mpr ⟨hu, hau⟩
        exact SimpleGraph.Adj.reachable (hadj_xy x₀ hx₀ u.1 huY).symm
    intro u v hu hv
    exact (hreach_x0 u hu).trans (hreach_x0 v hv).symm
  · -- Triangle K₃: at most 4 transversals, contradicting H'.card = 6!
    exfalso
    obtain ⟨b, hb13⟩ := hKcl t₁ ht₁K t₃ ht₃K
    obtain ⟨d, hd23⟩ := hKcl t₂ ht₂K t₃ ht₃K
    have hb1 : b ∈ t₁ := (mem_inter.mp hb13).1; have hb3 : b ∈ t₃ := (mem_inter.mp hb13).2
    have hd2 : d ∈ t₂ := (mem_inter.mp hd23).1; have hd3 : d ∈ t₃ := (mem_inter.mp hd23).2
    have hab : a ≠ b := fun h => ha3 (h ▸ hb3)
    have had : a ≠ d := fun h => ha3 (h ▸ hd3)
    have hbd : b ≠ d := fun h => h12 (pair_eq_block hlin hab ht₁H ht₂H ha1 hb1 ha2 (h ▸ hd2))
    obtain ⟨c, hc1, hca, hcb⟩ : ∃ c ∈ t₁, c ≠ a ∧ c ≠ b := by
      have hlt : ({a, b} : Block).card < t₁.card := by rw [card_pair hab, h3 t₁ ht₁H]; omega
      obtain ⟨c, hc1, hcab⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert, mem_singleton, not_or] at hcab
      exact ⟨c, hc1, hcab.1, hcab.2⟩
    obtain ⟨e, he2, hea, hed⟩ : ∃ e ∈ t₂, e ≠ a ∧ e ≠ d := by
      have hlt : ({a, d} : Block).card < t₂.card := by rw [card_pair had, h3 t₂ ht₂H]; omega
      obtain ⟨e, he2, haed⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert, mem_singleton, not_or] at haed
      exact ⟨e, he2, haed.1, haed.2⟩
    obtain ⟨f, hf3, hfb, hfd⟩ : ∃ f ∈ t₃, f ≠ b ∧ f ≠ d := by
      have hlt : ({b, d} : Block).card < t₃.card := by rw [card_pair hbd, h3 t₃ ht₃H]; omega
      obtain ⟨f, hf3, hbfd⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [mem_insert, mem_singleton, not_or] at hbfd
      exact ⟨f, hf3, hbfd.1, hbfd.2⟩
    have ht1_eq : t₁ = {a, b, c} := mem_triple_eq (h3 t₁ ht₁H) hab hca.symm hcb.symm ha1 hb1 hc1
    have ht2_eq : t₂ = {a, d, e} := mem_triple_eq (h3 t₂ ht₂H) had hea.symm hed.symm ha2 hd2 he2
    have ht3_eq : t₃ = {b, d, f} := mem_triple_eq (h3 t₃ ht₃H) hbd hfb.symm hfd.symm hb3 hd3 hf3
    have hfa : f ≠ a := fun h => ha3 (h ▸ hf3)
    have hbe : b ≠ e := fun h => h12 (pair_eq_block hlin hab ht₁H ht₂H ha1 hb1 ha2 (h ▸ he2))
    have hcd : c ≠ d := fun h => h12 (pair_eq_block hlin had ht₁H ht₂H ha1 (h ▸ hc1) ha2 hd2)
    have hce : c ≠ e := fun h => h12 (pair_eq_block hlin hca.symm ht₁H ht₂H ha1 hc1 ha2 (h ▸ he2))
    have hcf : c ≠ f := fun h => h13 (pair_eq_block hlin hcb.symm ht₁H ht₃H hb1 hc1 hb3 (h ▸ hf3))
    have hef : e ≠ f := fun h => h23 (pair_eq_block hlin hed.symm ht₂H ht₃H hd2 he2 hd3 (h ▸ hf3))
    -- Every t ∈ H' belongs to one of 4 types, each having card ≤ 1!
    let S1 := H'.filter fun t => a ∈ t ∧ f ∈ t
    let S2 := H'.filter fun t => b ∈ t ∧ e ∈ t
    let S3 := H'.filter fun t => c ∈ t ∧ d ∈ t
    let S4 := H'.filter fun t => c ∈ t ∧ e ∈ t ∧ f ∈ t
    have hcov : H' ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro t ht
      have htH := (mem_sdiff.mp ht).1
      have htK := (mem_sdiff.mp ht).2
      have hne1 : t ≠ t₁ := fun h => htK (h ▸ ht₁K)
      have hne2 : t ≠ t₂ := fun h => htK (h ▸ ht₂K)
      have hne3 : t ≠ t₃ := fun h => htK (h ▸ ht₃K)
      by_cases hat : a ∈ t
      · obtain ⟨u, hu⟩ := hhit t ht t₃ ht₃K
        have hut := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2
        rw [ht3_eq] at hu3; simp only [mem_insert, mem_singleton] at hu3
        rcases hu3 with rfl | rfl | rfl
        · exact absurd (pair_eq_block hlin hab htH ht₁H hat hut ha1 hb1) hne1
        · exact absurd (pair_eq_block hlin had htH ht₂H hat hut ha2 hd2) hne2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hat, hut⟩)))
      · by_cases hbt : b ∈ t
        · obtain ⟨u, hu⟩ := hhit t ht t₂ ht₂K
          have hut := (mem_inter.mp hu).1; have hu2 := (mem_inter.mp hu).2
          rw [ht2_eq] at hu2; simp only [mem_insert, mem_singleton] at hu2
          rcases hu2 with rfl | rfl | rfl
          · exact absurd hut hat
          · exact absurd (pair_eq_block hlin hbd htH ht₃H hbt hut hb3 hd3) hne3
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hbt, hut⟩)))
        · have hct : c ∈ t := by
            obtain ⟨u, hu⟩ := hhit t ht t₁ ht₁K
            have hut := (mem_inter.mp hu).1; have hu1 := (mem_inter.mp hu).2
            rw [ht1_eq] at hu1; simp only [mem_insert, mem_singleton] at hu1
            rcases hu1 with rfl | rfl | rfl
            · exact absurd hut hat
            · exact absurd hut hbt
            · exact hut
          by_cases hdt : d ∈ t
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hct, hdt⟩))
          · have het : e ∈ t := by
              obtain ⟨u, hu⟩ := hhit t ht t₂ ht₂K
              have hut := (mem_inter.mp hu).1; have hu2 := (mem_inter.mp hu).2
              rw [ht2_eq] at hu2; simp only [mem_insert, mem_singleton] at hu2
              rcases hu2 with rfl | rfl | rfl
              · exact absurd hut hat
              · exact absurd hut hdt
              · exact hut
            have hft : f ∈ t := by
              obtain ⟨u, hu⟩ := hhit t ht t₃ ht₃K
              have hut := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2
              rw [ht3_eq] at hu3; simp only [mem_insert, mem_singleton] at hu3
              rcases hu3 with rfl | rfl | rfl
              · exact absurd hut hbt
              · exact absurd hut hdt
              · exact hut
            exact mem_union_right _ (mem_filter.mpr ⟨ht, hct, het, hft⟩)
    have hS1 : S1.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
      pair_eq_block hlin hfa.symm (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_sdiff.mp (mem_filter.mp hv).1).1
        (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    have hS2 : S2.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
      pair_eq_block hlin hbe (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_sdiff.mp (mem_filter.mp hv).1).1
        (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    have hS3 : S3.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
      pair_eq_block hlin hcd (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_sdiff.mp (mem_filter.mp hv).1).1
        (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
    have hS4 : S4.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
      pair_eq_block hlin hce (mem_sdiff.mp (mem_filter.mp hu).1).1 (mem_sdiff.mp (mem_filter.mp hv).1).1
        (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2.1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2.1
    have hle4 : H'.card ≤ 4 := by
      calc H'.card ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := card_le_card hcov
        _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card := card_union_le _ _
        _ ≤ (S1 ∪ S2).card + S3.card + S4.card := by have := card_union_le (S1 ∪ S2) S3; omega
        _ ≤ S1.card + S2.card + S3.card + S4.card := by have := card_union_le S1 S2; omega
        _ ≤ 4 := by omega
    omega

private lemma three_comp_p3_transversals {H : Space} {W : Block} (hlin : Linear H)
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W) (hW : W.card = 11)
    {t₁ t₂ t₃ : Block} (ht₁ : t₁ ∈ H) (ht₂ : t₂ ∈ H) (ht₃ : t₃ ∈ H)
    (hd12 : Disjoint t₁ t₂) (hd23 : Disjoint t₂ t₃) (h13_ne : t₁ ≠ t₃) (h13_hit : (t₁ ∩ t₃).Nonempty)
    (hhit : ∀ t ∈ H \ {t₁, t₂, t₃}, (t ∩ t₁).Nonempty ∧ (t ∩ t₂).Nonempty ∧ (t ∩ t₃).Nonempty) :
    (H \ {t₁, t₂, t₃}).card ≤ 7 ∧
    ((H \ {t₁, t₂, t₃}).card = 7 →
      ∀ u v : ↑H, u.1 ∈ H \ {t₁, t₂, t₃} → v.1 ∈ H \ {t₁, t₂, t₃} → (disjGraph H).Reachable u v) := by
  let C₁ : Space := {t₁, t₂, t₃}
  let H' := H \ C₁
  obtain ⟨x, hx13⟩ := h13_hit
  have hx1 : x ∈ t₁ := (mem_inter.mp hx13).1
  have hx3 : x ∈ t₃ := (mem_inter.mp hx13).2
  have hx2 : x ∉ t₂ := fun h => disjoint_left.mp hd12 hx1 h
  have hd13e : Disjoint (t₁.erase x) (t₃.erase x) := by
    rw [disjoint_left]; intro z hz1 hz3
    exact h13_ne (pair_eq_block hlin (mem_erase.mp hz1).1 ht₁ ht₃ (mem_erase.mp hz1).2 hx1 (mem_erase.mp hz3).2 hx3)
  let X := H'.filter fun t => x ∈ t
  let Y := H'.filter fun t => x ∉ t
  have hXY : H'.card = X.card + Y.card :=
    (card_filter_add_card_filter_not (s := H') (p := fun t => x ∈ t)).symm
  -- Each t ∈ X hits t₂ in a unique point, distinct for different t ∈ X ⇒ X.card ≤ 3!
  have hX_map : ∀ t ∈ X, ∃ p ∈ t₂, p ∈ t := by
    intro t ht; obtain ⟨p, hp⟩ := (hhit t (mem_filter.mp ht).1).2.1
    exact ⟨p, (mem_inter.mp hp).2, (mem_inter.mp hp).1⟩
  have hX_inj : Set.InjOn (fun t => if h : t ∈ X then (hX_map t h).choose else x) ↑X := by
    intro u hu v hv heq
    have huX : u ∈ X := hu; have hvX : v ∈ X := hv
    simp only [dif_pos huX, dif_pos hvX] at heq
    set p := (hX_map u huX).choose
    have hpu := (hX_map u huX).choose_spec
    have hpv := (hX_map v hvX).choose_spec; rw [← heq] at hpv
    have hpx : p ≠ x := fun h => hx2 (h ▸ hpu.1)
    exact pair_eq_block hlin hpx (mem_sdiff.mp (mem_filter.mp huX).1).1
      (mem_sdiff.mp (mem_filter.mp hvX).1).1 hpu.2 (mem_filter.mp huX).2 hpv.2 (mem_filter.mp hvX).2
  have hX3 : X.card ≤ 3 := by
    calc X.card ≤ t₂.card := card_le_card_of_injOn _
          (fun t ht => by have ht : t ∈ X := Finset.mem_coe.mp ht; simp only [dif_pos ht]; exact Finset.mem_coe.mpr (hX_map t ht).choose_spec.1) hX_inj
      _ = 3 := h3 t₂ ht₂
  -- Each t ∈ Y hits t₁.erase x and t₃.erase x ⇒ Y.card ≤ 4!
  let P := (t₁.erase x) ×ˢ (t₃.erase x)
  have hP4 : P.card = 4 := by
    rw [card_product, card_erase_of_mem hx1, card_erase_of_mem hx3, h3 t₁ ht₁, h3 t₃ ht₃]
  have hY_map : ∀ t ∈ Y, ∃ p ∈ P, p.1 ∈ t ∧ p.2 ∈ t := by
    intro t ht
    have htH' := (mem_filter.mp ht).1; have hxt := (mem_filter.mp ht).2
    obtain ⟨a, ha⟩ := (hhit t htH').1
    obtain ⟨b, hb⟩ := (hhit t htH').2.2
    exact ⟨(a, b), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hxt (h ▸ (mem_inter.mp ha).1), (mem_inter.mp ha).2⟩,
      mem_erase.mpr ⟨fun h => hxt (h ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩⟩,
      (mem_inter.mp ha).1, (mem_inter.mp hb).1⟩
  have hY4 : Y.card ≤ 4 := by
    calc Y.card ≤ P.card := card_le_card_of_injOn
          (f := fun t => if h : t ∈ Y then (hY_map t h).choose else (x, x))
          (fun t ht => by have ht : t ∈ Y := Finset.mem_coe.mp ht; simp only [dif_pos ht]; exact Finset.mem_coe.mpr (hY_map t ht).choose_spec.1)
          (fun u hu v hv heq => by
            have hu : u ∈ Y := Finset.mem_coe.mp hu; have hv : v ∈ Y := Finset.mem_coe.mp hv
            simp only [dif_pos hu, dif_pos hv] at heq
            set p := (hY_map u hu).choose
            have hpu := (hY_map u hu).choose_spec
            have hpv := (hY_map v hv).choose_spec; rw [← heq] at hpv
            have hp12 : p.1 ≠ p.2 := fun h =>
              disjoint_left.mp hd13e (mem_product.mp hpu.1).1 (h ▸ (mem_product.mp hpu.1).2)
            exact pair_eq_block hlin hp12 (mem_sdiff.mp (mem_filter.mp hu).1).1
              (mem_sdiff.mp (mem_filter.mp hv).1).1 hpu.2.1 hpu.2.2 hpv.2.1 hpv.2.2)
      _ = 4 := hP4
  change H'.card ≤ 7 ∧ (H'.card = 7 → _)
  refine ⟨by omega, fun hH'7 => ?_⟩
  have hXeq3 : X.card = 3 := by omega
  have hYeq4 : Y.card = 4 := by omega
  -- Every y ∈ Y is a subset of (t₁.erase x) ∪ (t₃.erase x) ∪ t₂!
  -- Every u ∈ X has u ∩ (t₁.erase x ∪ t₃.erase x) = ∅, so u ∩ y ⊆ u ∩ t₂!
  have hdisj_of_diff_t2 : ∀ u ∈ X, ∀ y ∈ Y, Disjoint (u ∩ t₂) y → Disjoint u y := by
    intro u hu y hy hdt2
    have huH := (mem_sdiff.mp (mem_filter.mp hu).1).1
    have hux : x ∈ u := (mem_filter.mp hu).2
    have huC : u ∉ C₁ := (mem_sdiff.mp (mem_filter.mp hu).1).2
    have hyH := (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hyH' := (mem_filter.mp hy).1
    -- y = {a, b, c} with a ∈ t₁.erase x, b ∈ t₃.erase x, c ∈ t₂
    obtain ⟨⟨a, b⟩, habP, hay, hby⟩ := hY_map y hy
    obtain ⟨c, hc⟩ := (hhit y hyH').2.1
    have hcy : c ∈ y := (mem_inter.mp hc).1
    have hc2 : c ∈ t₂ := (mem_inter.mp hc).2
    have ha1 : a ∈ t₁.erase x := (mem_product.mp habP).1
    have hb3 : b ∈ t₃.erase x := (mem_product.mp habP).2
    have hab : a ≠ b := fun h => disjoint_left.mp hd13e ha1 (h ▸ hb3)
    have hac : a ≠ c := fun h => disjoint_left.mp hd12 (mem_erase.mp ha1).2 (h ▸ hc2)
    have hbc : b ≠ c := fun h => disjoint_left.mp hd23 (h ▸ hc2) (mem_erase.mp hb3).2
    have hyeq : y = {a, b, c} := mem_triple_eq (h3 y hyH) hab hac hbc hay hby hcy
    rw [disjoint_left]; intro z hzu hzy
    rw [hyeq] at hzy; simp only [mem_insert, mem_singleton] at hzy
    rcases hzy with rfl | rfl | rfl
    · exact huC (pair_eq_block hlin (mem_erase.mp ha1).1 huH ht₁ hzu hux (mem_erase.mp ha1).2 hx1 ▸ by simp [C₁])
    · exact huC (pair_eq_block hlin (mem_erase.mp hb3).1 huH ht₃ hzu hux (mem_erase.mp hb3).2 hx3 ▸ by simp [C₁])
    · exact disjoint_left.mp hdt2 (mem_inter.mpr ⟨hzu, hc2⟩) hcy
  -- For any u ∈ X, u ∩ t₂ is a singleton {p(u)}, and different u ∈ X have distinct p(u)!
  -- Moreover, each p ∈ t₂ appears in at most 2 triples of Y (since each y ∈ Y hits t₁.erase x of size 2)!
  -- And each y ∈ Y hits t₂ in ONLY 1 point (since y = {a, b, c} with a, b ∉ t₂), so y is disjoint from 2 of the 3 elements of X!
  -- For any y ∈ Y, y hits t₂ in a unique point, so at most 1 u ∈ X meets y ∩ t₂!
  -- Therefore, any two u₁, u₂ ∈ X: if there exists y ∈ Y avoiding both p(u₁) and p(u₂), u₁-y-u₂ is a path!
  -- Actually: pick the 3 elements x₁, x₂, x₃ of X with distinct points p₁, p₂, p₃ ∈ t₂!
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hXeq⟩ := card_eq_three.mp hXeq3
  have hx₁X : x₁ ∈ X := hXeq ▸ by simp
  have hx₂X : x₂ ∈ X := hXeq ▸ by simp
  have hx₃X : x₃ ∈ X := hXeq ▸ by simp
  have hx₁H : x₁ ∈ H := (mem_sdiff.mp (mem_filter.mp hx₁X).1).1
  have hx₂H : x₂ ∈ H := (mem_sdiff.mp (mem_filter.mp hx₂X).1).1
  have hx₃H : x₃ ∈ H := (mem_sdiff.mp (mem_filter.mp hx₃X).1).1
  -- Every y ∈ Y is disjoint from at least TWO of {x₁, x₂, x₃}!
  have hy_disj2 : ∀ y ∈ Y,
      (Disjoint x₁ y ∧ Disjoint x₂ y) ∨ (Disjoint x₁ y ∧ Disjoint x₃ y) ∨ (Disjoint x₂ y ∧ Disjoint x₃ y) := by
    intro y hy
    have hyH := (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hyt2_le1 : (y ∩ t₂).card ≤ 1 := hlin y hyH t₂ ht₂ (fun h => (mem_sdiff.mp (mem_filter.mp hy).1).2 (h ▸ by simp [C₁]))
    -- At most ONE of x₁, x₂, x₃ can intersect y ∩ t₂!
    have hnot_both : ∀ u₁ ∈ X, ∀ u₂ ∈ X, u₁ ≠ u₂ → Disjoint (u₁ ∩ t₂) y ∨ Disjoint (u₂ ∩ t₂) y := by
      intro u₁ hu₁ u₂ hu₂ hne
      by_contra h; push_neg at h
      obtain ⟨z₁, hz₁⟩ := not_disjoint_iff.mp h.1
      obtain ⟨z₂, hz₂⟩ := not_disjoint_iff.mp h.2
      have hz12 : z₁ = z₂ := card_le_one.mp hyt2_le1 z₁ (mem_inter.mpr ⟨hz₁.2, (mem_inter.mp hz₁.1).2⟩)
        z₂ (mem_inter.mpr ⟨hz₂.2, (mem_inter.mp hz₂.1).2⟩)
      subst hz12
      have hzx : z₁ ≠ x := fun h => hx2 (h ▸ (mem_inter.mp hz₁.1).2)
      exact hne (pair_eq_block hlin hzx (mem_sdiff.mp (mem_filter.mp hu₁).1).1
        (mem_sdiff.mp (mem_filter.mp hu₂).1).1 (mem_inter.mp hz₁.1).1 (mem_filter.mp hu₁).2
        (mem_inter.mp hz₂.1).1 (mem_filter.mp hu₂).2)
    rcases hnot_both x₁ hx₁X x₂ hx₂X hx12 with h1 | h2
    · rcases hnot_both x₂ hx₂X x₃ hx₃X hx23 with h2' | h3'
      · exact Or.inl ⟨hdisj_of_diff_t2 x₁ hx₁X y hy h1, hdisj_of_diff_t2 x₂ hx₂X y hy h2'⟩
      · exact Or.inr (Or.inl ⟨hdisj_of_diff_t2 x₁ hx₁X y hy h1, hdisj_of_diff_t2 x₃ hx₃X y hy h3'⟩)
    · rcases hnot_both x₁ hx₁X x₃ hx₃X hx13 with h1' | h3'
      · exact Or.inl ⟨hdisj_of_diff_t2 x₁ hx₁X y hy h1', hdisj_of_diff_t2 x₂ hx₂X y hy h2⟩
      · exact Or.inr (Or.inr ⟨hdisj_of_diff_t2 x₂ hx₂X y hy h2, hdisj_of_diff_t2 x₃ hx₃X y hy h3'⟩)
  -- Each xᵢ ∈ X has at most 2 y ∈ Y that meet xᵢ ∩ t₂ (so at least 2 y ∈ Y are disjoint from xᵢ)!
  have hx_le2_hit : ∀ u ∈ X, (Y.filter fun y => ¬ Disjoint u y).card ≤ 2 := by
    intro u hu
    obtain ⟨p, hp2, hpu⟩ := hX_map u hu
    have hsub : Y.filter (fun y => ¬ Disjoint u y) ⊆ Y.filter (fun y => p ∈ y) := by
      intro y hy
      have hyY := (mem_filter.mp hy).1; have hnd := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨hyY, ?_⟩
      by_contra hpny
      apply hnd; apply hdisj_of_diff_t2 u hu y hyY
      rw [disjoint_left]; intro z hzu hzy
      have hzp : z = p := by
        have hle1 := hlin u (mem_sdiff.mp (mem_filter.mp hu).1).1 t₂ ht₂ (fun h => (mem_sdiff.mp (mem_filter.mp hu).1).2 (h ▸ by simp [C₁]))
        exact card_le_one.mp hle1 z hzu p (mem_inter.mpr ⟨hpu, hp2⟩)
      exact hpny (hzp ▸ hzy)
    -- Every y ∈ Y with p ∈ y also hits t₁.erase x (size 2) in distinct points!
    have hmap2 : ∀ y ∈ Y.filter (fun y => p ∈ y), ∃ q ∈ t₁.erase x, q ∈ y := by
      intro y hy; have hyY := (mem_filter.mp hy).1
      obtain ⟨q, hq⟩ := (hhit y (mem_filter.mp hyY).1).1
      exact ⟨q, mem_erase.mpr ⟨fun h => (mem_filter.mp hyY).2 (h ▸ (mem_inter.mp hq).1), (mem_inter.mp hq).2⟩,
        (mem_inter.mp hq).1⟩
    calc (Y.filter fun y => ¬ Disjoint u y).card
        ≤ (Y.filter fun y => p ∈ y).card := card_le_card hsub
      _ ≤ (t₁.erase x).card := card_le_card_of_injOn
          (f := fun y => if h : y ∈ Y.filter (fun y => p ∈ y) then (hmap2 y h).choose else x)
          (fun y hy => by have hy : y ∈ Y.filter (fun y => p ∈ y) := Finset.mem_coe.mp hy; simp only [dif_pos hy]; exact Finset.mem_coe.mpr (hmap2 y hy).choose_spec.1)
          (fun y₁ hy₁ y₂ hy₂ heq => by
            have hy₁ : y₁ ∈ Y.filter (fun y => p ∈ y) := Finset.mem_coe.mp hy₁; have hy₂ : y₂ ∈ Y.filter (fun y => p ∈ y) := Finset.mem_coe.mp hy₂
            simp only [dif_pos hy₁, dif_pos hy₂] at heq
            set q := (hmap2 y₁ hy₁).choose
            have hq1 := (hmap2 y₁ hy₁).choose_spec
            have hq2 := (hmap2 y₂ hy₂).choose_spec; rw [← heq] at hq2
            have hqp : q ≠ p := fun h => disjoint_left.mp hd12 (mem_erase.mp hq1.1).2 (by change q ∈ t₂; rw [h]; exact hp2)
            exact pair_eq_block hlin hqp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy₁).1).1).1
              (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy₂).1).1).1 hq1.2 (mem_filter.mp hy₁).2
              hq2.2 (mem_filter.mp hy₂).2)
      _ = 2 := by rw [card_erase_of_mem hx1, h3 t₁ ht₁]
  -- Now prove x₁, x₂, x₃ are all in the same connected component of disjGraph H!
  -- Each y ∈ Y connects a pair among {x₁, x₂, x₃}. Since each xᵢ has ≥ 2 disjoint y ∈ Y,
  -- if x₁ is NOT reachable from x₂, then NO y ∈ Y is disjoint from both x₁ and x₂;
  -- hence every y ∈ Y disjoint from x₁ MUST be disjoint from x₃ (≥ 2 such y ⇒ x₁ ~ x₃!),
  -- AND every y ∈ Y disjoint from x₂ MUST be disjoint from x₃ (≥ 2 such y ⇒ x₂ ~ x₃!),
  -- so x₁ ~ x₃ ~ x₂, contradiction!!
  have hadj_of_disj : ∀ u (hu : u ∈ X) y (hy : y ∈ Y), Disjoint u y →
      (disjGraph H).Adj ⟨u, (mem_sdiff.mp (mem_filter.mp hu).1).1⟩
        ⟨y, (mem_sdiff.mp (mem_filter.mp hy).1).1⟩ := fun u hu y hy hd =>
    ⟨fun heq => (mem_filter.mp hy).2 (by have h : u = y := congrArg Subtype.val heq; exact h ▸ (mem_filter.mp hu).2), hd⟩
  have h12_reach : (disjGraph H).Reachable ⟨x₁, hx₁H⟩ ⟨x₂, hx₂H⟩ := by
    by_cases h : ∃ y ∈ Y, Disjoint x₁ y ∧ Disjoint x₂ y
    · obtain ⟨y, hy, hd1, hd2⟩ := h
      exact (SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X y hy hd1)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₂ hx₂X y hy hd2).symm)
    · push_neg at h
      have hex1 : (Y.filter fun y => Disjoint x₁ y).Nonempty := by
        have hle := hx_le2_hit x₁ hx₁X
        have hsum := card_filter_add_card_filter_not (s := Y) (p := fun y => Disjoint x₁ y)
        exact card_pos.mp (by omega)
      have hex2 : (Y.filter fun y => Disjoint x₂ y).Nonempty := by
        have hle := hx_le2_hit x₂ hx₂X
        have hsum := card_filter_add_card_filter_not (s := Y) (p := fun y => Disjoint x₂ y)
        exact card_pos.mp (by omega)
      obtain ⟨y₁, hy₁⟩ := hex1; obtain ⟨y₂, hy₂⟩ := hex2
      have hy₁Y := (mem_filter.mp hy₁).1; have hd11 := (mem_filter.mp hy₁).2
      have hy₂Y := (mem_filter.mp hy₂).1; have hd22 := (mem_filter.mp hy₂).2
      have hd13 : Disjoint x₃ y₁ := by
        rcases hy_disj2 y₁ hy₁Y with ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
        · exact absurd h2 (h y₁ hy₁Y hd11)
        · exact h3
        · exact absurd h2 (h y₁ hy₁Y hd11)
      have hd23 : Disjoint x₃ y₂ := by
        rcases hy_disj2 y₂ hy₂Y with ⟨h1, _⟩ | ⟨h1, hd3'⟩ | ⟨_, hd3'⟩
        · exact absurd hd22 (h y₂ hy₂Y h1)
        · exact hd3'
        · exact hd3'
      exact ((SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X y₁ hy₁Y hd11)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₃ hx₃X y₁ hy₁Y hd13).symm)).trans
        ((SimpleGraph.Adj.reachable (hadj_of_disj x₃ hx₃X y₂ hy₂Y hd23)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₂ hx₂X y₂ hy₂Y hd22).symm))
  have h13_reach : (disjGraph H).Reachable ⟨x₁, hx₁H⟩ ⟨x₃, hx₃H⟩ := by
    have hex3 : (Y.filter fun y => Disjoint x₃ y).Nonempty := by
      have hle := hx_le2_hit x₃ hx₃X
      have hsum := card_filter_add_card_filter_not (s := Y) (p := fun y => Disjoint x₃ y)
      exact card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hex3
    have hyY := (mem_filter.mp hy).1; have hd3 := (mem_filter.mp hy).2
    rcases hy_disj2 y hyY with ⟨hd1, _⟩ | ⟨hd1, _⟩ | ⟨hd2, _⟩
    · exact (SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X y hyY hd1)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₃ hx₃X y hyY hd3).symm)
    · exact (SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X y hyY hd1)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₃ hx₃X y hyY hd3).symm)
    · exact h12_reach.trans ((SimpleGraph.Adj.reachable (hadj_of_disj x₂ hx₂X y hyY hd2)).trans
        (SimpleGraph.Adj.reachable (hadj_of_disj x₃ hx₃X y hyY hd3).symm))
  have hreach_x1 : ∀ u : ↑H, u.1 ∈ H' → (disjGraph H).Reachable u ⟨x₁, hx₁H⟩ := by
    intro u hu
    by_cases hxu : x ∈ u.1
    · have huX : u.1 ∈ X := mem_filter.mpr ⟨hu, hxu⟩
      rw [hXeq] at huX; simp only [mem_insert, mem_singleton] at huX
      rcases huX with h1 | h2 | h3
      · have : u = ⟨x₁, hx₁H⟩ := Subtype.ext h1; rw [this]
      · have : u = ⟨x₂, hx₂H⟩ := Subtype.ext h2; rw [this]; exact h12_reach.symm
      · have : u = ⟨x₃, hx₃H⟩ := Subtype.ext h3; rw [this]; exact h13_reach.symm
    · have huY : u.1 ∈ Y := mem_filter.mpr ⟨hu, hxu⟩
      rcases hy_disj2 u.1 huY with ⟨hd1, _⟩ | ⟨hd1, _⟩ | ⟨hd2, _⟩
      · exact SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X u.1 huY hd1).symm
      · exact SimpleGraph.Adj.reachable (hadj_of_disj x₁ hx₁X u.1 huY hd1).symm
      · exact (SimpleGraph.Adj.reachable (hadj_of_disj x₂ hx₂X u.1 huY hd2).symm).trans h12_reach.symm
  intro u v hu hv
  exact (hreach_x1 u hu).trans (hreach_x1 v hv).symm

private lemma five_five_one_impossible {H : Space} {W : Block} (hlin : Linear H)
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W) (hW : W.card = 11)
    {t₀ : Block} (ht₀ : t₀ ∈ H) {C₁ C₂ : Space}
    (hC1sub : C₁ ⊆ H.erase t₀) (hC2sub : C₂ ⊆ H.erase t₀)
    (hC12disj : Disjoint C₁ C₂) (hC1 : C₁.card = 5) (hC2 : C₂.card = 5)
    (hhit0 : ∀ t ∈ C₁ ∪ C₂, (t ∩ t₀).Nonempty)
    (hhit12 : ∀ a ∈ C₁, ∀ b ∈ C₂, (a ∩ b).Nonempty) : False := by
  obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, ht0eq⟩ := card_eq_three.mp (h3 t₀ ht₀)
  let U8 := W \ t₀
  have hU8 : U8.card = 8 := by rw [card_sdiff_of_subset (hsupp t₀ ht₀), hW, h3 t₀ ht₀]
  let part (p : Point) (C : Space) : Space := C.filter fun t => p ∈ t
  have hpart_disj : ∀ p q, p ∈ t₀ → q ∈ t₀ → p ≠ q → ∀ C ⊆ H.erase t₀, Disjoint (part p C) (part q C) := by
    intro p q hp hq hpq C hC
    rw [disjoint_left]; intro t htp htq
    have htH : t ∈ H := mem_of_mem_erase (hC (mem_filter.mp htp).1)
    have htne : t ≠ t₀ := ne_of_mem_erase (hC (mem_filter.mp htp).1)
    exact htne (pair_eq_block hlin hpq htH ht₀ (mem_filter.mp htp).2 (mem_filter.mp htq).2 hp hq)
  have hsumC : ∀ C ⊆ H.erase t₀, (∀ t ∈ C, (t ∩ t₀).Nonempty) →
      C.card = (part p₀ C).card + (part p₁ C).card + (part p₂ C).card := by
    intro C hC hh
    have hcov : C = part p₀ C ∪ part p₁ C ∪ part p₂ C := by
      ext t; simp only [part, mem_union, mem_filter]
      constructor
      · intro ht; obtain ⟨x, hx⟩ := hh t ht
        have hx0 := (mem_inter.mp hx).2; rw [ht0eq] at hx0; simp only [mem_insert, mem_singleton] at hx0
        rcases hx0 with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨ht, (mem_inter.mp hx).1⟩)
        · exact Or.inl (Or.inr ⟨ht, (mem_inter.mp hx).1⟩)
        · exact Or.inr ⟨ht, (mem_inter.mp hx).1⟩
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hd01 := hpart_disj p₀ p₁ (ht0eq ▸ by simp) (ht0eq ▸ by simp) hp01 C hC
    have hd02 := hpart_disj p₀ p₂ (ht0eq ▸ by simp) (ht0eq ▸ by simp) hp02 C hC
    have hd12 := hpart_disj p₁ p₂ (ht0eq ▸ by simp) (ht0eq ▸ by simp) hp12 C hC
    calc C.card = (part p₀ C ∪ part p₁ C ∪ part p₂ C).card := congrArg Finset.card hcov
      _ = (part p₀ C).card + (part p₁ C).card + (part p₂ C).card := by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01]
  -- Helper: for a part P = part p C, its 2-sets (t.erase p) are pairwise disjoint subsets of U8!
  have hpart_edges_disj : ∀ p ∈ t₀, ∀ u ∈ H.erase t₀, ∀ v ∈ H.erase t₀,
      p ∈ u → p ∈ v → u ≠ v → Disjoint (u.erase p) (v.erase p) := by
    intro p _ u hu v hv hpu hpv huv
    rw [disjoint_left]; intro z hzu hzv
    exact huv (pair_eq_block hlin (mem_erase.mp hzu).1 (mem_of_mem_erase hu) (mem_of_mem_erase hv)
      (mem_erase.mp hzu).2 hpu (mem_erase.mp hzv).2 hpv)
  have hpart_sub_U8 : ∀ p ∈ t₀, ∀ u ∈ H.erase t₀, p ∈ u → u.erase p ⊆ U8 := by
    intro p hp u hu hpu z hz
    refine mem_sdiff.mpr ⟨hsupp u (mem_of_mem_erase hu) (mem_erase.mp hz).2, fun hz0 => ?_⟩
    exact ne_of_mem_erase hu (pair_eq_block hlin (mem_erase.mp hz).1 (mem_of_mem_erase hu) ht₀
      (mem_erase.mp hz).2 hpu hz0 hp)
  have hpart_le4 : ∀ p ∈ t₀, (part p (C₁ ∪ C₂)).card ≤ 4 := by
    intro p hp
    let S := part p (C₁ ∪ C₂)
    have hdisj : (S : Set Block).PairwiseDisjoint (fun u => u.erase p) := fun u hu v hv huv => by
      have hu : u ∈ S := Finset.mem_coe.mp hu; have hv : v ∈ S := Finset.mem_coe.mp hv
      exact hpart_edges_disj p hp u (union_subset hC1sub hC2sub (mem_filter.mp hu).1)
        v (union_subset hC1sub hC2sub (mem_filter.mp hv).1) (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv
    have hsub : S.biUnion (fun u => u.erase p) ⊆ U8 := biUnion_subset.mpr fun u hu =>
      hpart_sub_U8 p hp u (union_subset hC1sub hC2sub (mem_filter.mp hu).1) (mem_filter.mp hu).2
    have hcard : 2 * S.card = (S.biUnion fun u => u.erase p).card := by
      rw [card_biUnion hdisj]
      have : ∑ u ∈ S, (u.erase p).card = ∑ _u ∈ S, 2 := sum_congr rfl fun u hu => by
        rw [card_erase_of_mem (mem_filter.mp hu).2, h3 u (mem_of_mem_erase (union_subset hC1sub hC2sub (mem_filter.mp hu).1))]
      rw [this, sum_const, smul_eq_mul, mul_comm]
    change S.card ≤ 4; have := card_le_card hsub; omega
  -- Key cross-lemma: if p ≠ q ∈ t₀, every u ∈ part p C₁ and v ∈ part q C₂ have (u.erase p ∩ v.erase q).Nonempty!
  have hcross_hit : ∀ p q, p ∈ t₀ → q ∈ t₀ → p ≠ q →
      ∀ u ∈ part p C₁, ∀ v ∈ part q C₂, ((u.erase p) ∩ (v.erase q)).Nonempty := by
    intro p q hp hq hpq u hu v hv
    obtain ⟨z, hz⟩ := hhit12 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    have hzu := (mem_inter.mp hz).1; have hzv := (mem_inter.mp hz).2
    have hzp : z ≠ p := fun h => ne_of_mem_erase (hC2sub (mem_filter.mp hv).1)
      (pair_eq_block hlin hpq (mem_of_mem_erase (hC2sub (mem_filter.mp hv).1)) ht₀ (h ▸ hzv) (mem_filter.mp hv).2 hp hq)
    have hzq : z ≠ q := fun h => ne_of_mem_erase (hC1sub (mem_filter.mp hu).1)
      (pair_eq_block hlin hpq (mem_of_mem_erase (hC1sub (mem_filter.mp hu).1)) ht₀ (mem_filter.mp hu).2 (h ▸ hzu) hp hq)
    exact ⟨z, mem_inter.mpr ⟨mem_erase.mpr ⟨hzp, hzu⟩, mem_erase.mpr ⟨hzq, hzv⟩⟩⟩
  -- Hence if (part p C₁).card ≥ 3 then (part q C₂).card = 0 (and symmetrically)!
  have hle2_cross : ∀ p q, p ∈ t₀ → q ∈ t₀ → p ≠ q →
      (part p C₁).card ≥ 3 → (part q C₂).card = 0 := by
    intro p q hp hq hpq h3p
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    have hinj : ∀ u ∈ part p C₁, ∃ z ∈ v.erase q, z ∈ u.erase p := fun u hu => by
      obtain ⟨z, hz⟩ := hcross_hit p q hp hq hpq u hu v hv
      exact ⟨z, (mem_inter.mp hz).2, (mem_inter.mp hz).1⟩
    have hle := card_le_card_of_injOn
      (f := fun u => if h : u ∈ part p C₁ then (hinj u h).choose else p)
      (s := part p C₁) (t := v.erase q)
      (fun u hu => by have hu : u ∈ part p C₁ := Finset.mem_coe.mp hu; simp only [dif_pos hu]; exact Finset.mem_coe.mpr (hinj u hu).choose_spec.1)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have hu₁ : u₁ ∈ part p C₁ := Finset.mem_coe.mp hu₁; have hu₂ : u₂ ∈ part p C₁ := Finset.mem_coe.mp hu₂
        simp only [dif_pos hu₁, dif_pos hu₂] at heq
        set z := (hinj u₁ hu₁).choose
        have hz1 := (hinj u₁ hu₁).choose_spec
        have hz2 := (hinj u₂ hu₂).choose_spec; rw [← heq] at hz2
        by_contra hne
        exact disjoint_left.mp (hpart_edges_disj p hp u₁ (hC1sub (mem_filter.mp hu₁).1)
          u₂ (hC1sub (mem_filter.mp hu₂).1) (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2 hne) hz1.2 hz2.2)
    have hv2 : (v.erase q).card = 2 := by
      rw [card_erase_of_mem (mem_filter.mp hv).2, h3 v (mem_of_mem_erase (hC2sub (mem_filter.mp hv).1))]
    omega
  have hle2_cross_symm : ∀ p q, p ∈ t₀ → q ∈ t₀ → p ≠ q →
      (part q C₂).card ≥ 3 → (part p C₁).card = 0 := by
    intro p q hp hq hpq h3q
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
    have hinj : ∀ v ∈ part q C₂, ∃ z ∈ u.erase p, z ∈ v.erase q := fun v hv => by
      obtain ⟨z, hz⟩ := hcross_hit p q hp hq hpq u hu v hv
      exact ⟨z, (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have hle := card_le_card_of_injOn
      (f := fun v => if h : v ∈ part q C₂ then (hinj v h).choose else q)
      (s := part q C₂) (t := u.erase p)
      (fun v hv => by have hv : v ∈ part q C₂ := Finset.mem_coe.mp hv; simp only [dif_pos hv]; exact Finset.mem_coe.mpr (hinj v hv).choose_spec.1)
      (fun v₁ hv₁ v₂ hv₂ heq => by
        have hv₁ : v₁ ∈ part q C₂ := Finset.mem_coe.mp hv₁; have hv₂ : v₂ ∈ part q C₂ := Finset.mem_coe.mp hv₂
        simp only [dif_pos hv₁, dif_pos hv₂] at heq
        set z := (hinj v₁ hv₁).choose
        have hz1 := (hinj v₁ hv₁).choose_spec
        have hz2 := (hinj v₂ hv₂).choose_spec; rw [← heq] at hz2
        by_contra hne
        exact disjoint_left.mp (hpart_edges_disj q hq v₁ (hC2sub (mem_filter.mp hv₁).1)
          v₂ (hC2sub (mem_filter.mp hv₂).1) (mem_filter.mp hv₁).2 (mem_filter.mp hv₂).2 hne) hz1.2 hz2.2)
    have hu2 : (u.erase p).card = 2 := by
      rw [card_erase_of_mem (mem_filter.mp hu).2, h3 u (mem_of_mem_erase (hC1sub (mem_filter.mp hu).1))]
    omega
  -- Helper: if (part p C₁).card = 2 and (part q C₂).card ≥ 1 (p ≠ q), then for EVERY v ∈ part q C₂, v.erase q ⊆ V(part p C₁)!
  have hsub_of_two : ∀ p q, p ∈ t₀ → q ∈ t₀ → p ≠ q → (part p C₁).card = 2 →
      ∀ v ∈ part q C₂, v.erase q ⊆ (part p C₁).biUnion (fun u => u.erase p) := by
    intro p q hp hq hpq h2p v hv
    obtain ⟨u₁, u₂, hu12, hpeq⟩ := card_eq_two.mp h2p
    have hu₁ : u₁ ∈ part p C₁ := hpeq ▸ by simp
    have hu₂ : u₂ ∈ part p C₁ := hpeq ▸ by simp
    obtain ⟨z₁, hz₁⟩ := hcross_hit p q hp hq hpq u₁ hu₁ v hv
    obtain ⟨z₂, hz₂⟩ := hcross_hit p q hp hq hpq u₂ hu₂ v hv
    have hz12 : z₁ ≠ z₂ := fun h => disjoint_left.mp
      (hpart_edges_disj p hp u₁ (hC1sub (mem_filter.mp hu₁).1) u₂ (hC1sub (mem_filter.mp hu₂).1)
        (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2 hu12) (mem_inter.mp hz₁).1 (h ▸ (mem_inter.mp hz₂).1)
    have hv2 : (v.erase q).card = 2 := by
      rw [card_erase_of_mem (mem_filter.mp hv).2, h3 v (mem_of_mem_erase (hC2sub (mem_filter.mp hv).1))]
    have hveq : v.erase q = {z₁, z₂} := by
      symm; apply eq_of_subset_of_card_le
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact (mem_inter.mp hz₁).2; exact (mem_inter.mp hz₂).2
      · rw [card_pair hz12, hv2]
    rw [hveq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_biUnion.mpr ⟨u₁, hu₁, (mem_inter.mp hz₁).1⟩
    · exact mem_biUnion.mpr ⟨u₂, hu₂, (mem_inter.mp hz₂).1⟩
  -- Helper: V(part p C₁) has card 2 * (part p C₁).card, and V(part p C₁) is disjoint from V(part p C₂)!
  have hV_card : ∀ p ∈ t₀, ∀ C ⊆ H.erase t₀, ((part p C).biUnion fun u => u.erase p).card = 2 * (part p C).card := by
    intro p hp C hC
    rw [card_biUnion (fun u hu v hv huv => by
      have hu : u ∈ part p C := Finset.mem_coe.mp hu; have hv : v ∈ part p C := Finset.mem_coe.mp hv
      exact hpart_edges_disj p hp u (hC (mem_filter.mp hu).1) v (hC (mem_filter.mp hv).1)
        (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv)]
    have : ∑ u ∈ part p C, (u.erase p).card = ∑ _u ∈ part p C, 2 := sum_congr rfl fun u hu => by
      rw [card_erase_of_mem (mem_filter.mp hu).2, h3 u (mem_of_mem_erase (hC (mem_filter.mp hu).1))]
    rw [this, sum_const, smul_eq_mul, mul_comm]
  have hV_disj : ∀ p ∈ t₀,
      Disjoint ((part p C₁).biUnion fun u => u.erase p) ((part p C₂).biUnion fun v => v.erase p) := by
    intro p hp
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨u, hu, hzu⟩ := mem_biUnion.mp hz1
    obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hz2
    have huv : u ≠ v := fun h => disjoint_left.mp hC12disj (mem_filter.mp hu).1 (h ▸ (mem_filter.mp hv).1)
    exact disjoint_left.mp (hpart_edges_disj p hp u (hC1sub (mem_filter.mp hu).1) v (hC2sub (mem_filter.mp hv).1)
      (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv) hzu hzv
  -- All 6 part sizes are ≤ 2!
  have hsum1 := hsumC C₁ hC1sub (fun t ht => hhit0 t (mem_union_left _ ht))
  have hsum2 := hsumC C₂ hC2sub (fun t ht => hhit0 t (mem_union_right _ ht))
  have hp0m : p₀ ∈ t₀ := ht0eq ▸ by simp
  have hp1m : p₁ ∈ t₀ := ht0eq ▸ by simp
  have hp2m : p₂ ∈ t₀ := ht0eq ▸ by simp
  have hsum_part : ∀ p ∈ t₀, (part p C₁).card + (part p C₂).card ≤ 4 := by
    intro p hp
    have hdisj : Disjoint (part p C₁) (part p C₂) := disjoint_left.mpr fun t h1 h2 =>
      disjoint_left.mp hC12disj (mem_filter.mp h1).1 (mem_filter.mp h2).1
    have heq : part p C₁ ∪ part p C₂ = part p (C₁ ∪ C₂) := by ext t; simp only [part, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, heq]; exact hpart_le4 p hp
  have ha1_le2 : (part p₀ C₁).card ≤ 2 := by
    by_contra h; push_neg at h
    have hb2 := hle2_cross p₀ p₁ hp0m hp1m hp01 h
    have hd2 := hle2_cross p₀ p₂ hp0m hp2m hp02 h
    have := hsum_part p₀ hp0m; omega
  have hb1_le2 : (part p₁ C₁).card ≤ 2 := by
    by_contra h; push_neg at h
    have ha2 := hle2_cross p₁ p₀ hp1m hp0m hp01.symm h
    have hd2 := hle2_cross p₁ p₂ hp1m hp2m hp12 h
    have := hsum_part p₁ hp1m; omega
  have hd1_le2 : (part p₂ C₁).card ≤ 2 := by
    by_contra h; push_neg at h
    have ha2 := hle2_cross p₂ p₀ hp2m hp0m hp02.symm h
    have hb2 := hle2_cross p₂ p₁ hp2m hp1m hp12.symm h
    have := hsum_part p₂ hp2m; omega
  have ha2_le2 : (part p₀ C₂).card ≤ 2 := by
    by_contra h; push_neg at h
    have hb1 := hle2_cross_symm p₁ p₀ hp1m hp0m hp01.symm h
    have hd1 := hle2_cross_symm p₂ p₀ hp2m hp0m hp02.symm h
    have := hsum_part p₀ hp0m; omega
  have hb2_le2 : (part p₁ C₂).card ≤ 2 := by
    by_contra h; push_neg at h
    have ha1 := hle2_cross_symm p₀ p₁ hp0m hp1m hp01 h
    have hd1 := hle2_cross_symm p₂ p₁ hp2m hp1m hp12.symm h
    have := hsum_part p₁ hp1m; omega
  have hd2_le2 : (part p₂ C₂).card ≤ 2 := by
    by_contra h; push_neg at h
    have ha1 := hle2_cross_symm p₀ p₂ hp0m hp2m hp02 h
    have hb1 := hle2_cross_symm p₁ p₂ hp1m hp2m hp12 h
    have := hsum_part p₂ hp2m; omega
  -- Helper that kills any alignment with: p, q, r distinct in t₀,
  -- (part p C₁).card = 2, (part q C₁).card = 2, and (part q C₂).card = 2 ∧ (part r C₂).card = 1
  -- OR (part r C₂).card = 2 ∧ (part p C₂).card ≥ 1!
  have hkill : ∀ p q r, p ∈ t₀ → q ∈ t₀ → r ∈ t₀ → p ≠ q → p ≠ r → q ≠ r →
      (part p C₁).card = 2 → (part q C₁).card = 2 → (part r C₁).card = 1 → False := by
    intro p q r hp hq hr hpq hpr hqr hp1 hq1 hr1
    -- In C₂, at least one of (part q C₂), (part r C₂) has card 2, AND the other has card ≥ 1!
    have hsum2' : C₂.card = (part p C₂).card + (part q C₂).card + (part r C₂).card := by
      have hp' : p = p₀ ∨ p = p₁ ∨ p = p₂ := by rw [ht0eq] at hp; simpa only [mem_insert, mem_singleton] using hp
      have hq' : q = p₀ ∨ q = p₁ ∨ q = p₂ := by rw [ht0eq] at hq; simpa only [mem_insert, mem_singleton] using hq
      have hr' : r = p₀ ∨ r = p₁ ∨ r = p₂ := by rw [ht0eq] at hr; simpa only [mem_insert, mem_singleton] using hr
      rcases hp' with rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl <;> rcases hr' with rfl|rfl|rfl <;>
        first | omega | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr
    have hp2_le : (part p C₂).card ≤ 2 := by
      have hp' : p = p₀ ∨ p = p₁ ∨ p = p₂ := by rw [ht0eq] at hp; simpa only [mem_insert, mem_singleton] using hp
      rcases hp' with rfl|rfl|rfl <;> first | exact ha2_le2 | exact hb2_le2 | exact hd2_le2
    have hq2_le : (part q C₂).card ≤ 2 := by
      have hq' : q = p₀ ∨ q = p₁ ∨ q = p₂ := by rw [ht0eq] at hq; simpa only [mem_insert, mem_singleton] using hq
      rcases hq' with rfl|rfl|rfl <;> first | exact ha2_le2 | exact hb2_le2 | exact hd2_le2
    have hr2_le : (part r C₂).card ≤ 2 := by
      have hr' : r = p₀ ∨ r = p₁ ∨ r = p₂ := by rw [ht0eq] at hr; simpa only [mem_insert, mem_singleton] using hr
      rcases hr' with rfl|rfl|rfl <;> first | exact ha2_le2 | exact hb2_le2 | exact hd2_le2
    by_cases hr2 : (part r C₂).card = 2
    · -- V(part r C₂) ⊆ V(part p C₁) AND V(part r C₂) ⊆ V(part q C₁); all have card 4 ⇒ V(p,C₁) = V(q,C₁)!
      have hsub_rp : (part r C₂).biUnion (fun v => v.erase r) ⊆ (part p C₁).biUnion (fun u => u.erase p) :=
        biUnion_subset.mpr fun v hv => hsub_of_two p r hp hr hpr hp1 v hv
      have hsub_rq : (part r C₂).biUnion (fun v => v.erase r) ⊆ (part q C₁).biUnion (fun u => u.erase q) :=
        biUnion_subset.mpr fun v hv => hsub_of_two q r hq hr hqr hq1 v hv
      have heq_rp : (part r C₂).biUnion (fun v => v.erase r) = (part p C₁).biUnion (fun u => u.erase p) :=
        eq_of_subset_of_card_le hsub_rp (by rw [hV_card p hp C₁ hC1sub, hV_card r hr C₂ hC2sub, hp1, hr2])
      have heq_rq : (part r C₂).biUnion (fun v => v.erase r) = (part q C₁).biUnion (fun u => u.erase q) :=
        eq_of_subset_of_card_le hsub_rq (by rw [hV_card q hq C₁ hC1sub, hV_card r hr C₂ hC2sub, hq1, hr2])
      -- Now take ANY v ∈ part p C₂ (card ≥ 1): v.erase p is disjoint from V(p, C₁) = V(q, C₁), yet must hit part q C₁!
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (part p C₂).card)
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (part q C₁).card)
      obtain ⟨z, hz⟩ := hcross_hit q p hq hp hpq.symm u hu v hv
      have hz_in_Vq : z ∈ (part q C₁).biUnion (fun w => w.erase q) := mem_biUnion.mpr ⟨u, hu, (mem_inter.mp hz).1⟩
      have hz_in_Vp1 : z ∈ (part p C₁).biUnion (fun w => w.erase p) := heq_rp ▸ heq_rq.symm ▸ hz_in_Vq
      have hz_in_Vp2 : z ∈ (part p C₂).biUnion (fun w => w.erase p) := mem_biUnion.mpr ⟨v, hv, (mem_inter.mp hz).2⟩
      exact disjoint_left.mp (hV_disj p hp) hz_in_Vp1 hz_in_Vp2
    · -- hr2 ≠ 2, so (part r C₂).card = 1 and (part q C₂).card = 2 and (part p C₂).card = 2!
      have hq2 : (part q C₂).card = 2 := by omega
      have hr2_1 : (part r C₂).card = 1 := by omega
      -- V(q, C₂) ⊆ V(p, C₁) (both card 4 ⇒ V(q, C₂) = V(p, C₁))!
      have heq_qp : (part q C₂).biUnion (fun v => v.erase q) = (part p C₁).biUnion (fun u => u.erase p) :=
        eq_of_subset_of_card_le (biUnion_subset.mpr fun v hv => hsub_of_two p q hp hq hpq hp1 v hv)
          (by rw [hV_card p hp C₁ hC1sub, hV_card q hq C₂ hC2sub, hp1, hq2])
      -- Take v ∈ part r C₂: v.erase r ⊆ V(p, C₁) = V(q, C₂) AND v.erase r ⊆ V(q, C₁)!
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (part r C₂).card)
      have hv_sub_p : v.erase r ⊆ (part p C₁).biUnion (fun u => u.erase p) := hsub_of_two p r hp hr hpr hp1 v hv
      have hv_sub_q : v.erase r ⊆ (part q C₁).biUnion (fun u => u.erase q) := hsub_of_two q r hq hr hqr hq1 v hv
      have hv_pos : (v.erase r).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem (mem_filter.mp hv).2, h3 v (mem_of_mem_erase (hC2sub (mem_filter.mp hv).1))]; omega)
      obtain ⟨z, hz⟩ := hv_pos
      exact disjoint_left.mp (hV_disj q hq) (hv_sub_q hz) (heq_qp.symm ▸ hv_sub_p hz)
  -- Finally, one of (part p₀ C₁, part p₁ C₁, part p₂ C₁) is (2, 2, 1)!
  by_cases hd1 : (part p₂ C₁).card = 1
  · exact hkill p₀ p₁ p₂ hp0m hp1m hp2m hp01 hp02 hp12 (by omega) (by omega) hd1
  · by_cases hb1 : (part p₁ C₁).card = 1
    · exact hkill p₀ p₂ p₁ hp0m hp2m hp1m hp02 hp01 hp12.symm (by omega) (by omega) hb1
    · exact hkill p₁ p₂ p₀ hp1m hp2m hp0m hp12 hp01.symm hp02.symm (by omega) (by omega) (by omega)


private lemma comp_card_sum_and_parity (H : Space) :
    let G := disjGraph H
    let comps : Finset G.ConnectedComponent := univ
    (∑ C ∈ comps, (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card) = H.card ∧
    H.card % 2 = G.oddComponents.ncard % 2 := by
  intro G comps
  have hsum : (∑ C ∈ comps, (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card) = H.card := by
    rw [← card_biUnion (by
      intro C₁ _ C₂ _ hne
      exact disjoint_left.mpr fun x hx1 hx2 =>
        hne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2))]
    have hunion : comps.biUnion (fun C => univ.filter fun x : ↑H => G.connectedComponentMk x = C) = univ := by
      ext x; simp [comps]
    rw [hunion, card_univ, Fintype.card_coe]
  refine ⟨hsum, ?_⟩
  have hodd_eq : G.oddComponents.ncard =
      (comps.filter fun C => Odd (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext C
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, Finset.mem_coe, comps, mem_filter, mem_univ, true_and]
    have hcard_supp : C.supp.ncard = (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [hcard_supp]
  rw [hodd_eq, ← hsum]
  have hmod : ∀ s : Finset G.ConnectedComponent,
      (∑ C ∈ s, (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card) % 2 =
      (s.filter fun C => Odd (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card).card % 2 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [sum_empty, filter_empty, card_empty]
    | @insert a s ha ih =>
      rw [sum_insert ha, filter_insert]
      split_ifs with hodd
      · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
        have ha1 : (univ.filter fun x : ↑H => G.connectedComponentMk x = a).card % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      · have ha0 : (univ.filter fun x : ↑H => G.connectedComponentMk x = a).card % 2 = 0 := by
          rw [Nat.odd_iff] at hodd; omega
        omega
  exact hmod comps

private lemma three_comp_k3_or_p3 {H : Space} {C₁ : Space} (hC₁H : C₁ ⊆ H) (hC₁3 : C₁.card = 3)
    (hconn : ∀ a (ha : a ∈ C₁) b (hb : b ∈ C₁), (disjGraph H).Reachable ⟨a, hC₁H ha⟩ ⟨b, hC₁H hb⟩)
    (hclosed : ∀ a ∈ C₁, ∀ b ∈ H, b ∉ C₁ → (a ∩ b).Nonempty) :
    (∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → Disjoint a b) ∨
    (∃ t₁ t₂ t₃ : Block, C₁ = {t₁, t₂, t₃} ∧ t₁ ∈ H ∧ t₂ ∈ H ∧ t₃ ∈ H ∧
      Disjoint t₁ t₂ ∧ Disjoint t₂ t₃ ∧ t₁ ≠ t₃ ∧ (t₁ ∩ t₃).Nonempty) := by
  by_cases hall : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → Disjoint a b
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨t₁, ht₁, t₃, ht₃, h13, hnd13⟩ := hall
    have h13_hit : (t₁ ∩ t₃).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hnd13 (disjoint_iff_inter_eq_empty.mpr h)
    have hlt : ({t₁, t₃} : Space).card < C₁.card := by rw [card_pair h13, hC₁3]; omega
    obtain ⟨t₂, ht₂, ht₂_not⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at ht₂_not
    have hC₁eq : C₁ = {t₁, t₂, t₃} := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm ht₂_not.1, h13⟩),
          card_pair ht₂_not.2, hC₁3]
    have hstep : ∀ u (hu : u ∈ C₁) v (hv : v ∈ C₁), u ≠ v →
        ∃ w ∈ C₁, w ≠ u ∧ Disjoint u w := by
      intro u hu v hv huv
      obtain ⟨p⟩ := hconn u hu v hv
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj _ =>
        have hwC : w.1 ∈ C₁ := by
          by_contra hw
          exact (nonempty_iff_ne_empty.mp (hclosed u hu w.1 w.2 hw))
            (disjoint_iff_inter_eq_empty.mp hadj.2)
        exact ⟨w.1, hwC, fun h => hadj.1 (Subtype.ext h.symm), hadj.2⟩
    obtain ⟨w₁, hw₁C, hw₁ne, hd1w⟩ := hstep t₁ ht₁ t₂ ht₂ (Ne.symm ht₂_not.1)
    have hw₁eq : w₁ = t₂ := by
      rw [hC₁eq] at hw₁C; simp only [mem_insert, mem_singleton] at hw₁C
      rcases hw₁C with rfl | rfl | rfl
      · exact absurd rfl hw₁ne
      · rfl
      · exact absurd hd1w hnd13
    obtain ⟨w₃, hw₃C, hw₃ne, hd3w⟩ := hstep t₃ ht₃ t₂ ht₂ (Ne.symm ht₂_not.2)
    have hw₃eq : w₃ = t₂ := by
      rw [hC₁eq] at hw₃C; simp only [mem_insert, mem_singleton] at hw₃C
      rcases hw₃C with rfl | rfl | rfl
      · exact absurd hd3w.symm hnd13
      · rfl
      · exact absurd rfl hw₃ne
    exact ⟨t₁, t₂, t₃, hC₁eq, hC₁H ht₁, hC₁H ht₂, hC₁H ht₃,
      hw₁eq ▸ hd1w, (hw₃eq ▸ hd3w).symm, h13, h13_hit⟩

private lemma k3_forces_all_in_V9 {H : Space} {W : Block}
    (h3 : ∀ t ∈ H, t.card = 3) (hsupp : ∀ t ∈ H, t ⊆ W)
    {C₁ : Space} (hC₁H : C₁ ⊆ H) (hC₁3 : C₁.card = 3)
    (hdisj : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → Disjoint a b)
    (hhit : ∀ t ∈ H \ C₁, ∀ u ∈ C₁, (t ∩ u).Nonempty) :
    ∃ V9 ⊆ W, V9.card = 9 ∧ ∀ t ∈ H, t ⊆ V9 := by
  let V9 := C₁.biUnion id
  have hV9W : V9 ⊆ W := biUnion_subset.mpr fun u hu => hsupp u (hC₁H hu)
  have hV9card : V9.card = 9 := by
    change (C₁.biUnion fun u => u).card = 9
    rw [card_biUnion (fun a ha b hb hab => hdisj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab)]
    have : ∑ u ∈ C₁, u.card = ∑ _u ∈ C₁, 3 := sum_congr rfl fun u hu => h3 u (hC₁H hu)
    rw [this, sum_const, smul_eq_mul, hC₁3]
  refine ⟨V9, hV9W, hV9card, fun t ht => ?_⟩
  by_cases htC : t ∈ C₁
  · exact subset_biUnion_of_mem id htC
  · obtain ⟨u₁, u₂, u₃, h12, h13, h23, hCeq⟩ := card_eq_three.mp hC₁3
    have hu₁ : u₁ ∈ C₁ := hCeq ▸ by simp
    have hu₂ : u₂ ∈ C₁ := hCeq ▸ by simp
    have hu₃ : u₃ ∈ C₁ := hCeq ▸ by simp
    obtain ⟨x₁, hx₁⟩ := hhit t (mem_sdiff.mpr ⟨ht, htC⟩) u₁ hu₁
    obtain ⟨x₂, hx₂⟩ := hhit t (mem_sdiff.mpr ⟨ht, htC⟩) u₂ hu₂
    obtain ⟨x₃, hx₃⟩ := hhit t (mem_sdiff.mpr ⟨ht, htC⟩) u₃ hu₃
    have hx12 : x₁ ≠ x₂ := fun h => disjoint_left.mp (hdisj u₁ hu₁ u₂ hu₂ h12) (mem_inter.mp hx₁).2 (h ▸ (mem_inter.mp hx₂).2)
    have hx13 : x₁ ≠ x₃ := fun h => disjoint_left.mp (hdisj u₁ hu₁ u₃ hu₃ h13) (mem_inter.mp hx₁).2 (h ▸ (mem_inter.mp hx₃).2)
    have hx23 : x₂ ≠ x₃ := fun h => disjoint_left.mp (hdisj u₂ hu₂ u₃ hu₃ h23) (mem_inter.mp hx₂).2 (h ▸ (mem_inter.mp hx₃).2)
    have hteq : t = {x₁, x₂, x₃} := mem_triple_eq (h3 t ht) hx12 hx13 hx23
      (mem_inter.mp hx₁).1 (mem_inter.mp hx₂).1 (mem_inter.mp hx₃).1
    rw [hteq]; intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_biUnion.mpr ⟨u₁, hu₁, (mem_inter.mp hx₁).2⟩
    · exact mem_biUnion.mpr ⟨u₂, hu₂, (mem_inter.mp hx₂).2⟩
    · exact mem_biUnion.mpr ⟨u₃, hu₃, (mem_inter.mp hx₃).2⟩

set_option maxHeartbeats 2400000 in
private theorem paired6_or_seven_clique_or_ag9 {T : Space} {W : Block}
    (hlin : Linear T) (h3 : ∀ t ∈ T, t.card = 3)
    (hsupp : ∀ t ∈ T, t ⊆ W) (hW : W.card = 11)
    (hcovW : ∀ w ∈ W, ∃ t ∈ T, w ∈ t)
    (hcard_lo : 10 ≤ T.card) (hcard_hi : T.card ≤ 11) :
    (∃ c : ↑T → Fin 6, ProperCol T c ∧ ∀ γ : Fin 6, (T.attach.filter fun A => c A = γ).card ≤ 2) ∨
    (∃ F ⊆ T, F.card = 7 ∧ IsClique F) ∨
    (T.card = 11 ∧ ∃ t_s ∈ T, ∃ V9 ⊆ W, V9.card = 9 ∧ (∀ t ∈ T.erase t_s, t ⊆ V9) ∧
      ∃ C0 C1 C2 : Space, C0 ⊆ T.erase t_s ∧ C1 ⊆ T.erase t_s ∧ C2 ⊆ T.erase t_s ∧
        Disjoint C0 C1 ∧ Disjoint C0 C2 ∧ Disjoint C1 C2 ∧
        C0.card = 3 ∧ C1.card = 3 ∧ C2.card = 3 ∧
        (∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b) ∧
        (∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b) ∧
        (∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → Disjoint a b)) := by
  by_cases hntv : ∀ H : Space, H ⊆ T → H.card + (disjGraph H).oddComponents.ncard ≤ 12
  · exact Or.inl (paired_coloring_of_no_violator T 6 (by omega) hntv)
  push_neg at hntv
  obtain ⟨H, hHT, hviol⟩ := hntv
  have hlinH : Linear H := fun a ha b hb => hlin a (hHT ha) b (hHT hb)
  have h3H : ∀ t ∈ H, t.card = 3 := fun t ht => h3 t (hHT ht)
  have hsuppH : ∀ t ∈ H, t ⊆ W := fun t ht => hsupp t (hHT ht)
  have hHle : H.card ≤ 11 := (card_le_card hHT).trans hcard_hi
  let G := disjGraph H
  let compSet (C : G.ConnectedComponent) : Space :=
    H.filter fun t => ∃ ht : t ∈ H, G.connectedComponentMk ⟨t, ht⟩ = C
  have hcomp_card : ∀ C : G.ConnectedComponent,
      (compSet C).card = (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card := by
    intro C
    refine card_bij (fun t ht => ⟨t, (mem_filter.mp ht).1⟩) ?_ ?_ ?_
    · intro t ht; obtain ⟨htH, _, hC⟩ := mem_filter.mp ht; exact mem_filter.mpr ⟨mem_univ _, hC⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x hx; exact ⟨x.1, mem_filter.mpr ⟨x.2, x.2, (mem_filter.mp hx).2⟩, rfl⟩
  have hcomp_sub : ∀ C, compSet C ⊆ H := fun _ => filter_subset _ _
  have hcomp_disj : ∀ C₁ C₂, C₁ ≠ C₂ → Disjoint (compSet C₁) (compSet C₂) := by
    intro C₁ C₂ hne; rw [disjoint_left]; intro t h1 h2
    obtain ⟨_, _, hc1⟩ := mem_filter.mp h1; obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hcomp_hit : ∀ C₁ C₂, C₁ ≠ C₂ → ∀ a ∈ compSet C₁, ∀ b ∈ compSet C₂, (a ∩ b).Nonempty := by
    intro C₁ C₂ hne a ha b hb
    obtain ⟨haH, _, hc1⟩ := mem_filter.mp ha; obtain ⟨hbH, _, hc2⟩ := mem_filter.mp hb
    rw [nonempty_iff_ne_empty]; intro hempty
    have hadj : G.Adj ⟨a, haH⟩ ⟨b, hbH⟩ :=
      ⟨fun heq => hne (hc1.symm.trans ((congrArg G.connectedComponentMk heq).trans hc2)),
       disjoint_iff_inter_eq_empty.mpr hempty⟩
    exact hne (hc1.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hc2))
  have hcomp_conn : ∀ C, ∀ a (ha : a ∈ compSet C) b (hb : b ∈ compSet C),
      G.Reachable ⟨a, hcomp_sub C ha⟩ ⟨b, hcomp_sub C hb⟩ := by
    intro C a ha b hb
    obtain ⟨haH, _, hc1⟩ := mem_filter.mp ha; obtain ⟨hbH, _, hc2⟩ := mem_filter.mp hb
    exact SimpleGraph.ConnectedComponent.exact (hc1.trans hc2.symm)
  have hcomp_closed : ∀ C, ∀ a ∈ compSet C, ∀ b ∈ H, b ∉ compSet C → (a ∩ b).Nonempty := by
    intro C a ha b hb hbnC
    let Cb := G.connectedComponentMk ⟨b, hb⟩
    have hbCb : b ∈ compSet Cb := mem_filter.mpr ⟨hb, hb, rfl⟩
    have hne : C ≠ Cb := fun h => hbnC (h ▸ hbCb)
    exact hcomp_hit C Cb hne a ha b hbCb
  let oddF : Finset G.ConnectedComponent := univ.filter fun C => Odd (compSet C).card
  have hq_eq : G.oddComponents.ncard = oddF.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext C
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, Finset.mem_coe, oddF, mem_filter, mem_univ, true_and]
    have hcs : C.supp.ncard = (compSet C).card := by
      rw [hcomp_card, ← Set.ncard_coe_finset]
      congr 1; ext x; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [hcs]
  have ⟨hsum_all, hpar⟩ := comp_card_sum_and_parity H
  rw [hq_eq] at hviol hpar
  have hge14 : 14 ≤ H.card + oddF.card := by omega
  have hsum_odd_le : (∑ C ∈ oddF, (compSet C).card) ≤ H.card := by
    calc (∑ C ∈ oddF, (compSet C).card)
        ≤ ∑ C : G.ConnectedComponent, (compSet C).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ C : G.ConnectedComponent, (univ.filter fun x : ↑H => G.connectedComponentMk x = C).card :=
          sum_congr rfl fun C _ => hcomp_card C
      _ = H.card := hsum_all
  have hpick_clique : ∀ S ⊆ oddF, ∃ F ⊆ H, F.card = S.card ∧ IsClique F := by
    intro S hS
    have hne_c : ∀ C ∈ S, (compSet C).Nonempty := fun C hC =>
      card_pos.mp (Nat.pos_of_ne_zero fun h0 => by
        have := (mem_filter.mp (hS hC)).2; rw [h0] at this; exact Nat.not_odd_zero this)
    let f : G.ConnectedComponent → Block := fun C => if h : C ∈ S then (hne_c C h).choose else ∅
    have hf_mem : ∀ C (hC : C ∈ S), f C ∈ compSet C := fun C hC => by
      simp only [f, dif_pos hC]; exact (hne_c C hC).choose_spec
    have hf_inj : Set.InjOn f ↑S := by
      intro C₁ h1 C₂ h2 heq
      by_contra hne
      exact disjoint_left.mp (hcomp_disj C₁ C₂ hne) (hf_mem C₁ h1) (heq ▸ hf_mem C₂ h2)
    refine ⟨S.image f, ?_, card_image_of_injOn hf_inj, ?_⟩
    · intro t ht; obtain ⟨C, hC, rfl⟩ := mem_image.mp ht; exact hcomp_sub C (hf_mem C hC)
    · intro a ha b hb
      obtain ⟨C₁, h1, rfl⟩ := mem_image.mp ha; obtain ⟨C₂, h2, rfl⟩ := mem_image.mp hb
      by_cases heq : C₁ = C₂
      · subst heq; rw [inter_self]; exact card_pos.mp (by rw [h3H _ (hcomp_sub C₁ (hf_mem C₁ h1))]; omega)
      · exact hcomp_hit C₁ C₂ heq _ (hf_mem C₁ h1) _ (hf_mem C₂ h2)
  by_cases hq7 : 7 ≤ oddF.card
  · right; left
    obtain ⟨S, hSsub, hS7⟩ := exists_subset_card_eq hq7
    obtain ⟨F, hFH, hF7, hFcl⟩ := hpick_clique S hSsub
    exact ⟨F, hFH.trans hHT, hF7.trans hS7, hFcl⟩
  have hq_le6 : oddF.card ≤ 6 := by omega
  have hq_ge3 : 3 ≤ oddF.card := by omega
  let singF := oddF.filter fun C => (compSet C).card = 1
  let bigF := oddF.filter fun C => 3 ≤ (compSet C).card
  have hodd_part : oddF = singF ∪ bigF := by
    ext C; simp only [singF, bigF, mem_union, mem_filter]
    constructor
    · intro hC
      have hodd := Nat.odd_iff.mp (mem_filter.mp hC).2
      by_cases h1 : (compSet C).card = 1
      · exact Or.inl ⟨hC, h1⟩
      · exact Or.inr ⟨hC, by omega⟩
    · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
  have hsing_big_disj : Disjoint singF bigF := disjoint_left.mpr fun C h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hq_sum : oddF.card = singF.card + bigF.card := by
    rw [hodd_part, card_union_of_disjoint hsing_big_disj]
  have hcard_lb : singF.card + 3 * bigF.card ≤ H.card := by
    have h1 : ∑ C ∈ singF, (compSet C).card = singF.card := by
      rw [sum_congr rfl (fun C hC => (mem_filter.mp hC).2), sum_const, smul_eq_mul, mul_one]
    have h2 : 3 * bigF.card ≤ ∑ C ∈ bigF, (compSet C).card := by
      calc 3 * bigF.card = ∑ _C ∈ bigF, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ bigF, (compSet C).card := sum_le_sum fun C hC => (mem_filter.mp hC).2
    have h3 : ∑ C ∈ oddF, (compSet C).card = (∑ C ∈ singF, (compSet C).card) + (∑ C ∈ bigF, (compSet C).card) := by
      rw [hodd_part, sum_union hsing_big_disj]
    omega
  -- Helper: union of singleton components S ⊆ singF
  have hsing_union : ∀ S ⊆ singF,
      (S.biUnion compSet) ⊆ H ∧ (S.biUnion compSet).card = S.card ∧
      IsClique (S.biUnion compSet) ∧
      (∀ t ∈ H \ S.biUnion compSet, ∀ k ∈ S.biUnion compSet, (t ∩ k).Nonempty) := by
    intro S hS
    refine ⟨biUnion_subset.mpr fun C _ => hcomp_sub C, ?_, ?_, ?_⟩
    · rw [card_biUnion (fun C₁ _ C₂ _ hne => hcomp_disj C₁ C₂ hne)]
      rw [sum_congr rfl (fun C hC => (mem_filter.mp (hS hC)).2), sum_const, smul_eq_mul, mul_one]
    · intro a ha b hb
      obtain ⟨C₁, h1, ha1⟩ := mem_biUnion.mp ha; obtain ⟨C₂, h2, hb2⟩ := mem_biUnion.mp hb
      by_cases heq : C₁ = C₂
      · subst heq
        have hab : a = b := card_le_one.mp (le_of_eq (mem_filter.mp (hS h1)).2) a ha1 b hb2
        rw [hab, inter_self]; exact card_pos.mp (by rw [h3H b (hcomp_sub C₁ hb2)]; omega)
      · exact hcomp_hit C₁ C₂ heq a ha1 b hb2
    · intro t ht k hk
      have htH := (mem_sdiff.mp ht).1; have htnot := (mem_sdiff.mp ht).2
      obtain ⟨Ck, hCkS, hkCk⟩ := mem_biUnion.mp hk
      exact (hcomp_closed Ck k hkCk t htH (fun htCk => htnot (mem_biUnion.mpr ⟨Ck, hCkS, htCk⟩))).imp
        (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩)
  have hsing2_le9 : 2 ≤ singF.card → H.card ≤ 9 := by
    intro h2
    obtain ⟨S, hSsub, hS2⟩ := exists_subset_card_eq h2
    obtain ⟨hKH, hKcard, hKcl, hKhit⟩ := hsing_union S hSsub
    rw [hS2] at hKcard
    obtain ⟨t₁, t₂, htne, hKeq⟩ := card_eq_two.mp hKcard
    have ht₁K : t₁ ∈ S.biUnion compSet := hKeq ▸ by simp
    have ht₂K : t₂ ∈ S.biUnion compSet := hKeq ▸ by simp
    refine two_singletons_card_le_nine hlinH h3H hsuppH hW (hKH ht₁K) (hKH ht₂K) htne (fun t ht => ?_)
    by_cases htK : t ∈ S.biUnion compSet
    · exact ⟨hKcl t htK t₁ ht₁K, hKcl t htK t₂ ht₂K⟩
    · exact ⟨hKhit t (mem_sdiff.mpr ⟨ht, htK⟩) t₁ ht₁K, hKhit t (mem_sdiff.mpr ⟨ht, htK⟩) t₂ ht₂K⟩
  -- Helper: if H = T and all triples of H lie in some V9 ⊆ W (card 9), contradiction to hcovW!
  have hno_V9_allT : H.card = T.card → ∀ V9 ⊆ W, V9.card = 9 → (∀ t ∈ H, t ⊆ V9) → False := by
    intro hHeqT V9 hV9W hV99 hHinV9
    have hH_eq_T : H = T := eq_of_subset_of_card_le hHT (by omega)
    have hlt : V9.card < W.card := by omega
    obtain ⟨w, hwW, hwV9⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨t, htT, hwt⟩ := hcovW w hwW
    exact hwV9 (hHinV9 t (hH_eq_T ▸ htT) hwt)
  have hq_cases : oddF.card = 6 ∨ oddF.card = 5 ∨ oddF.card = 4 ∨ oddF.card = 3 := by omega
  rcases hq_cases with hq6 | hq5 | hq4 | hq3
  · -- q = 6: H.card = 8, singF.card = 5, bigF.card = 1!
    exfalso
    have h2 : 2 ≤ singF.card := by omega
    have hH9 := hsing2_le9 h2
    have hH8 : H.card = 8 := by rw [hq6] at hpar hge14; omega
    have hsing5 : 5 ≤ singF.card := by omega
    obtain ⟨S, hSsub, hS5⟩ := exists_subset_card_eq hsing5
    obtain ⟨hKH, hK5, hKcl, hKhit⟩ := hsing_union S hSsub
    rw [hS5] at hK5
    let K := S.biUnion compSet
    have hRsub : H \ K ⊆ H.filter (fun t => t ∉ K ∧ ∀ k ∈ K, (t ∩ k).Nonempty) := fun t ht =>
      mem_filter.mpr ⟨(mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2, hKhit t ht⟩
    have hRle2 := five_clique_transversals_le_two hlinH h3H hsuppH hW hKH hK5 hKcl
    have hdiff3 : (H \ K).card = 3 := by rw [card_sdiff_of_subset hKH, hH8, hK5]
    have hRle : (H \ K).card ≤ (H.filter fun t => t ∉ K ∧ ∀ k ∈ K, (t ∩ k).Nonempty).card := card_le_card hRsub
    change (H.filter fun t => t ∉ K ∧ ∀ k ∈ K, (t ∩ k).Nonempty).card ≤ 2 at hRle2
    omega
  · -- q = 5: H.card = 9, singF.card ≥ 3!
    exfalso
    have h2 : 2 ≤ singF.card := by omega
    have hH9_le := hsing2_le9 h2
    have hH9 : H.card = 9 := by rw [hq5] at hpar hge14; omega
    have hsing3 : 3 ≤ singF.card := by omega
    obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq hsing3
    obtain ⟨hKH, hK3, hKcl, hKhit⟩ := hsing_union S hSsub
    rw [hS3] at hK3
    let K := S.biUnion compSet
    have hconnH' := three_clique_six_transversals_conn hlinH h3H hsuppH hW hKH hK3 hKcl hH9 hKhit
    -- Since oddF.card = 5 and S.card = 3, there are TWO distinct odd components C₁, C₂ ∈ oddF \ S!
    have hdiff2 : 2 ≤ (oddF \ S).card := by
      rw [card_sdiff_of_subset (hSsub.trans (filter_subset _ _)), hq5, hS3]
    obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := one_lt_card.mp (by omega : 1 < (oddF \ S).card)
    have hC₁odd := (mem_sdiff.mp hC₁).1; have hC₁notS := (mem_sdiff.mp hC₁).2
    have hC₂odd := (mem_sdiff.mp hC₂).1; have hC₂notS := (mem_sdiff.mp hC₂).2
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero fun h0 => Nat.not_odd_zero (h0 ▸ (mem_filter.mp hC₁odd).2))
    obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero fun h0 => Nat.not_odd_zero (h0 ▸ (mem_filter.mp hC₂odd).2))
    have haK : a ∉ K := fun h => by
      obtain ⟨C, hCS, haC⟩ := mem_biUnion.mp h
      exact hC₁notS (by
        have heq : C₁ = C := by by_contra hne; exact disjoint_left.mp (hcomp_disj C₁ C hne) ha haC
        exact heq ▸ hCS)
    have hbK : b ∉ K := fun h => by
      obtain ⟨C, hCS, hbC⟩ := mem_biUnion.mp h
      exact hC₂notS (by
        have heq : C₂ = C := by by_contra hne; exact disjoint_left.mp (hcomp_disj C₂ C hne) hb hbC
        exact heq ▸ hCS)
    have hreach := hconnH' ⟨a, hcomp_sub C₁ ha⟩ ⟨b, hcomp_sub C₂ hb⟩
      (mem_sdiff.mpr ⟨hcomp_sub C₁ ha, haK⟩) (mem_sdiff.mpr ⟨hcomp_sub C₂ hb, hbK⟩)
    obtain ⟨_, _, hc1⟩ := mem_filter.mp ha; obtain ⟨_, _, hc2⟩ := mem_filter.mp hb
    exact hCne (hc1.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hc2))
  · -- q = 4: H.card = 10, singF.card = 1, bigF.card = 3, all 3 big components have card = 3!
    have hH10 : H.card = 10 := by rw [hq4] at hpar hge14; omega
    have hsing_le1 : singF.card ≤ 1 := by
      by_contra h; push_neg at h; have := hsing2_le9 h; omega
    have hsing1 : singF.card = 1 := by omega
    have hbig3 : bigF.card = 3 := by omega
    have hall_big3 : ∀ C ∈ bigF, (compSet C).card = 3 := by
      intro C hC
      have hge3 : 3 ≤ (compSet C).card := (mem_filter.mp hC).2
      have hsum_big : ∑ D ∈ bigF, (compSet D).card ≤ 9 := by
        have h1 : ∑ D ∈ singF, (compSet D).card = 1 := by
          rw [sum_congr rfl (fun D hD => (mem_filter.mp hD).2), sum_const, smul_eq_mul, hsing1]
        have h3 : ∑ D ∈ oddF, (compSet D).card = (∑ D ∈ singF, (compSet D).card) + (∑ D ∈ bigF, (compSet D).card) := by
          rw [hodd_part, sum_union hsing_big_disj]
        omega
      have hrest : 3 * (bigF.erase C).card ≤ ∑ D ∈ bigF.erase C, (compSet D).card := by
        calc 3 * (bigF.erase C).card = ∑ _D ∈ bigF.erase C, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ D ∈ bigF.erase C, (compSet D).card := sum_le_sum fun D hD => (mem_filter.mp (mem_of_mem_erase hD)).2
      have hsum_split : (compSet C).card + ∑ D ∈ bigF.erase C, (compSet D).card = ∑ D ∈ bigF, (compSet D).card :=
        add_sum_erase bigF (fun D => (compSet D).card) hC
      have herase2 : (bigF.erase C).card = 2 := by rw [card_erase_of_mem hC, hbig3]
      omega
    -- Every C ∈ bigF MUST be K₃ (not P₃, since P₃ makes H \ compSet C connected, contradicting ≥ 2 remaining odd comps)!
    have hall_k3 : ∀ C ∈ bigF, ∀ a ∈ compSet C, ∀ b ∈ compSet C, a ≠ b → Disjoint a b := by
      intro C hC
      rcases three_comp_k3_or_p3 (hcomp_sub C) (hall_big3 C hC) (hcomp_conn C) (hcomp_closed C) with hk3 | hp3
      · exact hk3
      · exfalso
        obtain ⟨t₁, t₂, t₃, hCeq, ht₁H, ht₂H, ht₃H, hd12, hd23, h13ne, h13hit⟩ := hp3
        have hhitC : ∀ t ∈ H \ {t₁, t₂, t₃}, (t ∩ t₁).Nonempty ∧ (t ∩ t₂).Nonempty ∧ (t ∩ t₃).Nonempty := by
          intro t ht
          have htH := (mem_sdiff.mp ht).1; have htnC : t ∉ compSet C := hCeq ▸ (mem_sdiff.mp ht).2
          have h1 := hcomp_closed C t₁ (hCeq ▸ by simp) t htH htnC
          have h2 := hcomp_closed C t₂ (hCeq ▸ by simp) t htH htnC
          have h3 := hcomp_closed C t₃ (hCeq ▸ by simp) t htH htnC
          exact ⟨h1.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩,
                 h2.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩,
                 h3.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
        have hdiff7 : (H \ {t₁, t₂, t₃}).card = 7 := by
          rw [← hCeq, card_sdiff_of_subset (hcomp_sub C), hH10, hall_big3 C hC]
        have hconn_rem := (three_comp_p3_transversals hlinH h3H hsuppH hW ht₁H ht₂H ht₃H hd12 hd23 h13ne h13hit hhitC).2 hdiff7
        -- Two other odd components D₁ ≠ D₂ in oddF.erase C!
        have hCodd : C ∈ oddF := (mem_filter.mp hC).1
        have hrem3 : (oddF.erase C).card = 3 := by rw [card_erase_of_mem hCodd, hq4]
        obtain ⟨D₁, hD₁, D₂, hD₂, hDne⟩ := one_lt_card.mp (by omega : 1 < (oddF.erase C).card)
        obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero fun h0 =>
          Nat.not_odd_zero (h0 ▸ (mem_filter.mp (mem_of_mem_erase hD₁)).2))
        obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero fun h0 =>
          Nat.not_odd_zero (h0 ▸ (mem_filter.mp (mem_of_mem_erase hD₂)).2))
        have ha_not : a ∉ ({t₁, t₂, t₃} : Space) := fun h =>
          disjoint_left.mp (hcomp_disj D₁ C (ne_of_mem_erase hD₁)) ha (hCeq ▸ h)
        have hb_not : b ∉ ({t₁, t₂, t₃} : Space) := fun h =>
          disjoint_left.mp (hcomp_disj D₂ C (ne_of_mem_erase hD₂)) hb (hCeq ▸ h)
        have hreach := hconn_rem ⟨a, hcomp_sub D₁ ha⟩ ⟨b, hcomp_sub D₂ hb⟩
          (mem_sdiff.mpr ⟨hcomp_sub D₁ ha, ha_not⟩) (mem_sdiff.mpr ⟨hcomp_sub D₂ hb, hb_not⟩)
        obtain ⟨_, _, hc1⟩ := mem_filter.mp ha; obtain ⟨_, _, hc2⟩ := mem_filter.mp hb
        exact hDne (hc1.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hc2))
    obtain ⟨D₀, D₁, D₂, h01, h02, h12, hbig_eq⟩ := card_eq_three.mp hbig3
    have hD₀ : D₀ ∈ bigF := hbig_eq ▸ by simp
    have hD₁ : D₁ ∈ bigF := hbig_eq ▸ by simp
    have hD₂ : D₂ ∈ bigF := hbig_eq ▸ by simp
    -- D₀ is K₃ ⇒ all 10 triples of H lie in V9!
    obtain ⟨V9, hV9W, hV99, hHinV9⟩ := k3_forces_all_in_V9 h3H hsuppH (hcomp_sub D₀) (hall_big3 D₀ hD₀)
      (hall_k3 D₀ hD₀) (fun t ht u hu =>
        (hcomp_closed D₀ u hu t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).imp
          fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩)
    -- If T.card = 10 then H = T, contradicting hcovW! So T.card = 11 and T \ H = {t_s}!
    have hT11 : T.card = 11 := by
      by_contra hne
      have hHleT : H.card ≤ T.card := card_le_card hHT; exact hno_V9_allT (by omega) V9 hV9W hV99 hHinV9
    have hdiff1 : (T \ H).card = 1 := by rw [card_sdiff_of_subset hHT, hT11, hH10]
    obtain ⟨t_s, hts_eq⟩ := card_eq_one.mp hdiff1
    have htsT : t_s ∈ T := (mem_sdiff.mp (hts_eq ▸ mem_singleton_self t_s)).1
    have hH_eq_erase : H = T.erase t_s := by
      ext t; simp only [mem_erase]
      constructor
      · intro htH
        refine ⟨fun heq => (mem_sdiff.mp (hts_eq ▸ mem_singleton_self t_s)).2 (heq ▸ htH), hHT htH⟩
      · rintro ⟨hne, htT⟩
        by_contra htnH
        have : t ∈ T \ H := mem_sdiff.mpr ⟨htT, htnH⟩
        rw [hts_eq, mem_singleton] at this; exact hne this
    right; right
    refine ⟨hT11, t_s, htsT, V9, hV9W, hV99, hH_eq_erase ▸ hHinV9,
      compSet D₀, compSet D₁, compSet D₂,
      hH_eq_erase ▸ hcomp_sub D₀, hH_eq_erase ▸ hcomp_sub D₁, hH_eq_erase ▸ hcomp_sub D₂,
      hcomp_disj D₀ D₁ h01, hcomp_disj D₀ D₂ h02, hcomp_disj D₁ D₂ h12,
      hall_big3 D₀ hD₀, hall_big3 D₁ hD₁, hall_big3 D₂ hD₂,
      hall_k3 D₀ hD₀, hall_k3 D₁ hD₁, hall_k3 D₂ hD₂⟩
  · -- q = 3: H.card = 11 (= T.card!), singF.card ≤ 1!
    exfalso
    have hH11 : H.card = 11 := by rw [hq3] at hpar hge14; omega
    have hsing_le1 : singF.card ≤ 1 := by
      by_contra h; push_neg at h; have := hsing2_le9 h; omega
    -- Either some C ∈ oddF has (compSet C).card = 3, OR the 3 components of oddF have sizes (5, 5, 1)!
    by_cases hex3 : ∃ C ∈ oddF, (compSet C).card = 3
    · obtain ⟨C, hC, hC3⟩ := hex3
      rcases three_comp_k3_or_p3 (hcomp_sub C) hC3 (hcomp_conn C) (hcomp_closed C) with hk3 | hp3
      · obtain ⟨V9, hV9W, hV99, hHinV9⟩ := k3_forces_all_in_V9 h3H hsuppH (hcomp_sub C) hC3 hk3
          (fun t ht u hu =>
            (hcomp_closed C u hu t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2).imp
              fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩)
        have hHleT : H.card ≤ T.card := card_le_card hHT; exact hno_V9_allT (by omega) V9 hV9W hV99 hHinV9
      · obtain ⟨t₁, t₂, t₃, hCeq, ht₁H, ht₂H, ht₃H, hd12, hd23, h13ne, h13hit⟩ := hp3
        have hhitC : ∀ t ∈ H \ {t₁, t₂, t₃}, (t ∩ t₁).Nonempty ∧ (t ∩ t₂).Nonempty ∧ (t ∩ t₃).Nonempty := by
          intro t ht
          have htH := (mem_sdiff.mp ht).1; have htnC : t ∉ compSet C := hCeq ▸ (mem_sdiff.mp ht).2
          have h1 := hcomp_closed C t₁ (hCeq ▸ by simp) t htH htnC
          have h2 := hcomp_closed C t₂ (hCeq ▸ by simp) t htH htnC
          have h3 := hcomp_closed C t₃ (hCeq ▸ by simp) t htH htnC
          exact ⟨h1.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩,
                 h2.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩,
                 h3.imp fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩
        have hle7 := (three_comp_p3_transversals hlinH h3H hsuppH hW ht₁H ht₂H ht₃H hd12 hd23 h13ne h13hit hhitC).1
        have hdiff8 : (H \ {t₁, t₂, t₃}).card = 8 := by rw [← hCeq, card_sdiff_of_subset (hcomp_sub C), hH11, hC3]
        omega
    · -- No component of oddF has card = 3! Every C ∈ bigF has card ≥ 5 (odd ≥ 5)!
      push_neg at hex3
      have hbig_ge5 : ∀ C ∈ bigF, 5 ≤ (compSet C).card := by
        intro C hC
        have hodd := Nat.odd_iff.mp (mem_filter.mp (mem_filter.mp hC).1).2
        have h3le := (mem_filter.mp hC).2
        have hne3 := hex3 C (mem_filter.mp hC).1
        omega
      have hsing1 : singF.card = 1 := by
        by_contra hne
        have h0 : singF.card = 0 := by omega
        have hbig3 : bigF.card = 3 := by omega
        have h15 : 15 ≤ ∑ C ∈ bigF, (compSet C).card := by
          calc 15 = ∑ _C ∈ bigF, 5 := by rw [sum_const, smul_eq_mul, hbig3]
            _ ≤ ∑ C ∈ bigF, (compSet C).card := sum_le_sum hbig_ge5
        have hsub : bigF ⊆ oddF := filter_subset _ _
        have hle11 : ∑ C ∈ bigF, (compSet C).card ≤ H.card :=
          (sum_le_sum_of_subset hsub).trans hsum_odd_le
        omega
      have hbig2 : bigF.card = 2 := by omega
      obtain ⟨C₀, hC₀eq⟩ := card_eq_one.mp hsing1
      obtain ⟨C₁, C₂, h12ne, hbig_eq⟩ := card_eq_two.mp hbig2
      have hC₀ : C₀ ∈ singF := hC₀eq ▸ mem_singleton_self C₀
      have hC₁ : C₁ ∈ bigF := hbig_eq ▸ by simp
      have hC₂ : C₂ ∈ bigF := hbig_eq ▸ by simp
      have hC01 : C₀ ≠ C₁ := fun h => disjoint_left.mp hsing_big_disj hC₀ (h ▸ hC₁)
      have hC02 : C₀ ≠ C₂ := fun h => disjoint_left.mp hsing_big_disj hC₀ (h ▸ hC₂)
      have hsum3 : (compSet C₀).card + (compSet C₁).card + (compSet C₂).card ≤ 11 := by
        have : ∑ C ∈ oddF, (compSet C).card = (compSet C₀).card + ((compSet C₁).card + (compSet C₂).card) := by
          rw [hodd_part, sum_union hsing_big_disj, hC₀eq, sum_singleton, hbig_eq, sum_pair h12ne]
        omega
      have hC₀1 : (compSet C₀).card = 1 := (mem_filter.mp hC₀).2
      have hC₁5 : (compSet C₁).card = 5 := by have := hbig_ge5 C₁ hC₁; have := hbig_ge5 C₂ hC₂; omega
      have hC₂5 : (compSet C₂).card = 5 := by have := hbig_ge5 C₁ hC₁; have := hbig_ge5 C₂ hC₂; omega
      obtain ⟨t₀, ht₀eq⟩ := card_eq_one.mp hC₀1
      have ht₀C : t₀ ∈ compSet C₀ := ht₀eq ▸ mem_singleton_self t₀
      have ht₀H : t₀ ∈ H := hcomp_sub C₀ ht₀C
      have hC1_sub : compSet C₁ ⊆ H.erase t₀ := fun t ht =>
        mem_erase.mpr ⟨fun h => disjoint_left.mp (hcomp_disj C₀ C₁ hC01) ht₀C (h ▸ ht), hcomp_sub C₁ ht⟩
      have hC2_sub : compSet C₂ ⊆ H.erase t₀ := fun t ht =>
        mem_erase.mpr ⟨fun h => disjoint_left.mp (hcomp_disj C₀ C₂ hC02) ht₀C (h ▸ ht), hcomp_sub C₂ ht⟩
      exact five_five_one_impossible hlinH h3H hsuppH hW ht₀H hC1_sub hC2_sub
        (hcomp_disj C₁ C₂ h12ne) hC₁5 hC₂5
        (fun t ht => by
          rcases mem_union.mp ht with h1 | h2
          · exact hcomp_hit C₁ C₀ hC01.symm t h1 t₀ ht₀C
          · exact hcomp_hit C₂ C₀ hC02.symm t h2 t₀ ht₀C)
        (fun a ha b hb => hcomp_hit C₁ C₂ h12ne a ha b hb)

end E19H2H4H2Part2


namespace E19H2H4H1Part3

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev TSet (L : Space) : Space := L.filter fun b => 3 ≤ b.card
private abbrev PSet (L : Space) : Space := L.filter fun b => b.card = 2
private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

/- ### Section 1: Basic linear space and cone identities -/

private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega

private lemma block_inter_deg_eq {K : Space} (hlin : Linear K) {b : Block} (hb : b ∈ K) :
    ((K.erase b).filter fun a => (b ∩ a).Nonempty).card =
      ∑ v ∈ b, ((K.filter fun a => v ∈ a).card - 1) := by
  let S (v : Point) : Space := (K.erase b).filter fun a => v ∈ a
  have hpw : (b : Set Point).PairwiseDisjoint S := by
    intro u hu v hv huv
    change Disjoint (S u) (S v)
    rw [disjoint_left]
    intro a hau hav
    obtain ⟨haE, hua⟩ := mem_filter.mp hau
    obtain ⟨_, hva⟩ := mem_filter.mp hav
    obtain ⟨hne, haK⟩ := mem_erase.mp haE
    exact hne (pair_eq_block hlin huv haK hb hua hva hu hv)
  have hunion : b.biUnion S = (K.erase b).filter fun a => (b ∩ a).Nonempty := by
    ext a
    simp only [S, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨v, hvb, haE, hva⟩
      exact ⟨haE, v, mem_inter.mpr ⟨hvb, hva⟩⟩
    · rintro ⟨haE, v, hv⟩
      obtain ⟨hvb, hva⟩ := mem_inter.mp hv
      exact ⟨v, hvb, haE, hva⟩
  rw [← hunion, card_biUnion hpw]
  refine sum_congr rfl fun v hv => ?_
  have heq : S v = (K.filter fun a => v ∈ a).erase b := by
    ext a; simp only [S, mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb, hv⟩)]

private lemma triple_card_eq3 {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {a : Block} (ha : a ∈ TSet L) : a.card = 3 := by
  obtain ⟨haL, ha3⟩ := mem_filter.mp ha
  have := hmax a haL
  omega

private lemma deg_pair_add_two_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (v : Point) :
    deg (PSet L) v + 2 * deg (TSet L) v = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hp : (L.filter fun e => e.card = 2 ∧ v ∈ e) = (PSet L).filter fun e => v ∈ e := by
    ext e; simp [PSet, and_assoc]
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) = 2 * deg (TSet L) v := by
    have hf : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = (TSet L).filter fun b => v ∈ b := by
      ext b; simp [TSet, and_assoc]
    rw [hf]
    calc ∑ a ∈ (TSet L).filter (fun b => v ∈ b), (a.card - 1)
        = ∑ _a ∈ (TSet L).filter (fun b => v ∈ b), 2 :=
          sum_congr rfl fun a ha => by rw [triple_card_eq3 hmax (mem_filter.mp ha).1]
      _ = 2 * deg (TSet L) v := by simp [deg, mul_comm]
  rw [hp, ht] at h
  exact h

private lemma exists_cone {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11) :
    ∃ v₀ : Point, deg (TSet L) v₀ = 0 ∧
      ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v ∧ deg (TSet L) v ≤ 5 := by
  let W := (TSet L).biUnion id
  have hW : W.card = 11 := hsupp
  have hcomp : ((univ : Block) \ W).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
  obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hcomp
  have hv₀_not : v₀ ∉ W := by
    have : v₀ ∈ (univ : Block) \ W := hv₀ ▸ mem_singleton_self v₀
    exact (mem_sdiff.mp this).2
  refine ⟨v₀, ?_, ?_⟩
  · apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨haT, hv₀a⟩ := mem_filter.mp ha
    exact hv₀_not (mem_biUnion.mpr ⟨a, haT, hv₀a⟩)
  · intro v hne
    have hvW : v ∈ W := by
      by_contra hnot
      have hmem : v ∈ (univ : Block) \ W := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
      rw [hv₀, mem_singleton] at hmem
      exact hne hmem
    obtain ⟨a, haT, hva⟩ := mem_biUnion.mp hvW
    have hpos : 1 ≤ deg (TSet L) v := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hva⟩⟩
    have hdeg := deg_pair_add_two_triple hsize hlin hcov hmax v
    omega

private lemma pair_mem_of_not_in_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (_hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Point} (huv : u ≠ v) (hno : ∀ a ∈ TSet L, ¬ ({u, v} : Block) ⊆ a) :
    ({u, v} : Block) ∈ PSet L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have hsub : ({u, v} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩
  have he2 : e.card = 2 := by
    by_contra hne2
    have h3 : 3 ≤ e.card := by have := hsize e heL; omega
    exact hno e (mem_filter.mpr ⟨heL, h3⟩) hsub
  have heq : ({u, v} : Block) = e := eq_of_subset_of_card_le hsub (by rw [he2, card_pair huv])
  exact mem_filter.mpr ⟨heq ▸ heL, card_pair huv⟩

private lemma cone_pair_mem {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {v : Point} (hv : v ≠ v₀) :
    ({v₀, v} : Block) ∈ PSet L := by
  apply pair_mem_of_not_in_triple hsize hlin hcov hv.symm
  intro a haT hsub
  have hv₀a : v₀ ∈ a := hsub (by simp)
  have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hv₀a⟩⟩
  omega

private lemma pair_comm' (u v : Point) : ({u, v} : Block) = {v, u} := by
  ext w; simp [or_comm]

private lemma ends_of_pair {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm' u x⟩

private lemma insert_inj' {x y z : Point} (hy : y ≠ x)
    (h : ({x, y} : Block) = {x, z}) : y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ (by simp : y ∈ ({x, y} : Block))
  simpa [hy] using hm

private lemma sum_deg_triples {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3) :
    ∑ v : Point, deg (TSet L) v = 3 * (TSet L).card := by
  have h1 : ∑ v : Point, deg (TSet L) v = ∑ a ∈ TSet L, a.card := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1]
  calc ∑ a ∈ TSet L, a.card = ∑ _a ∈ TSet L, 3 :=
        sum_congr rfl fun a ha => triple_card_eq3 hmax ha
    _ = 3 * (TSet L).card := by simp [mul_comm]

private lemma sum_deg_pairs {E : Space} (h2 : ∀ e ∈ E, e.card = 2) :
    ∑ v : Point, deg E v = 2 * E.card := by
  have h1 : ∑ v : Point, deg E v = ∑ e ∈ E, e.card := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1]
  calc ∑ e ∈ E, e.card = ∑ _e ∈ E, 2 := sum_congr rfl fun e he => h2 e he
    _ = 2 * E.card := by simp [mul_comm]

private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  let KU := K.filter fun a => 2 ≤ (a ∩ U).card
  have hpw : (KU : Set Block).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card
      (subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left))
    have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsub : KU.biUnion (fun a => (a ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
    exact mem_powersetCard.mpr ⟨h1.trans inter_subset_right, h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpw, card_powersetCard] at hcard
  have hsum : ∑ a ∈ K, (a ∩ U).card.choose 2 = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card := by
    calc ∑ a ∈ K, (a ∩ U).card.choose 2
        = ∑ a ∈ K, if 2 ≤ (a ∩ U).card then (a ∩ U).card.choose 2 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rfl
          · have : (a ∩ U).card < 2 := by omega
            interval_cases (a ∩ U).card <;> decide
      _ = ∑ a ∈ KU, (a ∩ U).card.choose 2 := (sum_filter _ _).symm
      _ = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card :=
          sum_congr rfl fun a _ => (card_powersetCard 2 _).symm
  rw [hsum]; exact hcard


private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega


private structure Compatible {k : ℕ} (L : Space) (c : ↑(TSet L) → Fin k) (N : Fin k → Space) : Prop where
  pairs : ∀ i, N i ⊆ PSet L
  matching : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoids : ∀ (A : ↑(TSet L)) e, e ∈ N (c A) → Disjoint A.1 e
  unique : ∀ i j, i ≠ j → Disjoint (N i) (N j)

private abbrev Absorbed {k : ℕ} (N : Fin k → Space) : Space := univ.biUnion N

private lemma color_of_simple_seed {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin k → Space} (hN : Compatible L c N)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    Colorable L := by
  have hfilt_card (v : Point) :
      deg (PSet L \ Absorbed N) v =
        ((L.filter (fun e => e.card = 2 ∧ v ∈ e)) \ univ.biUnion N).card := by
    apply congrArg Finset.card
    ext e; simp only [PSet, Absorbed, mem_filter, mem_sdiff]; tauto
  refine E19H2R1Analytic.color_of_match_absorb_fournier_12 L hsize k hk c N hc hN.matching hN.avoids ?_ ?_
  · intro v
    have hv : deg (PSet L \ Absorbed N) v ≤ 12 - k := hdeg v
    have heq : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    convert (show k + deg (PSet L \ Absorbed N) v ≤ 12 by omega) using 1
    rw [heq]
  · intro B hB hne
    apply hforest B _ hne
    intro v hv
    have h := (mem_filter.mp (hB hv)).2
    have h1 : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    have h2 : k + deg (PSet L \ Absorbed N) v = 12 := by
      convert h using 1; rw [h1]
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

private lemma color_of_hard_seed {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N₀ : Fin k → Space} (hN₀ : Compatible L c N₀)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N₀) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N₀) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N₀).filter fun e =>
        x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ k).card ≤ 1) :
    Colorable L := by
  let Feasible (m : ℕ) : Prop := ∃ N : Fin k → Space,
    Compatible L c N ∧ (∀ i, N₀ i ⊆ N i) ∧ (Absorbed N).card = m
  have hbound (N : Fin k → Space) (hN : Compatible L c N) : (Absorbed N).card ≤ (PSet L).card := by
    apply card_le_card; intro e he; obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.pairs i hi
  have hbest := Nat.findGreatest_spec (P := Feasible) (hbound N₀ hN₀)
    ⟨N₀, hN₀, fun _ => Subset.refl _, rfl⟩
  obtain ⟨N, hN, hN₀N, hcard⟩ := hbest
  have hmaxN (N' : Fin k → Space) (hN' : Compatible L c N') (hsub : ∀ i, N₀ i ⊆ N' i) :
      (Absorbed N').card ≤ (Absorbed N).card := by
    rw [hcard]; exact Nat.le_findGreatest (P := Feasible) (hbound N' hN') ⟨N', hN', hsub, rfl⟩
  let E := PSet L \ Absorbed N
  let E₀ := PSet L \ Absorbed N₀
  have hsubE : E ⊆ E₀ := fun e he => mem_sdiff.mpr
    ⟨(mem_sdiff.mp he).1, fun h => (mem_sdiff.mp he).2 (by
      obtain ⟨i, hi, hei⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨i, hi, hN₀N i hei⟩)⟩
  have hdegE (v : Point) : deg E v ≤ 12 - k :=
    (card_le_card (filter_subset_filter _ hsubE)).trans (hdeg v)
  have hhard (u v : Point) (huv : u ≠ v) (he : ({u, v} : Block) ∈ E)
      (hu : deg E u = 12 - k) (hv : deg E v = 12 - k) :
      2 + (deg (TSet L) u + deg (TSet L) v) ≤ k := by
    by_contra! hgt
    let TC (w : Point) := ((TSet L).attach.filter fun A => w ∈ A.1).image c
    let PC (w : Point) := (univ : Finset (Fin k)).filter fun i => ∃ a ∈ N i, w ∈ a
    have hTC (w : Point) : (TC w).card ≤ deg (TSet L) w := by
      refine card_image_le.trans (le_of_eq ?_)
      refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
    have hPC (w : Point) (hw : deg E w = 12 - k) : (PC w).card ≤ deg (PSet L) w - (12 - k) := by
      let S := (PSet L).filter fun a => w ∈ a
      have hhit (i : PC w) : ∃ a ∈ S ∩ Absorbed N, a ∈ N i.1 := by
        obtain ⟨a, ha, hwa⟩ := (mem_filter.mp i.2).2
        exact ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hN.pairs i.1 ha, hwa⟩, mem_biUnion.mpr ⟨i.1, mem_univ _, ha⟩⟩, ha⟩
      let f : PC w → ↑(S ∩ Absorbed N) := fun i => ⟨(hhit i).choose, (hhit i).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro i j h; apply Subtype.ext; by_contra hij
        have heq : (hhit i).choose = (hhit j).choose := congrArg Subtype.val h
        exact disjoint_left.mp (hN.unique i.1 j.1 hij) (hhit i).choose_spec.2 (heq ▸ (hhit j).choose_spec.2)
      have hc1 : (PC w).card ≤ (S ∩ Absorbed N).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hres : S \ Absorbed N = E.filter (fun a => w ∈ a) := by ext a; simp only [S, E, mem_sdiff, mem_filter]; tauto
      have hsp := card_sdiff_add_card_inter S (Absorbed N)
      rw [hres] at hsp; change deg E w + _ = deg (PSet L) w at hsp; omega
    let used (w : Point) := TC w ∪ PC w
    have hpu := deg_pair_add_two_triple hsize hlin hcov hmax u
    have hpv := deg_pair_add_two_triple hsize hlin hcov hmax v
    have hlu : (used u).card ≤ deg (TSet L) u + (deg (PSet L) u - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC u) (hPC u hu))
    have hlv : (used v).card ≤ deg (TSet L) v + (deg (PSet L) v - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC v) (hPC v hv))
    have hsmall : (used u ∪ used v).card < k := by
      have h1 := (card_union_le (used u) (used v)).trans (Nat.add_le_add hlu hlv)
      have hu_ge : 12 - k ≤ deg (PSet L) u := hu ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      have hv_ge : 12 - k ≤ deg (PSet L) v := hv ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (s := used u ∪ used v) (t := (univ : Finset (Fin k))) (by simpa using hsmall)
    have hlu' : i ∉ used u := fun h => hi (mem_union_left _ h)
    have hlv' : i ∉ used v := fun h => hi (mem_union_right _ h)
    let N' := Function.update N i (insert {u, v} (N i))
    have hNN' (j : Fin k) : N j ⊆ N' j := by
      by_cases h : j = i
      · subst j; intro a ha; simp [N', ha]
      · simp [N', Function.update_of_ne h]
    have hdisj_i (a : Block) (ha : a ∈ N i) : Disjoint {u, v} a := by
      rw [disjoint_left]; intro w hw hwa
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hlu' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
      · exact hlv' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
    have hN' : Compatible L c N' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a ha; by_cases h : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N']] at ha
          rcases mem_insert.mp ha with rfl | ha
          · exact (mem_sdiff.mp he).1
          · exact hN.pairs i ha
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha; exact hN.pairs j ha
      · intro j a ha b hb hab; by_cases h : j = i
        · subst j
          have heq : N' i = insert {u, v} (N i) := by simp [N']
          rw [heq] at ha hb
          rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj_i b hb
          · exact (hdisj_i a ha).symm
          · exact hN.matching i a ha b hb hab
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha hb; exact hN.matching j a ha b hb hab
      · intro A a ha; by_cases h : c A = i
        · rw [show N' (c A) = insert {u, v} (N (c A)) by simp [N', h]] at ha
          rcases mem_insert.mp ha with rfl | ha
          · rw [disjoint_left]; intro w hw hwp; simp only [mem_insert, mem_singleton] at hwp
            rcases hwp with rfl | rfl
            · exact hlu' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
            · exact hlv' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
          · exact hN.avoids A a ha
        · rw [show N' (c A) = N (c A) by simp [N', Function.update_of_ne h]] at ha; exact hN.avoids A a ha
      · intro j l hjl
        have fresh (t : Fin k) : ({u, v} : Block) ∉ N t := fun ht =>
          (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨t, mem_univ _, ht⟩)
        by_cases hj : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N'],
            show N' l = N l by simp [N', Function.update_of_ne hjl.symm], disjoint_insert_left]
          exact ⟨fresh l, hN.unique i l hjl⟩
        · by_cases hl : l = i
          · subst l; rw [show N' j = N j by simp [N', Function.update_of_ne hj],
              show N' i = insert {u, v} (N i) by simp [N'], disjoint_insert_right]
            exact ⟨fresh j, hN.unique j i hjl⟩
          · simpa [N', Function.update_of_ne hj, Function.update_of_ne hl] using hN.unique j l hjl
    have hlt : Absorbed N ⊂ Absorbed N' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => by obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he; exact mem_biUnion.mpr ⟨j, hj, hNN' j hej⟩,
        fun heq => (mem_sdiff.mp he).2 (heq ▸ mem_biUnion.mpr ⟨i, mem_univ _, by simp [N']⟩)⟩
    exact (not_lt_of_ge (hmaxN N' hN' fun j => (hN₀N j).trans (hNN' j))) (card_lt_card hlt)
  refine color_of_simple_seed hsize hk hc hN hdegE ?_
  intro B hB hne
  have hB₀ : B ⊆ univ.filter (fun v => deg E₀ v = 12 - k) := by
    intro v hv
    have hvE : deg E v = 12 - k := (mem_filter.mp (hB hv)).2
    have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) hsubE)
    have hge : deg E₀ v ≤ 12 - k := hdeg v
    exact mem_filter.mpr ⟨mem_univ _, by change deg E v ≤ deg E₀ v at hle; omega⟩
  obtain ⟨x, hx, hxf⟩ := hforest B hB₀ hne
  refine ⟨x, hx, (card_le_card ?_).trans hxf⟩
  intro e he
  obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
  have hu : deg E u = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  have hv : deg E v = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  refine mem_filter.mpr ⟨hsubE heE, hxe, heB, ?_⟩
  rw [sum_insert (by simp [huv]), sum_singleton]
  exact hhard u v huv heE hu hv

private lemma forest_of_card_le_two {E : Space} {B : Block} (hB2 : B.card ≤ 2) (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  refine (card_le_card (t := {B}) ?_).trans (by simp)
  intro e he
  obtain ⟨heE, _, heB⟩ := mem_filter.mp he
  exact mem_singleton.mpr (eq_of_subset_of_card_le heB (hB2.trans_eq (h2 e heE).symm))

private lemma forest_of_star_cover {E : Space} {B : Block} (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) {u : Point} (hstar : ∀ e ∈ E, e ⊆ B → u ∈ e) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  by_cases h1 : B.card ≤ 1
  · exact forest_of_card_le_two (by omega) hne h2
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B.erase u).card by
      by_cases hu : u ∈ B
      · rw [card_erase_of_mem hu]; omega
      · rw [erase_eq_of_notMem hu]; omega)
    obtain ⟨hxu, hxB⟩ := mem_erase.mp hx
    refine ⟨x, hxB, (card_le_card (t := {({u, x} : Block)}) ?_).trans (by simp)⟩
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    have hue := hstar e heE heB
    have hsub : ({u, x} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hxe⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [h2 e heE, card_pair hxu.symm])).symm



private abbrev V11 (v₀ : Point) : Block := univ.erase v₀

/- Part 3A: (r₁, r₂) bounds, SCol6_inter_le_four, and pick_star_k6 for paired-6 m = 10, 11 -/

private lemma r_bounds_m10_11 {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ w ∈ V11 v₀, 1 ≤ deg (TSet L) w)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    R₁.card ≤ 3 ∧
    (R₁.card = 3 → R₂.card ≤ 1) ∧
    (R₁.card = 2 → R₂.card ≤ 4 ∧ ((TSet L).card = 11 → R₂.card ≤ 2)) ∧
    (R₁.card = 1 → R₂.card ≤ 5 ∧ ((TSet L).card = 11 → R₂.card ≤ 4)) ∧
    (R₁.card = 0 → R₂.card ≤ 7 ∧ ((TSet L).card = 11 → R₂.card ≤ 6)) := by
  intro R₁ R₂
  let T := TSet L
  let W := V11 v₀
  let U := W \ (R₁ ∪ R₂)
  have hW11 : W.card = 11 := by change (V11 v₀).card = 11; rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hR12_sub : R₁ ∪ R₂ ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have hUcard : U.card + R₁.card + R₂.card = 11 := by
    rw [card_sdiff_of_subset hR12_sub, card_union_of_disjoint hR12_disj, hW11]
    have := card_le_card hR12_sub; rw [card_union_of_disjoint hR12_disj] at this; omega
  -- Sum of deg T v over W = 3 * T.card!
  have hsumW : ∑ v ∈ W, deg T v = 3 * T.card := by
    have hsum_all := sum_deg_triples hmax (L := L)
    have hd0 : deg T v₀ = 0 := by
      rw [deg, card_eq_zero, filter_eq_empty_iff]; intro t ht hmem
      have := hv₀ t (mem_filter.mp ht).1 hmem; have := triple_card_eq3 hmax ht; omega
    have hsplit : ∑ v ∈ univ, deg T v = deg T v₀ + ∑ v ∈ W, deg T v :=
      (add_sum_erase univ (fun v => deg T v) (mem_univ v₀)).symm
    change ∑ v ∈ univ, deg T v = 3 * T.card at hsum_all
    omega
  -- Sum of deg T v over U = 3 * T.card - R₁.card - 2 * R₂.card!
  have hsumU : ∑ v ∈ U, deg T v + R₁.card + 2 * R₂.card = 3 * T.card := by
    have hWpart : W = U ∪ (R₁ ∪ R₂) := (sdiff_union_of_subset hR12_sub).symm
    have hdisjU : Disjoint U (R₁ ∪ R₂) := disjoint_sdiff_self_left
    have h1 : ∑ v ∈ R₁, deg T v = R₁.card := by
      rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ R₂, deg T v = 2 * R₂.card := by
      rw [sum_congr rfl (fun v hv => (mem_filter.mp hv).2), sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ v ∈ W, deg T v = (∑ v ∈ U, deg T v) + ((∑ v ∈ R₁, deg T v) + (∑ v ∈ R₂, deg T v)) := by
      conv_lhs => rw [hWpart]
      rw [sum_union hdisjU, sum_union hR12_disj]
    omega
  -- Double count ∑_{v ∈ U} deg T v = ∑_{t ∈ T} (t ∩ U).card!
  have hdouble : ∑ v ∈ U, deg T v = ∑ t ∈ T, (t ∩ U).card := by
    simp_rw [deg, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter]
    have heq : U.filter (fun v => v ∈ t) = t ∩ U := by ext v; simp only [mem_filter, mem_inter, and_comm]
    rw [heq]
  -- Pair bound from sum_choose_two_triples_le!
  have hlinT : Linear T := fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hpair := sum_choose_two_triples_le hlinT U
  -- Ineq 1: for every k ≤ 3, 2 * k ≤ 2 + k * (k - 1)!
  have hineq1 : 2 * (∑ t ∈ T, (t ∩ U).card) ≤ 2 * T.card + U.card * (U.card - 1) := by
    have hpt : ∀ t ∈ T, 2 * (t ∩ U).card ≤ 2 + (t ∩ U).card * ((t ∩ U).card - 1) := by
      intro t ht
      have hle3 : (t ∩ U).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (triple_card_eq3 hmax ht))
      interval_cases (t ∩ U).card <;> decide
    calc 2 * (∑ t ∈ T, (t ∩ U).card)
        = ∑ t ∈ T, 2 * (t ∩ U).card := by rw [mul_sum]
      _ ≤ ∑ t ∈ T, (2 + (t ∩ U).card * ((t ∩ U).card - 1)) := sum_le_sum hpt
      _ = (∑ _t ∈ T, 2) + ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) := sum_add_distrib
      _ = 2 * T.card + ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * T.card + U.card * (U.card - 1) := by
          have : ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) = 2 * ∑ t ∈ T, (t ∩ U).card.choose 2 := by
            rw [mul_sum]; refine sum_congr rfl fun t _ => (Nat.choose_two_right _).symm ▸ by
              have hdiv : 2 ∣ (t ∩ U).card * ((t ∩ U).card - 1) := Nat.even_mul_pred_self _ |>.two_dvd
              exact (Nat.mul_div_cancel' hdiv).symm
          have : U.card * (U.card - 1) = 2 * U.card.choose 2 := by
            rw [Nat.choose_two_right]; exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd).symm
          omega
  -- Ineq 2: for every k ≤ 3, 4 * k ≤ 6 + k * (k - 1)!
  have hineq2 : 4 * (∑ t ∈ T, (t ∩ U).card) ≤ 6 * T.card + U.card * (U.card - 1) := by
    have hpt : ∀ t ∈ T, 4 * (t ∩ U).card ≤ 6 + (t ∩ U).card * ((t ∩ U).card - 1) := by
      intro t ht
      have hle3 : (t ∩ U).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (triple_card_eq3 hmax ht))
      interval_cases (t ∩ U).card <;> decide
    calc 4 * (∑ t ∈ T, (t ∩ U).card)
        = ∑ t ∈ T, 4 * (t ∩ U).card := by rw [mul_sum]
      _ ≤ ∑ t ∈ T, (6 + (t ∩ U).card * ((t ∩ U).card - 1)) := sum_le_sum hpt
      _ = (∑ _t ∈ T, 6) + ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) := sum_add_distrib
      _ = 6 * T.card + ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 6 * T.card + U.card * (U.card - 1) := by
          have : ∑ t ∈ T, (t ∩ U).card * ((t ∩ U).card - 1) = 2 * ∑ t ∈ T, (t ∩ U).card.choose 2 := by
            rw [mul_sum]; refine sum_congr rfl fun t _ => (Nat.choose_two_right _).symm ▸ by
              have hdiv : 2 ∣ (t ∩ U).card * ((t ∩ U).card - 1) := Nat.even_mul_pred_self _ |>.two_dvd
              exact (Nat.mul_div_cancel' hdiv).symm
          have : U.card * (U.card - 1) = 2 * U.card.choose 2 := by
            rw [Nat.choose_two_right]; exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd).symm
          omega
  rw [← hdouble] at hineq1 hineq2
  have hI1 : 4 * T.card ≤ 2 * R₁.card + 4 * R₂.card + U.card * (U.card - 1) := by omega
  have hI2 : 6 * T.card ≤ 4 * R₁.card + 8 * R₂.card + U.card * (U.card - 1) := by omega
  -- Every v ∈ U has deg T v ≥ 3 (from hsupp11)!
  have h3U : 3 * U.card ≤ ∑ v ∈ U, deg T v := by
    calc 3 * U.card = ∑ _v ∈ U, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ U, deg T v := sum_le_sum fun v hv => by
          have hvW : v ∈ W := (mem_sdiff.mp hv).1
          have hvn : v ∉ R₁ ∪ R₂ := (mem_sdiff.mp hv).2
          have h1 : 1 ≤ deg T v := hsupp11 v hvW
          have hne1 : deg T v ≠ 1 := fun h => hvn (mem_union_left _ (mem_filter.mpr ⟨hvW, h⟩))
          have hne2 : deg T v ≠ 2 := fun h => hvn (mem_union_right _ (mem_filter.mpr ⟨hvW, h⟩))
          omega
  have hdeg_le5 : ∀ v ∈ W, deg T v ≤ 5 := by
    intro v hv
    let F := T.filter fun t => v ∈ t
    have hpd : Set.PairwiseDisjoint (↑F : Set Block) (fun t => t.erase v) := by
      intro t₁ ht₁ t₂ ht₂ hne
      have h1 := mem_filter.mp (Finset.mem_coe.mp ht₁)
      have h2 := mem_filter.mp (Finset.mem_coe.mp ht₂)
      exact disjoint_left.mpr fun x hx1 hx2 => by
        have hxv : x ≠ v := (mem_erase.mp hx1).1
        have h2pt : ({x, v} : Block) ⊆ t₁ ∩ t₂ := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
          · exact mem_inter.mpr ⟨h1.2, h2.2⟩
        have hle := hlinT t₁ h1.1 t₂ h2.1 hne
        have h2le : 2 ≤ (t₁ ∩ t₂).card := (card_pair hxv).symm ▸ card_le_card h2pt
        omega
    have hsub : F.biUnion (fun t => t.erase v) ⊆ W.erase v := by
      refine biUnion_subset.mpr fun t ht => fun x hx => ?_
      have h1 := mem_filter.mp ht
      have hxne : x ≠ v := (mem_erase.mp hx).1
      have hxt : x ∈ t := (mem_erase.mp hx).2
      have hxv0 : x ≠ v₀ := fun h => by
        have := hv₀ t (mem_filter.mp h1.1).1 (h ▸ hxt); have := triple_card_eq3 hmax h1.1; omega
      exact mem_erase.mpr ⟨hxne, mem_erase.mpr ⟨hxv0, mem_univ x⟩⟩
    have hcard := card_le_card hsub
    rw [card_biUnion hpd, card_erase_of_mem hv, hW11] at hcard
    have hsum2 : ∑ t ∈ F, (t.erase v).card = 2 * deg T v := by
      rw [sum_congr rfl (fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, triple_card_eq3 hmax (mem_filter.mp ht).1]),
          sum_const, smul_eq_mul, mul_comm]
    omega
  have h5U : ∑ v ∈ U, deg T v ≤ 5 * U.card := by
    calc ∑ v ∈ U, deg T v ≤ ∑ _v ∈ U, 5 := sum_le_sum fun v hv => hdeg_le5 v (mem_sdiff.mp hv).1
      _ = 5 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Check all arithmetic bounds using U.card ∈ {0..11}!
  have hU_le11 : U.card ≤ 11 := by omega
  change 10 ≤ T.card at hm10; change T.card ≤ 11 at hm11
  have hm_cases : T.card = 10 ∨ T.card = 11 := by omega
  rcases hm_cases with hm | hm <;> interval_cases hu : U.card <;>
    (rw [hm] at hsumU hI1 hI2
     refine ⟨by omega, fun _ => by omega, fun _ => ⟨by omega, fun h11 => by change T.card = 11 at h11; omega⟩,
             fun _ => ⟨by omega, fun h11 => by change T.card = 11 at h11; omega⟩,
             fun _ => ⟨by omega, fun h11 => by change T.card = 11 at h11; omega⟩⟩)

private def SCol6 {L : Space} (c : ↑(TSet L) → Fin 6) (γ : Fin 6) : Block :=
  ((TSet L).attach.filter fun A => c A = γ).biUnion fun A => A.1

private lemma mem_SCol6 {L : Space} {c : ↑(TSet L) → Fin 6} {γ : Fin 6} {v : Point} :
    v ∈ SCol6 c γ ↔ ∃ A : ↑(TSet L), c A = γ ∧ v ∈ A.1 := by
  simp only [SCol6, mem_biUnion, mem_filter, mem_attach, true_and]

private lemma SCol6_card {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (γ : Fin 6) :
    (SCol6 c γ).card = 3 * ((TSet L).attach.filter fun A => c A = γ).card := by
  rw [SCol6, card_biUnion]
  · rw [sum_congr rfl (fun A _ => triple_card_eq3 hmax A.2), sum_const, smul_eq_mul, mul_comm]
  · intro A hA B hB hne
    exact disjoint_left.mpr fun x hxA hxB =>
      hc A B hne ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩ ((mem_filter.mp (Finset.mem_coe.mp hA)).2.trans (mem_filter.mp (Finset.mem_coe.mp hB)).2.symm)

private lemma SCol6_sub_V11 {L : Space} {v₀ : Point} (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    {c : ↑(TSet L) → Fin 6} (γ : Fin 6) : SCol6 c γ ⊆ V11 v₀ := by
  intro v hv
  obtain ⟨A, _, hvA⟩ := mem_SCol6.mp hv
  refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
  have := hv₀ A.1 (mem_filter.mp A.2).1 (h ▸ hvA); have := triple_card_eq3 hmax A.2; omega

private lemma SCol6_inter_le_four {L : Space} (hlin : Linear L)
    {c : ↑(TSet L) → Fin 6} (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2)
    {γ₁ γ₂ : Fin 6} (hne : γ₁ ≠ γ₂) :
    (SCol6 c γ₁ ∩ SCol6 c γ₂).card ≤ 4 := by
  let C₁ := (TSet L).attach.filter fun A => c A = γ₁
  let C₂ := (TSet L).attach.filter fun A => c A = γ₂
  have hsub : SCol6 c γ₁ ∩ SCol6 c γ₂ ⊆ (C₁ ×ˢ C₂).biUnion fun p => p.1.1 ∩ p.2.1 := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := mem_SCol6.mp (mem_inter.mp hv).1
    obtain ⟨B, hB, hvB⟩ := mem_SCol6.mp (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hA⟩, mem_filter.mpr ⟨mem_attach _ _, hB⟩⟩,
      mem_inter.mpr ⟨hvA, hvB⟩⟩
  calc (SCol6 c γ₁ ∩ SCol6 c γ₂).card
      ≤ ((C₁ ×ˢ C₂).biUnion fun p => p.1.1 ∩ p.2.1).card := card_le_card hsub
    _ ≤ ∑ p ∈ C₁ ×ˢ C₂, (p.1.1 ∩ p.2.1).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C₁ ×ˢ C₂, 1 := sum_le_sum fun p hp => by
        have h1 : c p.1 = γ₁ := (mem_filter.mp (mem_product.mp hp).1).2
        have h2 : c p.2 = γ₂ := (mem_filter.mp (mem_product.mp hp).2).2
        have hpne : p.1.1 ≠ p.2.1 := fun h => hne (h1.symm.trans ((congrArg c (Subtype.ext h)).trans h2))
        exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hpne
    _ = C₁.card * C₂.card := by rw [sum_const, smul_eq_mul, mul_one, card_product]
    _ ≤ 2 * 2 := Nat.mul_le_mul (hpair γ₁) (hpair γ₂)

private lemma count_SCol6_eq_deg {L : Space}
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (v : Point) :
    (univ.filter fun γ : Fin 6 => v ∈ SCol6 c γ).card = deg (TSet L) v := by
  refine card_bij (fun γ hγ => (mem_SCol6.mp (mem_filter.mp hγ).2).choose.1) ?_ ?_ ?_
  · intro γ hγ
    have hsp := (mem_SCol6.mp (mem_filter.mp hγ).2).choose_spec
    exact mem_filter.mpr ⟨(mem_SCol6.mp (mem_filter.mp hγ).2).choose.2, hsp.2⟩
  · intro γ₁ h1 γ₂ h2 heq
    have hsp1 := (mem_SCol6.mp (mem_filter.mp h1).2).choose_spec
    have hsp2 := (mem_SCol6.mp (mem_filter.mp h2).2).choose_spec
    have hsub : (mem_SCol6.mp (mem_filter.mp h1).2).choose = (mem_SCol6.mp (mem_filter.mp h2).2).choose := Subtype.ext heq
    exact hsp1.1.symm.trans ((congrArg c hsub).trans hsp2.1)
  · intro t ht
    have htT : t ∈ TSet L := (mem_filter.mp ht).1
    have hvt : v ∈ t := (mem_filter.mp ht).2
    let A : ↑(TSet L) := ⟨t, htT⟩
    have hmem : c A ∈ univ.filter (fun γ : Fin 6 => v ∈ SCol6 c γ) :=
      mem_filter.mpr ⟨mem_univ _, mem_SCol6.mpr ⟨A, rfl, hvt⟩⟩
    refine ⟨c A, hmem, ?_⟩
    set B := (mem_SCol6.mp (mem_filter.mp hmem).2).choose
    have hsp := (mem_SCol6.mp (mem_filter.mp hmem).2).choose_spec
    by_contra hne
    exact hc B A (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hsp.2, hvt⟩⟩ hsp.1

private lemma sum_SCol6_card {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∑ γ : Fin 6, (SCol6 c γ).card = 3 * (TSet L).card := by
  have h1 : ∀ γ : Fin 6, (SCol6 c γ).card = 3 * ((TSet L).attach.filter fun A => c A = γ).card := SCol6_card hmax hc
  rw [sum_congr rfl (fun γ _ => h1 γ), ← mul_sum]
  congr 1
  rw [← card_biUnion (fun γ₁ _ γ₂ _ hne => disjoint_left.mpr fun A h1 h2 =>
    hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  have hunion : (univ : Finset (Fin 6)).biUnion (fun γ => (TSet L).attach.filter fun A => c A = γ) = (TSet L).attach := by
    ext A; simp
  rw [hunion, card_attach]

private lemma pick_star_k6 {L : Space} {v₀ : Point}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ w ∈ V11 v₀, 1 ≤ deg (TSet L) w)
    (hm10 : 10 ≤ (TSet L).card) (hm11 : (TSet L).card ≤ 11)
    {c : ↑(TSet L) → Fin 6} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hpair : ∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2) :
    let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
    let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
    ∃ w : Fin 6 → Point,
      Function.Injective w ∧
      (∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ) ∧
      R₁ ⊆ univ.image w ∧
      (∀ u ∈ R₂ \ univ.image w, ∀ γ : Fin 6, u ∉ SCol6 c γ → w γ ∈ R₁ ∪ R₂) ∧
      ((R₁ ∪ R₂).card ≤ 5 → R₂ ⊆ univ.image w) ∧
      ((R₁ ∪ R₂).card = 6 → (R₂ \ univ.image w).card ≤ 1) ∧
      (R₂ \ univ.image w).card ≤ 2 := by
  intro R₁ R₂
  have hrb := r_bounds_m10_11 hlin hmax hv₀ hsupp11 hm10 hm11
  have hR1_le3 : R₁.card ≤ 3 := hrb.1
  have hR12_le7 : (R₁ ∪ R₂).card ≤ 7 := by
    have hdisj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [card_union_of_disjoint hdisj]
    have hr1 : R₁.card = 0 ∨ R₁.card = 1 ∨ R₁.card = 2 ∨ R₁.card = 3 := by omega
    rcases hr1 with h|h|h|h
    · have h2 : R₂.card ≤ 7 := (hrb.2.2.2.2 h).1; omega
    · have h2 : R₂.card ≤ 5 := (hrb.2.2.2.1 h).1; omega
    · have h2 : R₂.card ≤ 4 := (hrb.2.2.1 h).1; omega
    · have h2 : R₂.card ≤ 1 := hrb.2.1 h; omega
  have hW11 : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hSc_le6 : ∀ γ : Fin 6, (SCol6 c γ).card ≤ 6 := fun γ => by
    rw [SCol6_card hmax hc γ]; have := hpair γ; omega
  -- Existence of AT LEAST ONE valid injective w : Fin 6 → Point!
  -- Because sum (SCol6 c γ).card = 3*m ≤ 33 < 36, there is a color γ0 with (SCol6 c γ0).card ≤ 3, so |V11 \ S_γ0| ≥ 8!
  have hex_small : ∃ γ₀ : Fin 6, (SCol6 c γ₀).card ≤ 3 := by
    by_contra h; push Not at h
    have hge : ∀ γ : Fin 6, 6 ≤ (SCol6 c γ).card := fun γ => by
      have h1 := SCol6_card hmax hc γ; have h2 := h γ; omega
    have h36 : 36 ≤ ∑ γ : Fin 6, (SCol6 c γ).card := by
      calc 36 = ∑ _γ : Fin 6, 6 := by decide
        _ ≤ ∑ γ : Fin 6, (SCol6 c γ).card := sum_le_sum fun γ _ => hge γ
    rw [sum_SCol6_card hmax hc] at h36; omega
  have hex_valid : ∃ w : Fin 6 → Point, Function.Injective w ∧ ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ := by
    obtain ⟨γ₀, hγ₀⟩ := hex_small
    -- Inductively pick distinct vertices for any subset S ⊆ univ.erase γ₀ (each has ≥ 5 choices, |S| ≤ 5!), then pick γ₀ (≥ 8 choices)!
    have hstep : ∀ S : Finset (Fin 6), S ⊆ univ.erase γ₀ →
        ∃ f : Fin 6 → Point, Set.InjOn f ↑S ∧ ∀ γ ∈ S, f γ ∈ V11 v₀ \ SCol6 c γ := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; exact ⟨fun _ => v₀, by simp, fun _ h => by simp at h⟩
      | @insert a S ha ih =>
        intro hsub
        obtain ⟨f, hinj, hmem⟩ := ih ((subset_insert a S).trans hsub)
        have hScard : S.card ≤ 4 := by
          have h1 : (insert a S).card ≤ (univ.erase γ₀).card := card_le_card hsub
          rw [card_insert_of_notMem ha, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1; omega
        have havail : 5 ≤ (V11 v₀ \ SCol6 c a).card := by
          rw [card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ a), hW11]; have := hSc_le6 a; omega
        have hpos : 0 < ((V11 v₀ \ SCol6 c a) \ S.image f).card := by
          have h1 := card_sdiff_add_card_inter (V11 v₀ \ SCol6 c a) (S.image f)
          have h2 : ((V11 v₀ \ SCol6 c a) ∩ S.image f).card ≤ S.card :=
            (card_le_card inter_subset_right).trans card_image_le
          omega
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        refine ⟨Function.update f a x, ?_, ?_⟩
        · intro u hu v hv heq
          have hu' := Finset.mem_coe.mp hu; have hv' := Finset.mem_coe.mp hv
          rw [mem_insert] at hu' hv'
          rcases hu' with hu_eq | huS <;> rcases hv' with hv_eq | hvS
          · exact hu_eq.trans hv_eq.symm
          · subst hu_eq; have hvne : v ≠ u := fun h => ha (h ▸ hvS)
            rw [Function.update_self, Function.update_of_ne hvne] at heq
            exact absurd (heq ▸ mem_image_of_mem f hvS) (mem_sdiff.mp hx).2
          · subst hv_eq; have hune : u ≠ v := fun h => ha (h ▸ huS)
            rw [Function.update_self, Function.update_of_ne hune] at heq
            exact absurd (heq.symm ▸ mem_image_of_mem f huS) (mem_sdiff.mp hx).2
          · have hune : u ≠ a := fun h => ha (h ▸ huS)
            have hvne : v ≠ a := fun h => ha (h ▸ hvS)
            rw [Function.update_of_ne hune, Function.update_of_ne hvne] at heq
            exact hinj huS hvS heq
        · intro γ hγ; rw [mem_insert] at hγ
          rcases hγ with hγ_eq | hγS
          · subst hγ_eq; rw [Function.update_self]; exact (mem_sdiff.mp hx).1
          · have hγne : γ ≠ a := fun h => ha (h ▸ hγS)
            rw [Function.update_of_ne hγne]; exact hmem γ hγS
    obtain ⟨f, hinj, hmem⟩ := hstep (univ.erase γ₀) Subset.rfl
    have hav0 : 8 ≤ (V11 v₀ \ SCol6 c γ₀).card := by
      rw [card_sdiff_of_subset (SCol6_sub_V11 hmax hv₀ γ₀), hW11]; omega
    have hpos0 : 0 < ((V11 v₀ \ SCol6 c γ₀) \ (univ.erase γ₀).image f).card := by
      have h1 := card_sdiff_add_card_inter (V11 v₀ \ SCol6 c γ₀) ((univ.erase γ₀).image f)
      have h2 : ((V11 v₀ \ SCol6 c γ₀) ∩ (univ.erase γ₀).image f).card ≤ (univ.erase γ₀).card :=
        (card_le_card inter_subset_right).trans card_image_le
      have h3 : (univ.erase γ₀).card = 5 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨x₀, hx₀⟩ := card_pos.mp hpos0
    refine ⟨Function.update f γ₀ x₀, ?_, ?_⟩
    · intro u v heq
      by_cases hu : u = γ₀ <;> by_cases hv : v = γ₀
      · exact hu.trans hv.symm
      · subst hu; simp only [Function.update_self, Function.update_of_ne hv] at heq
        exact absurd (heq ▸ mem_image_of_mem f (mem_erase.mpr ⟨hv, mem_univ _⟩)) (mem_sdiff.mp hx₀).2
      · subst hv; simp only [Function.update_self, Function.update_of_ne hu] at heq
        exact absurd (heq.symm ▸ mem_image_of_mem f (mem_erase.mpr ⟨hu, mem_univ _⟩)) (mem_sdiff.mp hx₀).2
      · simp only [Function.update_of_ne hu, Function.update_of_ne hv] at heq
        exact hinj (mem_erase.mpr ⟨hu, mem_univ _⟩) (mem_erase.mpr ⟨hv, mem_univ _⟩) heq
    · intro γ
      by_cases hγ : γ = γ₀
      · subst hγ; simp only [Function.update_self]; exact (mem_sdiff.mp hx₀).1
      · simp only [Function.update_of_ne hγ]; exact hmem γ (mem_erase.mpr ⟨hγ, mem_univ _⟩)
  -- Maximize score(w) = 16 * |R₁ ∩ im w| + |R₂ ∩ im w| over all valid w!
  let ValidW (w : Fin 6 → Point) : Prop := Function.Injective w ∧ ∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ
  let score (w : Fin 6 → Point) : ℕ :=
    16 * (R₁.filter fun v => v ∈ univ.image w).card + (R₂.filter fun v => v ∈ univ.image w).card
  let Svalid : Finset (Fin 6 → Point) := univ.filter ValidW
  have hneS : Svalid.Nonempty := by
    obtain ⟨w0, hw0⟩ := hex_valid; exact ⟨w0, mem_filter.mpr ⟨mem_univ _, hw0⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ := exists_max_image Svalid score hneS
  obtain ⟨hw_inj, hw_av⟩ := (mem_filter.mp hw_mem).2
  have hscore_le : ∀ w', ValidW w' → score w' ≤ score w := fun w' hw' =>
    hw_max w' (mem_filter.mpr ⟨mem_univ _, hw'⟩)
  -- Helper: single-coordinate replacement w' = update w γ u (when u ∉ im w and u ∈ V11 \ S_γ)!
  have hupd_valid : ∀ (γ : Fin 6) (u : Point), u ∉ univ.image w → u ∈ V11 v₀ \ SCol6 c γ →
      ValidW (Function.update w γ u) := by
    intro γ u hun huav
    refine ⟨?_, ?_⟩
    · intro a b heq
      by_cases ha : a = γ <;> by_cases hb : b = γ
      · exact ha.trans hb.symm
      · subst ha; simp only [Function.update_self, Function.update_of_ne hb] at heq
        exact absurd (heq ▸ mem_image_of_mem w (mem_univ b)) hun
      · subst hb; simp only [Function.update_self, Function.update_of_ne ha] at heq
        exact absurd (heq.symm ▸ mem_image_of_mem w (mem_univ a)) hun
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at heq
        exact hw_inj heq
    · intro a; by_cases ha : a = γ
      · subst ha; simp only [Function.update_self]; exact huav
      · simp only [Function.update_of_ne ha]; exact hw_av a
  have hupd_im : ∀ (γ : Fin 6) (u : Point),
      univ.image (Function.update w γ u) = insert u ((univ.image w).erase (w γ)) := by
    intro γ u; ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨a, rfl⟩; by_cases ha : a = γ
      · subst ha; left; exact Function.update_self a u w
      · right; exact ⟨by rw [Function.update_of_ne ha]; exact fun h => ha (hw_inj h), a, (Function.update_of_ne ha u w).symm⟩
    · rintro (hx | ⟨hne, a, ha_eq⟩)
      · rw [hx]; exact ⟨γ, Function.update_self γ u w⟩
      · subst ha_eq; have ha : a ≠ γ := fun h => hne (h ▸ rfl)
        exact ⟨a, Function.update_of_ne ha u w⟩
  have hR12_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun v h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  -- 1. R₁ ⊆ univ.image w!
  have hR1_sub : R₁ ⊆ univ.image w := by
    intro u huR1; by_contra hun
    have hdu1 : deg (TSet L) u = 1 := (mem_filter.mp huR1).2
    have huV11 : u ∈ V11 v₀ := (mem_filter.mp huR1).1
    have hfree5 : (univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).card = 5 := by
      have h1 := count_SCol6_eq_deg hc u
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
      rw [card_univ, Fintype.card_fin, h1, hdu1] at h2; omega
    -- For every γ with u ∉ SCol6 c γ, w γ MUST be in R₁!
    have hallR1 : ∀ γ : Fin 6, u ∉ SCol6 c γ → w γ ∈ R₁ := by
      intro γ hγ; by_contra hwnR1
      let w' := Function.update w γ u
      have hval' := hupd_valid γ u hun (mem_sdiff.mpr ⟨huV11, hγ⟩)
      have hle := hscore_le w' hval'
      have him' := hupd_im γ u
      have hR1_inc : (R₁.filter fun v => v ∈ univ.image w').card = (R₁.filter fun v => v ∈ univ.image w).card + 1 := by
        have heq : R₁.filter (fun v => v ∈ univ.image w') = insert u (R₁.filter fun v => v ∈ univ.image w) := by
          ext v; simp only [mem_filter, mem_insert]; rw [him']; simp only [mem_insert, mem_erase]
          constructor
          · rintro ⟨hvR1, rfl | ⟨_, hv⟩⟩; exact Or.inl rfl; exact Or.inr ⟨hvR1, hv⟩
          · rintro (rfl | ⟨hvR1, hv⟩); exact ⟨huR1, Or.inl rfl⟩
            exact ⟨hvR1, Or.inr ⟨fun h => hwnR1 (h ▸ hvR1), hv⟩⟩
        rw [heq, card_insert_of_notMem (fun h => hun (mem_filter.mp h).2)]
      have hR2_dec : (R₂.filter fun v => v ∈ univ.image w).card ≤ (R₂.filter fun v => v ∈ univ.image w').card + 1 := by
        have hsub : (R₂.filter fun v => v ∈ univ.image w).erase (w γ) ⊆ R₂.filter fun v => v ∈ univ.image w' := by
          intro v hv; rw [mem_erase, mem_filter] at hv; rw [mem_filter]; refine ⟨hv.2.1, ?_⟩; rw [him', mem_insert]; exact Or.inr (mem_erase.mpr ⟨hv.1, hv.2.2⟩)
        have h1 := card_le_card hsub; have h2 := card_erase_le (s := R₂.filter fun v => v ∈ univ.image w) (a := w γ)
        by_cases hm : w γ ∈ R₂.filter fun v => v ∈ univ.image w
        · rw [card_erase_of_mem hm] at h1; omega
        · rw [erase_eq_of_notMem hm] at h1; omega
      dsimp only [score] at hle; rw [hR1_inc] at hle; omega
    have h5le : 5 ≤ R₁.card := by
      calc 5 = ((univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ).image w).card := by
            rw [card_image_of_injective _ hw_inj, hfree5]
        _ ≤ R₁.card := card_le_card fun x hx => by
            obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx; exact hallR1 γ (mem_filter.mp hγ).2
    omega
  -- 2. For every u ∈ R₂ \ im w and γ with u ∉ SCol6 c γ, w γ ∈ R₁ ∪ R₂!
  have hR2_miss : ∀ u ∈ R₂ \ univ.image w, ∀ γ : Fin 6, u ∉ SCol6 c γ → w γ ∈ R₁ ∪ R₂ := by
    intro u hu γ hγ
    have huR2 := (mem_sdiff.mp hu).1; have hun := (mem_sdiff.mp hu).2
    have huV11 := (mem_filter.mp huR2).1
    by_contra hwn
    have hwn1 : w γ ∉ R₁ := fun h => hwn (mem_union_left _ h)
    have hwn2 : w γ ∉ R₂ := fun h => hwn (mem_union_right _ h)
    let w' := Function.update w γ u
    have hle := hscore_le w' (hupd_valid γ u hun (mem_sdiff.mpr ⟨huV11, hγ⟩))
    have him' := hupd_im γ u
    have hR1_eq : (R₁.filter fun v => v ∈ univ.image w') = R₁.filter fun v => v ∈ univ.image w := by
      ext v; simp only [mem_filter]; rw [him']; simp only [mem_insert, mem_erase]
      constructor
      · rintro ⟨hv1, rfl | ⟨_, hv⟩⟩; exact absurd hv1 (disjoint_right.mp hR12_disj huR2); exact ⟨hv1, hv⟩
      · rintro ⟨hv1, hv⟩; exact ⟨hv1, Or.inr ⟨fun h => hwn1 (h ▸ hv1), hv⟩⟩
    have hR2_inc : (R₂.filter fun v => v ∈ univ.image w').card = (R₂.filter fun v => v ∈ univ.image w).card + 1 := by
      have heq : R₂.filter (fun v => v ∈ univ.image w') = insert u (R₂.filter fun v => v ∈ univ.image w) := by
        ext v; simp only [mem_filter, mem_insert]; rw [him']; simp only [mem_insert, mem_erase]
        constructor
        · rintro ⟨hv2, rfl | ⟨_, hv⟩⟩; exact Or.inl rfl; exact Or.inr ⟨hv2, hv⟩
        · rintro (rfl | ⟨hv2, hv⟩); exact ⟨huR2, Or.inl rfl⟩
          exact ⟨hv2, Or.inr ⟨fun h => hwn2 (h ▸ hv2), hv⟩⟩
      rw [heq, card_insert_of_notMem (fun h => hun (mem_filter.mp h).2)]
    dsimp only [score] at hle; rw [hR1_eq, hR2_inc] at hle; omega
  -- 3. Augmenting swap bound: if R₂ \ im w is nonempty, then |(R₁ ∪ R₂) ∩ im w| ≥ 5!
  have hcov_ge5 : (R₂ \ univ.image w).Nonempty → 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card := by
    intro ⟨u, hu⟩
    have huR2 := (mem_sdiff.mp hu).1; have hun := (mem_sdiff.mp hu).2
    have huV11 := (mem_filter.mp huR2).1; have hdu2 := (mem_filter.mp huR2).2
    let F_u := univ.filter fun γ : Fin 6 => u ∉ SCol6 c γ
    have hFu4 : F_u.card = 4 := by
      have h1 := count_SCol6_eq_deg hc u
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun γ => u ∈ SCol6 c γ)
      rw [card_univ, Fintype.card_fin, h1, hdu2] at h2
      change 2 + F_u.card = 6 at h2; omega
    have hsub4 : F_u.image w ⊆ (R₁ ∪ R₂).filter fun v => v ∈ univ.image w := by
      intro x hx; obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨hR2_miss u hu γ (mem_filter.mp hγ).2, mem_image_of_mem w (mem_univ γ)⟩
    have hge4 : 4 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card := by
      calc 4 = (F_u.image w).card := by rw [card_image_of_injective _ hw_inj, hFu4]
        _ ≤ _ := card_le_card hsub4
    by_contra hlt5
    have heq4 : ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card = 4 := by omega
    -- Then the 2 colors γ₁ ≠ γ₂ outside F_u BOTH have w γᵢ ∉ R₁ ∪ R₂, and BOTH contain u!
    have hcomp2 : (univ \ F_u).card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hFu4]
    obtain ⟨γ₁, γ₂, h12ne, hceq⟩ := card_eq_two.mp hcomp2
    have hγ₁ : γ₁ ∈ univ \ F_u := hceq ▸ by simp
    have hγ₂ : γ₂ ∈ univ \ F_u := hceq ▸ by simp
    have huS1 : u ∈ SCol6 c γ₁ := by
      have := (mem_sdiff.mp hγ₁).2; simp only [F_u, mem_filter, mem_univ, true_and, not_not] at this; exact this
    have huS2 : u ∈ SCol6 c γ₂ := by
      have := (mem_sdiff.mp hγ₂).2; simp only [F_u, mem_filter, mem_univ, true_and, not_not] at this; exact this
    -- Since F_u.image w has card 4 = |(R₁ ∪ R₂).filter (· ∈ im w)|, F_u.image w = (R₁ ∪ R₂).filter (· ∈ im w),
    -- so w γ₁ ∉ R₁ ∪ R₂ and w γ₂ ∉ R₁ ∪ R₂!
    have hFeq : F_u.image w = (R₁ ∪ R₂).filter fun v => v ∈ univ.image w :=
      eq_of_subset_of_card_le hsub4 (by rw [card_image_of_injective _ hw_inj, hFu4, heq4])
    have hw_not_R12 : ∀ γ ∈ univ \ F_u, w γ ∉ R₁ ∪ R₂ := by
      intro γ hγ hmem
      have : w γ ∈ F_u.image w := hFeq ▸ mem_filter.mpr ⟨hmem, mem_image_of_mem w (mem_univ γ)⟩
      obtain ⟨γ', hγ', heq⟩ := mem_image.mp this
      exact (mem_sdiff.mp hγ).2 (hw_inj heq ▸ hγ')
    -- Every γ ∈ F_u MUST have w γ ∈ SCol6 c γ₁ AND w γ ∈ SCol6 c γ₂ (otherwise 2-step swap strictly increases score!)
    have hall_in_S : ∀ γ ∈ F_u, ∀ δ ∈ univ \ F_u, w γ ∈ SCol6 c δ := by
      intro γ hγ δ hδ; by_contra hnot
      have hγδ : γ ≠ δ := fun h => (mem_sdiff.mp hδ).2 (h ▸ hγ)
      have hwnδ : w δ ∉ R₁ ∪ R₂ := hw_not_R12 δ hδ
      have hwnδ1 : w δ ∉ R₁ := fun h => hwnδ (mem_union_left _ h)
      have hwnδ2 : w δ ∉ R₂ := fun h => hwnδ (mem_union_right _ h)
      let w' := Function.update (Function.update w δ (w γ)) γ u
      have hw'_val : ValidW w' := by
        refine ⟨?_, ?_⟩
        · intro a b heq
          have ha_val : ∀ x, w' x = if x = γ then u else if x = δ then w γ else w x := fun x => by
            dsimp only [w']; by_cases hx1 : x = γ
            · subst hx1; simp
            · rw [Function.update_of_ne hx1]; by_cases hx2 : x = δ
              · subst hx2; simp [hx1]
              · simp [hx1, hx2]
          rw [ha_val a, ha_val b] at heq
          by_cases ha1 : a = γ <;> by_cases hb1 : b = γ
          · exact ha1.trans hb1.symm
          · rw [if_pos ha1, if_neg hb1] at heq; by_cases hb2 : b = δ
            · rw [if_pos hb2] at heq; exact absurd (heq ▸ mem_image_of_mem w (mem_univ γ)) hun
            · rw [if_neg hb2] at heq; exact absurd (heq ▸ mem_image_of_mem w (mem_univ b)) hun
          · rw [if_neg ha1, if_pos hb1] at heq; by_cases ha2 : a = δ
            · rw [if_pos ha2] at heq; exact absurd (heq.symm ▸ mem_image_of_mem w (mem_univ γ)) hun
            · rw [if_neg ha2] at heq; exact absurd (heq.symm ▸ mem_image_of_mem w (mem_univ a)) hun
          · rw [if_neg ha1, if_neg hb1] at heq
            by_cases ha2 : a = δ <;> by_cases hb2 : b = δ
            · exact ha2.trans hb2.symm
            · rw [if_pos ha2, if_neg hb2] at heq; exact absurd (hw_inj heq).symm hb1
            · rw [if_neg ha2, if_pos hb2] at heq; exact absurd (hw_inj heq) ha1
            · rw [if_neg ha2, if_neg hb2] at heq; exact hw_inj heq
        · intro a; dsimp only [w']
          by_cases ha1 : a = γ
          · subst ha1; simp only [Function.update_self]; exact mem_sdiff.mpr ⟨huV11, (mem_filter.mp hγ).2⟩
          · rw [Function.update_of_ne ha1]; by_cases ha2 : a = δ
            · subst ha2; simp only [Function.update_self]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hw_av γ)).1, hnot⟩
            · rw [Function.update_of_ne ha2]; exact hw_av a
      have him' : univ.image w' = insert u ((univ.image w).erase (w δ)) := by
        ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
        constructor
        · rintro ⟨a, rfl⟩; dsimp only [w']
          by_cases ha1 : a = γ
          · subst ha1; left; simp
          · rw [Function.update_of_ne ha1]; by_cases ha2 : a = δ
            · subst ha2; rw [Function.update_self]; right; exact ⟨fun h => hγδ (hw_inj h), γ, rfl⟩
            · rw [Function.update_of_ne ha2]; right; exact ⟨fun h => ha2 (hw_inj h), a, rfl⟩
        · rintro (hx | ⟨hne, a, ha_eq⟩)
          · rw [hx]; exact ⟨γ, by dsimp only [w']; simp⟩
          · subst ha_eq; by_cases ha1 : a = γ
            · subst ha1; exact ⟨δ, by dsimp only [w']; rw [Function.update_of_ne hγδ.symm, Function.update_self]⟩
            · have ha2 : a ≠ δ := fun h => hne (h ▸ rfl)
              exact ⟨a, by dsimp only [w']; rw [Function.update_of_ne ha1, Function.update_of_ne ha2]⟩
      have hle := hscore_le w' hw'_val
      have hR1_eq : (R₁.filter fun v => v ∈ univ.image w') = R₁.filter fun v => v ∈ univ.image w := by
        ext v; simp only [mem_filter]; rw [him']; simp only [mem_insert, mem_erase]
        constructor
        · rintro ⟨hv1, rfl | ⟨_, hv⟩⟩; exact absurd hv1 (disjoint_right.mp hR12_disj huR2); exact ⟨hv1, hv⟩
        · rintro ⟨hv1, hv⟩; exact ⟨hv1, Or.inr ⟨fun h => hwnδ1 (h ▸ hv1), hv⟩⟩
      have hR2_inc : (R₂.filter fun v => v ∈ univ.image w').card = (R₂.filter fun v => v ∈ univ.image w).card + 1 := by
        have heq : R₂.filter (fun v => v ∈ univ.image w') = insert u (R₂.filter fun v => v ∈ univ.image w) := by
          ext v; simp only [mem_filter, mem_insert]; rw [him']; simp only [mem_insert, mem_erase]
          constructor
          · rintro ⟨hv2, rfl | ⟨_, hv⟩⟩; exact Or.inl rfl; exact Or.inr ⟨hv2, hv⟩
          · rintro (rfl | ⟨hv2, hv⟩); exact ⟨huR2, Or.inl rfl⟩
            exact ⟨hv2, Or.inr ⟨fun h => hwnδ2 (h ▸ hv2), hv⟩⟩
        rw [heq, card_insert_of_notMem (fun h => hun (mem_filter.mp h).2)]
      dsimp only [score] at hle; rw [hR1_eq, hR2_inc] at hle; omega
    -- Therefore insert u (F_u.image w) ⊆ SCol6 c γ₁ ∩ SCol6 c γ₂ has card 5, contradicting SCol6_inter_le_four!
    have hsub5 : insert u (F_u.image w) ⊆ SCol6 c γ₁ ∩ SCol6 c γ₂ := by
      intro x hx; rw [mem_insert] at hx
      rcases hx with rfl | hx
      · exact mem_inter.mpr ⟨huS1, huS2⟩
      · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨hall_in_S γ hγ γ₁ hγ₁, hall_in_S γ hγ γ₂ hγ₂⟩
    have hun_Fu : u ∉ F_u.image w := fun h => by
      obtain ⟨γ, _, rfl⟩ := mem_image.mp h; exact hun (mem_image_of_mem w (mem_univ γ))
    have h5 : 5 ≤ (SCol6 c γ₁ ∩ SCol6 c γ₂).card := by
      calc 5 = (insert u (F_u.image w)).card := by rw [card_insert_of_notMem hun_Fu, card_image_of_injective _ hw_inj, hFu4]
        _ ≤ (SCol6 c γ₁ ∩ SCol6 c γ₂).card := card_le_card hsub5
    have := SCol6_inter_le_four hlin hpair h12ne; omega
  -- Put all 5 conclusions together!
  have hmiss_eq : (R₂ \ univ.image w).card + ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card = (R₁ ∪ R₂).card := by
    have heq : R₂ \ univ.image w = (R₁ ∪ R₂).filter fun v => v ∉ univ.image w := by
      ext v; simp only [mem_sdiff, mem_filter, mem_union]
      exact ⟨fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩, fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩⟩
    rw [heq, add_comm]
    exact card_filter_add_card_filter_not (s := R₁ ∪ R₂) (p := fun v => v ∈ univ.image w)
  refine ⟨w, hw_inj, hw_av, hR1_sub, hR2_miss, ?_, ?_, ?_⟩
  · intro hle5; rw [← sdiff_eq_empty_iff_subset]; by_contra hne
    have := hcov_ge5 (nonempty_iff_ne_empty.mpr hne)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); omega
  · intro heq6; by_cases hne : (R₂ \ univ.image w).Nonempty
    · have := hcov_ge5 hne; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  · by_cases hne : (R₂ \ univ.image w).Nonempty
    · have := hcov_ge5 hne; omega
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega


private lemma mem_triple_eq {t : Block} {a b c : Point} (ht : t.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) :
    t = {a, b, c} := by
  symm; apply eq_of_subset_of_card_le
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, ht]


/- Branch 3 (AG9): |T| = 11 with 10 triples on 9 points V9 (3 parallel classes C0, C1, C2 + t_rem) and 1 triple t_s = {u, a, b} -/

set_option maxHeartbeats 2400000 in
private theorem colorable_of_ag9 {L : Space} {v₀ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hsupp11 : ∀ w ∈ V11 v₀, 1 ≤ deg (TSet L) w)
    (hT11 : (TSet L).card = 11)
    {t_s : Block} (hts : t_s ∈ TSet L)
    {V9 : Block} (hV9sub : V9 ⊆ V11 v₀) (hV99 : V9.card = 9)
    (hHinV9 : ∀ t ∈ (TSet L).erase t_s, t ⊆ V9)
    {C0 C1 C2 : Space}
    (hC0 : C0 ⊆ (TSet L).erase t_s) (hC1 : C1 ⊆ (TSet L).erase t_s) (hC2 : C2 ⊆ (TSet L).erase t_s)
    (hd01 : Disjoint C0 C1) (hd02 : Disjoint C0 C2) (hd12 : Disjoint C1 C2)
    (hC03 : C0.card = 3) (hC13 : C1.card = 3) (hC23 : C2.card = 3)
    (hpd0 : ∀ a ∈ C0, ∀ b ∈ C0, a ≠ b → Disjoint a b)
    (hpd1 : ∀ a ∈ C1, ∀ b ∈ C1, a ≠ b → Disjoint a b)
    (hpd2 : ∀ a ∈ C2, ∀ b ∈ C2, a ≠ b → Disjoint a b) :
    Colorable L := by
  let T := TSet L
  have hT3 : ∀ t ∈ T, t.card = 3 := fun t ht => triple_card_eq3 hmax ht
  have hT_sub_V11 : ∀ t ∈ T, t ⊆ V11 v₀ := by
    intro t ht x hx
    refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
    have := hv₀ t (mem_filter.mp ht).1 (h ▸ hx); have := hT3 t ht; omega
  have hV11_card : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  -- Each of C0, C1, C2 covers ALL 9 points of V9!
  have hcov_Ci : ∀ C : Space, C ⊆ T.erase t_s → C.card = 3 →
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b) → C.biUnion id = V9 := by
    intro C hCT hC3 hpd
    apply eq_of_subset_of_card_le
    · exact biUnion_subset.mpr fun t ht => hHinV9 t (hCT ht)
    · change V9.card ≤ (C.biUnion fun t => t).card
      rw [card_biUnion (fun a ha b hb hab => hpd a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab)]
      have hsum : ∑ t ∈ C, t.card = 9 := by
        rw [sum_congr rfl (fun t ht => hT3 t (mem_of_mem_erase (hCT ht))), sum_const, smul_eq_mul, hC3]
      omega
  have hU0 : C0.biUnion id = V9 := hcov_Ci C0 hC0 hC03 hpd0
  have hU1 : C1.biUnion id = V9 := hcov_Ci C1 hC1 hC13 hpd1
  have hU2 : C2.biUnion id = V9 := hcov_Ci C2 hC2 hC23 hpd2
  -- Therefore every v ∈ V9 has deg T v ≥ 3!
  have hV9_deg3 : ∀ v ∈ V9, 3 ≤ deg T v := by
    intro v hv
    obtain ⟨t0, ht0, hvt0⟩ := mem_biUnion.mp (hU0.symm ▸ hv)
    obtain ⟨t1, ht1, hvt1⟩ := mem_biUnion.mp (hU1.symm ▸ hv)
    obtain ⟨t2, ht2, hvt2⟩ := mem_biUnion.mp (hU2.symm ▸ hv)
    have h01 : t0 ≠ t1 := fun h => disjoint_left.mp hd01 ht0 (h ▸ ht1)
    have h02 : t0 ≠ t2 := fun h => disjoint_left.mp hd02 ht0 (h ▸ ht2)
    have h12 : t1 ≠ t2 := fun h => disjoint_left.mp hd12 ht1 (h ▸ ht2)
    have hsub : ({t0, t1, t2} : Space) ⊆ T.filter fun t => v ∈ t := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_of_mem_erase (hC0 ht0), hvt0⟩
      · exact mem_filter.mpr ⟨mem_of_mem_erase (hC1 ht1), hvt1⟩
      · exact mem_filter.mpr ⟨mem_of_mem_erase (hC2 ht2), hvt2⟩
    calc 3 = ({t0, t1, t2} : Space).card := by
          rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      _ ≤ deg T v := card_le_card hsub
  -- The 2 remaining points R2 = V11 v₀ \ V9 = {a, b}!
  have hR2_card : (V11 v₀ \ V9).card = 2 := by rw [card_sdiff_of_subset hV9sub, hV11_card, hV99]
  obtain ⟨a, b, hab, hR2eq⟩ := card_eq_two.mp hR2_card
  have haR2 : a ∈ V11 v₀ \ V9 := hR2eq ▸ by simp
  have hbR2 : b ∈ V11 v₀ \ V9 := hR2eq ▸ by simp
  have haV11 : a ∈ V11 v₀ := (mem_sdiff.mp haR2).1; have haV9 : a ∉ V9 := (mem_sdiff.mp haR2).2
  have hbV11 : b ∈ V11 v₀ := (mem_sdiff.mp hbR2).1; have hbV9 : b ∉ V9 := (mem_sdiff.mp hbR2).2
  have hav0 : a ≠ v₀ := (mem_erase.mp haV11).1
  have hbv0 : b ≠ v₀ := (mem_erase.mp hbV11).1
  have ha_only_ts : ∀ t ∈ T, a ∈ t → t = t_s := by
    intro t ht hat; by_contra hne; exact haV9 (hHinV9 t (mem_erase.mpr ⟨hne, ht⟩) hat)
  have hb_only_ts : ∀ t ∈ T, b ∈ t → t = t_s := by
    intro t ht hbt; by_contra hne; exact hbV9 (hHinV9 t (mem_erase.mpr ⟨hne, ht⟩) hbt)
  have hats : a ∈ t_s := by
    obtain ⟨t, ht⟩ := card_pos.mp (hsupp11 a haV11)
    have := ha_only_ts t (mem_filter.mp ht).1 (mem_filter.mp ht).2
    exact this ▸ (mem_filter.mp ht).2
  have hbts : b ∈ t_s := by
    obtain ⟨t, ht⟩ := card_pos.mp (hsupp11 b hbV11)
    have := hb_only_ts t (mem_filter.mp ht).1 (mem_filter.mp ht).2
    exact this ▸ (mem_filter.mp ht).2
  have hda : deg T a = 1 := by
    have : T.filter (fun t => a ∈ t) = {t_s} := by
      ext t; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨ht, hat⟩ => ha_only_ts t ht hat, fun h => ⟨h ▸ hts, h ▸ hats⟩⟩
    rw [deg, this, card_singleton]
  have hdb : deg T b = 1 := by
    have : T.filter (fun t => b ∈ t) = {t_s} := by
      ext t; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨ht, hbt⟩ => hb_only_ts t ht hbt, fun h => ⟨h ▸ hts, h ▸ hbts⟩⟩
    rw [deg, this, card_singleton]
  -- Unique 3rd vertex u ∈ t_s \ {a, b} lies in V9!
  have hts_rem : (t_s \ {a, b}).card = 1 := by
    have hsub : ({a, b} : Block) ⊆ t_s := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, hT3 t_s hts, card_pair hab]
  obtain ⟨u, hueq⟩ := card_eq_one.mp hts_rem
  have hu_mem : u ∈ t_s \ {a, b} := hueq ▸ mem_singleton_self u
  have huts : u ∈ t_s := (mem_sdiff.mp hu_mem).1
  have hua : u ≠ a := fun h => (mem_sdiff.mp hu_mem).2 (h ▸ by simp)
  have hub : u ≠ b := fun h => (mem_sdiff.mp hu_mem).2 (h ▸ by simp)
  have huV9 : u ∈ V9 := by
    have huV11 : u ∈ V11 v₀ := hT_sub_V11 t_s hts huts
    by_contra hnot
    have : u ∈ V11 v₀ \ V9 := mem_sdiff.mpr ⟨huV11, hnot⟩
    rw [hR2eq] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact hua rfl; exact hub rfl
  have huv0 : u ≠ v₀ := (mem_erase.mp (hV9sub huV9)).1
  have hts_eq : t_s = {u, a, b} := mem_triple_eq (hT3 t_s hts) hua hub hab huts hats hbts
  -- Every v ∈ V9 \ {u} gives pairs {a, v} ∈ PSet L and {b, v} ∈ PSet L!
  have hpair_a : ∀ v ∈ V9, v ≠ u → ({a, v} : Block) ∈ PSet L := by
    intro v hv hvu
    have hva : a ≠ v := fun h => haV9 (h ▸ hv)
    refine pair_mem_of_not_in_triple hsize hlin hcov hva fun t ht hsub => ?_
    have hat : a ∈ t := hsub (by simp); have hvt : v ∈ t := hsub (by simp)
    have hteq : t = t_s := ha_only_ts t ht hat
    rw [hteq, hts_eq] at hvt; simp only [mem_insert, mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    · exact hvu rfl
    · exact haV9 hv
    · exact hbV9 hv
  have hpair_b : ∀ v ∈ V9, v ≠ u → ({b, v} : Block) ∈ PSet L := by
    intro v hv hvu
    have hvb : b ≠ v := fun h => hbV9 (h ▸ hv)
    refine pair_mem_of_not_in_triple hsize hlin hcov hvb fun t ht hsub => ?_
    have hbt : b ∈ t := hsub (by simp); have hvt : v ∈ t := hsub (by simp)
    have hteq : t = t_s := hb_only_ts t ht hbt
    rw [hteq, hts_eq] at hvt; simp only [mem_insert, mem_singleton] at hvt
    rcases hvt with rfl | rfl | rfl
    · exact hvu rfl
    · exact haV9 hv
    · exact hbV9 hv
  -- Unique triple t_u ∈ C2 containing u, and unique leftover triple t_rem ∈ (T.erase t_s) \ (C0 ∪ C1 ∪ C2)!
  have huU2 : u ∈ C2.biUnion id := hU2.symm ▸ huV9
  obtain ⟨t_u, htuC2, hutu⟩ := mem_biUnion.mp huU2
  change u ∈ t_u at hutu
  have htuT : t_u ∈ T := mem_of_mem_erase (hC2 htuC2)
  have htu_card : (t_u.erase u).card = 2 := by rw [card_erase_of_mem hutu, hT3 t_u htuT]
  obtain ⟨z₁, z₂, hz12, htu_er⟩ := card_eq_two.mp htu_card
  have hz₁e : z₁ ∈ t_u.erase u := htu_er ▸ by simp
  have hz₂e : z₂ ∈ t_u.erase u := htu_er ▸ by simp
  have hz1u : z₁ ≠ u := (mem_erase.mp hz₁e).1; have hz1tu : z₁ ∈ t_u := (mem_erase.mp hz₁e).2
  have hz2u : z₂ ≠ u := (mem_erase.mp hz₂e).1; have hz2tu : z₂ ∈ t_u := (mem_erase.mp hz₂e).2
  have hz1V9 : z₁ ∈ V9 := hHinV9 t_u (hC2 htuC2) hz1tu
  have hz2V9 : z₂ ∈ V9 := hHinV9 t_u (hC2 htuC2) hz2tu
  have htu_eq : t_u = {u, z₁, z₂} := mem_triple_eq (hT3 t_u htuT) hz1u.symm hz2u.symm hz12 hutu hz1tu hz2tu
  have hC012_sub : C0 ∪ C1 ∪ C2 ⊆ T.erase t_s := union_subset (union_subset hC0 hC1) hC2
  have hC012_card : (C0 ∪ C1 ∪ C2).card = 9 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01, hC03, hC13, hC23]
  have hrem_card : ((T.erase t_s) \ (C0 ∪ C1 ∪ C2)).card = 1 := by
    rw [card_sdiff_of_subset hC012_sub, card_erase_of_mem hts, hT11, hC012_card]
  obtain ⟨t_rem, htrem_eq⟩ := card_eq_one.mp hrem_card
  have htrem_mem : t_rem ∈ (T.erase t_s) \ (C0 ∪ C1 ∪ C2) := htrem_eq ▸ mem_singleton_self t_rem
  have htrem_er : t_rem ∈ T.erase t_s := (mem_sdiff.mp htrem_mem).1
  have htrem_not : t_rem ∉ C0 ∪ C1 ∪ C2 := (mem_sdiff.mp htrem_mem).2
  have htremT : t_rem ∈ T := mem_of_mem_erase htrem_er
  have htremV9 : t_rem ⊆ V9 := hHinV9 t_rem htrem_er
  -- Pick w₃, z₃, z₄ ∈ V9 \ t_u (card 6 ≥ 3)!
  have hV9_tu_card : (V9 \ t_u).card = 6 := by
    rw [card_sdiff_of_subset (hHinV9 t_u (hC2 htuC2)), hV99, hT3 t_u htuT]
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq (by omega : 3 ≤ (V9 \ t_u).card)
  obtain ⟨w₃, z₃, z₄, hw3z3, hw3z4, hz34, hS3eq⟩ := card_eq_three.mp hS3card
  have hw3_in : w₃ ∈ V9 \ t_u := hS3sub (hS3eq ▸ by simp)
  have hz3_in : z₃ ∈ V9 \ t_u := hS3sub (hS3eq ▸ by simp)
  have hz4_in : z₄ ∈ V9 \ t_u := hS3sub (hS3eq ▸ by simp)
  have hw3V9 : w₃ ∈ V9 := (mem_sdiff.mp hw3_in).1; have hw3ntu : w₃ ∉ t_u := (mem_sdiff.mp hw3_in).2
  have hz3V9 : z₃ ∈ V9 := (mem_sdiff.mp hz3_in).1; have hz3ntu : z₃ ∉ t_u := (mem_sdiff.mp hz3_in).2
  have hz4V9 : z₄ ∈ V9 := (mem_sdiff.mp hz4_in).1; have hz4ntu : z₄ ∉ t_u := (mem_sdiff.mp hz4_in).2
  -- Pick z₅, z₆, w₄ ∈ V9 \ t_rem avoiding {u, z₁, z₃}, {u, z₂, z₄, z₅}, {u, w₃, z₅, z₆}!
  have hV9_rem_card : (V9 \ t_rem).card = 6 := by rw [card_sdiff_of_subset htremV9, hV99, hT3 t_rem htremT]
  have hz5_pos : 0 < ((V9 \ t_rem) \ {u, z₁, z₃}).card := by
    have h1 := card_sdiff_add_card_inter (V9 \ t_rem) ({u, z₁, z₃} : Block)
    have h2 : ((V9 \ t_rem) ∩ {u, z₁, z₃}).card ≤ ({u, z₁, z₃} : Block).card := card_le_card inter_subset_right
    have h3 : ({u, z₁, z₃} : Block).card ≤ 3 := card_le_three
    omega
  obtain ⟨z₅, hz5m⟩ := card_pos.mp hz5_pos
  have hz5_rem : z₅ ∈ V9 \ t_rem := (mem_sdiff.mp hz5m).1
  have hz5_av : z₅ ∉ ({u, z₁, z₃} : Block) := (mem_sdiff.mp hz5m).2
  simp only [mem_insert, mem_singleton, not_or] at hz5_av
  have hz6_pos : 0 < ((V9 \ t_rem) \ {u, z₂, z₄, z₅}).card := by
    have h1 := card_sdiff_add_card_inter (V9 \ t_rem) ({u, z₂, z₄, z₅} : Block)
    have h2 : ((V9 \ t_rem) ∩ {u, z₂, z₄, z₅}).card ≤ ({u, z₂, z₄, z₅} : Block).card := card_le_card inter_subset_right
    have h3 : ({u, z₂, z₄, z₅} : Block).card ≤ 4 := by
      calc ({u, z₂, z₄, z₅} : Block).card ≤ ({z₂, z₄, z₅} : Block).card + 1 := card_insert_le _ _
        _ ≤ 4 := by have := card_le_three (a := z₂) (b := z₄) (c := z₅); omega
    omega
  obtain ⟨z₆, hz6m⟩ := card_pos.mp hz6_pos
  have hz6_rem : z₆ ∈ V9 \ t_rem := (mem_sdiff.mp hz6m).1
  have hz6_av : z₆ ∉ ({u, z₂, z₄, z₅} : Block) := (mem_sdiff.mp hz6m).2
  simp only [mem_insert, mem_singleton, not_or] at hz6_av
  have hw4_pos : 0 < ((V9 \ t_rem) \ {u, w₃, z₅, z₆}).card := by
    have h1 := card_sdiff_add_card_inter (V9 \ t_rem) ({u, w₃, z₅, z₆} : Block)
    have h2 : ((V9 \ t_rem) ∩ {u, w₃, z₅, z₆}).card ≤ ({u, w₃, z₅, z₆} : Block).card := card_le_card inter_subset_right
    have h3 : ({u, w₃, z₅, z₆} : Block).card ≤ 4 := by
      calc ({u, w₃, z₅, z₆} : Block).card ≤ ({w₃, z₅, z₆} : Block).card + 1 := card_insert_le _ _
        _ ≤ 4 := by have := card_le_three (a := w₃) (b := z₅) (c := z₆); omega
    omega
  obtain ⟨w₄, hw4m⟩ := card_pos.mp hw4_pos
  have hw4_rem : w₄ ∈ V9 \ t_rem := (mem_sdiff.mp hw4m).1
  have hw4_av : w₄ ∉ ({u, w₃, z₅, z₆} : Block) := (mem_sdiff.mp hw4m).2
  simp only [mem_insert, mem_singleton, not_or] at hw4_av
  -- Pick w₅ ∈ (V9.erase u) \ {w₃, w₄} (card ≥ 8 - 2 = 6)!
  have hw5_pos : 0 < ((V9.erase u) \ {w₃, w₄}).card := by
    have h1 := card_sdiff_add_card_inter (V9.erase u) ({w₃, w₄} : Block)
    have h2 : ((V9.erase u) ∩ {w₃, w₄}).card ≤ ({w₃, w₄} : Block).card := card_le_card inter_subset_right
    have h3 : ({w₃, w₄} : Block).card ≤ 2 := card_le_two
    have h4 : (V9.erase u).card = 8 := by rw [card_erase_of_mem huV9, hV99]
    omega
  obtain ⟨w₅, hw5m⟩ := card_pos.mp hw5_pos
  have hw5_eu : w₅ ∈ V9.erase u := (mem_sdiff.mp hw5m).1
  have hw5_av : w₅ ∉ ({w₃, w₄} : Block) := (mem_sdiff.mp hw5m).2
  simp only [mem_insert, mem_singleton, not_or] at hw5_av
  have hw5u : w₅ ≠ u := (mem_erase.mp hw5_eu).1; have hw5V9 : w₅ ∈ V9 := (mem_erase.mp hw5_eu).2
  have hz5V9 : z₅ ∈ V9 := (mem_sdiff.mp hz5_rem).1; have hz5nrem : z₅ ∉ t_rem := (mem_sdiff.mp hz5_rem).2
  have hz6V9 : z₆ ∈ V9 := (mem_sdiff.mp hz6_rem).1; have hz6nrem : z₆ ∉ t_rem := (mem_sdiff.mp hz6_rem).2
  have hw4V9 : w₄ ∈ V9 := (mem_sdiff.mp hw4_rem).1; have hw4nrem : w₄ ∉ t_rem := (mem_sdiff.mp hw4_rem).2
  -- Define the 6-coloring c : ↑T → Fin 6
  let c : ↑T → Fin 6 := fun A =>
    if A.1 ∈ C0 then 0
    else if A.1 ∈ C1 then 1
    else if A.1 ∈ C2.erase t_u then 2
    else if A.1 = t_u then 3
    else if A.1 = t_rem then 4
    else 5
  have hinv : ∀ X : ↑T,
      (c X = 0 → X.1 ∈ C0) ∧
      (c X = 1 → X.1 ∈ C1) ∧
      (c X = 2 → X.1 ∈ C2.erase t_u) ∧
      (c X = 3 → X.1 = t_u) ∧
      (c X = 4 → X.1 = t_rem) ∧
      (c X = 5 → X.1 = t_s) := by
    intro X
    by_cases h0 : X.1 ∈ C0
    · have hc0 : c X = 0 := by simp only [c, h0, ↓reduceIte]
      rw [hc0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    by_cases h1 : X.1 ∈ C1
    · have hc1 : c X = 1 := by simp only [c, h0, h1, ↓reduceIte]
      rw [hc1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    by_cases h2 : X.1 ∈ C2.erase t_u
    · have hc2 : c X = 2 := by simp only [c, h0, h1, h2, ↓reduceIte]
      rw [hc2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    by_cases h3 : X.1 = t_u
    · have hc3 : c X = 3 := by dsimp only [c]; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
      rw [hc3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    by_cases h4 : X.1 = t_rem
    · have hc4 : c X = 4 := by dsimp only [c]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      rw [hc4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide)⟩
    · have hc5 : c X = 5 := by dsimp only [c]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      have h5 : X.1 = t_s := by
        by_contra hne
        have hmem : X.1 ∈ (T.erase t_s) \ (C0 ∪ C1 ∪ C2) := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, X.2⟩, by
          simp only [mem_union, not_or]; refine ⟨⟨h0, h1⟩, fun hC2m => h2 (mem_erase.mpr ⟨h3, hC2m⟩)⟩⟩
        rw [htrem_eq, mem_singleton] at hmem; exact h4 hmem
      rw [hc5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5⟩
  have hc_prop : ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro A B hne hmeet heq
    have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    have hnd : ¬ Disjoint A.1 B.1 := fun hd => by
      obtain ⟨x, hx⟩ := hmeet; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hcases : c A = 0 ∨ c A = 1 ∨ c A = 2 ∨ c A = 3 ∨ c A = 4 ∨ c A = 5 := by
      have := (c A).isLt; rcases c A with ⟨v, hv⟩; interval_cases v <;> simp
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
    · exact hnd (hpd0 A.1 ((hinv A).1 h0) B.1 ((hinv B).1 (heq.symm.trans h0)) hAB)
    · exact hnd (hpd1 A.1 ((hinv A).2.1 h1) B.1 ((hinv B).2.1 (heq.symm.trans h1)) hAB)
    · exact hnd (hpd2 A.1 (mem_of_mem_erase ((hinv A).2.2.1 h2)) B.1 (mem_of_mem_erase ((hinv B).2.2.1 (heq.symm.trans h2))) hAB)
    · exact hAB (((hinv A).2.2.2.1 h3).trans ((hinv B).2.2.2.1 (heq.symm.trans h3)).symm)
    · exact hAB (((hinv A).2.2.2.2.1 h4).trans ((hinv B).2.2.2.2.1 (heq.symm.trans h4)).symm)
    · exact hAB (((hinv A).2.2.2.2.2 h5).trans ((hinv B).2.2.2.2.2 (heq.symm.trans h5)).symm)
  -- Build the seed N : Fin 6 → Space!
  let N : Fin 6 → Space := fun i =>
    match i.val with
    | 0 => {{v₀, a}}
    | 1 => {{v₀, b}}
    | 2 => {{v₀, u}, {a, z₁}, {b, z₂}}
    | 3 => {{v₀, w₃}, {a, z₃}, {b, z₄}}
    | 4 => {{v₀, w₄}, {a, z₅}, {b, z₆}}
    | _ => {{v₀, w₅}}
  have hv0_ne : ∀ x ∈ V9, x ≠ v₀ := fun x hx => (mem_erase.mp (hV9sub hx)).1
  have hab_ne_V9 : ∀ x ∈ V9, a ≠ x ∧ b ≠ x := fun x hx => ⟨fun h => haV9 (h ▸ hx), fun h => hbV9 (h ▸ hx)⟩
  have hdt0 : deg T v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]; intro t ht hmem
    have := hv₀ t (mem_filter.mp ht).1 hmem; have := hT3 t ht; omega
  have hcone_p : ∀ x : Point, x ≠ v₀ → ({v₀, x} : Block) ∈ PSet L := fun x hx =>
    cone_pair_mem hsize hlin hcov hdt0 hx
  -- Helper: prove N is Compatible L c N
  have hN_pairs : ∀ i : Fin 6, N i ⊆ PSet L := by
    intro i; fin_cases i <;> intro e he <;> simp only [N, mem_insert, mem_singleton] at he
    · subst he; exact hcone_p a hav0
    · subst he; exact hcone_p b hbv0
    · rcases he with rfl | rfl | rfl
      · exact hcone_p u huv0
      · exact hpair_a z₁ hz1V9 hz1u
      · exact hpair_b z₂ hz2V9 hz2u
    · rcases he with rfl | rfl | rfl
      · exact hcone_p w₃ (hv0_ne w₃ hw3V9)
      · exact hpair_a z₃ hz3V9 (fun h => hz3ntu (h ▸ hutu))
      · exact hpair_b z₄ hz4V9 (fun h => hz4ntu (h ▸ hutu))
    · rcases he with rfl | rfl | rfl
      · exact hcone_p w₄ (hv0_ne w₄ hw4V9)
      · exact hpair_a z₅ hz5V9 hz5_av.1
      · exact hpair_b z₆ hz6V9 hz6_av.1
    · subst he; exact hcone_p w₅ (hv0_ne w₅ hw5V9)
  have hpair_disj : ∀ x₁ x₂ y₁ y₂ : Point, x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
      Disjoint ({x₁, x₂} : Block) {y₁, y₂} := by
    intro x₁ x₂ y₁ y₂ h1 h2 h3 h4; rw [disjoint_left]; intro z hz1 hz2
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with rfl|rfl <;> rcases hz2 with rfl|rfl <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl
  have hN_match : ∀ i : Fin 6, ∀ e₁ ∈ N i, ∀ e₂ ∈ N i, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro i; fin_cases i <;> intro e₁ h1 e₂ h2 hne <;> simp only [N, mem_insert, mem_singleton] at h1 h2
    · rw [h1, h2] at hne; exact absurd rfl hne
    · rw [h1, h2] at hne; exact absurd rfl hne
    · rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl
      all_goals
        first
        | exact absurd rfl hne
        | exact hpair_disj _ _ _ _ hav0.symm (hv0_ne _ hz1V9).symm hua hz1u.symm
        | exact hpair_disj _ _ _ _ hbv0.symm (hv0_ne _ hz2V9).symm hub hz2u.symm
        | exact hpair_disj _ _ _ _ hav0 (hab_ne_V9 u huV9).1 (hv0_ne _ hz1V9) hz1u
        | exact hpair_disj _ _ _ _ hab (hab_ne_V9 z₂ hz2V9).1 (hab_ne_V9 z₁ hz1V9).2.symm hz12
        | exact hpair_disj _ _ _ _ hbv0 (hab_ne_V9 u huV9).2 (hv0_ne _ hz2V9) hz2u
        | exact hpair_disj _ _ _ _ hab.symm (hab_ne_V9 z₁ hz1V9).2 (hab_ne_V9 z₂ hz2V9).1.symm hz12.symm
    · have hw3u : w₃ ≠ u := fun h => hw3ntu (h ▸ hutu)
      rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl
      all_goals
        first
        | exact absurd rfl hne
        | exact hpair_disj _ _ _ _ hav0.symm (hv0_ne _ hz3V9).symm (hab_ne_V9 w₃ hw3V9).1.symm hw3z3
        | exact hpair_disj _ _ _ _ hbv0.symm (hv0_ne _ hz4V9).symm (hab_ne_V9 w₃ hw3V9).2.symm hw3z4
        | exact hpair_disj _ _ _ _ hav0 (hab_ne_V9 w₃ hw3V9).1 (hv0_ne _ hz3V9) hw3z3.symm
        | exact hpair_disj _ _ _ _ hab (hab_ne_V9 z₄ hz4V9).1 (hab_ne_V9 z₃ hz3V9).2.symm hz34
        | exact hpair_disj _ _ _ _ hbv0 (hab_ne_V9 w₃ hw3V9).2 (hv0_ne _ hz4V9) hw3z4.symm
        | exact hpair_disj _ _ _ _ hab.symm (hab_ne_V9 z₃ hz3V9).2 (hab_ne_V9 z₄ hz4V9).1.symm hz34.symm
    · rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl
      all_goals
        first
        | exact absurd rfl hne
        | exact hpair_disj _ _ _ _ hav0.symm (hv0_ne _ hz5V9).symm (hab_ne_V9 w₄ hw4V9).1.symm hw4_av.2.2.1
        | exact hpair_disj _ _ _ _ hbv0.symm (hv0_ne _ hz6V9).symm (hab_ne_V9 w₄ hw4V9).2.symm hw4_av.2.2.2
        | exact hpair_disj _ _ _ _ hav0 (hab_ne_V9 w₄ hw4V9).1 (hv0_ne _ hz5V9) (Ne.symm hw4_av.2.2.1)
        | exact hpair_disj _ _ _ _ hab (hab_ne_V9 z₆ hz6V9).1 (hab_ne_V9 z₅ hz5V9).2.symm (Ne.symm hz6_av.2.2.2)
        | exact hpair_disj _ _ _ _ hbv0 (hab_ne_V9 w₄ hw4V9).2 (hv0_ne _ hz6V9) (Ne.symm hw4_av.2.2.2)
        | exact hpair_disj _ _ _ _ hab.symm (hab_ne_V9 z₅ hz5V9).2 (hab_ne_V9 z₆ hz6V9).1.symm hz6_av.2.2.2
    · rw [h1, h2] at hne; exact absurd rfl hne
  have hN_avoids : ∀ i : Fin 6, ∀ e ∈ N i, ∀ A : ↑T, c A = i → Disjoint e A.1 := by
    intro i e he A hcA
    have hv0nA : v₀ ∉ A.1 := fun h => (mem_erase.mp (hT_sub_V11 A.1 A.2 h)).1 rfl
    fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
    · subst he
      have hsub := hHinV9 A.1 (hC0 ((hinv A).1 hcA))
      rw [disjoint_left]; intro z hz hza; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl; exact hv0nA hza; exact haV9 (hsub hza)
    · subst he
      have hsub := hHinV9 A.1 (hC1 ((hinv A).2.1 hcA))
      rw [disjoint_left]; intro z hz hza; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl; exact hv0nA hza; exact hbV9 (hsub hza)
    · have hAC2 := (hinv A).2.2.1 hcA
      have hdisj_tu : Disjoint A.1 t_u := hpd2 A.1 (mem_of_mem_erase hAC2) t_u htuC2 (mem_erase.mp hAC2).1
      have hsub := hHinV9 A.1 (hC2 (mem_of_mem_erase hAC2))
      rw [disjoint_left]; intro z hz hza
      rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz
      · rcases hz with rfl | rfl; exact hv0nA hza; exact disjoint_left.mp hdisj_tu hza hutu
      · rcases hz with rfl | rfl; exact haV9 (hsub hza); exact disjoint_left.mp hdisj_tu hza hz1tu
      · rcases hz with rfl | rfl; exact hbV9 (hsub hza); exact disjoint_left.mp hdisj_tu hza hz2tu
    · have hAtu := (hinv A).2.2.2.1 hcA
      rw [hAtu, disjoint_left]; intro z hz hza
      rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz
      · rcases hz with rfl | rfl; exact hv0nA (hAtu ▸ hza); exact hw3ntu hza
      · rcases hz with rfl | rfl; exact haV9 (hHinV9 t_u (hC2 htuC2) hza); exact hz3ntu hza
      · rcases hz with rfl | rfl; exact hbV9 (hHinV9 t_u (hC2 htuC2) hza); exact hz4ntu hza
    · have hArem := (hinv A).2.2.2.2.1 hcA
      rw [hArem, disjoint_left]; intro z hz hza
      rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz
      · rcases hz with rfl | rfl; exact hv0nA (hArem ▸ hza); exact hw4nrem hza
      · rcases hz with rfl | rfl; exact haV9 (htremV9 hza); exact hz5nrem hza
      · rcases hz with rfl | rfl; exact hbV9 (htremV9 hza); exact hz6nrem hza
    · subst he
      have hAts := (hinv A).2.2.2.2.2 hcA
      rw [hAts, hts_eq, disjoint_left]; intro z hz hza
      simp only [mem_insert, mem_singleton] at hz hza
      rcases hz with rfl | rfl
      · rcases hza with rfl | rfl | rfl; exact huv0 rfl; exact hav0 rfl; exact hbv0 rfl
      · rcases hza with rfl | rfl | rfl; exact hw5u rfl; exact haV9 hw5V9; exact hbV9 hw5V9
  -- Pairwise distinctness of edges across colors i ≠ j:
  have hpair_ne_of_v0 : ∀ x y : Point, x ≠ y → ({v₀, x} : Block) ≠ {v₀, y} := fun x y hxy heq => by
    have hx : x ∈ ({v₀, y} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
    have hy : y ∈ ({v₀, x} : Block) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> exact hxy rfl
    · exact hxy rfl
  have hpair_ne_of_p : ∀ p x y : Point, p ≠ x → x ≠ y → ({p, x} : Block) ≠ {p, y} := fun p x y hpx hxy heq => by
    have : x ∈ ({p, y} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact hpx rfl; exact hxy rfl
  have hpair_ne_ab : ∀ x y : Point, x ≠ b → y ≠ a → ({a, x} : Block) ≠ {b, y} := fun x y hxb hya heq => by
    have : a ∈ ({b, y} : Block) := heq ▸ mem_insert_self a _
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact hab rfl; exact hya rfl
  have hpair_ne_v0_ab : ∀ p x y : Point, p ≠ v₀ → y ≠ v₀ → ({v₀, x} : Block) ≠ {p, y} := fun p x y hp hy heq => by
    have : v₀ ∈ ({p, y} : Block) := heq ▸ mem_insert_self v₀ _
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl; exact hp rfl; exact hy rfl
  have hN_uniq : ∀ i j : Fin 6, i ≠ j → Disjoint (N i) (N j) := by
    intro i j hij; rw [disjoint_left]; intro e hi hj
    have hw3u : w₃ ≠ u := fun h => hw3ntu (h ▸ hutu)
    have hz1z3 : z₁ ≠ z₃ := fun h => hz3ntu (h ▸ hz1tu)
    have hz2z4 : z₂ ≠ z₄ := fun h => hz4ntu (h ▸ hz2tu)
    -- Map each edge to its unique color!
    let colE (e : Block) : Fin 6 :=
      if e = {v₀, a} then 0
      else if e = {v₀, b} then 1
      else if e = {v₀, u} ∨ e = {a, z₁} ∨ e = {b, z₂} then 2
      else if e = {v₀, w₃} ∨ e = {a, z₃} ∨ e = {b, z₄} then 3
      else if e = {v₀, w₄} ∨ e = {a, z₅} ∨ e = {b, z₆} then 4
      else 5
    have hcol : ∀ k : Fin 6, ∀ x ∈ N k, colE x = k := by
      intro k x hx
      fin_cases k <;> simp only [N, mem_insert, mem_singleton] at hx
      · subst hx; exact if_pos rfl
      · subst hx; dsimp only [colE]; rw [if_neg (hpair_ne_of_v0 b a hab.symm), if_pos rfl]; rfl
      · rcases hx with rfl | rfl | rfl <;> dsimp only [colE]
        · rw [if_neg (hpair_ne_of_v0 u a (hab_ne_V9 u huV9).1.symm), if_neg (hpair_ne_of_v0 u b (hab_ne_V9 u huV9).2.symm), if_pos (Or.inl rfl)]; rfl
        · rw [if_neg (hpair_ne_v0_ab a a z₁ hav0 (hv0_ne z₁ hz1V9)).symm, if_neg (hpair_ne_v0_ab a b z₁ hav0 (hv0_ne z₁ hz1V9)).symm, if_pos (Or.inr (Or.inl rfl))]; rfl
        · rw [if_neg (hpair_ne_v0_ab b a z₂ hbv0 (hv0_ne z₂ hz2V9)).symm, if_neg (hpair_ne_v0_ab b b z₂ hbv0 (hv0_ne z₂ hz2V9)).symm, if_pos (Or.inr (Or.inr rfl))]; rfl
      · rcases hx with rfl | rfl | rfl <;> dsimp only [colE]
        · rw [if_neg (hpair_ne_of_v0 w₃ a (hab_ne_V9 w₃ hw3V9).1.symm), if_neg (hpair_ne_of_v0 w₃ b (hab_ne_V9 w₃ hw3V9).2.symm),
            if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₃ u hw3u h; exact hpair_ne_v0_ab a w₃ z₁ hav0 (hv0_ne z₁ hz1V9) h; exact hpair_ne_v0_ab b w₃ z₂ hbv0 (hv0_ne z₂ hz2V9) h),
            if_pos (Or.inl rfl)]; rfl
        · rw [if_neg (hpair_ne_v0_ab a a z₃ hav0 (hv0_ne z₃ hz3V9)).symm, if_neg (hpair_ne_v0_ab a b z₃ hav0 (hv0_ne z₃ hz3V9)).symm,
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab a u z₃ hav0 (hv0_ne z₃ hz3V9)).symm h; exact hpair_ne_of_p a z₃ z₁ (hab_ne_V9 z₃ hz3V9).1 hz1z3.symm h; exact hpair_ne_ab z₃ z₂ (hab_ne_V9 z₃ hz3V9).2.symm (hab_ne_V9 z₂ hz2V9).1.symm h),
            if_pos (Or.inr (Or.inl rfl))]; rfl
        · rw [if_neg (hpair_ne_v0_ab b a z₄ hbv0 (hv0_ne z₄ hz4V9)).symm, if_neg (hpair_ne_v0_ab b b z₄ hbv0 (hv0_ne z₄ hz4V9)).symm,
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab b u z₄ hbv0 (hv0_ne z₄ hz4V9)).symm h; exact (hpair_ne_ab z₁ z₄ (hab_ne_V9 z₁ hz1V9).2.symm (hab_ne_V9 z₄ hz4V9).1.symm).symm h; exact hpair_ne_of_p b z₄ z₂ (hab_ne_V9 z₄ hz4V9).2 hz2z4.symm h),
            if_pos (Or.inr (Or.inr rfl))]; rfl
      · rcases hx with rfl | rfl | rfl <;> dsimp only [colE]
        · rw [if_neg (hpair_ne_of_v0 w₄ a (hab_ne_V9 w₄ hw4V9).1.symm), if_neg (hpair_ne_of_v0 w₄ b (hab_ne_V9 w₄ hw4V9).2.symm),
            if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₄ u hw4_av.1 h; exact hpair_ne_v0_ab a w₄ z₁ hav0 (hv0_ne z₁ hz1V9) h; exact hpair_ne_v0_ab b w₄ z₂ hbv0 (hv0_ne z₂ hz2V9) h),
            if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₄ w₃ hw4_av.2.1 h; exact hpair_ne_v0_ab a w₄ z₃ hav0 (hv0_ne z₃ hz3V9) h; exact hpair_ne_v0_ab b w₄ z₄ hbv0 (hv0_ne z₄ hz4V9) h),
            if_pos (Or.inl rfl)]; rfl
        · rw [if_neg (hpair_ne_v0_ab a a z₅ hav0 (hv0_ne z₅ hz5V9)).symm, if_neg (hpair_ne_v0_ab a b z₅ hav0 (hv0_ne z₅ hz5V9)).symm,
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab a u z₅ hav0 (hv0_ne z₅ hz5V9)).symm h; exact hpair_ne_of_p a z₅ z₁ (hab_ne_V9 z₅ hz5V9).1 hz5_av.2.1 h; exact hpair_ne_ab z₅ z₂ (hab_ne_V9 z₅ hz5V9).2.symm (hab_ne_V9 z₂ hz2V9).1.symm h),
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab a w₃ z₅ hav0 (hv0_ne z₅ hz5V9)).symm h; exact hpair_ne_of_p a z₅ z₃ (hab_ne_V9 z₅ hz5V9).1 hz5_av.2.2 h; exact hpair_ne_ab z₅ z₄ (hab_ne_V9 z₅ hz5V9).2.symm (hab_ne_V9 z₄ hz4V9).1.symm h),
            if_pos (Or.inr (Or.inl rfl))]; rfl
        · rw [if_neg (hpair_ne_v0_ab b a z₆ hbv0 (hv0_ne z₆ hz6V9)).symm, if_neg (hpair_ne_v0_ab b b z₆ hbv0 (hv0_ne z₆ hz6V9)).symm,
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab b u z₆ hbv0 (hv0_ne z₆ hz6V9)).symm h; exact (hpair_ne_ab z₁ z₆ (hab_ne_V9 z₁ hz1V9).2.symm (hab_ne_V9 z₆ hz6V9).1.symm).symm h; exact hpair_ne_of_p b z₆ z₂ (hab_ne_V9 z₆ hz6V9).2 hz6_av.2.1 h),
            if_neg (by rintro (h|h|h); exact (hpair_ne_v0_ab b w₃ z₆ hbv0 (hv0_ne z₆ hz6V9)).symm h; exact (hpair_ne_ab z₃ z₆ (hab_ne_V9 z₃ hz3V9).2.symm (hab_ne_V9 z₆ hz6V9).1.symm).symm h; exact hpair_ne_of_p b z₆ z₄ (hab_ne_V9 z₆ hz6V9).2 hz6_av.2.2.1 h),
            if_pos (Or.inr (Or.inr rfl))]; rfl
      · subst hx; dsimp only [colE]
        rw [if_neg (hpair_ne_of_v0 w₅ a (hab_ne_V9 w₅ hw5V9).1.symm), if_neg (hpair_ne_of_v0 w₅ b (hab_ne_V9 w₅ hw5V9).2.symm),
          if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₅ u hw5u h; exact hpair_ne_v0_ab a w₅ z₁ hav0 (hv0_ne z₁ hz1V9) h; exact hpair_ne_v0_ab b w₅ z₂ hbv0 (hv0_ne z₂ hz2V9) h),
          if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₅ w₃ hw5_av.1 h; exact hpair_ne_v0_ab a w₅ z₃ hav0 (hv0_ne z₃ hz3V9) h; exact hpair_ne_v0_ab b w₅ z₄ hbv0 (hv0_ne z₄ hz4V9) h),
          if_neg (by rintro (h|h|h); exact hpair_ne_of_v0 w₅ w₄ hw5_av.2 h; exact hpair_ne_v0_ab a w₅ z₅ hav0 (hv0_ne z₅ hz5V9) h; exact hpair_ne_v0_ab b w₅ z₆ hbv0 (hv0_ne z₆ hz6V9) h)]; rfl
    exact hij ((hcol i e hi).symm.trans (hcol j e hj))
  have hCompat : Compatible L c N := ⟨hN_pairs, hN_match, fun A e he => (hN_avoids (c A) e he A rfl).symm, hN_uniq⟩
  -- Every vertex v : Point has deg (PSet L \ Absorbed N) v ≤ 5 (< 6 = 12 - 6)!
  have hdeg5 : ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 5 := by
    intro v
    have hsplit : deg (PSet L \ Absorbed N) v + deg (Absorbed N) v = deg (PSet L) v := by
      have hsub : Absorbed N ⊆ PSet L := biUnion_subset.mpr fun i _ => hN_pairs i
      have h1 : (PSet L \ Absorbed N).filter (fun e => v ∈ e) =
          (PSet L).filter (fun e => v ∈ e) \ (Absorbed N).filter (fun e => v ∈ e) := by
        ext e; simp only [mem_filter, mem_sdiff]; tauto
      have h2 : (Absorbed N).filter (fun e => v ∈ e) ⊆ (PSet L).filter (fun e => v ∈ e) :=
        filter_subset_filter _ hsub
      rw [deg, deg, deg, h1, card_sdiff_of_subset h2]
      have := card_le_card h2; omega
    have hdp := deg_pair_add_two_triple hsize hlin hcov hmax v
    by_cases hv0eq : v = v₀
    · rw [hv0eq] at hsplit hdp ⊢
      have h6 : 6 ≤ deg (Absorbed N) v₀ := by
        let P6 : Block := {a, b, u, w₃, w₄, w₅}
        let f : Point → Block := fun x => {v₀, x}
        have hf_inj : Function.Injective f := fun x y heq => by
          by_contra hne; exact hpair_ne_of_v0 x y hne heq
        have hSsub : P6.image f ⊆ (Absorbed N).filter (fun e => v₀ ∈ e) := by
          intro e he; obtain ⟨x, hx, rfl⟩ := mem_image.mp he
          simp only [P6, mem_insert, mem_singleton] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(0 : Fin 6), mem_univ _, mem_singleton_self _⟩, mem_insert_self _ _⟩
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(1 : Fin 6), mem_univ _, mem_singleton_self _⟩, mem_insert_self _ _⟩
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(2 : Fin 6), mem_univ _, mem_insert_self _ _⟩, mem_insert_self _ _⟩
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(3 : Fin 6), mem_univ _, mem_insert_self _ _⟩, mem_insert_self _ _⟩
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(4 : Fin 6), mem_univ _, mem_insert_self _ _⟩, mem_insert_self _ _⟩
          · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(5 : Fin 6), mem_univ _, mem_singleton_self _⟩, mem_insert_self _ _⟩
        have hP6 : P6.card = 6 := by
          have hw3u : w₃ ≠ u := fun h => hw3ntu (h ▸ hutu)
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, (hab_ne_V9 u huV9).1, (hab_ne_V9 w₃ hw3V9).1, (hab_ne_V9 w₄ hw4V9).1, (hab_ne_V9 w₅ hw5V9).1⟩)]
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hab_ne_V9 u huV9).2, (hab_ne_V9 w₃ hw3V9).2, (hab_ne_V9 w₄ hw4V9).2, (hab_ne_V9 w₅ hw5V9).2⟩)]
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hw3u.symm, Ne.symm hw4_av.1, hw5u.symm⟩)]
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hw4_av.2.1, Ne.symm hw5_av.1⟩)]
          rw [card_pair (Ne.symm hw5_av.2)]
        have hScard : (P6.image f).card = 6 := by rw [card_image_of_injective P6 hf_inj, hP6]
        have := card_le_card hSsub; rw [hScard] at this; exact this
      omega
    · by_cases hva : v = a
      · rw [hva] at hsplit hdp ⊢
        have h4 : 4 ≤ deg (Absorbed N) a := by
          let P4 : Block := {v₀, z₁, z₃, z₅}
          let f : Point → Block := fun x => {a, x}
          have hf_inj : Set.InjOn f ↑P4 := fun x hx y hy heq => by
            by_contra hne
            have hxa : a ≠ x := by
              have hx' := Finset.mem_coe.mp hx; simp only [P4, mem_insert, mem_singleton] at hx'
              rcases hx' with h|h|h|h <;> rw [h]
              · exact hav0
              · exact (hab_ne_V9 z₁ hz1V9).1
              · exact (hab_ne_V9 z₃ hz3V9).1
              · exact (hab_ne_V9 z₅ hz5V9).1
            exact hpair_ne_of_p a x y hxa hne heq
          have hSsub : P4.image f ⊆ (Absorbed N).filter (fun e => a ∈ e) := by
            intro e he; obtain ⟨x, hx, rfl⟩ := mem_image.mp he
            simp only [P4, mem_insert, mem_singleton] at hx
            rcases hx with h|h|h|h <;> rw [h]
            · have hcomm : ({a, v₀} : Block) = {v₀, a} := pair_comm a v₀
              exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(0 : Fin 6), mem_univ _, by dsimp only [N, f]; rw [hcomm]; exact mem_singleton_self _⟩, mem_insert_self _ _⟩
            · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(2 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_self _ _)⟩, mem_insert_self _ _⟩
            · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(3 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_self _ _)⟩, mem_insert_self _ _⟩
            · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(4 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_self _ _)⟩, mem_insert_self _ _⟩
          have hz1z3 : z₁ ≠ z₃ := fun h => hz3ntu (h ▸ hz1tu)
          have hP4 : P4.card = 4 := by
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hv0_ne z₁ hz1V9).symm, (hv0_ne z₃ hz3V9).symm, (hv0_ne z₅ hz5V9).symm⟩)]
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hz1z3, Ne.symm hz5_av.2.1⟩)]
            rw [card_pair (Ne.symm hz5_av.2.2)]
          have hScard : (P4.image f).card = 4 := by rw [card_image_of_injOn hf_inj, hP4]
          have := card_le_card hSsub; rw [hScard] at this; exact this
        have hda : 1 ≤ deg (TSet L) a := by
          have : t_s ∈ (TSet L).filter (fun t => a ∈ t) := mem_filter.mpr ⟨hts, by rw [hts_eq]; simp⟩
          exact card_pos.mpr ⟨t_s, this⟩
        omega
      · by_cases hvb : v = b
        · rw [hvb] at hsplit hdp ⊢
          have h4 : 4 ≤ deg (Absorbed N) b := by
            let P4 : Block := {v₀, z₂, z₄, z₆}
            let f : Point → Block := fun x => {b, x}
            have hf_inj : Set.InjOn f ↑P4 := fun x hx y hy heq => by
              by_contra hne
              have hxb : b ≠ x := by
                have hx' := Finset.mem_coe.mp hx; simp only [P4, mem_insert, mem_singleton] at hx'
                rcases hx' with h|h|h|h <;> rw [h]
                · exact hbv0
                · exact (hab_ne_V9 z₂ hz2V9).2
                · exact (hab_ne_V9 z₄ hz4V9).2
                · exact (hab_ne_V9 z₆ hz6V9).2
              exact hpair_ne_of_p b x y hxb hne heq
            have hSsub : P4.image f ⊆ (Absorbed N).filter (fun e => b ∈ e) := by
              intro e he; obtain ⟨x, hx, rfl⟩ := mem_image.mp he
              simp only [P4, mem_insert, mem_singleton] at hx
              rcases hx with h|h|h|h <;> rw [h]
              · have hcomm : ({b, v₀} : Block) = {v₀, b} := pair_comm b v₀
                exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(1 : Fin 6), mem_univ _, by dsimp only [N, f]; rw [hcomm]; exact mem_singleton_self _⟩, mem_insert_self _ _⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(2 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩, mem_insert_self _ _⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(3 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩, mem_insert_self _ _⟩
              · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨(4 : Fin 6), mem_univ _, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩, mem_insert_self _ _⟩
            have hz2z4 : z₂ ≠ z₄ := fun h => hz4ntu (h ▸ hz2tu)
            have hP4 : P4.card = 4 := by
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(hv0_ne z₂ hz2V9).symm, (hv0_ne z₄ hz4V9).symm, (hv0_ne z₆ hz6V9).symm⟩)]
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hz2z4, Ne.symm hz6_av.2.1⟩)]
              rw [card_pair (Ne.symm hz6_av.2.2.1)]
            have hScard : (P4.image f).card = 4 := by rw [card_image_of_injOn hf_inj, hP4]
            have := card_le_card hSsub; rw [hScard] at this; exact this
          have hdb : 1 ≤ deg (TSet L) b := by
            have : t_s ∈ (TSet L).filter (fun t => b ∈ t) := mem_filter.mpr ⟨hts, by rw [hts_eq]; simp⟩
            exact card_pos.mpr ⟨t_s, this⟩
          omega
        · -- v ∈ V9! Already proved hV9_deg3!
          have hvV9 : v ∈ V9 := by
            have hvW : v ∈ V11 v₀ := mem_erase.mpr ⟨hv0eq, mem_univ v⟩
            have hv_ne_ab : v ∉ ({a, b} : Block) := by simp [hva, hvb]
            by_contra hnv9
            have : v ∈ V11 v₀ \ V9 := mem_sdiff.mpr ⟨hvW, hnv9⟩
            rw [hR2eq] at this; exact hv_ne_ab this
          have hdv3 : 3 ≤ deg (TSet L) v := hV9_deg3 v hvV9
          omega
  exact color_of_simple_seed hsize (by omega : 6 ≤ 12) hc_prop hCompat
    (fun v => le_trans (hdeg5 v) (by omega))
    (fun B hB ⟨x, hxB⟩ => by have := (mem_filter.mp (hB hxB)).2; have := hdeg5 x; omega)


private lemma colorable_of_seven_clique {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hm11 : (TSet L).card ≤ 11)
    {a b c d e f g : Point}
    (hnd7 : ([a, b, c, d, e, f, g] : List Point).Nodup)
    (hFsub : ({{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}, {c, d, g}, {c, e, f}} : Space) ⊆ TSet L) :
    Colorable L := by
  let W := (TSet L).biUnion id
  let L7 : List Point := [a, b, c, d, e, f, g]
  let S7 : Block := L7.toFinset
  have hS7_card : S7.card = 7 := by rw [List.toFinset_card_of_nodup hnd7]; rfl
  have hS7_sub : S7 ⊆ W := by
    intro x hx
    have hx' : x ∈ L7 := List.mem_toFinset.mp hx
    simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with hx | hx | hx | hx | hx | hx | hx
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, d, e}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, d, e}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, f, g}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, f, g}, hFsub (by simp), by simp⟩
  have hv₀_notW : v₀ ∉ W := fun h => by
    obtain ⟨t, ht, hv₀t⟩ := mem_biUnion.mp h
    have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hv₀t⟩⟩; omega
  let R4 : List Point := (W \ S7).toList
  have hR4_len : R4.length = 4 := by
    rw [length_toList, card_sdiff_of_subset hS7_sub, hsupp, hS7_card]
  have hR4_nd : R4.Nodup := nodup_toList _
  let all12 : List Point := L7 ++ R4 ++ [v₀]
  have hall12_len : all12.length = 12 := by simp [all12, L7, hR4_len]
  have hall12_nd : all12.Nodup := by
    have hnd11 : (L7 ++ R4).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd7, hR4_nd, fun x hx y hy heq => ?_⟩
      subst heq
      have hy' := mem_sdiff.mp (mem_toList.mp hy)
      exact hy'.2 (List.mem_toFinset.mpr hx)
    rw [List.nodup_append]
    refine ⟨hnd11, List.nodup_singleton v₀, fun x hx y hy heq => ?_⟩
    subst heq; rw [List.mem_singleton.mp hy] at hx
    rcases List.mem_append.mp hx with h7 | h4
    · exact hv₀_notW (hS7_sub (List.mem_toFinset.mpr h7))
    · exact hv₀_notW (mem_sdiff.mp (mem_toList.mp h4)).1
  let fwd : Point → Point := fun i => all12[i.val]'(hall12_len.symm ▸ i.isLt)
  have hfwd_inj : Function.Injective fwd := fun i j heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hall12_nd).mp heq)
  let σ : Equiv.Perm Point := (Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)).symm
  have hσ_fwd : ∀ i : Point, σ (fwd i) = i := fun i =>
    Equiv.symm_apply_apply (Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)) i
  have hσ0 : σ a = 0 := hσ_fwd 0
  have hσ1 : σ b = 1 := hσ_fwd 1
  have hσ2 : σ c = 2 := hσ_fwd 2
  have hσ3 : σ d = 3 := hσ_fwd 3
  have hσ4 : σ e = 4 := hσ_fwd 4
  have hσ5 : σ f = 5 := hσ_fwd 5
  have hσ6 : σ g = 6 := hσ_fwd 6
  have hσ11 : σ v₀ = 11 := by
    have h11 : fwd 11 = v₀ := by
      dsimp only [fwd, all12]
      rw [List.getElem_append_right (by simp [L7, hR4_len])]
      simp [L7, hR4_len]
    rw [← h11]; exact hσ_fwd 11
  let mapB : Block → Block := fun B => B.map σ.toEmbedding
  have hmapB_inj : Function.Injective mapB := Finset.map_injective σ.toEmbedding
  let L' : Space := L.image mapB
  have hT'_eq : L'.filter (fun B => 3 ≤ B.card) = (TSet L).image mapB := by
    ext B; simp only [L', TSet, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hAL, rfl⟩, h3⟩; exact ⟨A, ⟨hAL, by simpa [mapB] using h3⟩, rfl⟩
    · rintro ⟨A, ⟨hAL, h3⟩, rfl⟩; exact ⟨⟨A, hAL, rfl⟩, by simpa [mapB] using h3⟩
  have hsub_fano7 : E19Fano7Cert.stateOf12 E19Fano7Cert.fano7Masks ⊆ L'.filter (fun B => 3 ≤ B.card) := by
    rw [hT'_eq]
    intro B hB
    have hB_cases : B = {0, 1, 2} ∨ B = {0, 3, 4} ∨ B = {0, 5, 6} ∨ B = {1, 3, 5} ∨ B = {1, 4, 6} ∨ B = {2, 3, 6} ∨ B = {2, 4, 5} := by
      have hdec : E19Fano7Cert.stateOf12 E19Fano7Cert.fano7Masks =
          {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}} := by decide
      rw [hdec] at hB; simpa [mem_insert, mem_singleton] using hB
    rcases hB_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_image.mpr ⟨{a, b, c}, hFsub (by simp), by simp [mapB, hσ0, hσ1, hσ2]⟩
    · exact mem_image.mpr ⟨{a, d, e}, hFsub (by simp), by simp [mapB, hσ0, hσ3, hσ4]⟩
    · exact mem_image.mpr ⟨{a, f, g}, hFsub (by simp), by simp [mapB, hσ0, hσ5, hσ6]⟩
    · exact mem_image.mpr ⟨{b, d, f}, hFsub (by simp), by simp [mapB, hσ1, hσ3, hσ5]⟩
    · exact mem_image.mpr ⟨{b, e, g}, hFsub (by simp), by simp [mapB, hσ1, hσ4, hσ6]⟩
    · exact mem_image.mpr ⟨{c, d, g}, hFsub (by simp), by simp [mapB, hσ2, hσ3, hσ6]⟩
    · exact mem_image.mpr ⟨{c, e, f}, hFsub (by simp), by simp [mapB, hσ2, hσ4, hσ5]⟩
  have hsize' : ∀ B ∈ L', 2 ≤ B.card := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; simpa [mapB] using hsize A hA
  have hlin' : ∀ B1 ∈ L', ∀ B2 ∈ L', B1 ≠ B2 → (B1 ∩ B2).card ≤ 1 := by
    intro B1 h1 B2 h2 hne
    obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
    have hAne : A1 ≠ A2 := fun h => hne (h ▸ rfl)
    have hinter : mapB A1 ∩ mapB A2 = mapB (A1 ∩ A2) := (Finset.map_inter (f := σ.toEmbedding) A1 A2).symm
    rw [hinter, show (mapB (A1 ∩ A2)).card = (A1 ∩ A2).card from card_map _]
    exact hlin A1 hA1 A2 hA2 hAne
  have hmax' : ∀ B ∈ L', B.card ≤ 3 := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; simpa [mapB] using hmax A hA
  have hdom' : ∀ B ∈ L', 3 ≤ B.card → ∀ x ∈ B, x.val < 11 := by
    intro B hB h3 x hx
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hA3 : 3 ≤ A.card := by simpa [mapB] using h3
    obtain ⟨y, hyA, rfl⟩ := mem_map.mp hx
    have hyW : y ∈ W := mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, hA3⟩, hyA⟩
    have hyne : y ≠ v₀ := fun h => hv₀_notW (h ▸ hyW)
    have hσne : σ y ≠ 11 := fun h => hyne (σ.injective (h.trans hσ11.symm))
    have hlt12 : (σ y).val < 12 := (σ y).isLt
    have hne11 : (σ y).val ≠ 11 := fun h => hσne (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt12) hne11
  have hm11' : (L'.filter fun B => 3 ≤ B.card).card ≤ 11 := by
    rw [hT'_eq, card_image_of_injective _ hmapB_inj]; exact hm11
  obtain ⟨c', hc'⟩ := E19Fano7Cert.color_of_canonical_fano7 L' hsize' hlin' hmax' hdom' hsub_fano7 hm11'
  refine ⟨fun A => c' ⟨mapB A.1, mem_image.mpr ⟨A.1, A.2, rfl⟩⟩, ?_⟩
  intro A B hAB hmeet
  refine hc' _ _ (fun h => hAB (Subtype.ext (hmapB_inj (congrArg Subtype.val h)))) ?_
  change (mapB A.1 ∩ mapB B.1).Nonempty
  rw [← Finset.map_inter]; exact hmeet.map



private def Colorable (L : Space) : Prop :=
  ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private structure BaseHyp (L : Space) (v₀ : Point) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  linear : Linear L
  covers : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 3
  cone : ∀ a ∈ L, v₀ ∈ a → a.card = 2
  supp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x
  m_ge10 : 10 ≤ (TSet L).card
  m_le11 : (TSet L).card ≤ 11

end E19H2H4H1Part3

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

open Finset E19H2H4H1Part3
open scoped Classical

def H1 : Prop := ∀ (L : Space) (v₀ : Point), BaseHyp L v₀ →
  ∀ (c : ↑(TSet L) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2) →
    ∀ (w : Fin 6 → Point), Function.Injective w →
      (∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ) →
      (((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w) →
      ((((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
        5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
              ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card) →
      ∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
        ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6

def H2 : Prop := ∀ (L : Space) (v₀ : Point), BaseHyp L v₀ →
  ∀ (c : ↑(TSet L) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ γ : Fin 6, ((TSet L).attach.filter fun A => c A = γ).card ≤ 2) →
    ∀ (w : Fin 6 → Point), Function.Injective w →
      (∀ γ : Fin 6, w γ ∈ V11 v₀ \ SCol6 c γ) →
      (((V11 v₀).filter fun v => deg (TSet L) v = 1) ⊆ univ.image w) →
      ((((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
        5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
              ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card) →
      (∃ N : Fin 6 → Space, Compatible L c N ∧ (∀ γ : Fin 6, ({v₀, w γ} : Block) ∈ N γ) ∧
        ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 6) →
      E19H2H4H1Part3.Colorable L

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 L hsetup hm10 hm11
  rcases hsetup with ⟨hsize, hlin, hcov, hmax, _, hsupp, _, _, _⟩
  change 10 ≤ (TSet L).card at hm10
  change (TSet L).card ≤ 11 at hm11
  change ((TSet L).biUnion id).card = 11 at hsupp
  obtain ⟨v₀, hv₀_deg0, hW_eq⟩ := exists_cone hsize hlin hcov hmax hsupp
  have hv₀_notT : ∀ t ∈ TSet L, v₀ ∉ t := fun t ht hv => by
    have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hv⟩⟩; omega
  have hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2 := fun a ha hv => by
    by_contra hne2; have h3 : 3 ≤ a.card := by have := hsize a ha; omega
    exact hv₀_notT a (mem_filter.mpr ⟨ha, h3⟩) hv
  have hsupp11 : ∀ x ∈ V11 v₀, 1 ≤ deg (TSet L) x := fun x hx => by
    have h1 := (hW_eq x (mem_erase.mp hx).1).1
    exact card_pos.mpr (by
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp (by
        have hWsub : (TSet L).biUnion id ⊆ V11 v₀ := biUnion_subset.mpr fun t ht y hy =>
          mem_erase.mpr ⟨fun h => hv₀_notT t ht (h ▸ hy), mem_univ y⟩
        have hWeq : (TSet L).biUnion id = V11 v₀ := eq_of_subset_of_card_le hWsub (by
          rw [hsupp, V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
        exact hWeq.symm ▸ hx)
      exact ⟨t, mem_filter.mpr ⟨ht, hxt⟩⟩)
  have hbase : BaseHyp L v₀ := ⟨hsize, hlin, hcov, hmax, hv₀, hsupp11, hm10, hm11⟩
  have hlinT : E19H2H4H2Part2.Linear (TSet L) := fun a ha b hb hne =>
    hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  have h3T : ∀ t ∈ TSet L, t.card = 3 := fun t ht => triple_card_eq3 hmax ht
  have hT_sub : ∀ t ∈ TSet L, t ⊆ V11 v₀ := fun t ht x hx =>
    mem_erase.mpr ⟨fun h => hv₀_notT t ht (h ▸ hx), mem_univ x⟩
  have hV11_card : (V11 v₀).card = 11 := by rw [V11, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hcovW : ∀ x ∈ V11 v₀, ∃ t ∈ TSet L, x ∈ t := fun x hx => by
    obtain ⟨t, ht⟩ := card_pos.mp (hsupp11 x hx); exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  rcases E19H2H4H2Part2.paired6_or_seven_clique_or_ag9 hlinT h3T hT_sub hV11_card hcovW hm10 hm11 with
      ⟨c, hc, hpair⟩ | ⟨F, hFT, hF7, hFcl⟩ | ⟨hT11, ts, hts, V9, hV9sub, hV99, hHinV9, C0, C1, C2, hC0, hC1, hC2, hd01, hd02, hd12, hC03, hC13, hC23, hpd0, hpd1, hpd2⟩
  · obtain ⟨w, hw_inj, hw_av, hR1_sub, hU2_props⟩ :=
      pick_star_k6 hlin hmax hv₀ hsupp11 hm10 hm11 hc hpair
    have hU2_bound : (((V11 v₀).filter fun v => deg (TSet L) v = 2) \ univ.image w).Nonempty →
        5 ≤ ((((V11 v₀).filter fun v => deg (TSet L) v = 1) ∪
              ((V11 v₀).filter fun v => deg (TSet L) v = 2)).filter fun v => v ∈ univ.image w).card := by
      intro hne
      let R₁ := (V11 v₀).filter fun v => deg (TSet L) v = 1
      let R₂ := (V11 v₀).filter fun v => deg (TSet L) v = 2
      change 5 ≤ ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card
      have hgt5 : ¬ (R₁ ∪ R₂).card ≤ 5 := fun h5 => by
        obtain ⟨u, hu⟩ := hne; exact (mem_sdiff.mp hu).2 (hU2_props.2.1 h5 (mem_sdiff.mp hu).1)
      have hpart : (R₁ ∪ R₂).card = ((R₁ ∪ R₂).filter fun v => v ∈ univ.image w).card + (R₂ \ univ.image w).card := by
        have h1 : (R₁ ∪ R₂).filter (fun v => v ∈ univ.image w) = (R₁ ∪ R₂) ∩ univ.image w := by ext v; simp
        have h2 : (R₁ ∪ R₂) \ univ.image w = R₂ \ univ.image w := by
          ext v; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨h12, hn⟩ => ⟨h12.resolve_left (fun h1 => hn (hR1_sub h1)), hn⟩, fun ⟨h2, hn⟩ => ⟨Or.inr h2, hn⟩⟩
        rw [h1, ← h2, add_comm]; exact (card_sdiff_add_card_inter _ _).symm
      by_cases h6 : (R₁ ∪ R₂).card = 6
      · have hle1 : (R₂ \ univ.image w).card ≤ 1 := hU2_props.2.2.1 h6; omega
      · have hle2 : (R₂ \ univ.image w).card ≤ 2 := hU2_props.2.2.2; omega
    exact h2 L v₀ hbase c hc hpair w hw_inj hw_av hR1_sub hU2_bound
      (h1 L v₀ hbase c hc hpair w hw_inj hw_av hR1_sub hU2_bound)
  · have hFlin : E19H2H4H2Part2.Linear F := fun a ha b hb => hlinT a (hFT ha) b (hFT hb)
    have hF3 : ∀ t ∈ F, t.card = 3 := fun t ht => h3T t (hFT ht)
    obtain ⟨a, b, c, d, e, f, g, hnd7, hFeq⟩ := E19H2H4H2Part2.seven_clique_is_fano7 hFlin hF3 hFcl hF7
    exact colorable_of_seven_clique hsize hlin hmax hsupp hv₀_deg0 hm11 hnd7 (hFeq ▸ hFT)
  · exact colorable_of_ag9 hsize hlin hcov hmax hv₀ hsupp11 hT11 hts hV9sub hV99 hHinV9 hC0 hC1 hC2 hd01 hd02 hd12 hC03 hC13 hC23 hpd0 hpd1 hpd2

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
